import Canon.Lemmas.HigherFusion.FusionTwo.AdjunctionSymm
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.TwoComponents
import Canon.Lemmas.StatementNotions.Supercohomology.InvertibleClasses
import Canon.Lemmas.StatementNotions.Supercohomology.KappaWords
import Canon.Lemmas.StatementNotions.Supercohomology.ParallelEquivalences

/-!
# Invertible objects of a context of super vector spaces

A simple 1-morphism between invertible objects of a context of super vector spaces is an equivalence
if it has no odd 2-endomorphisms.  A composite of two simple 1-morphisms with odd 2-endomorphisms
has two different simple summands, and these are equivalences.  So of three invertible objects two
are equivalent.

## Main definitions

* `StatementNotions.parityRank`: the dimension of the 2-endomorphisms of a parity.

## Main results

* `StatementNotions.finrank_end_comp`: the 2-endomorphisms of a composite.
* `StatementNotions.exists_isEquivalence_comp`: the equivalence in a composite.
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat Limits

noncomputable section

namespace StatementNotions

open FurtherProofs
open FurtherProofs.EmergentFermions (bit_cases exists_decomposition
  LineFamily.finrank_comp_adjoint)
open FurtherProofs.MultifusionClassification (IsInvertible)
open ShortProofs.HigherFusion (InvertibleContext)

section

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [IsPresemisimple C] {a b : C}

theorem simple_of_finrank_end (h : Module.finrank ℂ (a ⟶ a) = 1) : Simple a := by
  have h0 : 𝟙 a ≠ 0 := fun h0 => by
    have : Subsingleton (a ⟶ a) := ⟨fun f g => by
      rw [← Category.comp_id f, ← Category.comp_id g, h0, comp_zero, comp_zero]⟩
    exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := ℂ)).symm.trans h)
  exact Reduction.simple_of_scalar_end (k := ℂ) (fun h => h0 ((IsZero.iff_id_eq_zero a).1 h))
    fun f => ((finrank_eq_one_iff_of_nonzero' (𝟙 a) h0).1 h f).imp fun _ h => h.symm

theorem nonempty_iso_of_finrank_ne_zero [Simple a] [Simple b]
    (h : Module.finrank ℂ (a ⟶ b) ≠ 0) : Nonempty (a ≅ b) := by
  by_contra hc
  have : Subsingleton (a ⟶ b) := subsingleton_of_forall_eq 0 fun t => by_contra fun ht =>
    hc ⟨@asIso _ _ _ _ t (IsPresemisimple.isIso_of_simple ht)⟩
  exact h Module.finrank_zero_of_subsingleton

end

theorem simple_superLines : ∀ s, Simple (superLines.line s)
  | ⟨0, _⟩ =>
    have : IsFusion ℂ (SuperVec.{0} ℂ).1 := VecG.isFusion
    IsFusion.simple_unit ℂ (SuperVec.{0} ℂ).1
  | ⟨1, _⟩ => VecG.single_simple _

theorem homOrthogonal_superLines : HomOrthogonal superLines.line := fun s t h =>
  subsingleton_of_forall_eq 0 fun f => by
    fin_cases s <;> fin_cases t
    exacts [(h rfl).elim, SuperVec.hom_unit_fermionLine_eq_zero ℂ f,
      SuperVec.hom_fermionLine_unit_eq_zero f, (h rfl).elim]

variable {ι : Type} {X : CentralCat.{0, u} ℂ ι (SuperVec.{0} ℂ).1} {i j : ι}
  {x y z : X.toGrayCat.hom i j}

/-- The action of super vector spaces on an object, on its right. -/
abbrev rightFunctor (x : X.toGrayCat.hom i j) : (SuperVec.{0} ℂ).1 ⥤ (x ⟶ x) :=
  X.central.fn j ⋙ X.toGrayCat.actLeft x

theorem isEquivalence_lineAt (x : X.toGrayCat.hom i j) (s : ZMod 2) :
    Bicategory.IsEquivalence (lineAt X superLines x s) :=
  let e : lineAt X superLines x s ≫ lineAt X superLines x s ≅ 𝟙 x :=
    Functor.Monoidal.μIso (rightFunctor x) _ _ ≪≫ (rightFunctor x).mapIso
      (superLines.mul (CharTwo.add_self_eq_zero s) ≪≫ superLines.unit.symm) ≪≫
        (Functor.Monoidal.εIso (rightFunctor x)).symm
  ⟨_, ⟨e.symm⟩, ⟨e⟩⟩

/-- A 1-morphism is its composite with the line of zero. -/
def compLineZero (f : x ⟶ y) : f ≅ f ≫ lineAt X superLines y 0 :=
  (ρ_ f).symm ≪≫ whiskerLeftIso f (lineOneIso superLines y)

section Lines

variable (hj : (X.central.fn j).IsEquivalence)

include hj

theorem isEquivalence_rightFunctor (hx : IsInvertible x) : (rightFunctor x).IsEquivalence :=
  have := isEquivalence_actLeft hx
  inferInstance

theorem simple_lineAt (hx : IsInvertible x) (s : ZMod 2) : Simple (lineAt X superLines x s) :=
  have := isEquivalence_rightFunctor hj hx
  have := simple_superLines s
  simple_obj (rightFunctor x) _

theorem simple_id_of_isInvertible (hx : IsInvertible x) : Simple (𝟙 x) :=
  have := simple_lineAt hj hx 0
  Simple.of_iso (lineOneIso superLines x)

theorem homOrthogonal_lineAt (hx : IsInvertible x) : HomOrthogonal (lineAt X superLines x) :=
  fun _ _ h => by
    have := isEquivalence_rightFunctor hj hx
    have := homOrthogonal_superLines h
    exact (rightFunctor x).map_surjective.subsingleton

theorem exists_iso_lineAt (hx : IsInvertible x) (e : x ⟶ x) [Simple e] :
    ∃ s, Nonempty (e ≅ lineAt X superLines x s) := by
  have hJ := isEquivalence_rightFunctor hj hx
  obtain ⟨e', ⟨i⟩⟩ := hJ.essSurj.mem_essImage e
  have : Simple e' := (simple_obj_iff (rightFunctor x) e').1 (Simple.of_iso i)
  exact (exists_iso_line e').imp fun s ⟨i'⟩ => ⟨i.symm ≪≫ (rightFunctor x).mapIso i'⟩

/-- An equivalence has no odd 2-endomorphisms. -/
theorem subsingleton_hom_line (hy : IsInvertible y) {f : x ⟶ y} (hf : Bicategory.IsEquivalence f) :
    Subsingleton (f ⟶ f ≫ lineAt X superLines y 1) := by
  have := CoherentSections.isEquivalence_precomp hf y
  have := homOrthogonal_lineAt hj hy (zero_ne_one (α := ZMod 2))
  have : Subsingleton (f ≫ lineAt X superLines y 0 ⟶ f ≫ lineAt X superLines y 1) :=
    (precomp y f).map_surjective.subsingleton
  exact ⟨fun s t => (cancel_epi (compLineZero f).inv).1 (Subsingleton.elim _ _)⟩

end Lines

/-- The dimension of the 2-morphisms of parity `s` from a 1-morphism to itself. -/
def parityRank (f : x ⟶ y) (s : ZMod 2) : ℕ :=
  Module.finrank ℂ (f ⟶ f ≫ lineAt X superLines y s)

theorem finrank_end_eq (f : x ⟶ y) : Module.finrank ℂ (f ⟶ f) = parityRank f 0 :=
  (Linear.homCongr ℂ (Iso.refl f) (compLineZero f)).finrank_eq

theorem parityRank_adjoint {f : x ⟶ y} {r : y ⟶ x} (adj : f ⊣ r) (s : ZMod 2) :
    parityRank r s = parityRank f s := by
  have := precomp_additive ℂ x f
  have : (precomp x f).Linear ℂ := ⟨fun θ c => LocallyLinear.whiskerLeft_smul f c θ⟩
  calc Module.finrank ℂ (r ⟶ r ≫ lineAt X superLines x s)
      = Module.finrank ℂ (r ≫ 𝟙 x ⟶ r ≫ lineAt X superLines x s) :=
        (Linear.homCongr ℂ (ρ_ r).symm (Iso.refl _)).finrank_eq
    _ = Module.finrank ℂ (𝟙 x ⟶ f ≫ r ≫ lineAt X superLines x s) :=
        ((adj.precompAdj x).homLinearEquivOfLinear _ _).finrank_eq
    _ = Module.finrank ℂ (𝟙 x ⟶ (f ≫ lineAt X superLines y s) ≫ r) :=
        (Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso f (linePass X superLines r s).symm ≪≫
          (α_ _ _ _).symm)).finrank_eq
    _ = Module.finrank ℂ (𝟙 x ≫ f ⟶ f ≫ lineAt X superLines y s) :=
        (LineFamily.finrank_comp_adjoint adj _ _).symm
    _ = _ := (Linear.homCongr ℂ (λ_ f) (Iso.refl _)).finrank_eq

variable (hX : InvertibleContext ℂ X)

include hX

theorem parityRank_zero (f : x ⟶ y) [Simple f] : parityRank f 0 = 1 :=
  (finrank_end_eq f).symm.trans (finrank_eq_one (𝟙 f) (id_nonzero f) fun t =>
    (exists_smul_id_of_simple (hX.isFiniteSemisimple i j) t).imp fun _ h => h.symm)

theorem simple_of_adjunction {f : x ⟶ y} [Simple f] {r : y ⟶ x} (adj : f ⊣ r) : Simple r :=
  have := (hX.isFiniteSemisimple i j y x).1
  simple_of_finrank_end
    ((finrank_end_eq r).trans ((parityRank_adjoint adj 0).trans (parityRank_zero hX f)))

/-- A simple 1-morphism with odd 2-endomorphisms absorbs the odd line. -/
theorem nonempty_iso_comp_line (f : x ⟶ y) [Simple f] (h : parityRank f 1 ≠ 0) :
    Nonempty (f ≅ f ≫ lineAt X superLines y 1) := by
  have := (hX.isFiniteSemisimple i j x y).1
  have := CoherentSections.isEquivalence_postcomp (isEquivalence_lineAt y 1) x
  have : Simple (f ≫ lineAt X superLines y 1) := simple_obj (postcomp x _) f
  exact nonempty_iso_of_finrank_ne_zero h

theorem parityRank_one (f : x ⟶ y) [Simple f] (h : parityRank f 1 ≠ 0) : parityRank f 1 = 1 := by
  obtain ⟨e⟩ := nonempty_iso_comp_line hX f h
  exact (Linear.homCongr ℂ (Iso.refl f) (e.symm ≪≫ compLineZero f)).finrank_eq.trans
    (parityRank_zero hX f)

variable (hj : (X.central.fn j).IsEquivalence)

include hj

/-- The 2-endomorphisms of a composite through an invertible object. -/
theorem finrank_end_comp (hy : IsInvertible y) (f : x ⟶ y) (g : y ⟶ z) :
    Module.finrank ℂ (f ≫ g ⟶ f ≫ g) =
      parityRank g 0 * parityRank f 0 + parityRank g 1 * parityRank f 1 := by
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hX.hasAdjoints g
  have hB := hX.isFiniteSemisimple i j
  have := (hB y y).1
  have hs := simple_lineAt hj hy
  obtain ⟨D⟩ := exists_decomposition (X := lineAt X superLines y)
    (fun S hS => exists_iso_lineAt hj hy S) (g ≫ r)
  have := precomp_additive ℂ y f
  have := (hB x y).2.1
  have h : Module.finrank ℂ (f ≫ g ⟶ f ≫ g) = ∑ s, parityRank g s * parityRank f s := by
    rw [LineFamily.finrank_comp_adjoint adj]
    refine ((Linear.homCongr ℂ (Iso.refl f) (α_ f g r)).finrank_eq.trans
      (D.finrank_hom_map (k := ℂ) (precomp y f) (homOrthogonal_lineAt hj hy)
        (fun s => exists_smul_id_of_simple hB) (fun s => id_nonzero _) f)).trans
          (Finset.sum_congr rfl fun s _ => congrArg (· * _) ?_)
    rw [← LineFamily.finrank_comp_adjoint adj, (hB y z).finrank_hom_comm]
    exact (Linear.homCongr ℂ (Iso.refl g) (linePass X superLines g s)).finrank_eq
  exact h.trans (Fin.sum_univ_two fun s : ZMod 2 => parityRank g s * parityRank f s)

/-- A simple 1-morphism without odd 2-endomorphisms is an equivalence. -/
theorem isEquivalence_of_parityRank (hx : IsInvertible x) (hy : IsInvertible y) (f : x ⟶ y)
    [Simple f] (h : parityRank f 1 = 0) : Bicategory.IsEquivalence f := by
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hX.hasAdjoints f
  have hB := hX.isFiniteSemisimple i j
  have := (hB x x).1
  have := (hB y y).1
  have := simple_id_of_isInvertible hj hx
  have := simple_id_of_isInvertible hj hy
  have h0 := parityRank_zero hX f
  have : Simple (f ≫ r) := simple_of_finrank_end <| by
    rw [finrank_end_comp hX hj hy, parityRank_adjoint adj, parityRank_adjoint adj, h0, h]
  have : Simple (r ≫ f) := simple_of_finrank_end <| by
    rw [finrank_end_comp hX hj hx, parityRank_adjoint adj, parityRank_adjoint adj, h0, h]
  have := IsPresemisimple.isIso_of_simple (unit_ne_zero (k := ℂ) adj (Simple.not_isZero f))
  have := IsPresemisimple.isIso_of_simple (counit_ne_zero (k := ℂ) adj (Simple.not_isZero f))
  exact ⟨r, ⟨asIso adj.unit⟩, ⟨asIso adj.counit⟩⟩

/-- A simple 1-morphism with odd 2-endomorphisms is isomorphic to all parallel simple ones. -/
theorem nonempty_iso_of_parityRank (hx : IsInvertible x) (hy : IsInvertible y) (f g : x ⟶ y)
    [Simple f] [Simple g] (hf : parityRank f 1 ≠ 0) : Nonempty (f ≅ g) := by
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hX.hasAdjoints f
  have hB := hX.isFiniteSemisimple i j
  have := (hB x x).1
  have := (hB x y).1
  have h : ¬ IsZero (g ≫ r) := fun h => by
    have : Subsingleton (g ≫ r ⟶ g ≫ r) := ⟨fun _ _ => h.eq_of_src _ _⟩
    have h' := finrank_end_comp hX hj hy g r
    rw [parityRank_adjoint adj, parityRank_zero hX, parityRank_zero hX,
      Module.finrank_zero_of_subsingleton] at h'
    omega
  obtain ⟨e, he, ⟨R⟩⟩ := exists_simple_retract h
  obtain ⟨s, ⟨i⟩⟩ := exists_iso_lineAt hj hx e
  have hi : R.i ≠ 0 := fun h => Simple.not_isZero e <| by
    rw [IsZero.iff_id_eq_zero, ← R.retract, h, zero_comp]
  obtain ⟨k⟩ : Nonempty (f ≫ lineAt X superLines y s ≅ f) := by
    obtain rfl | rfl := bit_cases s
    exacts [⟨(compLineZero f).symm⟩, (nonempty_iso_comp_line hX f hf).map Iso.symm]
  refine nonempty_iso_of_finrank_ne_zero fun h0 => hi ?_
  have h1 : Module.finrank ℂ (e ⟶ g ≫ r) = 0 := by
    rw [← LineFamily.finrank_comp_adjoint adj, (Linear.homCongr ℂ (whiskerRightIso i f ≪≫
      linePass X superLines f s ≪≫ k) (Iso.refl g)).finrank_eq, h0]
  have := (hB x x).2.1 e (g ≫ r)
  exact @Subsingleton.elim _ (Module.finrank_zero_iff.1 h1) _ _

/-- **Of three invertible objects two are equivalent**: a composite of simple 1-morphisms with odd
2-endomorphisms contains an equivalence. -/
theorem exists_isEquivalence_comp (hx : IsInvertible x) (hy : IsInvertible y) (hz : IsInvertible z)
    (f : x ⟶ y) (g : y ⟶ z) [Simple f] [Simple g] (hf : parityRank f 1 ≠ 0)
    (hg : parityRank g 1 ≠ 0) : ∃ h : x ⟶ z, Bicategory.IsEquivalence h := by
  by_contra hc
  have hB := hX.isFiniteSemisimple i j
  have := (hB x z).1
  have := (hB x z).2.1
  have h2 := finrank_end_comp hX hj hy f g
  rw [parityRank_zero hX, parityRank_zero hX, parityRank_one hX f hf, parityRank_one hX g hg] at h2
  obtain ⟨w, hw, -⟩ := exists_simple_retract (X := f ≫ g) fun h => by
    have : Subsingleton (f ≫ g ⟶ f ≫ g) := ⟨fun _ _ => h.eq_of_src _ _⟩
    rw [Module.finrank_zero_of_subsingleton] at h2
    omega
  obtain ⟨D⟩ := exists_decomposition (X := fun _ : Unit => w) (fun s hs =>
    ⟨(), nonempty_iso_of_parityRank hX hj hx hz s w fun h =>
      hc ⟨s, isEquivalence_of_parityRank hX hj hx hz s h⟩⟩) (f ≫ g)
  have h1 := D.finrank_hom_eq_sum_mul (k := ℂ) (fun i j h => (h rfl).elim)
    (fun _ => exists_smul_id_of_simple hB) (fun _ => id_nonzero w) (f ≫ g)
  rw [Fintype.sum_unique, (hB x z).finrank_hom_comm w, h2] at h1
  have h3 : Module.finrank ℂ (f ≫ g ⟶ w) ≤ 1 ∨ 2 ≤ Module.finrank ℂ (f ≫ g ⟶ w) := by omega
  obtain h | h := h3 <;> nlinarith

omit hj in
/-- Every invertible endomorphism of an object has a simple 1-morphism to the unit. -/
theorem exists_simple_hom_unit (hi : (X.central.fn i).IsEquivalence) {x : X.toGrayCat.hom i i}
    (hx : IsInvertible x) : ∃ f : x ⟶ X.toGrayCat.unit i, Simple f := by
  by_contra! hc
  have := simple_id_of_isInvertible hi hx
  have := (hX.isFiniteSemisimple i i x (X.toGrayCat.unit i)).1
  refine Simple.not_isZero (𝟙 x) (hX.detectedByUnit i (𝟙 x) fun _ f => ?_)
  by_contra hf
  obtain ⟨g, hg, -⟩ := exists_simple_retract hf
  exact hc g hg

end StatementNotions
