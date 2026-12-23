import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.TransportConservative
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ChartValues
import Canon.DerivedGeometry.PerfectArtinStack
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueAlongEdge
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.Limits.DiscreteLimit
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.SheafLimits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.SparseSums

/-!
# Compact sheaves have bounded cohomology

Let `F n` be quasi-coherent sheaves on any prestack whose values at all points have no homology
below `n`.  At each point only finitely many of them reach a given degree, so their coproduct is
their product as well.  Hence out of a compact sheaf, which sees finitely many summands of a
coproduct, there is only the zero map to the sheaves of large degree; on a perfect Artin stack this
holds for the structure sheaf.

See more: Drinfeld–Gaitsgory, *On some finiteness questions for algebraic stacks*.

## Main results

* `SatakeTheory.exists_comp_sigmaProj_eq`: such a coproduct is a product;
* `SatakeTheory.exists_forall_subsingleton_hom_of_sparse`: maps out of a compact sheaf;

-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open CategoryTheory.Limits
open DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)
open InfinityCat.DiscreteDiagram (sset IsHomotopyProduct)
open CategoryTheory.Triangulated.CompactThick (sigmaProj factorsFiniteSums ι_sigmaProj_self
  ι_sigmaProj_of_ne)

noncomputable section

namespace SatakeTheory

/-- If the maps to `y` are the families of maps to the `a s`, then those to `x` are so too exactly
when composition with the comparison is bijective. -/
theorem bijective_comp_family_iff {C : Type*} [Category* C] {w x y : C} {S : Type*} {a : S → C}
    {φ : x ⟶ y} {π : ∀ s, y ⟶ a s} {e : ∀ s, x ⟶ a s} (h : ∀ s, φ ≫ π s = e s)
    (hπ : Function.Bijective fun (f : w ⟶ y) (s : S) => f ≫ π s) :
    (Function.Bijective fun (f : w ⟶ x) (s : S) => f ≫ e s) ↔
      Function.Bijective fun f : w ⟶ x => f ≫ φ := by
  rw [← hπ.of_comp_iff' fun f : w ⟶ x => f ≫ φ]
  refine iff_of_eq (congrArg _ (funext fun f => funext fun s => ?_))
  rw [Function.comp_apply, Category.assoc, h]

/-- Composition with an isomorphism is bijective. -/
theorem bijective_comp_of_isIso {C : Type*} [Category* C] {w x y : C} (φ : x ⟶ y) [IsIso φ] :
    Function.Bijective fun f : w ⟶ x => f ≫ φ :=
  ⟨fun _ _ h => (cancel_mono φ).1 h, fun f => ⟨f ≫ inv φ, by simp⟩⟩

variable {k : Type u} [Field k] [CharZero k]

section Modules

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) {S : Type (u + 1)} [Small.{u} S]

/-- Small discrete diagrams of modules have final cones. -/
theorem exists_isFinalCone_moduleCategory (p : sset S ⟶ moduleCategory R) :
    ∃ (c : sset S ⊗ Δ[1] ⟶ moduleCategory R) (y : (moduleCategory R) _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y := by
  obtain ⟨_, hp⟩ := exists_isPresentable_moduleCategory R
  obtain ⟨c, hc⟩ := hp.hasSmallLimits (sset S) (fun _ => ‹Small.{u} S›) p
  exact ⟨coneCylinder c, coneApex c, ι₁_coneCylinder c, ι₀_coneCylinder c,
    (isLimitCone_iff_isFinalCone c).1 hc⟩

/-- Edges of modules form a product when the maps out of the shifts of the algebra are families
of maps to their targets. -/
theorem isHomotopyProduct_of_unitShifts {x : (moduleCategory R) _⦋0⦌}
    {a : S → (moduleCategory R) _⦋0⦌} (e : ∀ s, Edge x (a s))
    (he : ∀ n : ℤ, Function.Bijective fun (f : HomotopyCategory.mk
        (V := (truncation 2).obj (moduleCategory R))
        (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) ⟶ HomotopyCategory.mk x)
      (s : S) => f ≫ HomotopyCategory.homMk (e s).toTruncated) : IsHomotopyProduct e := by
  have := quasicategory_moduleCategory R
  obtain ⟨c, y, c₁, c₀, hc⟩ := exists_isFinalCone_moduleCategory R (DiscreteDiagram.hom a)
  let π : ∀ s, Edge y (a s) := fun s => DiscreteDiagram.edgeAt c s
    (by rw [c₀, SSet.const_app_vertex]) (by rw [c₁]; exact DiscreteDiagram.hom_app_zero a s)
  have hπ : IsHomotopyProduct π :=
    DiscreteDiagram.isHomotopyProduct_of_isFinalCone (h₀ := c₀) (h₁ := c₁) (fun s => rfl) hc
  obtain ⟨φ, hφ⟩ := (hπ x).2 fun s => HomotopyCategory.homMk (e s).toTruncated
  obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq φ
  have := (isInvertibleEdge_iff_isIso_class d).1
    (isInvertibleEdge_of_bijective_unitShifts d fun n =>
      (bijective_comp_family_iff (congrFun hφ) (hπ _)).1 (he n))
  exact fun w => (bijective_comp_family_iff (congrFun hφ) (hπ w)).2 (bijective_comp_of_isIso _)

end Modules

section Sheaves

variable {Z : Prestack k} [Preadditive (qcohHo.obj (op Z))]

/-- The sheaves of a sequence, as objects of the homotopy category. -/
abbrev sequenceObj (E : ℕ → (QCoh Z : SSet.{u + 1}) _⦋0⦌) (n : ULift.{u} ℕ) : qcohHo.obj (op Z) :=
  (SSet.hoObj (E n.down) : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))

variable {E : ℕ → (QCoh Z : SSet.{u + 1}) _⦋0⦌} [HasCoproduct (sequenceObj E)]
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  (hy : (dgPoints.algebra Z).app _ y = algebraVertex R)

/-- The value of a zero map is zero. -/
theorem valueFunctor_map_zero (A B : qcohHo.obj (op Z)) :
    letI := hoPreadditive (isStableCategory_moduleCategory R)
    (valueFunctor hy).map (0 : A ⟶ B) = 0 := by
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have hZ := isStableCategory_qcoh Z
  obtain ⟨z, hz⟩ := hZ.exists_zero
  have := hZ.quasicategory
  have := quasicategory_moduleCategory R
  let W : qcohHo.obj (op Z) := (SSet.hoObj z : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))
  have hW : IsZero ((valueFunctor hy).obj W) := isZero_hoObj_of_isZeroVertex
    (isZeroVertex_app_of_preservesSmallColimits (preservesSmallColimits_pointValue hy)
      (isStableCategory_moduleCategory R).exists_zero hz)
  rw [← comp_zero (f := (0 : A ⟶ W)) (Z := B), Functor.map_comp, hW.eq_of_tgt
    ((valueFunctor hy).map (0 : A ⟶ W)) 0, zero_comp]

/-- Maps out of the shifts of the algebra to the value of a sparse coproduct are families of maps
to the values of the summands. -/
theorem bijective_unitShift_comp_value (m : ℤ) {N : ℕ}
    (hE : ∀ n, N ≤ n → ∀ a, ((valueTuple Z (E n) y).obj a).toDGModule.HomologyVanishes m) :
    Function.Bijective fun (f : (SSet.hoObj (moduleObject R
        ((SemifreeModule.unit R.1.obj).shift m)) : SSet.hoFunctor.obj (moduleCategory R)) ⟶
          (valueFunctor hy).obj (∐ sequenceObj E)) (n : ULift.{u} ℕ) =>
      f ≫ (valueFunctor hy).map (sigmaProj (sequenceObj E) n) := by
  have := (isStableCategory_qcoh Z).quasicategory
  have := quasicategory_moduleCategory R
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have hC : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK q => moduleCategory_exists_isColimitCocone R K hK q
  have : HasCoproducts.{u} (SSet.hoFunctor.obj (moduleCategory R)) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} hC
  have hJ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (valueFunctor hy) := fun J =>
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _
    (isCocomplete_qcoh Z) (fun _ _ => (preservesSmallColimits_iff _).1
      (preservesSmallColimits_pointValue hy) _ fun _ => ‹Small.{u} _›) J
  let V := valueFunctor hy
  let Y : ULift.{u} ℕ → SSet.hoFunctor.obj (moduleCategory R) := fun n => V.obj (sequenceObj E n)
  let L := isColimitOfHasCoproductOfPreservesColimit V (sequenceObj E)
  let e : V.obj (∐ sequenceObj E) ⟶ ∐ Y := Cofan.IsColimit.desc L (Sigma.ι Y)
  have he : ∀ n, V.map (Sigma.ι (sequenceObj E) n) ≫ e = Sigma.ι Y n :=
    fun n => Cofan.IsColimit.fac L (Sigma.ι Y) n
  have : IsIso e := by
    refine ⟨Sigma.desc fun n => V.map (Sigma.ι (sequenceObj E) n), ?_, ?_⟩
    · refine Cofan.IsColimit.hom_ext L _ _ fun n => ?_
      change V.map (Sigma.ι (sequenceObj E) n) ≫ e ≫ _ = V.map (Sigma.ι (sequenceObj E) n) ≫ 𝟙 _
      rw [← Category.assoc, he, Sigma.ι_desc, Category.comp_id]
    · refine Sigma.hom_ext _ _ fun n => ?_
      rw [← Category.assoc, Sigma.ι_desc, he, Category.comp_id]
  have hcomp : ∀ n, e ≫ sigmaProj Y n = V.map (sigmaProj (sequenceObj E) n) := fun n => by
    refine Cofan.IsColimit.hom_ext L _ _ fun i => ?_
    change V.map (Sigma.ι (sequenceObj E) i) ≫ e ≫ _ =
      V.map (Sigma.ι (sequenceObj E) i) ≫ V.map _
    rw [← Category.assoc, he, ← V.map_comp]
    by_cases h : i = n
    · subst h
      rw [ι_sigmaProj_self, ι_sigmaProj_self, V.map_id]
    · rw [ι_sigmaProj_of_ne _ h, ι_sigmaProj_of_ne _ h]
      exact (valueFunctor_map_zero hy _ _).symm
  refine (bijective_comp_family_iff hcomp (bijective_comp_sigmaProj Y
    (factorsFiniteSums_shift_unit R m)
    ((Finset.range N).map ⟨ULift.up, ULift.up_injective⟩) fun n hn => ?_)).2
      (bijective_comp_of_isIso e)
  have h := hE n.down (by
    by_contra h
    exact hn (Finset.mem_map.2 ⟨n.down, Finset.mem_range.2 (not_le.1 h), rfl⟩))
  rw [valueTuple_eq_pointValue hy] at h
  have h' := h 0
  change ∀ f : _ ⟶ SSet.hoObj ((pointValue hy).app _ (E n.down)), f = 0
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((pointValue hy).app _ (E n.down))
  rw [hM, forall_hom_shift_unit_eq_zero_iff]
  change (moduleOf R ((pointValue hy).app _ (E n.down))).toDGModule.HomologyVanishes m at h'
  rwa [hM, moduleOf_moduleObject] at h'

/-- **A coproduct of sheaves is a product** when at each point and in each degree only finitely many
summands have homology. -/
theorem exists_comp_sigmaProj_eq
    (hE : ∀ y (m : ℤ), ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      ((valueTuple Z (E n) y).obj a).toDGModule.HomologyVanishes m) {W : qcohHo.obj (op Z)}
    (f : ∀ n, W ⟶ sequenceObj E n) :
    ∃ g : W ⟶ ∐ sequenceObj E, ∀ n, g ≫ sigmaProj (sequenceObj E) n = f n := by
  have := (isStableCategory_qcoh Z).quasicategory
  let T : (QCoh Z : SSet.{u + 1}) _⦋0⦌ := (∐ sequenceObj E).as.as
  choose d hd using fun n : ULift.{u} ℕ => TwoCells.exists_homMk_eq (E := (QCoh Z : SSet.{u + 1}))
    (x := T) (y := E n.down) (sigmaProj (sequenceObj E) n)
  let d' : ∀ s : ULift.{u + 1} ℕ, Edge T (E s.down) := fun s => d ⟨s.down⟩
  obtain ⟨h, h₀, h₁, hh⟩ := DiscreteDiagram.exists_cone d'
  have key : IsHomotopyProduct d' := by
    refine DiscreteDiagram.isHomotopyProduct_of_isFinalCone hh
      (isFinalCone_qcoh fun R y hy => ?_)
    have := quasicategory_moduleCategory R
    let a : ULift.{u + 1} ℕ → (moduleCategory R) _⦋0⦌ := fun s => (pointValue hy).app _ (E s.down)
    obtain ⟨c, z, c₁, c₀, hc⟩ := exists_isFinalCone_moduleCategory R (DiscreteDiagram.hom a)
    have h₀' : ι₀ ≫ h ≫ pointValue hy = SSet.const ((pointValue hy).app _ T) := by
      rw [← Category.assoc, h₀, SSet.const_comp]
    have h₁' : ι₁ ≫ h ≫ pointValue hy = DiscreteDiagram.hom a := by
      rw [← Category.assoc, h₁]
      refine DiscreteDiagram.hom_ext fun s => ?_
      rw [DiscreteDiagram.hom_app_zero, NatTrans.comp_app]
      exact congrArg ((pointValue hy).app _) (DiscreteDiagram.hom_app_zero _ s)
    refine DiscreteDiagram.isFinalCone_of_isHomotopyProduct (h₀ := h₀') (h₁ := h₁')
      (e := fun s => (d' s).map (pointValue hy)) (fun s => ?_) ?_ c₁ c₀ hc
    · exact (InfinityCat.component_comp h (pointValue hy) s).trans
        (congrArg ((pointValue hy).app _) (hh s))
    · refine isHomotopyProduct_of_unitShifts R _ fun m => ?_
      refine Eq.mp (congrArg Function.Bijective (funext fun f => funext fun s => ?_))
        ((Equiv.piCongrLeft' _ (Equiv.ulift.trans Equiv.ulift.symm)).bijective.comp
          (bijective_unitShift_comp_value hy m (hE y m).choose_spec))
      exact congrArg (fun g => f ≫ (valueFunctor hy).map g) (hd ⟨s.down⟩).symm
  obtain ⟨g, hg⟩ := (key W.as.as).2 fun s => f ⟨s.down⟩
  exact ⟨g, fun n => (congrArg (g ≫ ·) (hd n).symm).trans (congrFun hg ⟨n.down⟩)⟩

omit [Preadditive (qcohHo.obj (op Z))] in
/-- Let `P n` be sets of sheaves such that at each point and in each degree only the members of
finitely many have homology.  Out of a compact sheaf there is only the zero map to the members of
`P n` for some `n`. -/
theorem exists_forall_subsingleton_hom_of_sparse {x : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact Cardinal.aleph0.{u} x)
    {P : ℕ → Set ((QCoh Z : SSet.{u + 1}) _⦋0⦌)}
    (hP : ∀ y (m : ℤ), ∃ N : ℕ, ∀ n, N ≤ n → ∀ F ∈ P n, ∀ a,
      ((valueTuple Z F y).obj a).toDGModule.HomologyVanishes m) :
    ∃ n : ℕ, ∀ F ∈ P n,
      Subsingleton ((SSet.hoObj x : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) ⟶
        SSet.hoObj F) := by
  by_contra! h
  choose E hE hn using h
  have hZ := isStableCategory_qcoh Z
  have := hZ.quasicategory
  let hadd : Preadditive ((truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory :=
    hoPreadditive hZ
  let : Preadditive (qcohHo.obj (op Z)) := hadd
  have : HasZeroObject ((truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory :=
    hasZeroObject_hoFunctor hZ.exists_zero
  have : HasCoproducts.{u} (qcohHo.obj (op Z)) := hasCoproducts_hoFunctor_qcoh Z
  let X : qcohHo.obj (op Z) := (SSet.hoObj x : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))
  have hX : factorsFiniteSums.{u} (qcohHo.obj (op Z)) X :=
    StableGeneration.factorsFiniteSums_of_isCardinalCompact (isCocomplete_qcoh Z) hx
  choose f hf using fun n : ULift.{u} ℕ =>
    @exists_ne (X ⟶ sequenceObj E n) (hn n.down) 0
  obtain ⟨g, hg⟩ := exists_comp_sigmaProj_eq
    (fun y m => (hP y m).imp fun _ h n hn => h n hn _ (hE n)) f
  have hfin := finite_setOf_comp_sigmaProj_ne_zero (sequenceObj E) hX g
  simp only [hg, hf, ne_eq, not_false_eq_true, Set.ofPred_true] at hfin
  exact Set.infinite_univ hfin

end Sheaves

end SatakeTheory
