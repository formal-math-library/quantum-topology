/-
The colimit of the loop spaces of a prespectrum.
-/
import Canon.AlgebraicTopology.Spectrum.IndexingSetEquivalence
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Mathlib.Order.DirectedInverseSystem

/-!
# The colimit of the loop spaces of a prespectrum

For a prespectrum `D` on an indexing set `A` and `V` in `A`, the loop spaces
`Ω^{W − V} (D W)`, for `W` in `A` above `V`, form a directed system.  Their colimits, with the
colimit topologies, are a prespectrum `D.loopColimit` under `D`.

## Main definitions

* `CoordinateFree.Prespectrum.push`: the map `Ω^{W − V} (D W) → Ω^{W' − V} (D W')` for `W ≤ W'`.
* `CoordinateFree.Prespectrum.cut`: a loop over `W − V` as a family of loops over `W − V'`.
* `CoordinateFree.Prespectrum.loopColimit`: the prespectrum of the colimits.
-/

universe u

open CategoryTheory OnePoint Topology Set

noncomputable section

namespace ContinuousMap

variable {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Postcomposition of based maps with a based map. -/
def BasedMap.postcomp {p : P} {y : Y} {z : Z} (g : C(Y, Z)) (hg : g y = z) :
    C(BasedMap p y, BasedMap p z) :=
  ⟨fun φ => ⟨g.comp φ.1, (congrArg g φ.2).trans hg⟩,
    ((continuous_postcomp g).comp continuous_subtype_val).subtype_mk _⟩

@[simp]
theorem BasedMap.postcomp_apply {p : P} {y : Y} {z : Z} (g : C(Y, Z)) (hg : g y = z)
    (φ : BasedMap p y) (q : P) : (BasedMap.postcomp g hg φ).1 q = g (φ.1 q) := rfl

/-- Postcomposition with an inducing map is inducing. -/
theorem BasedMap.isInducing_postcomp {p : P} {y : Y} {z : Z} {g : C(Y, Z)} (hg : g y = z)
    (h : IsInducing g) : IsInducing (BasedMap.postcomp (p := p) g hg) :=
  .of_comp (BasedMap.postcomp g hg).continuous continuous_subtype_val
    ((ContinuousMap.isInducing_postcomp g h).comp IsInducing.subtypeVal)

/-- The based maps that factor through an embedding. -/
theorem BasedMap.mem_range_postcomp_iff {p : P} {y : Y} {z : Z} {g : C(Y, Z)} (hg : g y = z)
    (h : IsEmbedding g) {ψ : BasedMap p z} :
    ψ ∈ range (BasedMap.postcomp (p := p) g hg) ↔ ∀ q, ψ.1 q ∈ range g := by
  refine ⟨?_, fun hψ => ?_⟩
  · rintro ⟨φ, rfl⟩ q
    exact ⟨φ.1 q, rfl⟩
  · choose f hf using hψ
    have hc : Continuous f := h.continuous_iff.2 <| by
      rw [show g ∘ f = ψ.1 from funext hf]
      exact ψ.1.continuous
    exact ⟨⟨⟨f, hc⟩, h.injective ((hf p).trans (ψ.2.trans hg.symm))⟩,
      Subtype.ext (ContinuousMap.ext hf)⟩

/-- Postcomposition with a closed embedding is a closed embedding. -/
theorem BasedMap.isClosedEmbedding_postcomp {p : P} {y : Y} {z : Z} {g : C(Y, Z)} (hg : g y = z)
    (h : IsClosedEmbedding g) : IsClosedEmbedding (BasedMap.postcomp (p := p) g hg) := by
  refine ⟨.of_comp (BasedMap.postcomp g hg).continuous continuous_subtype_val
    ((isEmbedding_postcomp g h.isEmbedding).comp IsEmbedding.subtypeVal), ?_⟩
  have : range (BasedMap.postcomp (p := p) g hg) = ⋂ q : P, {ψ | ψ.1 q ∈ range g} := by
    ext ψ
    rw [mem_range_postcomp_iff hg h.isEmbedding, mem_iInter]
    rfl
  rw [this]
  exact isClosed_iInter fun q =>
    h.isClosed_range.preimage ((continuous_eval_const q).comp continuous_subtype_val)

end ContinuousMap

namespace CoordinateFree.Prespectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- The members of an indexing set above a subspace. -/
abbrev Above (A : IndexingSet U) (V : Submodule ℝ U) : Type u := {W : A // V ≤ W.1}

instance (V : Submodule ℝ U) : IsDirectedOrder (Above A V) :=
  ⟨fun W W' => Spectrum.exists_upper W W'⟩

variable (D : Prespectrum.{u, u} A) {V : Submodule ℝ U}

/-- The adjoint structure maps of `D`, as based maps. -/
def adjoint (W W' : A) (h : W.1 ≤ W'.1) : C(D.space W, D.Loop W.1 W') :=
  ⟨D.adjointStructureMap W W' h, D.continuous_adjointStructureMap W W' h⟩

theorem adjoint_base (W W' : A) (h : W.1 ≤ W'.1) :
    D.adjoint W W' h (D.base W) = ⟨ContinuousMap.const _ (D.base W'), rfl⟩ :=
  Subtype.ext (ContinuousMap.ext fun a => D.structureMap_base W W' h a)

/-- The structure maps of `D` carry loops on `D W` to loops on `D W'`. -/
def push (W W' : Above A V) (h : W ≤ W') : C(D.Loop V W.1, D.Loop V W'.1) :=
  ContinuousMap.comp
    ⟨(loopJoinHomeomorph (complementAdd W.2 h) (D.base W'.1)).symm, Homeomorph.continuous _⟩
    (ContinuousMap.BasedMap.postcomp (D.adjoint W.1 W'.1 h) (D.adjoint_base W.1 W'.1 h))

theorem push_join (W W' : Above A V) (h : W ≤ W') (φ : D.Loop V W.1)
    (a : OnePoint ↥(W.1.1 ⊓ Vᗮ)) (b : OnePoint ↥(W'.1.1 ⊓ W.1.1ᗮ)) :
    (D.push W W' h φ).1 (join (complementAdd W.2 h) (a, b)) =
      D.structureMap W.1 W'.1 h (φ.1 a, b) :=
  congrArg (fun ψ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1.1 ⊓ Vᗮ))
      (⟨ContinuousMap.const _ (D.base W'.1), rfl⟩ : D.Loop W.1.1 W'.1) => (ψ.1 a).1 b)
    ((loopJoinHomeomorph (complementAdd W.2 h) (D.base W'.1)).apply_symm_apply
      (ContinuousMap.BasedMap.postcomp (D.adjoint W.1 W'.1 h) (D.adjoint_base W.1 W'.1 h) φ))

/-- Loops are equal when they agree on the sums. -/
theorem loop_ext {W W' : Above A V} (h : W ≤ W') {φ ψ : D.Loop V W'.1}
    (e : ∀ a b, φ.1 (join (complementAdd W.2 h) (a, b)) =
      ψ.1 (join (complementAdd W.2 h) (a, b))) : φ = ψ :=
  Subtype.ext <| ContinuousMap.ext fun c => by
    obtain ⟨⟨a, b⟩, rfl⟩ := join_surjective (complementAdd W.2 h) c
    exact e a b

instance : DirectedSystem (fun W : Above A V => D.Loop V W.1) (D.push · · ·) where
  map_self W φ := by
    refine D.loop_ext (le_refl W) fun a b => ?_
    rw [push_join]
    induction b using OnePoint.rec with
    | infty => rw [structureMap_infty, join_infty_right, φ.2]
    | coe b =>
      have hb : b = 0 := Subtype.ext <|
        (Submodule.mem_bot ℝ).1 (Submodule.inf_orthogonal_eq_bot W.1.1 ▸ b.2)
      subst hb
      refine (D.structureMap_self W.1 _).trans (congrArg φ.1 ?_)
      induction a using OnePoint.rec with
      | infty => rfl
      | coe a => exact congrArg OnePoint.some (Subtype.ext (add_zero a.1).symm)
  map_map W₃ W₂ W₁ h h' φ := by
    refine D.loop_ext (h.trans h') fun a b => ?_
    obtain ⟨⟨b, c⟩, rfl⟩ := join_surjective (complementAdd h h') b
    rw [push_join, ← structureMap_join, ← push_join]
    refine Eq.trans ?_ (D.push_join W₂ W₃ h' _ _ _)
    exact congrArg (D.push _ _ _ _).1
      (join_assoc _ _ _ _ (fun _ _ _ => Subtype.ext (add_assoc _ _ _)) a b c).symm

theorem push_self (W : Above A V) (φ : D.Loop V W.1) : D.push W W le_rfl φ = φ :=
  DirectedSystem.map_self (F := fun W : Above A V => D.Loop V W.1) (f := (D.push · · ·)) φ

theorem push_push {W W' W'' : Above A V} (h : W ≤ W') (h' : W' ≤ W'') (φ : D.Loop V W.1) :
    D.push W' W'' h' (D.push W W' h φ) = D.push W W'' (h.trans h') φ :=
  DirectedSystem.map_map (F := fun W : Above A V => D.Loop V W.1) (f := (D.push · · ·)) h h' φ

/-! ### The colimit -/

/-- The colimit of the loop spaces `Ω^{W − V} (D W)`. -/
def LoopColimit (V : Submodule ℝ U) : Type u :=
  DirectLimit (fun W : Above A V => D.Loop V W.1) (D.push · · ·)

instance : TopologicalSpace (D.LoopColimit V) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

/-- The class of a loop in the colimit. -/
def ofLoop (W : Above A V) : C(D.Loop V W.1, D.LoopColimit V) :=
  ⟨fun φ => Quotient.mk _ ⟨W, φ⟩, continuous_quotient_mk'.comp continuous_sigmaMk⟩

theorem ofLoop_push (W W' : Above A V) (h : W ≤ W') (φ : D.Loop V W.1) :
    D.ofLoop W' (D.push W W' h φ) = D.ofLoop W φ :=
  (DirectLimit.eq_of_le (F := fun W : Above A V => D.Loop V W.1) (f := (D.push · · ·))
    ⟨W, φ⟩ W' h).symm

/-- A map out of the colimit is continuous if it is so on the loop spaces. -/
theorem continuous_of_ofLoop {Z : Type*} [TopologicalSpace Z] {f : D.LoopColimit V → Z}
    (hf : ∀ W, Continuous fun φ => f (D.ofLoop W φ)) : Continuous f :=
  isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_sigma hf)

/-- A set is closed in the colimit if it is so in the loop spaces. -/
theorem isClosed_loopColimit_iff {S : Set (D.LoopColimit V)} :
    IsClosed S ↔ ∀ W, IsClosed (D.ofLoop W ⁻¹' S) :=
  isQuotientMap_quotient_mk'.isClosed_preimage.symm.trans isClosed_sigma_iff

/-- There is a member of `A` above two given ones. -/
theorem exists_above (W W' : A) : ∃ Y : Above A W'.1, W.1 ≤ Y.1.1 := by
  obtain ⟨T, hT, hle⟩ := A.exists_le (W.1 ⊔ W'.1) inferInstance
  exact ⟨⟨⟨T, hT⟩, le_sup_right.trans hle⟩, le_sup_left.trans hle⟩

variable {V' : Submodule ℝ U}

/-- A member above `V'` is one above `V`. -/
abbrev Above.restrict (h : V ≤ V') (W : Above A V') : Above A V := ⟨W.1, h.trans W.2⟩

/-- Every point of the colimit is the class of a loop at an arbitrarily high level. -/
theorem exists_ofLoop {W : A} (h : V ≤ W.1) (x : D.LoopColimit V) :
    ∃ (Y : Above A W.1) (φ : D.Loop V Y.1), D.ofLoop (Y.restrict h) φ = x := by
  obtain ⟨X, φ, rfl⟩ : ∃ X φ, D.ofLoop X φ = x := by
    obtain ⟨⟨X, φ⟩, rfl⟩ := Quotient.exists_rep x
    exact ⟨X, φ, rfl⟩
  obtain ⟨Y, hY⟩ := exists_above X.1 W
  exact ⟨Y, D.push X (Y.restrict h) hY φ, D.ofLoop_push _ _ _ φ⟩

/-- A loop over `W − V` as a based family of loops over `W − V'`, parametrised by `V' − V`. -/
def cut (h : V ≤ V') (W : Above A V') :
    D.Loop V W.1 ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V' ⊓ Vᗮ))
      (⟨ContinuousMap.const _ (D.base W.1), rfl⟩ : D.Loop V' W.1) :=
  have : FiniteDimensional ℝ V' := Submodule.finiteDimensional_of_le W.2
  loopJoinHomeomorph (complementAdd h W.2) (D.base W.1)

theorem cut_apply (h : V ≤ V') (W : Above A V') (φ : D.Loop V W.1) (a : OnePoint ↥(V' ⊓ Vᗮ))
    (b : OnePoint ↥(W.1.1 ⊓ V'ᗮ)) :
    ((D.cut h W φ).1 a).1 b = φ.1 (join (complementAdd h W.2) (a, b)) := rfl

theorem cut_push (h : V ≤ V') (W W' : Above A V') (hW : W ≤ W') (φ : D.Loop V W.1)
    (a : OnePoint ↥(V' ⊓ Vᗮ)) :
    (D.cut h W' (D.push (W.restrict h) (W'.restrict h) hW φ)).1 a =
      D.push W W' hW ((D.cut h W φ).1 a) := by
  refine D.loop_ext hW fun b c => ?_
  rw [push_join, cut_apply, cut_apply, ← D.push_join (W.restrict h) (W'.restrict h) hW]
  exact congrArg (D.push _ _ _ _).1
    (join_assoc _ _ _ _ (fun _ _ _ => Subtype.ext (add_assoc _ _ _)) a b c).symm

/-- The constant loop. -/
abbrev constLoop (V : Submodule ℝ U) (W : A) : D.Loop V W :=
  ⟨ContinuousMap.const _ (D.base W), rfl⟩

theorem push_constLoop (W W' : Above A V) (h : W ≤ W') :
    D.push W W' h (D.constLoop V W.1) = D.constLoop V W'.1 :=
  D.loop_ext h fun a b => (D.push_join W W' h _ a b).trans (D.structureMap_base W.1 W'.1 h b)

theorem ofLoop_constLoop (W W' : Above A V) :
    D.ofLoop W (D.constLoop V W.1) = D.ofLoop W' (D.constLoop V W'.1) := by
  obtain ⟨Y, hY, hY'⟩ := Spectrum.exists_upper W W'
  rw [← D.ofLoop_push W Y hY, ← D.ofLoop_push W' Y hY', push_constLoop, push_constLoop]

variable {W : A}

/-- The family of the classes of a loop over `Y − V`, seen over `W − V`. -/
def slideLoop (h : V ≤ W.1) (Y : Above A W.1) :
    C(D.Loop V Y.1, C(OnePoint ↥(W.1 ⊓ Vᗮ), D.LoopColimit W.1)) :=
  ⟨fun φ => (D.ofLoop Y).comp (D.cut h Y φ).1,
    (ContinuousMap.continuous_postcomp _).comp
      (continuous_subtype_val.comp (D.cut h Y).continuous)⟩

theorem slideLoop_apply (h : V ≤ W.1) (Y : Above A W.1) (φ : D.Loop V Y.1)
    (a : OnePoint ↥(W.1 ⊓ Vᗮ)) : D.slideLoop h Y φ a = D.ofLoop Y ((D.cut h Y φ).1 a) := rfl

theorem slideLoop_push (h : V ≤ W.1) (Y Y' : Above A W.1) (hY : Y ≤ Y') (φ : D.Loop V Y.1) :
    D.slideLoop h Y' (D.push (Y.restrict h) (Y'.restrict h) hY φ) = D.slideLoop h Y φ :=
  ContinuousMap.ext fun a => by rw [slideLoop_apply, slideLoop_apply, cut_push, ofLoop_push]

theorem slideLoop_push_eq (h : V ≤ W.1) (X : Above A V) (Y Y' : Above A W.1)
    (hY : X ≤ Y.restrict h) (hY' : X ≤ Y'.restrict h) (φ : D.Loop V X.1) :
    D.slideLoop h Y (D.push X (Y.restrict h) hY φ) =
      D.slideLoop h Y' (D.push X (Y'.restrict h) hY' φ) := by
  obtain ⟨Z, hZ, hZ'⟩ := exists_ge_ge Y Y'
  rw [← D.slideLoop_push h Y Z hZ, ← D.slideLoop_push h Y' Z hZ', push_push, push_push]

/-- The values of `slide` on loops. -/
def slideAux (h : V ≤ W.1) (X : Above A V) :
    C(D.Loop V X.1, C(OnePoint ↥(W.1 ⊓ Vᗮ), D.LoopColimit W.1)) :=
  (D.slideLoop h (exists_above X.1 W).choose).comp
    (D.push X ((exists_above X.1 W).choose.restrict h) (exists_above X.1 W).choose_spec)

theorem slideAux_push (h : V ≤ W.1) (X X' : Above A V) (hX : X ≤ X') (φ : D.Loop V X.1) :
    D.slideAux h X φ = D.slideAux h X' (D.push X X' hX φ) := by
  have e := D.push_push hX (W'' := (exists_above X'.1 W).choose.restrict h)
    (exists_above X'.1 W).choose_spec φ
  exact (D.slideLoop_push_eq h X (exists_above X.1 W).choose (exists_above X'.1 W).choose
    (exists_above X.1 W).choose_spec (hX.trans (exists_above X'.1 W).choose_spec) φ).trans
    (congrArg (D.slideLoop h (exists_above X'.1 W).choose) e.symm)

/-- A point of the colimit at `V` as a family of points of the colimit at `W`, parametrised by
`W − V`. -/
def slide (h : V ≤ W.1) (x : D.LoopColimit V) : C(OnePoint ↥(W.1 ⊓ Vᗮ), D.LoopColimit W.1) :=
  DirectLimit.lift (F := fun W : Above A V => D.Loop V W.1) (D.push · · ·)
    (fun X φ => D.slideAux h X φ) (D.slideAux_push h) x

theorem slide_ofLoop (h : V ≤ W.1) (Y : Above A W.1) (φ : D.Loop V Y.1) :
    D.slide h (D.ofLoop (Y.restrict h) φ) = D.slideLoop h Y φ := by
  change D.slideAux h (Y.restrict h) φ = _
  exact D.slideLoop_push h Y _ (exists_above Y.1 W).choose_spec φ

theorem continuous_slide (h : V ≤ W.1) : Continuous (D.slide h) :=
  D.continuous_of_ofLoop fun X => (D.slideAux h X).continuous

/-- The structure map of the colimits. -/
def slideMap (h : V ≤ W.1) :
    C(D.LoopColimit V × OnePoint ↥(W.1 ⊓ Vᗮ), D.LoopColimit W.1) :=
  ⟨fun p => D.slide h p.1 p.2,
    ContinuousMap.continuous_uncurry_of_continuous ⟨D.slide h, D.continuous_slide h⟩⟩

theorem slideMap_ofLoop (h : V ≤ W.1) (Y : Above A W.1) (φ : D.Loop V Y.1)
    (a : OnePoint ↥(W.1 ⊓ Vᗮ)) :
    D.slideMap h (D.ofLoop (Y.restrict h) φ, a) = D.ofLoop Y ((D.cut h Y φ).1 a) :=
  congrArg (fun f : C(_, _) => f a) (D.slide_ofLoop h Y φ)

/-- The colimits of the loop spaces, as a prespectrum. -/
def loopColimit : Prespectrum.{u, u} A where
  space V := D.LoopColimit V.1
  base V := D.ofLoop ⟨V, le_rfl⟩ (D.constLoop V.1 V)
  structureMap V W h := D.slideMap h
  structureMap_base V W h a :=
    (congrArg (fun x => D.slideMap h (x, a))
      (D.ofLoop_constLoop ⟨V, le_rfl⟩ (Above.restrict h ⟨W, le_rfl⟩))).trans
      (D.slideMap_ofLoop h ⟨W, le_rfl⟩ _ a)
  structureMap_infty V W h x := by
    obtain ⟨Y, φ, rfl⟩ := D.exists_ofLoop h x
    rw [slideMap_ofLoop, (D.cut h Y φ).2]
    exact D.ofLoop_constLoop _ _
  structureMap_self V x := by
    obtain ⟨Y, φ, rfl⟩ := D.exists_ofLoop le_rfl x
    rw [slideMap_ofLoop]
    refine congrArg (D.ofLoop Y) (Subtype.ext (ContinuousMap.ext fun b => ?_))
    rw [cut_apply]
    refine congrArg φ.1 ?_
    induction b using OnePoint.rec with
    | infty => rfl
    | coe b => exact congrArg OnePoint.some (Subtype.ext (zero_add b.1))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
    obtain ⟨Y, φ, rfl⟩ := D.exists_ofLoop (h₁₂.trans h₂₃) x
    rw [D.slideMap_ofLoop (h₁₂.trans h₂₃) Y φ, D.slideMap_ofLoop h₁₂ (Y.restrict h₂₃) φ,
      slideMap_ofLoop]
    refine congrArg (D.ofLoop Y) (Subtype.ext (ContinuousMap.ext fun c => ?_))
    exact congrArg φ.1 (join_assoc (complementAdd h₁₂ h₂₃) _ _ _
      (fun _ _ _ => Subtype.ext (add_assoc _ _ _)) a b c).symm

theorem push_adjoint {V : A} (X X' : Above A V.1) (h : X ≤ X') (x : D.space V) :
    D.push X X' h (D.adjoint V X.1 X.2 x) = D.adjoint V X'.1 X'.2 x :=
  D.loop_ext h fun a b => (D.push_join X X' h _ a b).trans
    (D.structureMap_join V X.1 X'.1 X.2 h x a b)

/-- The loops given by a point of `D` have one class. -/
theorem ofLoop_adjoint {V : A} (X X' : Above A V.1) (x : D.space V) :
    D.ofLoop X (D.adjoint V X.1 X.2 x) = D.ofLoop X' (D.adjoint V X'.1 X'.2 x) := by
  obtain ⟨Y, hY, hY'⟩ := exists_ge_ge X X'
  rw [← D.ofLoop_push X Y hY, ← D.ofLoop_push X' Y hY', push_adjoint, push_adjoint]

/-- The point of the colimit given by a point of `D`. -/
def point (V : A) : C(D.space V, D.LoopColimit V.1) :=
  (D.ofLoop ⟨V, le_rfl⟩).comp (D.adjoint V V le_rfl)

theorem point_eq {V : A} (X : Above A V.1) (x : D.space V) :
    D.point V x = D.ofLoop X (D.adjoint V X.1 X.2 x) := D.ofLoop_adjoint _ _ x

theorem point_structureMap {V W : A} (h : V.1 ≤ W.1) (x : D.space V)
    (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
    D.point W (D.structureMap V W h (x, a)) = D.slideMap h (D.point V x, a) := by
  rw [D.point_eq (Above.restrict h ⟨W, le_rfl⟩), slideMap_ofLoop]
  exact congrArg (D.ofLoop ⟨W, le_rfl⟩) (Subtype.ext (ContinuousMap.ext fun b =>
    D.structureMap_join V W W h le_rfl x a b))

theorem structureMap_loop (X : Above A V) (φ : D.Loop V X.1) (a : OnePoint ↥(X.1.1 ⊓ Vᗮ))
    (b : OnePoint ↥(X.1.1 ⊓ X.1.1ᗮ)) :
    φ.1 (join (complementAdd X.2 le_rfl) (a, b)) = D.structureMap X.1 X.1 le_rfl (φ.1 a, b) := by
  rw [← D.push_join X X le_rfl φ a b, push_self]

/-- The classes of the points of a loop. -/
theorem slideMap_ofLoop_self (X : Above A V) (φ : D.Loop V X.1) (a : OnePoint ↥(X.1.1 ⊓ Vᗮ)) :
    D.slideMap X.2 (D.ofLoop X φ, a) = D.point X.1 (φ.1 a) :=
  (D.slideMap_ofLoop X.2 ⟨X.1, le_rfl⟩ φ a).trans (congrArg (D.ofLoop ⟨X.1, le_rfl⟩)
    (Subtype.ext (ContinuousMap.ext fun b => D.structureMap_loop X φ a b)))

/-- The map from a prespectrum to the colimit of its loop spaces. -/
def toLoopColimit : D ⟶ D.loopColimit where
  map := D.point
  map_base V := congrArg (D.ofLoop ⟨V, le_rfl⟩) (D.adjoint_base V V le_rfl)
  map_structureMap _ _ h p := D.point_structureMap h p.1 p.2

end CoordinateFree.Prespectrum
