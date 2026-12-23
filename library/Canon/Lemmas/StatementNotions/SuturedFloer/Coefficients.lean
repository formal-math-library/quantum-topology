/-
The complex with coefficients of a balanced diagram, by the signed counts.
-/
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands
import Canon.Sutured.FloerCoefficients

/-!
# The homology with coefficients by its matrix

The complex over `ℤ` tensored with `R` is free on the generators, and its differential has the
signed counts in `R` as coefficients.

## Main results

* `StatementNotions.SuturedFloer.nonempty_homologyWithCoefficients_equiv`: the homology over `R`.
* `StatementNotions.SuturedFloer.nonempty_homologyWithCoefficients_equiv_homologyModTwo`: over `F₂`.
-/

open scoped Manifold ContDiff TensorProduct
open Set HeegaardFloer Sutured FarFloer

noncomputable section

namespace StatementNotions.SuturedFloer

/-- Conjugate endomorphisms have one homology. -/
theorem nonempty_cyclesModBoundaries_equiv {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {δ : V →ₗ[R] V} {ε : W →ₗ[R] W} (e : V ≃ₗ[R] W)
    (h : ∀ v, e (δ v) = ε (e v)) :
    Nonempty (CyclesModBoundaries δ ≃ₗ[R] CyclesModBoundaries ε) := by
  have h' : ∀ w, e.symm (ε w) = δ (e.symm w) := fun w => by
    rw [e.symm_apply_eq, h, e.apply_symm_apply]
  refine ⟨LinearEquiv.ofLinearMap (cyclesMap e h) (cyclesMap e.symm h') ?_ ?_⟩ <;>
    refine LinearMap.ext fun v => ?_ <;> obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
  · exact congrArg Submodule.Quotient.mk (Subtype.ext (e.apply_symm_apply v.1))
  · exact congrArg Submodule.Quotient.mk (Subtype.ext (e.symm_apply_apply v.1))

/-- The homology of two basis vectors of which the first goes to `n` times the second: the scalars
that `n` kills and those modulo `n`. -/
theorem nonempty_cyclesModBoundaries_prod_equiv {R : Type*} [CommRing R] (n : R) :
    Nonempty (CyclesModBoundaries ((LinearMap.inr R R R).comp
        ((LinearMap.lsmul R R n).comp (LinearMap.fst R R R))) ≃ₗ[R]
      ↥(LinearMap.ker (LinearMap.lsmul R R n)) × (R ⧸ Ideal.span {n})) := by
  set δ : R × R →ₗ[R] R × R :=
    (LinearMap.inr R R R).comp ((LinearMap.lsmul R R n).comp (LinearMap.fst R R R))
  have hδ : ∀ v : R × R, δ v = (0, n * v.1) := fun v => rfl
  have hker : ∀ v : R × R, v ∈ LinearMap.ker δ ↔ n * v.1 = 0 := fun v => by
    rw [LinearMap.mem_ker, hδ, Prod.mk_eq_zero]
    exact and_iff_right rfl
  let f : ↥(LinearMap.ker δ) →ₗ[R]
      ↥(LinearMap.ker (LinearMap.lsmul R R n)) × (R ⧸ Ideal.span {n}) :=
    LinearMap.prod
      (((LinearMap.fst R R R).comp (LinearMap.ker δ).subtype).codRestrict _ fun v =>
        LinearMap.mem_ker.2 ((hker v.1).1 v.2))
      ((Submodule.mkQ (Ideal.span {n})).comp
        ((LinearMap.snd R R R).comp (LinearMap.ker δ).subtype))
  have hf : Function.Surjective f := by
    rintro ⟨⟨r, hr⟩, q⟩
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨⟨(r, t), (hker _).2 hr⟩, rfl⟩
  have hk : LinearMap.ker f = (LinearMap.range δ).submoduleOf (LinearMap.ker δ) := by
    ext ⟨v, hv⟩
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, LinearMap.mem_range]
    refine Prod.mk_eq_zero.trans ?_
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 h2)
      exact ⟨(r, 0), Prod.ext (congrArg Subtype.val h1).symm ((mul_comm n r).trans hr)⟩
    · rintro ⟨w, hw⟩
      refine ⟨Subtype.ext (congrArg Prod.fst hw).symm, (Submodule.Quotient.mk_eq_zero _).2
        (Ideal.mem_span_singleton'.2 ⟨w.1, (mul_comm _ _).trans (congrArg Prod.snd hw)⟩)⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hf)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- **The homology over `R`** is that of the complex free on the generators whose differential has
the signed counts in `R` as coefficients. -/
theorem nonempty_homologyWithCoefficients_equiv (R : Type*) [CommRing R] (J : T.Path)
    (or : T.Orientations) (G : Set D.Generator) :
    Nonempty (T.homologyWithCoefficients R J or G ≃ₗ[R] CyclesModBoundaries
      (Finsupp.linearCombination R fun x : ↥G => ∑ᶠ y : ↥G, Finsupp.single y
        ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : R))) := by
  classical
  have := FarFloer.Sutured.finite_generator (D := D)
  have : Fintype ↥G := Fintype.ofFinite _
  refine nonempty_cyclesModBoundaries_equiv (TensorProduct.finsuppScalarRight ℤ R R ↥G) fun v => ?_
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul r v => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]
  | single x a => ?_
  have h : TensorProduct.finsuppScalarRight ℤ R R ↥G (r ⊗ₜ[ℤ] Finsupp.single x a) =
      Finsupp.single x (a • r) := by
    rw [TensorProduct.finsuppScalarRight_apply_tmul, Finsupp.sum_single_index (by simp)]
  ext z
  rw [LinearMap.baseChange_tmul, TensorProduct.finsuppScalarRight_apply_tmul_apply, h]
  simp [CoherentOrientation.signedDifferential, finsum_single_apply, mul_assoc, mul_comm r]

/-- **Over the field with two elements** signs do not matter: where the signed counts reduce to the
counts modulo two, the homology is that of the complex modulo two. -/
theorem nonempty_homologyWithCoefficients_equiv_homologyModTwo (J : T.Path) (or : T.Orientations)
    (h : ∀ x y : D.Generator, ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : ZMod 2) =
      diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)) :
    Nonempty (T.homologyWithCoefficients (ZMod 2) J or univ ≃ₗ[ZMod 2] D.homologyModTwo T J) := by
  classical
  have := FarFloer.Sutured.finite_generator (D := D)
  have : Fintype D.Generator := Fintype.ofFinite _
  obtain ⟨e⟩ := nonempty_homologyWithCoefficients_equiv (ZMod 2) J or univ
  obtain ⟨e'⟩ := nonempty_cyclesModBoundaries_equiv
    (δ := Finsupp.linearCombination (ZMod 2) fun x : ↥(univ : Set D.Generator) =>
      ∑ᶠ y : ↥(univ : Set D.Generator), Finsupp.single y
        ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : ZMod 2))
    (ε := Finsupp.linearCombination (ZMod 2) fun x : D.Generator =>
      ∑ᶠ y : D.Generator, Finsupp.single y
        (diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
          (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)))
    (Finsupp.domLCongr (Equiv.Set.univ D.Generator)) fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v w hv hw => simp only [map_add, hv, hw]
      | single x a => ?_
      ext z
      simp [Finsupp.domLCongr_apply, finsum_single_apply, ← h]
  exact ⟨e.trans e'⟩

end StatementNotions.SuturedFloer

end
