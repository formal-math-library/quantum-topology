/-
The signature of a four-manifold read from the intersection form on its second homology.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Classes
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Inertia.CommonPullback
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.Manifold.Signature.Sanity

/-!
# The signature from the form on homology

Let `μ` be a chain of even middle degree `k + k` with boundary in a set `S`, and let integral
cocycles relative to `S` have cap products with `μ` whose classes generate the homology in degree
`k`.  Then their real classes generate the real cohomology relative to `S` up to the radical of the
cup form, so the signature of the cup form is that of their matrix of cup products.

## Main results

* `FurtherTheorems.GordonLitherland.sigPos_comp_eq`: forms generated up to the radical.
* `FurtherTheorems.GordonLitherland.sigPos_sub_sigNeg_cupForm`.
-/

open Set Module QuadraticForm AlgebraicTopology BordismPresentation.SignatureLayer

noncomputable section

namespace FurtherTheorems.GordonLitherland

section Inertia

variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup U]
  [Module ℝ U] [FiniteDimensional ℝ U] {B : LinearMap.BilinForm ℝ V}

/-- The inertia of a symmetric form is that of its pull-back along a linear map whose values
generate the space up to the radical. -/
theorem sigPos_comp_eq (hB : B.IsSymm) (f : U →ₗ[ℝ] V) (h : ∀ x, ∃ u, ∀ y, B y (x - f u) = 0) :
    sigPos (B.toQuadraticMap.comp f) = sigPos B.toQuadraticMap ∧
      sigNeg (B.toQuadraticMap.comp f) = sigNeg B.toQuadraticMap := by
  let R := LinearMap.ker B.flip
  let g : U × R →ₗ[ℝ] V := f.coprod R.subtype
  have hg : Function.Surjective g := fun x => by
    obtain ⟨u, hu⟩ := h x
    exact ⟨(u, ⟨x - f u, LinearMap.mem_ker.2 (LinearMap.ext hu)⟩), by simp [g]⟩
  have hfst : Function.Surjective (LinearMap.fst ℝ U R) := LinearMap.fst_surjective
  have key : (B.toQuadraticMap.comp f).comp (LinearMap.fst ℝ U R) = B.toQuadraticMap.comp g := by
    ext ⟨u, r⟩
    have hr : ∀ y, B y r = 0 := LinearMap.congr_fun (LinearMap.mem_ker.1 r.2)
    have hr' : ∀ y, B r y = 0 := fun y => (hB.eq _ _).symm.trans (hr y)
    simp [g, hr, hr']
  exact ⟨sigPos_eq_of_comp_eq hfst hg key, sigNeg_eq_of_comp_eq hfst hg key⟩

end Inertia

variable {X : Type} [TopologicalSpace X] {S : Set X} {p q : ℕ}

/-- An integral relative cocycle, read with real values. -/
theorem intCast_mem_relativeCocycles {α : singularCochain X ℤ q}
    (hα : α ∈ relativeCocycles ℤ X ℤ S q) :
    (fun σ => (α σ : ℝ)) ∈ relativeCocycles ℝ X ℝ S q := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
    mem_singularCocycles_iff.2 (funext fun σ => ?_)⟩
  · rw [mem_relativeCochains_iff_forall.1 hα.1 σ hσ, Int.cast_zero]
  · have h := congrFun (mem_singularCocycles_iff.1 hα.2) σ
    simp only [singularCoboundary_apply_eq_sum] at h ⊢
    simpa using congrArg (Int.cast : ℤ → ℝ) h

/-- The cup product of a real with an integral cochain is the value of the former on the cap
product of the latter. -/
theorem linearCombination_cochainCupAux_intCast (φ : singularCochain X ℝ p)
    (α : singularCochain X ℤ q) {n : ℕ} (μ : singularChain X n) :
    Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) p q n φ fun σ => (α σ : ℝ)) μ =
      Finsupp.linearCombination ℤ φ (capChain p q n α μ) := by
  rw [linearCombination_capChain]
  congr 2
  funext σ
  rw [cochainCupAux_apply, LinearMap.mul_apply', zsmul_eq_mul, mul_comm]

/-- A real cocycle that vanishes on cycles whose classes generate the integral homology is a
coboundary. -/
theorem exists_singularCoboundary_eq_of_span {ι : Type*} {c : ι → singularChain X (p + 1)}
    (hc : ∀ i, singularChainBoundary X (p + 1) (c i) = 0)
    (hspan : Submodule.span ℤ (range fun i => cycleClass ℤ (singularChainComplexB ℤ X) (p + 1)
      ((singularChainLinearEquivFinsupp ℤ X (p + 1)).symm (c i))) = ⊤)
    {γ : singularCochain X ℝ (p + 1)} (hγ : γ ∈ singularCocyclesB ℝ X ℝ (p + 1))
    (h : ∀ i, Finsupp.linearCombination ℤ γ (c i) = 0) :
    ∃ χ, singularCoboundary ℝ X ℝ p χ = γ := by
  have hγ' : γ ∈ singularCocyclesB ℤ X ℝ (p + 1) := mem_singularCocycles_iff.2 (funext fun σ => by
    have h := congrFun (mem_singularCocycles_iff.1 hγ) σ
    simpa only [singularCoboundary_apply_eq_sum] using h)
  have h0 : singularCohomologyB.kronecker ℤ X ℝ (p + 1) (Submodule.Quotient.mk ⟨γ, hγ'⟩) = 0 :=
    LinearMap.ext_on hspan fun x hx => by
      obtain ⟨i, rfl⟩ := hx
      exact (kronecker_mk_cycleClass_symm _ _ (hc i)).trans (h i)
  obtain ⟨χ, -, hχ⟩ := exists_isVanishingOn_coboundary_eq (R := ℝ) (S := (∅ : Set X))
    (Module.Baer.of_divisible ℝ) (φ := γ) fun z hz => by
      have hz0 : singularChainBoundary X (p + 1) z = 0 :=
        eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set X))) hz hz
      exact (kronecker_mk_cycleClass_symm ⟨γ, hγ'⟩ z hz0).symm.trans (LinearMap.congr_fun h0 _)
  exact ⟨χ, hχ⟩

/-- **Real classes up to the radical.**  Let `μ` be a chain with boundary in `S`, and let integral
relative cocycles `α i` have cap products with `μ` whose classes generate the homology.  Every real
relative cocycle has the same cup products with all cocycles as a combination of the `α i`. -/
theorem exists_sum_smul_of_span {ι : Type*} [Fintype ι] {μ : singularChain X (p + 1 + q)}
    (hμ : singularChainBoundary X (p + 1 + q) μ ∈ singularChainsIn X S (p + 1 + q - 1))
    {α : ι → singularCochain X ℤ q} (hα : ∀ i, α i ∈ relativeCocycles ℤ X ℤ S q)
    (hspan : Submodule.span ℤ (range fun i => cycleClass ℤ (singularChainComplexB ℤ X) (p + 1)
      ((singularChainLinearEquivFinsupp ℤ X (p + 1)).symm (capChain (p + 1) q _ (α i) μ))) = ⊤)
    {β : singularCochain X ℝ q} (hβ : β ∈ relativeCocycles ℝ X ℝ S q) :
    ∃ t : ι → ℝ, ∀ γ ∈ singularCocyclesB ℝ X ℝ (p + 1),
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) q _ γ
        (β - ∑ i, t i • fun σ => (α i σ : ℝ))) μ = 0 := by
  let ev : ι → singularCocyclesB ℝ X ℝ (p + 1) →ₗ[ℝ] ℝ := fun i =>
    (Manifold.IntersectionForm.chainEval (capChain (p + 1) q _ (α i) μ)).comp (Submodule.subtype _)
  let cup : singularCochain X ℝ q →ₗ[ℝ] singularCocyclesB ℝ X ℝ (p + 1) →ₗ[ℝ] ℝ :=
    ((cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) q (p + 1 + q)).compr₂
      (Manifold.IntersectionForm.chainEval μ)).flip.compl₂ (Submodule.subtype _)
  have hcup : ∀ i, cup (fun σ => (α i σ : ℝ)) = ev i := fun i =>
    LinearMap.ext fun γ => linearCombination_cochainCupAux_intCast γ.1 (α i) μ
  have hker : ⨅ i, LinearMap.ker (ev i) ≤ LinearMap.ker (cup β) := fun γ hγ => by
    obtain ⟨χ, hχ⟩ := exists_singularCoboundary_eq_of_span (fun i =>
      singularChainBoundary_capChain_of_mem_relativeCocycles (p + 1) q _ rfl (hα i) hμ) hspan γ.2
      fun i => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hγ i)
    refine LinearMap.mem_ker.2 ?_
    show Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) q _ γ.1 β) μ = 0
    rw [← hχ]
    refine Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_left (S := S)
      (by omega) hμ χ (mem_singularCocycles_iff.1 hβ.2) fun σ hσ => ?_
    rw [cochainCupAux_apply, Manifold.IntersectionForm.apply_eq_zero_of_mem_relativeCochains hβ.1 _
      fun s => by
        rw [Manifold.IntersectionForm.toMap_map]
        exact hσ _, map_zero]
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (mem_span_of_iInf_ker_le_ker hker)
  refine ⟨t, fun γ hγ => ?_⟩
  have h : cup (β - ∑ i, t i • fun σ => (α i σ : ℝ)) = 0 := by
    rw [map_sub, map_sum, ← ht]
    simp only [map_smul, hcup, sub_self]
  exact LinearMap.congr_fun h ⟨γ, hγ⟩

/-- The real cup products of integral cochains are their integral cup products. -/
theorem linearCombination_cochainCupAux_intCast_intCast (α : singularCochain X ℤ p)
    (β : singularCochain X ℤ q) {n : ℕ} (μ : singularChain X n) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) p q n
        (fun σ => (α σ : ℝ)) fun σ => (β σ : ℝ)) μ =
      (Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℤ ℤ) p q n α β) μ : ℤ) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Int.cast_sum]
  exact Finset.sum_congr rfl fun σ _ => by simp [cochainCupAux_apply]

/-- **The signature from integral classes.**  If the cap products with `μ` of integral relative
cocycles generate the homology, the signature of the cup form of `μ` is that of their matrix. -/
theorem sigPos_sub_sigNeg_cupForm (hp : Even (p + 1)) {μ : singularChain X (p + 1 + (p + 1))}
    (hμ : singularChainBoundary X (p + 1 + (p + 1)) μ ∈
      singularChainsIn X S (p + 1 + (p + 1) - 1))
    [FiniteDimensional ℝ (relativeCohomology ℝ X ℝ S (p + 1))] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : ι → singularCochain X ℤ (p + 1)}
    (hα : ∀ i, α i ∈ relativeCocycles ℤ X ℤ S (p + 1))
    (hspan : Submodule.span ℤ (range fun i => cycleClass ℤ (singularChainComplexB ℤ X) (p + 1)
      ((singularChainLinearEquivFinsupp ℤ X (p + 1)).symm
        (capChain (p + 1) (p + 1) _ (α i) μ))) = ⊤) :
    (sigPos (cupForm hμ).toQuadraticMap : ℤ) - sigNeg (cupForm hμ).toQuadraticMap =
      ((Matrix.of fun i j => Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℤ ℤ) (p + 1) (p + 1) _ (α i) (α j)) μ).map
          (Int.cast : ℤ → ℝ)).signature := by
  let a : ι → relativeCocycles ℝ X ℝ S (p + 1) := fun i => ⟨_, intCast_mem_relativeCocycles (hα i)⟩
  let f : (ι → ℝ) →ₗ[ℝ] relativeCohomology ℝ X ℝ S (p + 1) :=
    (Submodule.mkQ _).comp (Fintype.linearCombination ℝ a)
  have hsymm := cupForm_isSymm hμ hp
  obtain ⟨h1, h2⟩ := sigPos_comp_eq hsymm f fun x => by
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨t, ht⟩ := exists_sum_smul_of_span hμ hα hspan β.2
    refine ⟨t, fun y => ?_⟩
    obtain ⟨γ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine (cupForm_mk hμ γ (β - Fintype.linearCombination ℝ a t)).trans ?_
    rw [Fintype.linearCombination_apply, Submodule.coe_sub, Submodule.coe_sum]
    exact ht γ.1 γ.2.2
  set A := (Matrix.of fun i j => Finsupp.linearCombination ℤ
    (cochainCupAux (LinearMap.mul ℤ ℤ) (p + 1) (p + 1) _ (α i) (α j)) μ).map (Int.cast : ℤ → ℝ)
  have hA : ∀ i j, A i j = cupForm hμ (Submodule.Quotient.mk (a i)) (Submodule.Quotient.mk (a j)) :=
    fun i j => (linearCombination_cochainCupAux_intCast_intCast (α i) (α j) μ).symm
  obtain ⟨e1, e2⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm A
    (Matrix.IsSymm.ext fun i j => by rw [hA, hA, hsymm.eq])
  have hq : (cupForm hμ).toQuadraticMap.comp f = A.toQuadraticForm' := by
    ext c
    have hf : f c = ∑ i, c i • Submodule.Quotient.mk (a i) := by
      show Submodule.mkQ _ (Fintype.linearCombination ℝ a c) = _
      rw [Fintype.linearCombination_apply, map_sum]
      rfl
    show cupForm hμ (f c) (f c) = Matrix.toLinearMap₂' ℝ A c c
    rw [Matrix.toLinearMap₂'_apply, hf]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hA, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm.eq]
  rw [Matrix.signature, e1, e2, ← hq, h1, h2]

end FurtherTheorems.GordonLitherland
