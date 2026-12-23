/-
Changing the complex structure of a surface in embedded pieces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexPieces

/-!
# Changing complex structures

Two complex structures of a surface with the same orientation are joined by a third one that agrees
with the first where a given function is `0` and with the second where it is `1`. The complex
structure of a surface can be changed in compact parts of embedded pieces.

## Main results

* `StatementNotions.OpenModuli.exists_interpolation`
* `StatementNotions.OpenModuli.exists_implant`
-/

open Set Filter Topology Function Manifold
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] {I K : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

/-- The products of smooth functions and smooth fields of endomorphisms are smooth. -/
theorem contMDiff_smul_endomorphism {n : ℕ} {χ : M → ℝ} (hχ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ χ)
    (hI : ContMDiff ((𝓡 n).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      fun p : ExtendedSimplex n × M => Bundle.TotalSpace.mk'
        (E := fun x : M => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
        (Plane →L[ℝ] Plane) p.2 (I p.2)) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      fun p : ExtendedSimplex n × M => Bundle.TotalSpace.mk'
        (E := fun x : M => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
        (Plane →L[ℝ] Plane) p.2 (χ p.2 • I p.2) := fun q => by
  have h := hI.contMDiffAt (x := q)
  rw [contMDiffAt_hom_bundle] at h ⊢
  refine ⟨h.1, ((hχ.comp contMDiff_snd).contMDiffAt.smul h.2).congr_of_eventuallyEq
    (.of_forall fun q' => ?_)⟩
  ext v
  simp [ContinuousLinearMap.inCoordinates]

/-- **Two complex structures with the same orientation are joined.** -/
theorem exists_interpolation (hI : IsComplexFamily (n := 0) fun _ => I)
    (hK : IsComplexFamily (n := 0) fun _ => K)
    (h : ∀ x v, ∃ s t : ℝ, 0 < t ∧ K x v = s • v + t • I x v) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ χ) :
    ∃ T : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x,
      IsComplexFamily (n := 0) (fun _ => T) ∧
      (∀ x v, ∃ s t : ℝ, 0 < t ∧ T x v = s • v + t • I x v) ∧ (∀ x, χ x = 0 → T x = I x) ∧
      ∀ x, χ x = 1 → T x = K x := by
  have b₀ : ExtendedSimplex 0 := Classical.arbitrary _
  have hE : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hsq : ∀ x (v : TangentSpace (𝓡∂ 2) x), I x (I x v) = -v := hI.comp_self b₀
  let ν : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x := fun x =>
    χ x • antiPart (E := Plane) (I x) (K x)
  have hanti : ∀ x v, ν x (I x v) = -I x (ν x v) := fun x v => by
    refine (congrArg (χ x • ·) (antiPart_anti (E := Plane) (J := K x) (hsq x) v)).trans ?_
    exact (smul_neg _ _).trans (congrArg Neg.neg (map_smul (I x) _ _).symm)
  have hν := contMDiff_smul_endomorphism (n := 0) (I := fun x => antiPart (E := Plane) (I x) (K x))
    hχ fun q => contMDiffAt_of_conj (Φ := antiPart) antiPart_conj
      (fun T => contDiff_antiPart.contDiffAt) hI.contMDiff.contMDiffAt hK.contMDiff.contMDiffAt
  refine ⟨fun x => ofAntiPart (E := Plane) (I x) (ν x), ⟨fun _ x v => ?_, fun q => ?_⟩,
    fun x v => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact ofAntiPart_ofAntiPart hE (hsq x) (hanti x) v
  · refine contMDiffAt_of_conj (Φ := ofAntiPart) ofAntiPart_conj (fun T => ?_)
      hI.contMDiff.contMDiffAt hν.contMDiffAt
    obtain ⟨c, hc, h⟩ := exists_comp_self_eq_smul hE (hsq q.2) (hanti q.2)
    exact contDiffAt_ofAntiPart (lt_of_lt_of_eq (by positivity : 0 < 1 + c) (congrArg (1 + ·)
      ((halfTrace_conj T (ν q.2)).trans (halfTrace_eq hE h)).symm))
  · exact ofAntiPart_oriented hE (hsq x) (hanti x) v
  · show ofAntiPart (E := Plane) (I x) (χ x • _) = _
    rw [hx, zero_smul]
    exact ofAntiPart_zero _
  · show ofAntiPart (E := Plane) (I x) (χ x • _) = _
    rw [hx, one_smul]
    exact ofAntiPart_antiPart hE (hsq x) (hK.comp_self b₀ x) (h x)

/-- **Changing a complex structure in pieces**: a complex structure on a surface can be replaced in
a closed part of disjoint embedded pieces. -/
theorem exists_implant (hI : IsComplexFamily (n := 0) fun _ => I) {P ι : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P] {f : ι → P → M}
    (hf : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (f i))
    (hfi : ∀ i j p q, f i p = f j q → i = j ∧ p = q)
    {T : ι → ∀ p : P, TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) p}
    (hT : ∀ i, IsComplexFamily (n := 0) fun _ => T i) {C : Set P}
    (hC : IsClosed (⋃ i, f i '' C))
    (hTC : ∀ i, ∀ p ∉ C, ∀ v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (f i) p (T i p v) =
      I (f i p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f i) p v)) :
    ∃ J : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x,
      IsComplexFamily (n := 0) (fun _ => J) ∧ (∀ x ∉ ⋃ i, f i '' C, J x = I x) ∧
      ∀ i p v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (f i) p (T i p v) =
        J (f i p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f i) p v) := by
  have b₀ : ExtendedSimplex 0 := Classical.arbitrary _
  let D : ∀ i p, TangentSpace (𝓡∂ 2) p ≃L[ℝ] TangentSpace (𝓡∂ 2) (f i p) := fun i p =>
    (hf i p).mfderivToContinuousLinearEquiv (by simp)
  have h1 : ∀ x, x ∈ ⋃ i, f i '' C → ∃ i p, p ∈ C ∧ f i p = x := fun x hx => by
    obtain ⟨i, p, hp, h⟩ := mem_iUnion.1 hx
    exact ⟨i, p, hp, h⟩
  have key : ∀ x : M, ∃ J : TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x,
      (∀ v, J (J v) = -v) ∧ (x ∉ ⋃ i, f i '' C → J = I x) ∧ ∀ i p, f i p = x → ∀ v,
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f i) p (T i p v) : Plane) =
          J (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f i) p v : Plane) := fun x => by
    by_cases hx : x ∈ ⋃ i, f i '' C
    · obtain ⟨i, p, hp, rfl⟩ := h1 x hx
      refine ⟨(D i p : _ →L[ℝ] _) ∘L T i p ∘L ((D i p).symm : _ →L[ℝ] _), fun v => ?_,
        fun h => absurd hx h, fun j q hq v => ?_⟩
      · show D i p (T i p ((D i p).symm (D i p (T i p ((D i p).symm v))))) = -v
        rw [ContinuousLinearEquiv.symm_apply_apply, (hT i).comp_self b₀, map_neg,
          ContinuousLinearEquiv.apply_symm_apply]
      · obtain ⟨rfl, rfl⟩ := hfi j i q p hq
        exact congrArg (fun w => D j q (T j q w)) ((D j q).symm_apply_apply v).symm
    · refine ⟨I x, hI.comp_self b₀ x, fun _ => rfl, fun i p hp v => ?_⟩
      subst hp
      exact hTC i p (fun h => hx (mem_iUnion.2 ⟨i, p, h, rfl⟩)) v
  choose J hJ hJI hJT using key
  have hJT' : ∀ i p v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (f i) p (T i p v) =
      J (f i p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f i) p v) := fun i p => hJT _ i p rfl
  refine ⟨J, ⟨fun _ => hJ, fun q => ?_⟩, hJI, hJT'⟩
  by_cases hq : q.2 ∈ ⋃ i, f i '' C
  · obtain ⟨i, p, hp, h⟩ := h1 _ hq
    have h2 := contMDiffAt_endomorphism (i := fun _ : ExtendedSimplex 0 => f i)
      (.const 0 (hf i) fun p q h => (hfi i i p q h).2) (hT i) (J' := fun _ => J)
      (fun _ => hJT' i) q.1 p
    simp only [h] at h2
    exact h2
  · refine hI.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem (hC.isOpen_compl.mem_nhds hq)]
      with q' hq'
    simp only [hJI _ hq']

end StatementNotions.OpenModuli
