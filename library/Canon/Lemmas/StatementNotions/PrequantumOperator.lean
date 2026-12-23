/-
The operators of the published formula for Hitchin's connection on a compact symplectic manifold.
-/
import Canon.Lemmas.Manifold.KahlerKoszul
import Canon.Lemmas.FurtherNotions.HitchinFormula.Decomposition
import Canon.Lemmas.FurtherNotions.HitchinFormula.Tensor
import Canon.Lemmas.StatementNotions.BivectorSign
import Canon.StatementNotions.PublishedConnection
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The operators of the published formula on a symplectic manifold

On a compact symplectic manifold with a prequantum line bundle and a smooth family of Kähler
structures the published formula for Hitchin's connection defines an operator for every tangent
vector, and it determines it on smooth sections: the tensor exists, it has a decomposition in
Hamiltonian fields, and the value of the formula does not depend on the decomposition.

## Main results

* `StatementNotions.PrequantumCircleBundle.isCircleConnection`: the circle bundle.
* `StatementNotions.IsPublishedFormula.apply_eq`: uniqueness at a point.
* `StatementNotions.PrequantumCircleBundle.publishedFormulaValue_eq`: independence of the
  decomposition.
* `StatementNotions.PrequantumCircleBundle.exists_isPublishedFormula`: existence.
* `StatementNotions.PrequantumCircleBundle.exists_isHamiltonianDecomposition`: the decompositions on a
  compact manifold.
-/

open FurtherTheory.Faithful Manifold FurtherNotions.HitchinFormula QuantumRep.SUn Disproofs
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace StatementNotions

/-- **The published formula determines the operator** on the smooth sections, at every point near
which Hitchin's tensor has a decomposition. -/
theorem IsPublishedFormula.apply_eq {E H E' H' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
    {L : PrequantumCircleBundle I M I' P} {n : ℕ} {k : ℕ+} {𝒯 : Type*}
    {J : 𝒯 → Π m : M, TangentSpace I m →L[ℝ] TangentSpace I m} {F : 𝒯 → M → ℝ} {c : ℝ → 𝒯} {t : ℝ}
    {u u' : (P → ℂ) → P → ℂ} (hu : IsPublishedFormula L n k J F c t u)
    (hu' : IsPublishedFormula L n k J F c t u') {s : P → ℂ} (hs : L.IsSmoothSection k s) {p : P}
    (hp : ∀ (J' : M → E → E) (G : M → LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)),
      (∀ m Y, HasDerivAt (fun τ => (J (c τ) m : E →L[ℝ] E) Y) (J' m Y) t) →
      (∀ m, IsContractedBivector (E := E) (J (c t) m) (J' m)
        (complexCovector (E := E) (ContinuousLinearMap.flip (L.form m))) (G m)) →
      ∃ (N : ℕ) (a : Fin N → Fin N → M → ℂ) (h : Fin N → M → ℝ) (W : Fin N → P → E'),
        L.IsHamiltonianDecomposition G p a h W) : u s p = u' s p := by
  obtain ⟨hK, J₁, F₁, G, hJ, hF, hG, hu⟩ := hu
  obtain ⟨-, J₂, F₂, G', hJ', hF', hG', hu'⟩ := hu'
  obtain rfl : J₁ = J₂ := funext₂ fun m Y => HasDerivAt.unique (F := E) (hJ m Y) (hJ' m Y)
  obtain ⟨N, a, h, W, ha, hh, hW, hd⟩ := hp J₁ G hJ hG
  obtain ⟨K, -⟩ := hK (c t)
  have h0 := fun m {G} => isContractedBivector_flip_iff (E := E) (B := L.form m) (G := G)
    (J := J (c t) m) (J' := J₁ m) (K.form_swap m)
  have h1 : ∀ m α Z, G' m α (complexCovector (E := E) (L.form m) Z) =
      G m α (complexCovector (E := E) (L.form m) Z) := fun m α Z => neg_injective <|
    (((h0 m).1 (hG' m)).contract α Z).trans (((h0 m).1 (hG m)).contract α Z).symm
  rw [hu s hs p N a h W ⟨ha, hh, hW, hd⟩, hu' s hs p N a h W ⟨ha, hh, hW, hd.mono fun q hq α Z =>
    (h1 _ α Z).trans (hq α Z)⟩, (hF _).unique (hF' _)]

variable {m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) P]
  [IsManifold (𝓡 (m + 1)) ∞ P]
  {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
  (L : PrequantumCircleBundle (𝓡 m) M (𝓡 (m + 1)) P)

/-- The circle bundle of a prequantum line bundle, with its rotations by angles. -/
theorem PrequantumCircleBundle.isCircleConnection : letI := L.action
    IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) (fun t p => Circle.exp t • p) L.proj
      L.θ := by
  let := L.action
  have hadd : ∀ s t (p : P), Circle.exp (s + t) • p = Circle.exp s • Circle.exp t • p :=
    fun s t p => by rw [Circle.exp_add, mul_smul]
  refine ⟨L.contMDiff_rotation, L.contMDiff_proj, L.surjective_mfderiv_proj, fun p q => ?_, hadd,
    fun s t p hp => ?_, L.contMDiff_θ, fun t p => ?_, fun t p v => L.θ_invariant _ p v⟩
  · refine (L.proj_eq_iff p q).trans ⟨fun ⟨c, hc⟩ => ?_, fun ⟨t, ht⟩ => ⟨_, ht⟩⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective c
    exact ⟨t, hc⟩
  · exact (inv_mul_eq_one.1 (L.free ((Circle.exp t)⁻¹ * Circle.exp s) p
      (by rw [mul_smul, hp, inv_smul_smul]))).symm
  · have he : (fun τ => Circle.exp τ • p) =
        (fun τ => Circle.exp τ • Circle.exp t • p) ∘ fun τ : ℝ => τ - t := by
      funext τ
      rw [Function.comp_apply, ← hadd, sub_add_cancel]
    have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun τ : ℝ => τ - t) t (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
    have hrp : ContMDiff 𝓘(ℝ) (𝓡 (m + 1)) ∞ fun τ => Circle.exp τ • Circle.exp t • p :=
      L.contMDiff_rotation.comp (contMDiff_id.prodMk contMDiff_const)
    have hc := (hrp.mdifferentiableAt (by simp) (x := t - t)).hasMFDerivAt.comp
      (f := fun τ : ℝ => τ - t) t hd
    have h1 : ∀ τ : ℝ, τ = 0 → L.θ (Circle.exp t • p) (mfderiv 𝓘(ℝ) (𝓡 (m + 1))
        (fun σ => Circle.exp σ • Circle.exp t • p) τ (1 : ℝ)) = 1 := by
      rintro τ rfl
      exact L.θ_vertical (Circle.exp t • p)
    rw [he, hc.mfderiv]
    exact h1 _ (sub_self t)

variable [IsManifold (𝓡 m) ∞ M]

/-- The form of a Kähler structure is not degenerate. -/
theorem eq_zero_of_form_eq_zero (K : KahlerStructure (𝓡 m) Ω) (x : M)
    (v : EuclideanSpace ℝ (Fin m)) (hv : ∀ w, Ω x v w = 0) : v = 0 :=
  K.symplecticForm.nondegenerate x v fun w => (K.symplecticForm_apply x v w).trans (hv w)

/-- **The tensor of the published formula exists** for a differentiable family of Kähler
structures. -/
theorem exists_isContractedBivector_of_hasDerivAt {K : ℝ → KahlerStructure (𝓡 m) Ω} {t : ℝ} {x : M}
    {J' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hJ : ∀ Y, HasDerivAt
      (fun τ => ((K τ).J x : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) Y) (J' Y) t) :
    ∃ G, IsContractedBivector (E := EuclideanSpace ℝ (Fin m)) ((K t).J x) J'
      (complexCovector (E := EuclideanSpace ℝ (Fin m)) (Ω x)) G := by
  let B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := Ω x
  let J : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := fun τ => (K τ).J x
  replace hJ : ∀ Y, HasDerivAt (fun τ => J τ Y) (J' Y) t := hJ
  have hs : ∀ v w, B v w = -B w v := (K t).form_swap x
  have hJs : ∀ τ v w, B (J τ v) w = B (J τ w) v := fun τ v w => by
    rw [hs, hs (J τ w)]
    exact congrArg Neg.neg ((K τ).metric_symm x w v)
  have hlin : IsLinearMap ℝ J' := by
    refine ⟨fun v w => (hJ (v + w)).unique ?_, fun a v => (hJ (a • v)).unique ?_⟩
    · exact ((hJ v).add (hJ w)).congr_of_eventuallyEq (.of_forall fun τ => map_add (J τ) v w)
    · exact ((hJ v).const_smul a).congr_of_eventuallyEq (.of_forall fun τ => map_smul (J τ) a v)
  have h1 : ∀ v w, B (J' v) w = B (J' w) v := fun v w => by
    have h2 : ∀ v w, HasDerivAt (fun τ => B (J τ v) w) (B (J' v) w) t := fun v w =>
      (B.flip w).hasFDerivAt.comp_hasDerivAt t (hJ v)
    exact (h2 v w).unique ((h2 w v).congr_of_eventuallyEq (.of_forall fun τ => hJs τ v w))
  have h2 : ∀ v w, B (J' v) (J t w) = -B (J t v) (J' w) := fun v w => by
    have h3 := (B.hasFDerivAt_of_bilinear (hJ v).hasFDerivAt (hJ w).hasFDerivAt).hasDerivAt
    have h4 := (h3.congr_of_eventuallyEq (.of_forall fun τ =>
      ((K τ).Ω_J x v w).symm)).unique (hasDerivAt_const t (B v w))
    refine eq_neg_of_add_eq_zero_right (Eq.trans ?_ h4)
    simp
  exact exists_isContractedBivector (eq_zero_of_form_eq_zero (K t) x) hs (J t).toLinearMap
    (hlin.mk' _) h1 fun v w => (hJs t _ w).trans ((hs _ _).trans
      ((neg_eq_iff_eq_neg.2 (h2 v w)).trans (hJs t v _)))

variable [T2Space M] [T2Space P] {L}

/-- **The value of the published formula does not depend on the decomposition of the tensor.** -/
theorem PrequantumCircleBundle.publishedFormulaValue_eq (K : KahlerStructure (𝓡 m) L.form)
    {G : M → LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ)} {p : P} {N N' : ℕ}
    {a : Fin N → Fin N → M → ℂ} {h : Fin N → M → ℝ} {W : Fin N → P → EuclideanSpace ℝ (Fin (m + 1))}
    {a' : Fin N' → Fin N' → M → ℂ} {h' : Fin N' → M → ℝ}
    {W' : Fin N' → P → EuclideanSpace ℝ (Fin (m + 1))}
    (hd : L.IsHamiltonianDecomposition G p a h W) (hd' : L.IsHamiltonianDecomposition G p a' h' W')
    {k : ℕ+} {s : P → ℂ} (hs : L.IsSmoothSection k s) (n : ℕ) (F : M → ℝ) (f : ℂ) :
    publishedFormulaValue (L.cov k) k n (fun i j q => a i j (L.proj q)) W
        (fun j => mvfderiv (𝓡 m) F (L.proj p) (L.dproj p (W j p))) f s p =
      publishedFormulaValue (L.cov k) k n (fun i j q => a' i j (L.proj q)) W'
        (fun j => mvfderiv (𝓡 m) F (L.proj p) (L.dproj p (W' j p))) f s p := by
  let := L.action
  have hnd := eq_zero_of_form_eq_zero K
  have hsr : ∀ t p, s (Circle.exp t • p) * Complex.exp ((k : ℕ) * t * Complex.I) = s p :=
    fun t p => by rw [← hs.2 (Circle.exp t) p, Circle.coe_exp, ← Complex.exp_nat_mul, mul_assoc]
  have hT : ∀ᶠ q in 𝓝 p, ∀ α β : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ,
      ∑ i, ∑ j, a i j (L.proj q) * α (L.dproj q (W i q)) * β (L.dproj q (W j q)) =
        ∑ i, ∑ j, a' i j (L.proj q) * α (L.dproj q (W' i q)) * β (L.dproj q (W' j q)) := by
    filter_upwards [hd.2.2.2, hd'.2.2.2] with q hq hq'
    exact sum_eq_of_isBivectorDecomposition (hnd _) (K.form_swap _) hq hq'
  have h1 := sum_covDeriv_eq L.isCircleConnection rfl (Ω := L.form) (fun Z Z' hZ hZ' x =>
    (K.symplecticForm.contMDiffAt_apply (hZ x) (hZ' x)).congr_of_eventuallyEq
      (.of_forall fun x => (K.symplecticForm_apply x _ _).symm)) hnd hs.1 hsr K.form_swap
        hd.1 hd.2.1 (hd.2.2.1.mono fun q hq i v => DFunLike.congr_fun (hq i) v) hd'.1 hd'.2.1
          (hd'.2.2.1.mono fun q hq i v => DFunLike.congr_fun (hq i) v) hT
  obtain ⟨α, hα⟩ := exists_covector L.isCircleConnection rfl hs.1 hsr p
  have h2 := hT.self_of_nhds α (Complex.ofRealCLM.comp (mvfderiv (𝓡 m) F (L.proj p)))
  have h3 : ∀ w, L.cov k s p w = α (L.dproj p w) := hα
  have h4 : ∀ {N : ℕ} (b : Fin N → Fin N → M → ℂ) (V : Fin N → P → EuclideanSpace ℝ (Fin (m + 1))),
      ∑ i, ∑ j, b i j (L.proj p) *
          (mvfderiv (𝓡 m) F (L.proj p) (L.dproj p (V j p)) : ℂ) * L.cov k s p (V i p) =
        ∑ i, ∑ j, b i j (L.proj p) * α (L.dproj p (V i p)) *
          Complex.ofRealCLM.comp (mvfderiv (𝓡 m) F (L.proj p)) (L.dproj p (V j p)) := fun b V =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [h3, mul_right_comm]
      rfl
  have h5 := (h4 a W).trans (h2.trans (h4 a' W').symm)
  exact congrArg₂ (fun x y => 1 / (2 * ((k : ℂ) + n)) * (x - 2 * y + k * f * s p)) h1 h5

/-- **The operator of the published formula exists** for a family of complex structures whose
tensor and potentials are differentiable along the path. -/
theorem PrequantumCircleBundle.exists_isPublishedFormula [MeasurableSpace M] [BorelSpace M]
    {𝒯 : Type*} {n : ℕ} (k : ℕ+) {J : 𝒯 → Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x}
    {F : 𝒯 → M → ℝ} (hF : ArePublishedPotentials L.form n J F) {c : ℝ → 𝒯} {t : ℝ}
    {J' : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {F' : M → ℝ}
    (hJ : ∀ x Y, HasDerivAt
      (fun τ => (J (c τ) x : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) Y) (J' x Y) t)
    (hF' : ∀ x, HasDerivAt (fun τ => F (c τ) x) (F' x) t) :
    ∃ u, IsPublishedFormula L n k J F c t u := by
  classical
  choose K vol ric hK hint hR using hF
  have hJK : ∀ τ, (K (c τ)).J = J (c τ) := fun τ => hK (c τ)
  choose G hG using fun x => exists_isContractedBivector_of_hasDerivAt (K := fun τ => K (c τ))
    (x := x) (J' := J' x) (t := t) fun Y => by simpa only [hJK] using hJ x Y
  rw [hJK] at hG
  replace hG : ∀ x, IsContractedBivector (E := EuclideanSpace ℝ (Fin m)) (J (c t) x) (J' x)
      (complexCovector (E := EuclideanSpace ℝ (Fin m)) (ContinuousLinearMap.flip (L.form x)))
      (-G x) := fun x =>
    (isContractedBivector_flip_iff ((K (c t)).form_swap x)).2 ((neg_neg (G x)).symm ▸ hG x)
  let value (s : P → ℂ) (p : P) (N : ℕ) (a : Fin N → Fin N → M → ℂ)
    (W : Fin N → P → EuclideanSpace ℝ (Fin (m + 1))) : ℂ :=
    publishedFormulaValue (L.cov k) k n (fun i j q => a i j (L.proj q)) W
      (fun j => mvfderiv (𝓡 m) (F (c t)) (L.proj p) (L.dproj p (W j p))) (F' (L.proj p)) s p
  refine ⟨fun s p => if h : ∃ (N : ℕ) (a : Fin N → Fin N → M → ℂ)
    (W : Fin N → P → EuclideanSpace ℝ (Fin (m + 1))) (h : Fin N → M → ℝ),
      L.IsHamiltonianDecomposition (-G) p a h W then
        value s p h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose else 0,
    fun σ => ⟨K σ, vol σ, ric σ, hK σ, hint σ, hR σ⟩, J', F', -G, hJ, hF', hG,
    fun s hs p N a h W hd => ?_⟩
  have h1 : ∃ (N : ℕ) (a : Fin N → Fin N → M → ℂ)
      (W : Fin N → P → EuclideanSpace ℝ (Fin (m + 1))) (h : Fin N → M → ℝ),
      L.IsHamiltonianDecomposition (-G) p a h W := ⟨N, a, W, h, hd⟩
  dsimp only
  rw [dif_pos h1]
  exact publishedFormulaValue_eq (K (c t)) h1.choose_spec.choose_spec.choose_spec.choose_spec hd hs
    n _ _

/-- A contracted bivector is a combination of vectors `X i` that have dual vectors `Y i`. -/
theorem isBivectorDecomposition_of_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {J : E →L[ℝ] E} {J' : E →ₗ[ℝ] E} {N : ℕ} {X Y : Fin N → E}
    (hX : ∀ v, ∑ i, B v (Y i) • X i = v) (hY : ∀ v, ∑ i, B (X i) v • Y i = v)
    {G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)}
    (hG : IsContractedBivector J J' (complexCovector B) G) :
    IsBivectorDecomposition G (complexCovector B) (fun v w => B v w) (fun i j => (1 / 2 : ℂ) *
      ((B (J' (Y j)) (Y i) : ℂ) - Complex.I * (B (J (J' (Y j))) (Y i) : ℂ))) X := fun α Z => by
  have h1 : ∀ v, ∑ i, (B v (Y i) : ℂ) * α (X i) = α v := fun v => by
    conv_rhs => rw [← hX v]
    simp only [map_sum, map_smul, Complex.real_smul]
  have h2 : J' Z = ∑ j, B (X j) Z • J' (Y j) := by
    conv_lhs => rw [← hY Z]
    simp only [map_sum, map_smul]
  rw [hG.contract, h2, Finset.sum_comm]
  simp only [map_sum, map_smul, Complex.real_smul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h1 (J' (Y j)), ← h1 (J (J' (Y j)))]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A smooth tensor on a compact manifold has a decomposition.** -/
theorem PrequantumCircleBundle.exists_isHamiltonianDecomposition [CompactSpace M]
    (L : PrequantumCircleBundle (𝓡 m) M (𝓡 (m + 1)) P) (K : KahlerStructure (𝓡 m) L.form)
    {J' : M → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    (hJ' : ∀ X : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
        ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, J' x (X x)⟩ : TangentBundle (𝓡 m) M))
    {G : M → LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ)}
    (hG : ∀ x, IsContractedBivector (E := EuclideanSpace ℝ (Fin m)) (K.J x) (J' x)
      (complexCovector (E := EuclideanSpace ℝ (Fin m)) (ContinuousLinearMap.flip (L.form x)))
      (G x)) :
    ∃ (N : ℕ) (a : Fin N → Fin N → M → ℂ) (h : Fin N → M → ℝ)
      (W : Fin N → P → EuclideanSpace ℝ (Fin (m + 1))),
      ∀ p, L.IsHamiltonianDecomposition G p a h W := by
  let := L.action
  have hΩ : ∀ Z Z' : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 m) M)) →
        ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => L.form x (Z x) (Z' x) := fun Z Z' hZ hZ' x =>
    (K.symplecticForm.contMDiffAt_apply (hZ x) (hZ' x)).congr_of_eventuallyEq
      (.of_forall fun x => (K.symplecticForm_apply x _ _).symm)
  obtain ⟨N, e, he, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 m) (M := M)
  have hd : ∀ i x v, rawDeriv (𝓡 m) 𝓘(ℝ) (fun x => e x i) x v = rawDeriv (𝓡 m) (𝓡 N) e x v i :=
    fun i x v => congrArg (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => T v)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasMFDerivAt.comp x
        (he.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  obtain ⟨X, Y, W, hfr⟩ := L.isCircleConnection.exists_isHamiltonianFrame rfl (Ω := L.form)
    (H := fun i x => e x i) hΩ (eq_zero_of_form_eq_zero K)
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp he) fun x v hv =>
      hinj x ((PiLp.ext fun i => (hd i x v).symm.trans (hv i)).trans (map_zero _).symm)
  refine ⟨N, fun i j x => -((1 / 2 : ℂ) * ((L.form x (J' x (Y j x)) (Y i x) : ℂ) -
    Complex.I * (L.form x (K.J x (J' x (Y j x))) (Y i x) : ℂ))), fun i x => e x i, W, fun p =>
      ⟨fun i j => ?_, hfr.contMDiff_function, .of_forall fun q i => ?_, .of_forall fun q α Z => ?_⟩⟩
  · have h1 := hΩ _ _ (hJ' _ (hfr.contMDiff_dual j)) (hfr.contMDiff_dual i)
    have h2 := hΩ _ _ (K.contMDiff_J _ (hJ' _ (hfr.contMDiff_dual j))) (hfr.contMDiff_dual i)
    have h3 : ContDiff ℝ ∞ fun y : ℝ × ℝ => -((1 / 2 : ℂ) * ((y.1 : ℂ) - Complex.I * (y.2 : ℂ))) :=
      (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).sub
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))).neg
    exact h3.contMDiff.comp (h1.prodMk_space h2)
  · ext v
    exact (congrArg (fun w => L.form (L.proj q) w v) (hfr.proj_lift i q)).trans
      (hfr.form_hamiltonian i (L.proj q) v)
  · have h2 : (fun i => L.dproj q (W i q)) = fun i => X i (L.proj q) :=
      funext fun i => hfr.proj_lift i q
    rw [h2]
    refine isBivectorDecomposition_neg (isBivectorDecomposition_of_dual
      (hfr.sum_form_smul (eq_zero_of_form_eq_zero K _))
      (fun v => Eq.trans ?_ (hfr.sum_smul_dual (L.proj q) v))
      ((isContractedBivector_flip_iff (K.form_swap _)).1 (hG (L.proj q)))) α Z
    exact Finset.sum_congr rfl fun j _ => congrArg (· • _) (hfr.form_hamiltonian j _ v)

end StatementNotions

end
