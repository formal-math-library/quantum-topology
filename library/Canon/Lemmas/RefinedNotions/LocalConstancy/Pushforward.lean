/-
Push-forward of classical observables along smooth maps.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Brackets

/-!
# Push-forward of observables

A smooth map of manifolds together with a matrix on the components of the fields pulls back arrays,
so it pushes forward sequences of coefficients.  When the matrix keeps the degrees and carries the
fields to fields, observables go to observables, and the coderivations of operators that correspond
under the map correspond as well, for example the Chevalley–Eilenberg differentials of two theories.

## Main definitions

* `BVTheory.pullKernel`, `BVTheory.pushJet`: pull-back of arrays, push-forward of coefficients.

## Main results

* `BVTheory.pushJet_mem`: observables go to observables.
* `BVTheory.pushJet_coderivation`: coderivations of corresponding operators.
* `BVTheory.pushJet_pushJet`: composites.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u v w

namespace BVTheory

variable {m n k l : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {E : FieldBundle m M} {E' : FieldBundle n N}

/-- The pull-back of an array along a map of the points and a matrix on the components. -/
def pullKernel (f : M → N) (φ : Matrix (Fin E.size) (Fin E'.size) ℝ) (s : Kernel E' k) :
    Kernel E k :=
  fun x α => ∑ β : Fin k → Fin E'.size, (∏ i, φ (α i) (β i)) * s (f ∘ x) β

/-- The push-forward of sequences of coefficients along a map of the points and a matrix on the
components. -/
def pushJet (f : M → N) (φ : Matrix (Fin E.size) (Fin E'.size) ℝ) : Jet E →ₗ[ℝ] Jet E' where
  toFun O := fun _ => onSmooth fun s => O _ (pullKernel f φ s)
  map_add' A B := funext fun k => funext fun s => by
    by_cases hs : IsSmoothKernel s
    · simp [onSmooth_apply _ hs]
    · simp [onSmooth_of_not _ hs]
  map_smul' c A := funext fun k => funext fun s => by
    by_cases hs : IsSmoothKernel s
    · simp [onSmooth_apply _ hs]
    · simp [onSmooth_of_not _ hs]

variable {f : M → N} {φ : Matrix (Fin E.size) (Fin E'.size) ℝ}

theorem pushJet_apply (O : Jet E) {s : Kernel E' k} (hs : IsSmoothKernel s) :
    pushJet f φ O k s = O k (pullKernel f φ s) :=
  if_pos hs

theorem pushJet_of_not (O : Jet E) {s : Kernel E' k} (hs : ¬IsSmoothKernel s) :
    pushJet f φ O k s = 0 :=
  if_neg hs

/-! ### Pull-back of arrays -/

/-- The product of the entries of products of matrices. -/
theorem prod_mul_apply {ι κ ν : Type*} [Fintype κ] (A : Fin k → Matrix ι κ ℝ)
    (B : Fin k → Matrix κ ν ℝ) (α : Fin k → ι) (γ : Fin k → ν) :
    ∏ i, (A i * B i) (α i) (γ i) =
      ∑ β : Fin k → κ, (∏ i, A i (α i) (β i)) * ∏ i, B i (β i) (γ i) := by
  classical
  simp only [Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

/-- Smooth families of arrays are pulled back to smooth families. -/
theorem contMDiff_pullKernel (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) {j : ℕ}
    {σ : EuclideanSpace ℝ (Fin j) → Kernel E' k}
    (hσ : ContMDiff ((𝓡 j).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E'.size) → ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin j) × (Fin k → N) => σ p.1 p.2) :
    ContMDiff ((𝓡 j).prod (powModel m k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin j) × (Fin k → M) => pullKernel f φ (σ p.1) p.2 :=
  contMDiff_pi_space.2 fun _ => ContMDiff.sum fun β _ => contMDiff_const.mul
    ((contMDiff_pi_space.1 hσ β).comp (contMDiff_fst.prodMk
      (contMDiff_pow_iff.2 fun i => hf.comp ((contMDiff_pow_apply i).comp contMDiff_snd))))

/-- Smooth arrays are pulled back to smooth arrays. -/
theorem IsSmoothKernel.pullKernel (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) {s : Kernel E' k}
    (hs : IsSmoothKernel s) : IsSmoothKernel (pullKernel f φ s) :=
  (contMDiff_pullKernel (j := 0) (σ := fun _ => s) hf (hs.comp contMDiff_snd)).comp
    ((contMDiff_const (c := 0)).prodMk contMDiff_id)

/-- The pull-back of the projection of an array to the sections of a bundle. -/
theorem pullKernel_projectKernel (hφ : ∀ x, E.proj x * φ = φ * E'.proj (f x)) (s : Kernel E' k) :
    pullKernel f φ (E'.projectKernel s) = E.projectKernel (pullKernel f φ s) := by
  funext x α
  simp only [pullKernel, FieldBundle.projectKernel, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin k → Fin E.size)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  refine congrArg (· * _) ?_
  refine (prod_mul_apply (fun _ => φ) (fun i => E'.proj (f (x i))) α γ).symm.trans
    (Eq.trans ?_ (prod_mul_apply (fun i => E.proj (x i)) (fun _ => φ) α γ))
  exact Finset.prod_congr rfl fun i _ => by rw [hφ]

/-- The pull-back along a composite. -/
theorem pullKernel_pullKernel {r : ℕ} {L : Type w} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin r)) L] {E'' : FieldBundle r L} {g : N → L}
    {ψ : Matrix (Fin E'.size) (Fin E''.size) ℝ} (s : Kernel E'' k) :
    pullKernel f φ (pullKernel g ψ s) = pullKernel (g ∘ f) (φ * ψ) s := by
  funext x α
  simp only [pullKernel, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_mul, ← prod_mul_apply (fun _ => φ) (fun _ => ψ) α γ]
  rfl

/-- The pull-back along the identity changes nothing. -/
theorem pullKernel_id (s : Kernel E k) : pullKernel id 1 s = s := by
  classical
  funext x α
  simp only [pullKernel, Matrix.one_apply]
  rw [Finset.sum_eq_single α (fun β _ hβ => ?_) fun h => absurd (Finset.mem_univ α) h]
  · simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi.symm), zero_mul]

section Degree

variable (hd : ∀ a b, E.degree a ≠ E'.degree b → φ a b = 0)
include hd

/-- Terms in which a letter has another degree are zero. -/
theorem prod_eq_zero_or_degree_eq (α : Fin k → Fin E.size) (β : Fin k → Fin E'.size) :
    ∏ i, φ (α i) (β i) = 0 ∨ ∀ i, E.degree (α i) = E'.degree (β i) := by
  by_cases h : ∀ i, E.degree (α i) = E'.degree (β i)
  · exact .inr h
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) (hd _ _ hi))

/-- Twists commute with pull-back. -/
theorem pullKernel_degreeTwist (e : ℤ) (s : Kernel E' k) :
    pullKernel f φ (degreeTwist e s) = degreeTwist e (pullKernel f φ s) := by
  funext x α
  simp only [pullKernel, degreeTwist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rcases prod_eq_zero_or_degree_eq hd α β with h | h
  · simp [h]
  · rw [show E.wordDegree α = E'.wordDegree β from Finset.sum_congr rfl fun i _ => h i]
    ring

/-- Permutations of the places commute with pull-back. -/
theorem pullKernel_reindex (π : Equiv.Perm (Fin k)) (s : Kernel E' k) :
    pullKernel f φ (reindex π s) = reindex π (pullKernel f φ s) := by
  funext x α
  simp only [pullKernel, reindex, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl _)) _ _ fun β => ?_
  have h1 : Equiv.arrowCongr π.symm (Equiv.refl _) β = β ∘ π := rfl
  have h2 : ∏ i, φ ((α ∘ π) i) ((β ∘ π) i) = ∏ i, φ (α i) (β i) :=
    Equiv.prod_comp π fun i => φ (α i) (β i)
  rw [h1, h2]
  rcases prod_eq_zero_or_degree_eq hd α β with h | h
  · simp [h]
  · rw [show koszulSign π α = koszulSign π β by simp only [koszulSign, h]]
    ring_nf
    rfl

end Degree

/-- Changing the length commutes with pull-back. -/
theorem pullKernel_castKernel (h : k = l) (s : Kernel E' k) :
    pullKernel f φ (castKernel h s) = castKernel h (pullKernel f φ s) := by
  subst h
  rfl

variable {e : ℤ}

/-- A map applied to an appended tuple. -/
theorem comp_append {X Y : Type*} (g : X → Y) (x : Fin k → X) (y : Fin l → X) :
    g ∘ Fin.append x y = Fin.append (g ∘ x) (g ∘ y) :=
  funext fun i => Fin.addCases (fun i => by simp) (fun i => by simp) i

/-- **Corresponding operators in the first places.** -/
theorem applyFirst_pullKernel {B : MultiOp E k} {B' : MultiOp E' k} (hB' : IsInsertion e B')
    (hBB' : ∀ s, IsSmoothKernel s → ∀ x a,
      B (pullKernel f φ s) x a = ∑ b, φ a b * B' s (f x) b)
    {s : Kernel E' (k + l)} (hs : IsSmoothKernel s) :
    applyFirst B (pullKernel f φ s) = pullKernel f φ (applyFirst B' s) := by
  funext y γ
  let z : Fin l → M := y ∘ Fin.natAdd 1
  let δ : Fin l → Fin E.size := γ ∘ Fin.natAdd 1
  let c : (Fin l → Fin E'.size) → ℝ := fun δ' => ∏ j, φ (δ j) (δ' j)
  have hT : ∀ δ', IsSmoothKernel (c δ' • firstSlice (f ∘ z) δ' s) :=
    fun δ' => (hs.firstSlice (f ∘ z) δ').const_smul _
  have e : firstSlice z δ (pullKernel f φ s) =
      pullKernel f φ (∑ δ', c δ' • firstSlice (f ∘ z) δ' s) := by
    funext x α
    simp only [firstSlice, pullKernel, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← (Fin.appendEquiv k l).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun δ' _ => ?_
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right, c, comp_append]
    ring
  rw [applyFirst_eq, e, hBB' _ (isSmoothKernel_sum _ fun δ' _ => hT δ'),
    hB'.map_sum _ fun δ' _ => hT δ']
  simp only [pullKernel, Finset.sum_apply, Finset.mul_sum]
  rw [← (Fin.appendEquiv 1 l).sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin E'.size)).symm _ _ fun b =>
    Finset.sum_congr rfl fun δ' _ => ?_
  rw [hB'.map_smul _ (hs.firstSlice (f ∘ z) δ')]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    applyFirst_eq, Fin.prod_univ_one, Pi.smul_apply, smul_eq_mul, c, z, δ, Function.comp_def]
  rw [← mul_assoc]
  rfl

/-! ### Push-forward of observables -/

/-- **Push-forward along a composite.** -/
theorem pushJet_pushJet {r : ℕ} {L : Type w} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin r)) L] {E'' : FieldBundle r L} {g : N → L}
    (hg : ContMDiff (𝓡 n) (𝓡 r) ∞ g) {ψ : Matrix (Fin E'.size) (Fin E''.size) ℝ} (O : Jet E) :
    pushJet g ψ (pushJet f φ O) = pushJet (g ∘ f) (φ * ψ) O := by
  funext k s
  by_cases hs : IsSmoothKernel s
  · rw [pushJet_apply _ hs, pushJet_apply _ (hs.pullKernel hg), pullKernel_pullKernel,
      pushJet_apply _ hs]
  · rw [pushJet_of_not _ hs, pushJet_of_not _ hs]

/-- **Coderivations of corresponding operators** correspond. -/
theorem pushJet_coderivation (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hd : ∀ a b, E.degree a ≠ E'.degree b → φ a b = 0) {P : (k : ℕ) → MultiOp E k}
    {P' : (k : ℕ) → MultiOp E' k} (hP' : ∀ k, IsInsertion e (P' k))
    (hPP' : ∀ k s, IsSmoothKernel s → ∀ x a,
      P k (pullKernel f φ s) x a = ∑ b, φ a b * P' k s (f x) b) (O : Jet E) :
    pushJet f φ (coderivation e P O) = coderivation e P' (pushJet f φ O) := by
  funext j s
  by_cases hs : IsSmoothKernel s
  · rw [pushJet_apply _ hs, coderivation_apply _ _ (hs.pullKernel hf), coderivation_apply _ _ hs]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ => ?_
    have h := ((hs.degreeTwist e).castKernel (Finset.mem_antidiagonal.mp p.2).symm).reindex π
    rw [coderivationArray, coderivationArray,
      pushJet_apply _ ((hP' _).isSmoothKernel_applyFirst h),
      ← applyFirst_pullKernel (hP' _) (hPP' _) h, pullKernel_reindex hd, pullKernel_castKernel,
      pullKernel_degreeTwist hd]
  · rw [pushJet_of_not _ hs, coderivation, onSmooth_of_not _ hs]

/-- **The push-forward commutes with the Chevalley–Eilenberg differentials** of theories with
corresponding brackets. -/
theorem pushJet_ceDifferential [MeasurableSpace M] [MeasurableSpace N] [T2Space N]
    [IsManifold (𝓡 n) ∞ N] {T : LInfinityTheory m M} {T' : LInfinityTheory n N}
    {φ : Matrix (Fin T.bundle.size) (Fin T'.bundle.size) ℝ} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hd : ∀ a b, T.bundle.degree a ≠ T'.bundle.degree b → φ a b = 0)
    (hTT' : ∀ k s, IsSmoothKernel s → ∀ x a,
      T.bracket k (pullKernel f φ s) x a = ∑ b, φ a b * T'.bracket k s (f x) b)
    (O : Jet T.bundle) :
    pushJet f φ (T.ceDifferential O) = T'.ceDifferential (pushJet f φ O) := by
  rw [T.ceDifferential_eq_coderivation, T'.ceDifferential_eq_coderivation]
  exact pushJet_coderivation hf hd T'.isInsertion_bracket hTT' O

/-- Push-forward along the identity changes no observable. -/
theorem pushJet_id {U : Set M} {d : ℤ} {O : Jet E} (hO : IsClassicalObservable U d O) :
    pushJet id 1 O = O := by
  funext k s
  by_cases hs : IsSmoothKernel s
  · rw [pushJet_apply _ hs, pullKernel_id]
  · rw [pushJet_of_not _ hs, (hO.isDistribution k).apply_of_not_isAdmissible _ fun h => hs h.1]

variable [T2Space M] [IsManifold (𝓡 m) ∞ M] [T2Space N] [IsManifold (𝓡 n) ∞ N]

/-- **The push-forward of an observable** is an observable. -/
theorem pushJet_mem (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hd : ∀ a b, E.degree a ≠ E'.degree b → φ a b = 0)
    (hφ : ∀ x, E.proj x * φ = φ * E'.proj (f x)) {U : Set M} {V : Set N} (hUV : MapsTo f U V)
    {d : ℤ} {O : Jet E} (hO : IsClassicalObservable U d O) :
    IsClassicalObservable V d (pushJet f φ O) := by
  refine isClassicalObservable_of_coeff fun k => ?_
  have hF := hO.isDistribution k
  have hFc := (hO.hasCompactSupportIn k).isCompact_distSupport
  obtain ⟨C, hCU, hC, hFC⟩ := hO.hasCompactSupportIn k
  have hadm : ∀ {s : Kernel E k}, IsSmoothKernel s → IsAdmissible (O k) s :=
    (isAdmissible_iff hFc).2
  have hcont : Continuous fun x : Fin k → M => f ∘ x :=
    continuous_pi fun i => hf.continuous.comp (continuous_apply i)
  obtain ⟨h1, h2⟩ := isDistribution_of_localised (H := pushJet f φ O k)
    (isCompact_univ_pi fun _ => hC.image hf.continuous)
    (fun s t hs ht => by
      rw [pushJet_apply _ hs, pushJet_apply _ ht, pushJet_apply _ (hs.add ht),
        ← hF.map_add _ _ (hadm (hs.pullKernel hf)) (hadm (ht.pullKernel hf))]
      exact congrArg (O k) (funext fun x => funext fun α => by
        simp [pullKernel, mul_add, Finset.sum_add_distrib]))
    (fun c s hs => by
      rw [pushJet_apply _ hs, pushJet_apply _ (hs.const_smul c),
        ← hF.map_smul c _ (hadm (hs.pullKernel hf))]
      exact congrArg (O k) (funext fun x => funext fun α => by
        simp [pullKernel, Finset.mul_sum, mul_left_comm]))
    (fun s hs => pushJet_of_not _ hs)
    (fun χ hχ h1 s hs => by
      rw [pushJet_apply _ hs, pushJet_apply _ (hs.mul_fun hχ)]
      refine hF.apply_congr hFc ((hs.mul_fun hχ).pullKernel hf) (hs.pullKernel hf) fun x hx => ?_
      have hx' : f ∘ x ∈ univ.pi fun _ : Fin k => f '' C := fun i _ => ⟨x i, hFC hx i trivial, rfl⟩
      filter_upwards [hcont.continuousAt.eventually (h1 _ hx')] with y hy
      funext α
      simp [pullKernel, hy])
    (fun s hs => by
      rw [pushJet_apply _ hs, pushJet_apply _ hs.projectKernel, pullKernel_projectKernel hφ,
        hF.apply_projectKernel _ (hadm (hs.pullKernel hf))])
    fun j σ hσ => by
      have hs : ∀ t, IsSmoothKernel (σ t) := fun t =>
        hσ.comp (contMDiff_const.prodMk contMDiff_id)
      simp only [pushJet_apply _ (hs _)]
      exact hF.contDiff_family _ _ (contMDiff_pullKernel hf hσ)
        fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun _ _ => inter_subset_right⟩
  refine ⟨h1, ⟨_, (image_mono hCU).trans hUV.image_subset, hC.image hf.continuous, h2⟩,
    fun π s hs => ?_, fun s hs h0 => ?_⟩
  · rw [pushJet_apply _ hs.1, pushJet_apply _ (hs.1.reindex π), pullKernel_reindex hd]
    exact (hO.isSymmetric k).apply_reindex hF hFc π (hs.1.pullKernel hf)
  · rw [pushJet_apply _ hs.1]
    refine (hO.isOfDegree k).apply_eq_zero hF hFc (hs.1.pullKernel hf) fun x α hα =>
      Finset.sum_eq_zero fun β _ => ?_
    rcases prod_eq_zero_or_degree_eq hd α β with h | h
    · simp [h]
    · rw [h0 _ β, mul_zero]
      rw [← hα]
      exact congrArg (· + d) (Finset.sum_congr rfl fun i _ => (h i).symm)

end BVTheory
