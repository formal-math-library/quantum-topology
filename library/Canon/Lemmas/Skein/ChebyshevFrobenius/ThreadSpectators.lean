/-
Threading along the image of a family of bands under an embedding, next to spectator bands.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.ThreadIsotopy
import Canon.Lemmas.Skein.Threading

/-!
# Threading with spectators

Let `j : M → M'` be a smooth injective orientation-preserving map and let `c` be a family of
bands of `M'` outside the range of `j`: the spectators.  Threading polynomials `T i` along the
spectators and taking the image under `j` of the links of `M` defines a linear map of skein
modules, a combination of the maps `Skein.SkeinModule.unionRight` for the parallel cables of
the spectators.  It sends the threading of polynomials along any family of bands of `M` to the
threading along the images of these bands together with the spectators.

The file also collects three ways of changing the bands without changing the threading: the
bands matter only on the strip `|t| ≤ 1`, they may be made thinner, and they may be renumbered.

## Main results

* `Skein.KCF.thread_congr_of_eqOn`: threading depends on the bands only through the strip
  `|t| ≤ 1`.
* `Skein.KCF.thread_comp_mul_snd`: thinner bands give the same threading.
* `Skein.KCF.thread_comp_equiv`: threading is invariant under a renumbering of the bands.
* `Skein.KCF.exists_linearMap_thread_append`: the linear map of the spectators.
* `Skein.KCF.exists_linearMap_thread_update`: the same map for a family of bands of `M'` with two
  marked bands, all the others being spectators.
-/

open scoped Manifold ContDiff
open Set Polynomial Function

noncomputable section

namespace Skein

section ThreadSum

variable {R : Type*} [CommSemiring R] {N : Type*} [AddCommMonoid N] [Module R N]

/-- The sum `threadSum` over two families of components put together is the iterated sum over
the first family and the second. -/
theorem threadSum_append {m n : ℕ} (P : Fin m → R[X]) (Q : Fin n → R[X])
    (G : (Fin m → ℕ) → (Fin n → ℕ) → N) :
    threadSum (Fin.append P Q)
        (fun k => G (fun i => k (Fin.castAdd n i)) fun j => k (Fin.natAdd m j)) =
      threadSum P fun k₁ => threadSum Q fun k₂ => G k₁ k₂ := by
  unfold threadSum
  simp only [Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun k _ => (fun i => k (Fin.castAdd n i), fun j => k (Fin.natAdd m j)))
    (fun kk _ => Fin.append kk.1 kk.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Fintype.mem_piFinset] at hk
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simpa using hk (Fin.castAdd n i)
    · simpa using hk (Fin.natAdd m j)
  · rintro ⟨k₁, k₂⟩ hk
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hk
    rw [Fintype.mem_piFinset]
    intro i
    induction i using Fin.addCases with
    | left i => simpa using hk.1 i
    | right j => simpa using hk.2 j
  · intro k _
    funext i
    induction i using Fin.addCases with
    | left i => simp
    | right j => simp
  · rintro ⟨k₁, k₂⟩ _
    simp
  · intro k _
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]

end ThreadSum

namespace KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-! ### Changing the bands without changing the threading -/

/-- The derivative in the direction of the second variable of the function `(s, t) ↦ ρ * t`. -/
theorem fderiv_mul_snd (ρ : ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => ρ * p.2) q (0, 1) = ρ := by
  have h : HasFDerivAt (fun p : ℝ × ℝ => ρ * p.2) (ρ • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul ρ
  rw [h.fderiv]
  simp

/-- The bands of a family made thinner, the `i`-th one being replaced by its middle part of
relative width `ρ i ∈ (0, 1]`, form a family of bands. -/
theorem isBandFamily_comp_mul_snd {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i ≤ 1) :
    IsBandFamily I (fun i p => b i (p.1, ρ i * p.2)) :=
  hb.comp_fibre (ψ := fun i p => ρ i * p.2) (fun i => contDiff_const.mul contDiff_snd)
    (fun _ _ _ => rfl)
    (fun i s t ht => by
      rw [abs_mul, abs_of_pos (hρ i)]
      exact mul_le_one₀ (hρ' i) (abs_nonneg t) ht)
    (fun i s t _ => by
      rw [fderiv_mul_snd]
      exact hρ i)

variable [IsManifold I ∞ M] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- Threading depends on the maps `b i` only through their values on the strip `|t| ≤ 1`. -/
theorem thread_congr_of_eqOn [T2Space M] {n : ℕ} {b b' : Fin n → ℝ × ℝ → M}
    (h : ∀ i s t, |t| ≤ 1 → b i (s, t) = b' i (s, t)) (P : Fin n → R[X]) :
    threadFamily o A P b = threadFamily o A P b' := by
  unfold threadFamily
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  unfold cable
  congr 1
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, t, ht, (h i s t (parallelStrip_subset _ ht)).symm⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, t, ht, h i s t (parallelStrip_subset _ ht)⟩

/-- **Thinner bands.**  Threading is unchanged when the bands are made thinner: the `i`-th band
is replaced by its middle part of relative width `ρ i ∈ (0, 1]`. -/
theorem thread_comp_mul_snd [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i ≤ 1) (P : Fin n → R[X]) :
    threadFamily o A P (fun i p => b i (p.1, ρ i * p.2)) = threadFamily o A P b :=
  thread_comp_fibre o A hb (ψ := fun i p => ρ i * p.2)
    (fun i => contDiff_const.mul contDiff_snd) (fun _ _ _ => rfl)
    (fun i s t ht => by
      rw [abs_mul, abs_of_pos (hρ i)]
      exact mul_le_one₀ (hρ' i) (abs_nonneg t) ht)
    (fun i s t _ => by
      rw [fderiv_mul_snd]
      exact hρ i) P

/-- **Renumbering.**  Threading is invariant under a renumbering of the bands together with
their polynomials. -/
theorem thread_comp_equiv [T2Space M] {n n' : ℕ} (e : Fin n ≃ Fin n') (P : Fin n' → R[X])
    (b : Fin n' → ℝ × ℝ → M) :
    threadFamily o A (fun i => P (e i)) (fun i => b (e i)) = threadFamily o A P b := by
  rw [thread_eq_threadSum, thread_eq_threadSum, threadSum_comp_equiv e P]
  congr 1
  funext k
  congr 1
  unfold cable
  congr 1
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨e i, s, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨e.symm i, s, t, by simpa using ht, by simp⟩

/-! ### The linear map of the spectators -/

/-- The image under `j` of a parallel cable of bands of `M`, together with a parallel cable of
bands of `M'` outside the range of `j`, is the parallel cable of the two families put
together. -/
theorem unionRight_mk_cable [T2Space M] [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j)
    (ho : o.Preserves o' j) {m : ℕ} {c : Fin m → ℝ × ℝ → M'} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) {k : ℕ} {a : Fin k → ℝ × ℝ → M}
    (ha : IsBandFamily I a) (κ : Fin k → ℕ) (μ : Fin m → ℕ) :
    SkeinModule.unionRight o o' R A j (cable I' c μ) (SkeinModule.mk o R A (cable I a κ)) =
      SkeinModule.mk o' R A
        (cable I' (Fin.append (fun i p => j (a i p)) c) (Fin.append κ μ)) := by
  have hB := (ha.comp_append hj hinj ho hc hdisj).1
  refine SkeinModule.unionRight_mk_of_coe_eq hj hinj ho
    (hdisj.mono_right (coe_cable_subset c μ)) ?_
  rw [coe_cable hB, coe_cable ha, coe_cable hc]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left] at ht ⊢
      exact Or.inl ⟨a i (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
    | right i =>
      rw [Fin.append_right] at ht ⊢
      exact Or.inr ⟨i, s, t, ht, rfl⟩
  · rintro (⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩ | ⟨i, s, t, ht, rfl⟩)
    · exact ⟨Fin.castAdd m i, s, t, by rwa [Fin.append_left], by rw [Fin.append_left]⟩
    · exact ⟨Fin.natAdd k i, s, t, by rwa [Fin.append_right], by rw [Fin.append_right]⟩

/-- **Threading with spectators.**  Let `j : M → M'` be a smooth injective orientation-preserving
map and `c` a family of bands of `M'` which does not meet the range of `j`, with a polynomial
`T i` for each of its bands.  There is a linear map of skein modules which sends the threading
of polynomials along any family of bands `a` of `M` to the threading along the images of the
bands of `a` together with the bands of `c`, the latter threaded by the `T i`. -/
theorem exists_linearMap_thread_append [T2Space M] [T2Space M'] {j : M → M'}
    (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Preserves o' j) {m : ℕ} {c : Fin m → ℝ × ℝ → M'}
    (hc : IsBandFamily I' c) (hdisj : Disjoint (range j) (bandSet c)) (T : Fin m → R[X]) :
    ∃ Λ : SkeinModule o R A →ₗ[R] SkeinModule o' R A,
      ∀ (k : ℕ) (a : Fin k → ℝ × ℝ → M) (P : Fin k → R[X]), IsBandFamily I a →
        Λ (threadFamily o A P a) =
          threadFamily o' A (Fin.append P T) (Fin.append (fun i p => j (a i p)) c) := by
  refine ⟨threadSum T fun μ => SkeinModule.unionRight o o' R A j (cable I' c μ),
    fun k a P ha => ?_⟩
  rw [thread_eq_threadSum, thread_eq_threadSum, map_threadSum]
  have key : ∀ κ : Fin k → ℕ,
      (threadSum T fun μ => SkeinModule.unionRight o o' R A j (cable I' c μ))
          (SkeinModule.mk o R A (cable I a κ)) =
        threadSum T fun μ => SkeinModule.mk o' R A
          (cable I' (Fin.append (fun i p => j (a i p)) c) (Fin.append κ μ)) := fun κ => by
    have h := map_threadSum (LinearMap.applyₗ (R := R) (SkeinModule.mk o R A (cable I a κ)) :
      (SkeinModule o R A →ₗ[R] SkeinModule o' R A) →ₗ[R] SkeinModule o' R A) T
      fun μ => SkeinModule.unionRight o o' R A j (cable I' c μ)
    simp only [LinearMap.applyₗ_apply_apply] at h
    rw [h]
    congr 1
    funext μ
    exact unionRight_mk_cable hj hinj ho hc hdisj ha κ μ
  simp only [key]
  rw [← threadSum_append P T fun κ μ => SkeinModule.mk o' R A
    (cable I' (Fin.append (fun i p => j (a i p)) c) (Fin.append κ μ))]
  congr 1
  funext K
  congr 2
  funext i
  induction i using Fin.addCases with
  | left i => simp
  | right i => simp

/-! ### Two marked bands -/

omit [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- Two distinct indices of `Fin n` are the first two of a numbering of `Fin n` by
`Fin (2 + m)`. -/
theorem exists_equiv_castAdd_zero_one {n : ℕ} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    ∃ (m : ℕ) (e : Fin (2 + m) ≃ Fin n),
      e (Fin.castAdd m 0) = i₁ ∧ e (Fin.castAdd m 1) = i₂ := by
  classical
  have hf : Injective ![i₁, i₂] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  let e₁ : Fin 2 ≃ ↥(range ![i₁, i₂]) := Equiv.ofInjective _ hf
  let e₂ : Fin (Fintype.card ↥(range ![i₁, i₂])ᶜ) ≃ ↥(range ![i₁, i₂])ᶜ :=
    (Fintype.equivFin _).symm
  refine ⟨Fintype.card ↥(range ![i₁, i₂])ᶜ,
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl _)), ?_, ?_⟩
  · simp [e₁]
  · simp [e₁]

variable [T2Space M']

/-- **Threading with spectators, two marked bands.**  Let `j : M → M'` be a smooth injective
orientation-preserving map, `b` a family of bands of `M'` with two marked bands `i₁ ≠ i₂`, all
the others (the spectators) outside the range of `j`, and `T i` a polynomial for each band.
There is one linear map `Λ` of skein modules with the two following properties.

* For two bands `a₁`, `a₂` of `M` and two polynomials `P`, `Q`, it sends the threading of `P`,
  `Q` along `a₁`, `a₂` to the threading along the family `b` with the two marked bands replaced
  by the images of `a₁`, `a₂` and threaded by `P`, `Q`, the spectators being threaded by the
  `T i`.
* When the spectators are all threaded by the same polynomial `p`, it sends the threading of
  `p` along any family of bands `a` of `M` to the threading of `p` along any family of bands of
  `M'` which sweeps out the image of `a` and the spectators. -/
theorem exists_linearMap_thread_update [T2Space M] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Preserves o' j) {n : ℕ} {b : Fin n → ℝ × ℝ → M'}
    (hb : IsBandFamily I' b) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (hdisj : ∀ i, i ≠ i₁ → i ≠ i₂ → Disjoint (range j) (band b i)) (T : Fin n → R[X]) :
    ∃ Λ : SkeinModule o R A →ₗ[R] SkeinModule o' R A,
      (∀ (a₁ a₂ : ℝ × ℝ → M) (P Q : R[X]), IsBandFamily I ![a₁, a₂] →
        Λ (threadFamily o A ![P, Q] ![a₁, a₂]) =
          threadFamily o' A (update (update T i₁ P) i₂ Q)
            (update (update b i₁ fun p => j (a₁ p)) i₂ fun p => j (a₂ p))) ∧
      ∀ p : R[X], (∀ i, i ≠ i₁ → i ≠ i₂ → T i = p) →
        ∀ (k : ℕ) (a : Fin k → ℝ × ℝ → M), IsBandFamily I a →
          ∀ (n' : ℕ) (b₀ : Fin n' → ℝ × ℝ → M'), IsBandFamily I' b₀ →
            bandSet b₀ = j '' bandSet a ∪ ⋃ i ∈ {i | i ≠ i₁ ∧ i ≠ i₂}, band b i →
            Λ (threadFamily o A (fun _ => p) a) = threadFamily o' A (fun _ => p) b₀ := by
  obtain ⟨m, e, he₁, he₂⟩ := exists_equiv_castAdd_zero_one hne
  have hspec : ∀ l : Fin m, e (Fin.natAdd 2 l) ≠ i₁ ∧ e (Fin.natAdd 2 l) ≠ i₂ := fun l => by
    constructor
    · rw [← he₁]
      intro h
      have := congrArg Fin.val (e.injective h)
      simp at this
    · rw [← he₂]
      intro h
      have := congrArg Fin.val (e.injective h)
      simp at this
      omega
  have hσ : Injective fun l : Fin m => e (Fin.natAdd 2 l) := fun l l' h =>
    Fin.natAdd_injective _ _ (e.injective h)
  have hc : IsBandFamily I' fun l : Fin m => b (e (Fin.natAdd 2 l)) := hb.reindex hσ
  have hcset : bandSet (fun l : Fin m => b (e (Fin.natAdd 2 l))) =
      ⋃ i ∈ {i | i ≠ i₁ ∧ i ≠ i₂}, band b i := by
    rw [bandSet_eq_iUnion]
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨l, hl⟩
      exact ⟨e (Fin.natAdd 2 l), hspec l, hl⟩
    · rintro ⟨i, ⟨hi₁, hi₂⟩, hx⟩
      obtain ⟨y, rfl⟩ := e.surjective i
      induction y using Fin.addCases with
      | left y =>
        fin_cases y
        · exact absurd he₁ hi₁
        · exact absurd he₂ hi₂
      | right l => exact ⟨l, hx⟩
  have hdisj' : Disjoint (range j) (bandSet fun l : Fin m => b (e (Fin.natAdd 2 l))) := by
    rw [bandSet_eq_iUnion, disjoint_iUnion_right]
    exact fun l => hdisj _ (hspec l).1 (hspec l).2
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_thread_append (R := R) (A := A) hj hinj ho hc hdisj'
    fun l => T (e (Fin.natAdd 2 l))
  refine ⟨Λ, fun a₁ a₂ P Q ha => ?_, fun p hp k a ha n' b₀ hb₀ hset => ?_⟩
  · rw [hΛ 2 ![a₁, a₂] ![P, Q] ha,
      ← thread_comp_equiv e (update (update T i₁ P) i₂ Q)
        (update (update b i₁ fun p => j (a₁ p)) i₂ fun p => j (a₂ p))]
    congr 1
    · funext i
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        fin_cases i
        · show P = update (update T i₁ P) i₂ Q (e (Fin.castAdd m 0))
          rw [he₁, update_of_ne hne, update_self]
        · show Q = update (update T i₁ P) i₂ Q (e (Fin.castAdd m 1))
          rw [he₂, update_self]
      | right l =>
        rw [Fin.append_right, update_of_ne (hspec l).2, update_of_ne (hspec l).1]
    · funext i
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        fin_cases i
        · show (fun p => j (a₁ p)) =
            update (update b i₁ fun p => j (a₁ p)) i₂ (fun p => j (a₂ p)) (e (Fin.castAdd m 0))
          rw [he₁, update_of_ne hne, update_self]
        · show (fun p => j (a₂ p)) =
            update (update b i₁ fun p => j (a₁ p)) i₂ (fun p => j (a₂ p)) (e (Fin.castAdd m 1))
          rw [he₂, update_self]
      | right l =>
        rw [Fin.append_right, update_of_ne (hspec l).2, update_of_ne (hspec l).1]
  · obtain ⟨hB, hBset⟩ := ha.comp_append hj hinj ho hc hdisj'
    rw [hΛ k a (fun _ => p) ha]
    have hP : Fin.append (fun _ : Fin k => p) (fun l : Fin m => T (e (Fin.natAdd 2 l))) =
        fun _ => p := by
      funext i
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]
      | right l => rw [Fin.append_right, hp _ (hspec l).1 (hspec l).2]
    rw [hP]
    exact thread_const_eq_of_bandSet_eq o' A hb₀ hB (by rw [hset, hBset, hcset]) p

end KCF

end Skein
