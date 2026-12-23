import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily.Rank
import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily.Word
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Banded operators at a singular parameter

The coefficients of banded operators may have limits at a parameter `a` where their common
denominators vanish. If the letters of a word tend in this sense to maps near a cube, then the
binomials in the word have blocks of rank at least the rank of the polynomial in the product of
these maps on the vectors of the cube.

## Main definitions

* `Canon.BandedFamily.ActsInLimit`: the coefficients tend to those of a map;
* `Canon.BandedFamily.latticeMap`: a banded operator on the functions on the lattice.

## Main results

* `Canon.BandedFamily.finrank_span_le_rank_block`
-/

noncomputable section

open MvPolynomial Finset Filter Topology

namespace Canon.BandedFamily

variable {ι κ : Type*} [Fintype κ] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The map `f` sends the vectors of the point `σ` where the limits at `a` of the coefficients of
the banded operator do, the denominator not vanishing near `a`. -/
def ActsInLimit (T : BandedFamily ι κ) (a : ℂ) (e : (ι → ℤ) → κ → W) (f : W →ₗ[ℂ] W)
    (σ : ι → ℤ) : Prop :=
  (∀ᶠ A in 𝓝[≠] a, aeval (point A σ) T.den ≠ 0) ∧ ∃ c : (ι → ℤ) → κ → κ → ℂ,
    (∀ s ∈ T.shifts, ∀ l l', Tendsto (fun A => T.coeff A σ s l l') (𝓝[≠] a) (𝓝 (c s l l'))) ∧
      ∀ l, f (e σ l) = ∑ s ∈ T.shifts, ∑ l', c s l l' • e (σ + s) l'

/-- The banded operator at a parameter on the functions on the lattice. -/
def latticeMap (T : BandedFamily ι κ) (A : ℂ) : Module.End ℂ ((ι → ℤ) → κ → ℂ) where
  toFun x τ l' := ∑ s ∈ T.shifts, ∑ l, T.coeff A (τ - s) s l l' * x (τ - s) l
  map_add' x y := funext fun τ => funext fun l' => by simp [mul_add, sum_add_distrib]
  map_smul' c x := funext fun τ => funext fun l' => by simp [mul_sum, mul_left_comm]

variable [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- The function that is one at one point and index. -/
def latticeVec (σ : ι → ℤ) (l : κ) : (ι → ℤ) → κ → ℂ := Pi.single σ (Pi.single l 1)

omit [Fintype κ] [DecidableEq ι] in
theorem latticeVec_apply (σ τ : ι → ℤ) (l l' : κ) :
    latticeVec σ l τ l' = if τ = σ ∧ l' = l then 1 else 0 := by
  by_cases h : τ = σ <;> by_cases h' : l' = l <;> simp [latticeVec, h, h']

omit [DecidableEq ι] in
/-- A banded operator acts as itself on the functions on the lattice. -/
theorem actsAt_latticeMap (T : BandedFamily ι κ) (A : ℂ) (σ : ι → ℤ) :
    T.ActsAt latticeVec (T.latticeMap A) A σ := fun _ l => by
  funext τ l'
  simp only [latticeMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, latticeVec_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : τ = σ + s
  · subst h
    simp
  · have : τ - s ≠ σ := fun e => h (by rw [← e, sub_add_cancel])
    simp [h, this]

/-- The points within `k` of a point. -/
def nearPoints (σ : ι → ℤ) (k : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Icc (σ i - k) (σ i + k)

theorem mem_nearPoints {σ τ : ι → ℤ} {k : ℕ} :
    τ ∈ nearPoints σ k ↔ ∀ i, |τ i - σ i| ≤ k := by
  simp only [nearPoints, Fintype.mem_piFinset, mem_Icc, abs_le]
  exact forall_congr' fun i => by omega

theorem nearPoints_mono {σ : ι → ℤ} {k k' : ℕ} (h : k ≤ k') :
    nearPoints σ k ⊆ nearPoints σ k' := fun _ hτ =>
  mem_nearPoints.2 fun i => (mem_nearPoints.1 hτ i).trans (by exact_mod_cast h)

variable (a : ℂ) (e : (ι → ℤ) → κ → W)

/-- A family of functions near `σ` tends at `a` to one that stands for the vector `y`. -/
def IsLimitVector (σ : ι → ℤ) (k : ℕ) (x : ℂ → (ι → ℤ) → κ → ℂ) (y : W) : Prop :=
  (∀ A, ∀ τ ∉ nearPoints σ k, x A τ = 0) ∧ ∃ c : (ι → ℤ) → κ → ℂ,
    Tendsto x (𝓝[≠] a) (𝓝 c) ∧ y = ∑ τ ∈ nearPoints σ k, ∑ l, c τ l • e τ l

variable {a e} {σ : ι → ℤ} {k : ℕ} {x x' : ℂ → (ι → ℤ) → κ → ℂ} {y y' : W}

omit [DecidableEq κ] in
theorem IsLimitVector.mono (h : IsLimitVector a e σ k x y) {k' : ℕ} (hk : k ≤ k') :
    IsLimitVector a e σ k' x y := by
  obtain ⟨hx, c, hc, rfl⟩ := h
  refine ⟨fun A τ hτ => hx A τ fun h => hτ (nearPoints_mono hk h), c, hc,
    sum_subset (nearPoints_mono hk) fun τ _ hτ => ?_⟩
  have : c τ = 0 := tendsto_nhds_unique ((continuous_apply τ).tendsto c |>.comp hc)
    (tendsto_const_nhds.congr fun A => (hx A τ hτ).symm)
  simp [this]

theorem isLimitVector_latticeVec (σ : ι → ℤ) (l : κ) :
    IsLimitVector a e σ 0 (fun _ => latticeVec σ l) (e σ l) := by
  refine ⟨fun _ τ hτ => ?_, latticeVec σ l, tendsto_const_nhds, ?_⟩
  · have : τ ≠ σ := fun h => hτ (mem_nearPoints.2 (by simp [h]))
    simp [latticeVec, this]
  · rw [sum_eq_single σ (fun τ _ h => by simp [latticeVec, h])
      (fun h => absurd (mem_nearPoints.2 (by simp)) h)]
    simp [latticeVec_apply, ite_smul]

omit [DecidableEq κ] in
theorem IsLimitVector.sub (h : IsLimitVector a e σ k x y) (h' : IsLimitVector a e σ k x' y') :
    IsLimitVector a e σ k (fun A => x A - x' A) (y - y') := by
  obtain ⟨hx, c, hc, rfl⟩ := h
  obtain ⟨hx', c', hc', rfl⟩ := h'
  refine ⟨fun A τ hτ => by simp [hx A τ hτ, hx' A τ hτ], c - c', hc.sub hc', ?_⟩
  simp [sub_smul, sum_sub_distrib]

omit [DecidableEq κ] in
theorem IsLimitVector.smul (h : IsLimitVector a e σ k x y) {r : ℂ → ℂ} (hr : ContinuousAt r a) :
    IsLimitVector a e σ k (fun A => r A • x A) (r a • y) := by
  obtain ⟨hx, c, hc, rfl⟩ := h
  exact ⟨fun A τ hτ => by simp [hx A τ hτ], r a • c,
    (hr.tendsto.mono_left nhdsWithin_le_nhds).smul hc, by simp [smul_sum, smul_smul]⟩

omit [DecidableEq κ] in
/-- A banded operator that tends to `f` near the point takes limits to limits. -/
theorem IsLimitVector.step {T : BandedFamily ι κ} {f : W →ₗ[ℂ] W}
    (h : IsLimitVector a e σ k x y) (hT : ∀ τ ∈ nearPoints σ k, T.ActsInLimit a e f τ) :
    IsLimitVector a e σ (k + T.radius) (fun A => T.latticeMap A (x A)) (f y) := by
  classical
  obtain ⟨hx, c, hc, rfl⟩ := h
  choose d hd hfd using fun τ hτ => (hT τ hτ).2
  let d' : (ι → ℤ) → (ι → ℤ) → κ → κ → ℂ := fun τ s l l' =>
    if h : τ ∈ nearPoints σ k then d τ h s l l' else 0
  have hmem : ∀ s ∈ T.shifts, ∀ τ ∈ nearPoints σ k, τ + s ∈ nearPoints σ (k + T.radius) :=
    fun s hs τ hτ => mem_nearPoints.2 fun i => by
      calc |(τ + s) i - σ i| = |(τ i - σ i) + s i| := by simp [add_sub_right_comm]
        _ ≤ |τ i - σ i| + |s i| := abs_add_le _ _
        _ ≤ _ := by
          push_cast
          exact add_le_add (mem_nearPoints.1 hτ i) (abs_le_radius T hs i)
  have hc0 : ∀ τ ∉ nearPoints σ k, c τ = 0 := fun τ hτ => tendsto_nhds_unique
    ((continuous_apply τ).tendsto c |>.comp hc) (tendsto_const_nhds.congr fun A => (hx A τ hτ).symm)
  refine ⟨fun A τ hτ => funext fun l' => ?_,
    fun τ l' => ∑ s ∈ T.shifts, ∑ l, d' (τ - s) s l l' * c (τ - s) l, ?_, ?_⟩
  · simp only [latticeMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    refine sum_eq_zero fun s hs => sum_eq_zero fun l _ => ?_
    rw [hx A (τ - s) fun h => hτ (by simpa using hmem s hs _ h), Pi.zero_apply, mul_zero]
  · refine tendsto_pi_nhds.2 fun τ => tendsto_pi_nhds.2 fun l' => ?_
    refine tendsto_finsetSum _ fun s hs => tendsto_finsetSum _ fun l _ => ?_
    by_cases hτ : τ - s ∈ nearPoints σ k
    · simp only [d', dif_pos hτ]
      exact (hd _ hτ s hs l l').mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hc (τ - s)) l)
    · simpa [hc0 _ hτ] using tendsto_const_nhds.congr fun A => by simp [hx A _ hτ]
  · calc f (∑ τ ∈ nearPoints σ k, ∑ l, c τ l • e τ l)
        = ∑ τ ∈ nearPoints σ k, ∑ s ∈ T.shifts, ∑ l', (∑ l, d' τ s l l' * c τ l) •
            e (τ + s) l' := by
          simp only [map_sum, map_smul]
          refine Finset.sum_congr rfl fun τ hτ => ?_
          simp only [hfd τ hτ, smul_sum, smul_smul, sum_smul, d', dif_pos hτ]
          rw [sum_comm]
          exact Finset.sum_congr rfl fun s _ => by simp only [mul_comm (c τ _)]; exact sum_comm
      _ = ∑ s ∈ T.shifts, ∑ τ ∈ nearPoints σ (k + T.radius),
            ∑ l', (∑ l, d' (τ - s) s l l' * c (τ - s) l) • e τ l' := by
          rw [sum_comm]
          refine Finset.sum_congr rfl fun s hs => ?_
          refine Eq.trans ?_ (sum_subset (s₁ := (nearPoints σ k).image (· + s))
            (fun τ hτ => by
              obtain ⟨τ, h, rfl⟩ := mem_image.1 hτ
              exact hmem s hs τ h)
            fun τ _ hτ => sum_eq_zero fun l' _ => ?_)
          · rw [sum_image (by simp)]
            simp
          · rw [sum_eq_zero fun l _ => ?_, zero_smul]
            rw [hc0 (τ - s) fun h => hτ (mem_image.2 ⟨τ - s, h, sub_add_cancel τ s⟩),
              Pi.zero_apply, mul_zero]
      _ = _ := by
          rw [sum_comm]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [sum_comm]
          simp only [sum_smul]

omit [DecidableEq κ] in
/-- A word in banded operators takes limits to limits within its radius. -/
theorem IsLimitVector.word (h : IsLimitVector a e σ k x y)
    (w : List (BandedFamily ι κ × Module.End ℂ W))
    (hw : ∀ p ∈ w, ∀ τ ∈ nearPoints σ (k + wordRadius (w.map Prod.fst)),
      p.1.ActsInLimit a e p.2 τ) :
    IsLimitVector a e σ (k + wordRadius (w.map Prod.fst))
      (fun A => (w.map fun p => p.1.latticeMap A).prod (x A)) ((w.map Prod.snd).prod y) := by
  induction w with
  | nil => simpa [wordRadius] using h
  | cons p w ih =>
    have hle : k + wordRadius (w.map Prod.fst) ≤ k + wordRadius ((p :: w).map Prod.fst) := by
      simp [wordRadius]
    have h' := (ih fun q hq τ hτ =>
      hw q (List.mem_cons_of_mem _ hq) τ (nearPoints_mono hle hτ)).step
        fun τ hτ => hw p List.mem_cons_self τ (nearPoints_mono hle hτ)
    simpa [wordRadius, add_assoc, add_comm p.1.radius] using h'

omit [DecidableEq κ] in
/-- A power of a word takes limits to limits. -/
theorem IsLimitVector.pow (h : IsLimitVector a e σ k x y)
    (w : List (BandedFamily ι κ × Module.End ℂ W)) : ∀ N : ℕ,
    (∀ p ∈ w, ∀ τ ∈ nearPoints σ (k + N * wordRadius (w.map Prod.fst)),
      p.1.ActsInLimit a e p.2 τ) →
    IsLimitVector a e σ (k + N * wordRadius (w.map Prod.fst))
      (fun A => ((w.map fun p => p.1.latticeMap A).prod ^ N) (x A))
      (((w.map Prod.snd).prod ^ N) y)
  | 0, _ => by simpa using h
  | N + 1, hw => by
    have e' : k + (N + 1) * wordRadius (w.map Prod.fst) =
        k + N * wordRadius (w.map Prod.fst) + wordRadius (w.map Prod.fst) := by ring
    rw [e'] at hw ⊢
    have h' := ((h.pow w N) fun p hp τ hτ =>
      hw p hp τ (nearPoints_mono (Nat.le_add_right _ _) hτ)).word w hw
    simp only [pow_succ', Module.End.mul_apply]
    exact h'

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
/-- The polynomial of the binomials, the first one last. -/
theorem aeval_binomials_cons (U : Module.End ℂ W) (A : ℂ) (N : ℕ) (x : ℤ) (es : List ℤ) (v : W) :
    Polynomial.aeval U ((x :: es).map fun z : ℤ =>
        Polynomial.X ^ N - Polynomial.C (A ^ (z * (N : ℤ)))).prod v =
      (U ^ N) (Polynomial.aeval U
          (es.map fun z : ℤ => Polynomial.X ^ N - Polynomial.C (A ^ (z * (N : ℤ)))).prod v) -
        A ^ (x * (N : ℤ)) • Polynomial.aeval U
          (es.map fun z : ℤ => Polynomial.X ^ N - Polynomial.C (A ^ (z * (N : ℤ)))).prod v := by
  simp [Algebra.algebraMap_eq_smul_one]

omit [DecidableEq κ] in
/-- The binomials in a word take limits to limits. -/
theorem IsLimitVector.binomials (ha : a ≠ 0) (h : IsLimitVector a e σ k x y)
    (w : List (BandedFamily ι κ × Module.End ℂ W)) (N : ℕ) : ∀ es : List ℤ,
    (∀ p ∈ w, ∀ τ ∈ nearPoints σ (k + es.length * (N * wordRadius (w.map Prod.fst))),
      p.1.ActsInLimit a e p.2 τ) →
    IsLimitVector a e σ (k + es.length * (N * wordRadius (w.map Prod.fst)))
      (fun A => Polynomial.aeval (w.map fun p => p.1.latticeMap A).prod
        (es.map fun z : ℤ => Polynomial.X ^ N - Polynomial.C (A ^ (z * (N : ℤ)))).prod (x A))
      (Polynomial.aeval (w.map Prod.snd).prod
        (es.map fun z : ℤ => Polynomial.X ^ N - Polynomial.C (a ^ (z * (N : ℤ)))).prod y)
  | [], _ => by simpa using h
  | z :: es, hw => by
    have e' : k + (z :: es).length * (N * wordRadius (w.map Prod.fst)) =
        k + es.length * (N * wordRadius (w.map Prod.fst)) + N * wordRadius (w.map Prod.fst) := by
      simp only [List.length_cons]
      ring
    rw [e'] at hw ⊢
    have h' := h.binomials ha w N es fun p hp τ hτ =>
      hw p hp τ (nearPoints_mono (Nat.le_add_right _ _) hτ)
    simp only [aeval_binomials_cons]
    exact (h'.pow w N hw).sub
      ((h'.smul (continuousAt_zpow₀ a (z * (N : ℤ)) (.inl ha))).mono (Nat.le_add_right _ _))

/-- If the letters of a word tend at `a` to maps near a cube, the block of the binomials in the word
has at least the rank of their polynomial in the product of the maps on the vectors of the cube,
and its denominators do not vanish over rational functions. -/
theorem finrank_span_le_rank_block (ha : a ≠ 0) (w : List (BandedFamily ι κ × Module.End ℂ W))
    (N : ℕ) (es : List ℤ) (σ₀ : ι → ℤ) (L : ℕ)
    (h : ∀ p ∈ w, ∀ σ ∈ cube σ₀ L, ∀ τ : ι → ℤ,
      (∀ i, |τ i - σ i| ≤ ((es.length + 1) * (N + 1) * wordRadius (w.map Prod.fst) : ℕ)) →
        p.1.ActsInLimit a e p.2 τ) :
    (∀ σ ∈ cube σ₀ L, aeval (point (RatFunc.X : RatFunc ℂ) σ)
        (binomialFamily (wordFamily (w.map Prod.fst)) N es).den ≠ 0) ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range fun v : cube σ₀ L × κ =>
          Polynomial.aeval (w.map Prod.snd).prod (es.map fun z : ℤ =>
            Polynomial.X ^ N - Polynomial.C (a ^ (z * (N : ℤ)))).prod (e v.1 v.2))) ≤
        ((binomialFamily (wordFamily (w.map Prod.fst)) N es).block σ₀ L).rank := by
  classical
  set ρ := wordRadius (w.map Prod.fst)
  set R := (es.length + 1) * (N + 1) * ρ with hR
  set Q := binomialFamily (wordFamily (w.map Prod.fst)) N es
  set P : ℂ → Polynomial ℂ := fun A =>
    (es.map fun z : ℤ => Polynomial.X ^ N - Polynomial.C (A ^ (z * (N : ℤ)))).prod with hP
  set U : ℂ → Module.End ℂ ((ι → ℤ) → κ → ℂ) := fun A => (w.map fun p => p.1.latticeMap A).prod
  set V := fun v : cube σ₀ L × κ => Polynomial.aeval (w.map Prod.snd).prod (P a) (e v.1 v.2)
  have hreach : es.length * (N * ρ) ≤ R := by rw [hR]; ring_nf; omega
  have hreach' : (es.length + 1) * (N * (wordFamily (w.map Prod.fst)).radius) + ρ ≤ R := by
    have h1 : (es.length + 1) * (N * (wordFamily (w.map Prod.fst)).radius) ≤
        (es.length + 1) * (N * ρ) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (radius_wordFamily_le _))
    rw [hR]
    ring_nf at h1 ⊢
    omega
  -- the denominators near `a`
  have hden : ∀ᶠ A in 𝓝[≠] a, A ≠ 0 ∧ ∀ σ ∈ cube σ₀ L, aeval (point A σ) Q.den ≠ 0 := by
    have hall : ∀ᶠ A in 𝓝[≠] a, ∀ σ ∈ cube σ₀ L, ∀ τ ∈ nearPoints σ R, ∀ p ∈ w,
        aeval (point A τ) p.1.den ≠ 0 :=
      (Finset.eventually_all _).2 fun σ hσ => (Finset.eventually_all _).2 fun τ hτ =>
        (eventually_all_finite w.finite_toSet).2 fun p hp =>
          (h p hp σ hσ τ (mem_nearPoints.1 hτ)).1
    filter_upwards [hall, (continuousAt_id.eventually_ne ha).filter_mono nhdsWithin_le_nhds]
      with A hA hA0
    refine ⟨hA0, fun σ hσ => aeval_den_binomialFamily_ne_zero hA0 _ N es fun τ hτ =>
      aeval_den_wordFamily_ne_zero hA0 _ fun T hT υ hυ => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hT
    refine hA σ hσ υ (mem_nearPoints.2 fun i => ?_) p hp
    calc |υ i - σ i| ≤ |υ i - τ i| + |τ i - σ i| := abs_sub_le _ _ _
      _ ≤ (ρ : ℤ) + ((es.length + 1) * (N * (wordFamily (w.map Prod.fst)).radius) : ℕ) :=
          add_le_add (hυ i) (by exact_mod_cast hτ i)
      _ ≤ R := by exact_mod_cast (by omega)
  -- the limits of the columns
  have hlim : ∀ v : cube σ₀ L × κ, IsLimitVector a e (v.1 : ι → ℤ) (es.length * (N * ρ))
      (fun A => Polynomial.aeval (U A) (P A) (latticeVec (v.1 : ι → ℤ) v.2)) (V v) := fun v => by
    have := (isLimitVector_latticeVec (a := a) (e := e) (v.1 : ι → ℤ) v.2).binomials ha w N es
      fun p hp τ hτ => h p hp v.1 v.1.2 τ (mem_nearPoints.1
        (nearPoints_mono (by simpa using hreach) hτ))
    simpa using this
  choose hsupp c hc hV using hlim
  -- independent images have independent limits
  obtain ⟨κ', b, hb, hspan, hli⟩ := exists_linearIndependent' ℂ V
  have : Fintype κ' := Fintype.ofInjective b hb
  set S := (cube σ₀ L).biUnion fun σ => nearPoints σ (es.length * (N * ρ))
  let Φ : (S × κ → ℂ) →ₗ[ℂ] W := Fintype.linearCombination ℂ fun u : S × κ => e u.1 u.2
  have hsub : ∀ v : cube σ₀ L × κ, nearPoints (v.1 : ι → ℤ) (es.length * (N * ρ)) ⊆ S :=
    fun v => subset_biUnion_of_mem (fun σ => nearPoints σ (es.length * (N * ρ))) v.1.2
  let res : ((ι → ℤ) → κ → ℂ) →ₗ[ℂ] (S × κ → ℂ) :=
    LinearMap.pi fun u => LinearMap.proj u.2 ∘ₗ LinearMap.proj (u.1 : ι → ℤ)
  have hΦ : ∀ v, Φ (res (c v)) = V v := fun v => by
    rw [hV v, Fintype.linearCombination_apply, Fintype.sum_prod_type]
    simp only [res, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_coe_sort S fun τ => ∑ l, c v τ l • e τ l]
    refine (sum_subset (hsub v) fun τ _ hτ => ?_).symm
    have : c v τ = 0 := tendsto_nhds_unique ((continuous_apply τ).tendsto _ |>.comp (hc v))
      (tendsto_const_nhds.congr fun A => (hsupp v A τ hτ).symm)
    simp [this]
  have hcli : LinearIndependent ℂ fun i => res (c (b i)) :=
    LinearIndependent.of_comp Φ (by simpa [Function.comp_def, hΦ] using hli)
  have hev : ∀ᶠ A in 𝓝[≠] a, LinearIndependent ℂ fun i =>
      res (Polynomial.aeval (U A) (P A) (latticeVec ((b i).1 : ι → ℤ) (b i).2)) := by
    refine Tendsto.eventually (p := fun g : κ' → S × κ → ℂ => LinearIndependent ℂ g)
      (tendsto_pi_nhds.2 fun i => ?_) hcli.eventually
    exact tendsto_pi_nhds.2 fun u =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hc (b i)) (u.1 : ι → ℤ)) u.2
  obtain ⟨A, ⟨hA0, hdA⟩, hliA⟩ := (hden.and hev).exists
  have hX := Q.den_ne_zero_and_rank_translatedBlock_le_rank_block σ₀ L hA0 hdA
  refine ⟨hX.1, le_trans ?_ hX.2⟩
  have hact : ∀ σ ∈ cube σ₀ L,
      Q.ActsAt latticeVec (Polynomial.aeval (U A) (P A)) A ((0 : ι → ℤ) + σ) := fun σ _ => by
    refine ActsAt.binomialFamily hA0 N es fun τ _ => ?_
    have := ActsAt.wordFamily (e := latticeVec) hA0 (w.map fun p => (p.1, p.1.latticeMap A))
      (σ := τ) fun q hq υ _ => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
        exact actsAt_latticeMap _ _ _
    simpa [List.map_map, Function.comp_def] using this
  refine le_trans ?_ (Q.finrank_span_image_le_rank σ₀ L 0 hact (by simpa using hdA))
  rw [← hspan, finrank_span_eq_card hli,
    ← finrank_span_eq_card (LinearIndependent.of_comp res hliA)]
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun v : cube σ₀ L × κ =>
      Polynomial.aeval (U A) (P A) (latticeVec ((0 : ι → ℤ) + v.1) v.2))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_subset_range_iff_exists_comp.2
    ⟨b, funext fun i => by simp⟩))

end Canon.BandedFamily

end
