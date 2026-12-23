/-
The weight filtration of a nilpotent endomorphism: basic properties.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The weight filtration of a nilpotent endomorphism

For an endomorphism `c` of a vector space `V` the term `W_y` of the weight filtration is the sum
over `j` of the images under `c ^ j` of the kernels of `c ^ (2j - y + 1)`.  On a Jordan string of
length `l + 1` its members are the vectors of weight at least `y`, the weights being
`-l, -l + 2, …, l` along the string, so `c` raises weights by two.

Everything is proved from the formula, without strings:

* `W` is antitone, exhaustive and separated for nilpotent `c`, and is kept by every linear map
  that intertwines two endomorphisms;
* `c ^ y` maps `W_{-y}` onto `W_y`, and induces an injection of the graded pieces;
* if `c` is self-adjoint for a nondegenerate form, `W_y` is the orthogonal of `W_{1-y}`;
* passing to `V / ker c` shifts the filtration by one;
* `W` is graded when `c` is homogeneous.
-/

namespace HodgeRiemann

open LinearMap (ker range)

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  {c : Module.End K V} {c' : Module.End K V'} {y y' : ℤ} {j k : ℕ} {x z : V}

/-- The weight filtration of an endomorphism, as a decreasing filtration. -/
def weightFiltration (c : Module.End K V) (y : ℤ) : Submodule K V :=
  ⨆ j : ℕ, (ker (c ^ (2 * (j : ℤ) - y + 1).toNat)).map (c ^ j)

theorem pow_apply_eq_zero_of_le (hjk : j ≤ k) (hx : (c ^ j) x = 0) : (c ^ k) x = 0 := by
  rw [← Nat.sub_add_cancel hjk, pow_add, Module.End.mul_apply, hx, map_zero]

theorem pow_apply_mem_weightFiltration (hk : (k : ℤ) ≤ 2 * j - y + 1) (hx : (c ^ k) x = 0) :
    (c ^ j) x ∈ weightFiltration c y := by
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem ?_)
  exact LinearMap.mem_ker.2 (pow_apply_eq_zero_of_le (by omega) hx)

theorem weightFiltration_le_iff {p : Submodule K V} :
    weightFiltration c y ≤ p ↔
      ∀ (j : ℕ) (x : V), (c ^ (2 * (j : ℤ) - y + 1).toNat) x = 0 → (c ^ j) x ∈ p := by
  rw [weightFiltration, iSup_le_iff]
  exact forall_congr' fun j => Submodule.map_le_iff_le_comap

theorem weightFiltration_antitone (c : Module.End K V) : Antitone (weightFiltration c) :=
  fun _ _ h => weightFiltration_le_iff.2 fun j x hx => by
    rcases Int.le_total (2 * (j : ℤ) - _ + 1) 0 with h0 | h0
    · rw [Int.toNat_eq_zero.2 h0, pow_zero, Module.End.one_apply] at hx
      simp [hx]
    · exact pow_apply_mem_weightFiltration (k := _) (by omega) hx

theorem weightFiltration_eq_top {N : ℕ} (hc : c ^ N = 0) (hy : y ≤ 1 - N) :
    weightFiltration c y = ⊤ :=
  eq_top_iff.2 fun x _ => by
    simpa using pow_apply_mem_weightFiltration (c := c) (j := 0) (k := N) (x := x) (y := y)
      (by omega) (by simp [hc])

theorem weightFiltration_eq_bot {N : ℕ} (hc : c ^ N = 0) (hy : (N : ℤ) ≤ y) :
    weightFiltration c y = ⊥ := by
  refine eq_bot_iff.2 (weightFiltration_le_iff.2 fun j x hx => ?_)
  rw [Submodule.mem_bot]
  by_cases hj : N ≤ j
  · rw [← Nat.sub_add_cancel hj, pow_add, hc, mul_zero, LinearMap.zero_apply]
  · exact pow_apply_eq_zero_of_le (by omega) hx

/-- Intertwining maps respect the weight filtrations. -/
theorem map_mem_weightFiltration (f : V →ₗ[K] V') (hf : ∀ v, f (c v) = c' (f v))
    (hx : x ∈ weightFiltration c y) : f x ∈ weightFiltration c' y := by
  have hfp : ∀ (n : ℕ) (v : V), f ((c ^ n) v) = (c' ^ n) (f v) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro v; simp [pow_succ', hf, ih]
  refine (weightFiltration_le_iff (p := (weightFiltration c' y).comap f)).2 (fun j v hv => ?_) hx
  rw [Submodule.mem_comap, hfp]
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem ?_)
  rw [LinearMap.mem_ker, ← hfp, hv, map_zero]

/-- An endomorphism commuting with `c` keeps the weight filtration of `c`. -/
theorem map_mem_weightFiltration_of_commute {L : Module.End K V} (hL : Commute L c)
    (hx : x ∈ weightFiltration c y) : L x ∈ weightFiltration c y :=
  map_mem_weightFiltration L (fun v => DFunLike.congr_fun hL.eq v) hx

theorem pow_mem_weightFiltration_add (n : ℕ) (hx : x ∈ weightFiltration c y) :
    (c ^ n) x ∈ weightFiltration c (y + 2 * n) := by
  refine (weightFiltration_le_iff (p := (weightFiltration c (y + 2 * n)).comap (c ^ n))).2
    (fun j v hv => ?_) hx
  rw [Submodule.mem_comap, ← Module.End.mul_apply, ← pow_add]
  rcases Int.le_total (2 * (j : ℤ) - y + 1) 0 with h0 | h0
  · rw [Int.toNat_eq_zero.2 h0, pow_zero, Module.End.one_apply] at hv
    simp [hv]
  · exact pow_apply_mem_weightFiltration (by omega) hv

theorem apply_mem_weightFiltration_add_two (hx : x ∈ weightFiltration c y) :
    c x ∈ weightFiltration c (y + 2) := by
  simpa using pow_mem_weightFiltration_add 1 hx

/-- `c ^ y` maps `W_{-y}` onto `W_y`. -/
theorem exists_pow_apply_eq {m : ℕ} (hx : x ∈ weightFiltration c m) :
    ∃ u ∈ weightFiltration c (-(m : ℤ)), (c ^ m) u = x := by
  refine Submodule.mem_map.1 ((weightFiltration_le_iff
    (p := (weightFiltration c (-(m : ℤ))).map (c ^ m))).2 (fun j v hv => ?_) hx)
  by_cases hj : m ≤ j
  · refine Submodule.mem_map.2
      ⟨(c ^ (j - m)) v, pow_apply_mem_weightFiltration (by omega) hv, ?_⟩
    rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' hj]
  · rw [pow_apply_eq_zero_of_le (by omega) hv]
    exact zero_mem _

theorem mem_weightFiltration_of_pow_apply_eq_zero (hx : (c ^ k) x = 0) (hy : y ≤ 1 - k) :
    x ∈ weightFiltration c y := by
  simpa using pow_apply_mem_weightFiltration (c := c) (j := 0) (k := k) (x := x) (y := y)
    (by omega) hx

theorem mem_weightFiltration_zero_of_apply_eq_zero (hx : c x = 0) :
    x ∈ weightFiltration c 0 :=
  mem_weightFiltration_of_pow_apply_eq_zero (k := 1) (by simpa using hx) (by simp)

/-- A vector killed by `c` of weight at least `m` is a value of `c ^ m`, and of `c` if `0 < m`. -/
theorem exists_apply_eq_of_mem_weightFiltration {m : ℕ} (hm : 0 < m)
    (hx : x ∈ weightFiltration c m) : ∃ u, c u = x := by
  obtain ⟨u, -, hu⟩ := exists_pow_apply_eq hx
  exact ⟨(c ^ (m - 1)) u, by rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hm, hu]⟩

/-- `c ^ y` is injective from `W_{-y} / W_{1-y}` to `W_y / W_{y+1}`. -/
theorem mem_weightFiltration_of_pow_mem {m : ℕ}
    (h : (c ^ m) x ∈ weightFiltration c (m + 1)) : x ∈ weightFiltration c (1 - m) := by
  obtain ⟨u, hu, hcu⟩ := exists_pow_apply_eq (m := m + 1) (by exact_mod_cast h)
  have h1 : c u ∈ weightFiltration c (1 - m) :=
    weightFiltration_antitone c (by push_cast; omega) (apply_mem_weightFiltration_add_two hu)
  have h2 : (c ^ m) (x - c u) = 0 := by
    rw [map_sub, ← Module.End.mul_apply, ← pow_succ, hcu, sub_self]
  simpa using add_mem (mem_weightFiltration_of_pow_apply_eq_zero h2 le_rfl) h1

theorem mem_weightFiltration_of_pow_mem_iff {m : ℕ} :
    (c ^ m) x ∈ weightFiltration c (m + 1) ↔ x ∈ weightFiltration c (1 - m) :=
  ⟨mem_weightFiltration_of_pow_mem, fun h =>
    weightFiltration_antitone c (by omega) (pow_mem_weightFiltration_add m h)⟩

/-- A quotient by the kernel of `c` shifts the weights by one. -/
theorem weightFiltration_map_of_ker_eq (f : V →ₗ[K] V') (hf : ∀ v, f (c v) = c' (f v))
    (hsurj : Function.Surjective f) (hker : ker f = ker c) :
    weightFiltration c' (y + 1) = (weightFiltration c y).map f := by
  have hfp : ∀ (n : ℕ) (v : V), f ((c ^ n) v) = (c' ^ n) (f v) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro v; simp [pow_succ', hf, ih]
  have hkey : ∀ (n : ℕ) (v : V), (c' ^ n) (f v) = 0 ↔ (c ^ (n + 1)) v = 0 := fun n v => by
    rw [← hfp, ← LinearMap.mem_ker, hker, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ']
  refine le_antisymm (weightFiltration_le_iff.2 fun j w hw => ?_) ?_
  · obtain ⟨v, rfl⟩ := hsurj w
    rcases Int.le_total (2 * (j : ℤ) - (y + 1) + 1) 0 with h0 | h0
    · rw [Int.toNat_eq_zero.2 h0, pow_zero, Module.End.one_apply] at hw
      simp [hw]
    · rw [← hfp]
      refine Submodule.mem_map_of_mem (pow_apply_mem_weightFiltration ?_ ((hkey _ v).1 hw))
      omega
  · rw [Submodule.map_le_iff_le_comap, weightFiltration_le_iff]
    intro j v hv
    rw [Submodule.mem_comap, hfp]
    rcases Int.le_total (2 * (j : ℤ) - y + 1) 0 with h0 | h0
    · rw [Int.toNat_eq_zero.2 h0, pow_zero, Module.End.one_apply] at hv
      simp [hv]
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 * (j : ℤ) - y + 1).toNat = n ∧ n = n := ⟨_, rfl, rfl⟩
      rw [hn.1] at hv
      rcases n with _ | n
      · simp only [pow_zero, Module.End.one_apply] at hv
        simp [hv]
      · exact pow_apply_mem_weightFiltration (by omega) ((hkey n v).2 hv)

section Form

variable (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ u v, B (c u) v = B u (c v))

include hB

theorem pow_apply_left (n : ℕ) (u v : V) : B ((c ^ n) u) v = B u ((c ^ n) v) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    nth_rw 1 [pow_succ']
    rw [Module.End.mul_apply, hB, ih, ← Module.End.mul_apply, ← pow_succ]

/-- For a form with self-adjoint `c`, weights that add up to something positive are orthogonal. -/
theorem weightFiltration_orthogonal (h : 0 < y + y') (hx : x ∈ weightFiltration c y)
    (hz : z ∈ weightFiltration c y') : B x z = 0 := by
  refine (weightFiltration_le_iff (p := ker (B.flip z))).2 (fun j u hu => ?_) hx
  rw [LinearMap.mem_ker, LinearMap.flip_apply]
  refine (weightFiltration_le_iff (p := ker (B ((c ^ j) u)))).2 (fun i v hv => ?_) hz
  rw [LinearMap.mem_ker]
  by_cases hij : (2 * (j : ℤ) - y + 1).toNat ≤ i + j
  · rw [← pow_apply_left B hB, ← Module.End.mul_apply, ← pow_add,
      pow_apply_eq_zero_of_le hij hu, map_zero, LinearMap.zero_apply]
  · rw [pow_apply_left B hB, ← Module.End.mul_apply, ← pow_add,
      pow_apply_eq_zero_of_le (by omega) hv, map_zero]

end Form

section Dimension

variable [FiniteDimensional K V]

open Module (finrank)

/-- The pieces of weights `-m` and `m` have the same dimension. -/
theorem finrank_weightFiltration_symm (c : Module.End K V) (m : ℕ) :
    finrank K (weightFiltration c (-(m : ℤ))) + finrank K (weightFiltration c (m + 1)) =
      finrank K (weightFiltration c (1 - m)) + finrank K (weightFiltration c m) := by
  set A := weightFiltration c (-(m : ℤ))
  set T := weightFiltration c (m + 1)
  have hg := LinearMap.finrank_range_add_finrank_ker ((T.mkQ ∘ₗ (c ^ m)).domRestrict A)
  have hp := LinearMap.finrank_range_add_finrank_ker (T.mkQ.domRestrict (weightFiltration c m))
  have hker : ker ((T.mkQ ∘ₗ (c ^ m)).domRestrict A) =
      (weightFiltration c (1 - m)).comap A.subtype := by
    ext ⟨u, hu⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, T]
    exact mem_weightFiltration_of_pow_mem_iff
  have hker' : ker (T.mkQ.domRestrict (weightFiltration c m)) =
      T.comap (weightFiltration c m).subtype := by
    ext ⟨u, hu⟩
    simp [LinearMap.domRestrict_apply]
  have hrange : range ((T.mkQ ∘ₗ (c ^ m)).domRestrict A) =
      range (T.mkQ.domRestrict (weightFiltration c m)) := by
    apply le_antisymm
    · rintro _ ⟨⟨u, hu⟩, rfl⟩
      refine ⟨⟨(c ^ m) u, ?_⟩, rfl⟩
      have h := pow_mem_weightFiltration_add m hu
      rwa [show (-(m : ℤ)) + 2 * m = m by omega] at h
    · rintro _ ⟨⟨u, hu⟩, rfl⟩
      obtain ⟨w, hw, rfl⟩ := exists_pow_apply_eq hu
      exact ⟨⟨w, hw⟩, rfl⟩
  rw [hrange, hker,
    (Submodule.comapSubtypeEquivOfLe (weightFiltration_antitone c (by omega))).finrank_eq] at hg
  rw [hker',
    (Submodule.comapSubtypeEquivOfLe (weightFiltration_antitone c (by omega))).finrank_eq] at hp
  simp only [A, T] at *
  omega

theorem finrank_weightFiltration_add {N : ℕ} (hc : c ^ N = 0) (y : ℤ) :
    finrank K (weightFiltration c y) + finrank K (weightFiltration c (1 - y)) = finrank K V := by
  have hstep : ∀ m : ℕ,
      finrank K (weightFiltration c (-(m : ℤ))) + finrank K (weightFiltration c (m + 1)) =
        finrank K V := by
    intro m
    induction hm : N - m generalizing m with
    | zero =>
      rw [weightFiltration_eq_top hc (by omega), weightFiltration_eq_bot hc (by omega)]
      simp
    | succ n ih =>
      have h1 := ih (m + 1) (by omega)
      have h2 := finrank_weightFiltration_symm c (m + 1)
      have hD : ∀ a b : ℤ, a = b →
          finrank K (weightFiltration c a) = finrank K (weightFiltration c b) :=
        fun a b h => by rw [h]
      have h3 := hD (1 - ((m + 1 : ℕ) : ℤ)) (-(m : ℤ)) (by omega)
      have h4 := hD ((m + 1 : ℕ) : ℤ) ((m : ℤ) + 1) (by omega)
      omega
  rcases Int.le_total y 0 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, y = -(m : ℤ) := ⟨(-y).toNat, by omega⟩
    rw [show 1 - -(m : ℤ) = m + 1 by omega]
    exact hstep m
  · rcases Nat.eq_zero_or_pos y.toNat with h0 | h0
    · rw [show y = -((0 : ℕ) : ℤ) by omega]
      simpa using hstep 0
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, y = (m : ℤ) + 1 := ⟨(y - 1).toNat, by omega⟩
      rw [show 1 - ((m : ℤ) + 1) = -(m : ℤ) by omega, add_comm]
      exact hstep m

/-- For a nondegenerate form, `W_y` is the orthogonal of `W_{1-y}`. -/
theorem mem_weightFiltration_iff_orthogonal (B : V →ₗ[K] V →ₗ[K] K)
    (hB : ∀ u v, B (c u) v = B u (c v)) (hnd : ∀ u, (∀ v, B u v = 0) → u = 0)
    {N : ℕ} (hc : c ^ N = 0) :
    x ∈ weightFiltration c y ↔ ∀ z ∈ weightFiltration c (1 - y), B x z = 0 := by
  set T := weightFiltration c (1 - y)
  set Φ : V →ₗ[K] Module.Dual K T := T.dualRestrict ∘ₗ B with hΦ
  have hmem : ∀ u, u ∈ ker Φ ↔ ∀ z ∈ T, B u z = 0 := fun u => by
    simp [hΦ, LinearMap.ext_iff]
  have hle : weightFiltration c y ≤ ker Φ := fun u hu =>
    (hmem u).2 fun z hz => weightFiltration_orthogonal B hB (by omega) hu hz
  have hinj : Function.Injective B :=
    (injective_iff_map_eq_zero B).2 fun u hu => hnd u fun v => by simp [hu]
  have hsurjB : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := V)).symm).1 hinj
  have hrank : finrank K (range Φ) = finrank K T := by
    have hΦs : Function.Surjective Φ :=
      (Subspace.dualRestrict_surjective (W := T)).comp hsurjB
    rw [LinearMap.range_eq_top.2 hΦs, finrank_top,
      Subspace.dual_finrank_eq]
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 := finrank_weightFiltration_add (c := c) hc y
  have heq : weightFiltration c y = ker Φ :=
    Submodule.eq_of_le_of_finrank_le hle (by simp only [T] at *; omega)
  rw [heq]
  exact hmem x

end Dimension

section Graded

variable {ι : Type*} {𝒱 : ι → Submodule K V}

/-- The kernel of a homogeneous map with injective shift of indices is graded. -/
theorem ker_le_iSup_inf (h𝒱 : iSupIndep 𝒱) (htop : iSup 𝒱 = ⊤) (f : V →ₗ[K] V) (σ : ι → ι)
    (hσ : Function.Injective σ) (hf : ∀ n, ∀ v ∈ 𝒱 n, f v ∈ 𝒱 (σ n)) :
    ker f ≤ ⨆ n, ker f ⊓ 𝒱 n := by
  classical
  intro x hx
  obtain ⟨g, hg, hgx⟩ := (Submodule.mem_iSup_iff_exists_finsupp 𝒱 x).1 (htop ▸ Submodule.mem_top)
  have hz : ∀ n ∈ g.support, f (g n) = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero (fun n => 𝒱 (σ n))).1 (h𝒱.comp hσ) g.support
      (fun n => f (g n)) (fun n _ => hf n _ (hg n))
      (by rw [← map_sum, show ∑ n ∈ g.support, g n = x from hgx]; exact hx)
  rw [← hgx]
  refine sum_mem fun n hn => Submodule.mem_iSup_of_mem n ⟨LinearMap.mem_ker.2 (hz n hn), hg n⟩

/-- The weight filtration of a homogeneous endomorphism is graded. -/
theorem weightFiltration_le_iSup_inf (h𝒱 : iSupIndep 𝒱) (htop : iSup 𝒱 = ⊤) (σ : ι → ι)
    (hσ : Function.Injective σ) (hc : ∀ n, ∀ v ∈ 𝒱 n, c v ∈ 𝒱 (σ n)) (y : ℤ) :
    weightFiltration c y ≤ ⨆ n, weightFiltration c y ⊓ 𝒱 n := by
  have hpow : ∀ (m : ℕ) (n : ι), ∀ v ∈ 𝒱 n, (c ^ m) v ∈ 𝒱 (σ^[m] n) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro n v hv
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
      exact hc _ _ (ih n v hv)
  rw [weightFiltration_le_iff]
  intro j x hx
  have hx' := ker_le_iSup_inf h𝒱 htop _ _ (hσ.iterate _) (hpow _) (LinearMap.mem_ker.2 hx)
  refine Submodule.iSup_induction _ hx'
    (motive := fun u => (c ^ j) u ∈ ⨆ n, weightFiltration c y ⊓ 𝒱 n) (fun n u hu => ?_)
    (by simp) (fun u v hu hv => by simpa using add_mem hu hv)
  exact Submodule.mem_iSup_of_mem (σ^[j] n)
    ⟨Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem hu.1), hpow j n u hu.2⟩

end Graded

end HodgeRiemann
