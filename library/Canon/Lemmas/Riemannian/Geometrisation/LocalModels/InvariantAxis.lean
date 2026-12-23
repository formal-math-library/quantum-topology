/-
An axis invariant under a free cocompact group of motions of three-space.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Bieberbach
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.PlaneLattice
import Mathlib.Data.Nat.Factors
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# An invariant axis

A group acts freely, properly and cocompactly on three-space by orientation preserving motions.
Some unit vector is then kept up to sign by all linear parts and is normal to two independent
translations (`LocalModels.exists_invariant_axis`), so the group preserves a family of parallel
planes, and one of the planes has a slab that meets its images only under the translations of a
lattice (`LocalModels.exists_slab_coordinates`).

Route: no classification of the finite rotation groups is used.  If a rotation part `r` has odd
prime order `p` and axis `u`, the `p`-th power of an element over `r` translates by a multiple of
the shortest translation `α u` along the axis, and this multiple is no sum of the `r`-orbit of a
translation, as the group has no torsion.  For another rotation part `x` the number
`p ⟪x u, u⟫` is an integer, and were it prime to `p` the multiple would be such a sum; so the
images of the axis are equal or orthogonal to it, and three orthogonal ones are not permuted by
`r`.  Without such a part the rotation parts form a two-group, with a central element.
-/

noncomputable section

open Metric Set Function Module Finset
open scoped RealInnerProductSpace

namespace LocalModels

open Riemannian.Coord (Space)

variable {Γ : Type*} [Group Γ] {L : Γ →* (Space 3 ≃ₗᵢ[ℝ] Space 3)} {a : Γ → Space 3}
  (ha : ∀ g h, a (g * h) = a g + L g (a h)) (hker : ∀ g, L g = 1 → a g = 0 → g = 1)

include ha in
/-- The translation part of a power. -/
private theorem translation_pow (g : Γ) (k : ℕ) :
    a (g ^ k) = ∑ i ∈ range k, (L g ^ i) (a g) := by
  induction k with
  | zero =>
    have h := ha 1 1
    simpa using h
  | succ k ih => rw [pow_succ, ha, ih, sum_range_succ, map_pow]

include ha in
/-- The translation part of an integral power of a translation. -/
private theorem translation_zpow {h : Γ} (hh : L h = 1) (k : ℤ) : a (h ^ k) = (k : ℝ) • a h := by
  have hnat : ∀ n : ℕ, a (h ^ n) = (n : ℝ) • a h := fun n => by
    rw [translation_pow ha]
    simp [hh, Nat.cast_smul_eq_nsmul]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, hnat]
    simp
  · rw [zpow_neg, zpow_natCast, translation_inv ha, map_inv, map_pow, hh, one_pow, inv_one, hnat]
    simp

include ha hker in
/-- A power with no rotation part translates along the axis, and not trivially unless the element
is one. -/
private theorem translation_pow_fixed {g : Γ} {m : ℕ} (hm : 0 < m) (hg : L g ^ m = 1)
    (hfree : ∀ g : Γ, (∃ x, L g x + a g = x) → g = 1) :
    L g (a (g ^ m)) = a (g ^ m) ∧ (a (g ^ m) = 0 → g = 1) := by
  refine ⟨?_, fun h0 => ?_⟩
  · have h1 := ha g (g ^ m)
    rw [← pow_succ', pow_succ, ha, map_pow, hg, add_comm (a g)] at h1
    exact (add_right_cancel h1).symm
  · have hgm : g ^ m = 1 := hker _ (by rw [map_pow, hg]) h0
    refine hfree g ⟨(m : ℝ)⁻¹ • ∑ i ∈ range m, a (g ^ i), ?_⟩
    have hsum : ∑ i ∈ range m, a (g ^ (i + 1)) = ∑ i ∈ range m, a (g ^ i) := by
      have h2 := sum_range_succ' (fun i => a (g ^ i)) m
      have h3 := sum_range_succ (fun i => a (g ^ i)) m
      rw [hgm] at h3
      rw [pow_zero] at h2
      exact add_right_cancel (h2.symm.trans h3)
    conv_rhs => rw [← hsum]
    simp only [pow_succ', ha, sum_add_distrib, sum_const, card_range, map_smul, map_sum]
    rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul, add_comm]

/-- A rotation other than one fixes only multiples of a fixed unit vector. -/
private theorem eq_smul_of_fixed {A : Space 3 ≃ₗᵢ[ℝ] Space 3}
    (hdet : 0 < LinearMap.det (A.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)) (hA : A ≠ 1)
    {u : Space 3} (hu : ⟪u, u⟫ = (1 : ℝ)) (hAu : A u = u) {w : Space 3} (hAw : A w = w) :
    w = ⟪w, u⟫ • u := by
  by_contra hne
  refine hA (LinearIsometryEquiv.ext (eq_self_of_fix_pair hdet (w := w - ⟪w, u⟫ • u) ?_ ?_
    (by rw [map_sub, map_smul, hAw, hAu]) hAu hu))
  · exact sub_ne_zero.2 hne
  · rw [inner_sub_left, real_inner_smul_left, hu, mul_one, sub_self]

variable (hdet : ∀ g, 0 < LinearMap.det ((L g).toLinearEquiv : Space 3 →ₗ[ℝ] Space 3))
  (hfree : ∀ g : Γ, (∃ x, L g x + a g = x) → g = 1)
  (hfin : ∀ R : ℝ, {g : Γ | ‖a g‖ ≤ R}.Finite)

include ha hker hdet hfree hfin in
/-- **The axis of a rotation part of odd prime order is invariant.** -/
private theorem axis_invariant_of_prime {g : Γ} {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hgp : L g ^ p = 1) (hg : L g ≠ 1) :
    ∃ u : Space 3, ⟪u, u⟫ = (1 : ℝ) ∧ L g u = u ∧ ∀ x, L x u = u ∨ L x u = -u := by
  set r := L g
  set v := a (g ^ p)
  obtain ⟨hrv, hv0⟩ := translation_pow_fixed ha hker hp.pos hgp hfree
  have hv : v ≠ 0 := fun h => hg (by rw [show r = L g from rfl, hv0 h, map_one])
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set u := ‖v‖⁻¹ • v
  have hu : ⟪u, u⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn, one_pow]
  have hru : r u = u := by
    show r (‖v‖⁻¹ • v) = _
    rw [map_smul, hrv]
  have hvu : v = ‖v‖ • u := by rw [smul_smul, mul_inv_cancel₀ hvn, one_smul]
  have hrpow : ∀ i : ℕ, (r ^ i) u = u := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, LinearIsometryEquiv.coe_mul, comp_apply, hru, ih]
  -- the sum over the orbit of a vector lies on the axis
  let N : Space 3 → Space 3 := fun w => ∑ i ∈ range p, (r ^ i) w
  have hN : ∀ w, N w = ((p : ℝ) * ⟪w, u⟫) • u := fun w => by
    have hfix : r (N w) = N w := by
      have h2 := sum_range_succ' (fun i => (r ^ i) w) p
      have h3 := sum_range_succ (fun i => (r ^ i) w) p
      rw [hgp] at h3
      rw [pow_zero] at h2
      simp only [N, map_sum]
      refine Eq.trans (sum_congr rfl fun i _ => ?_) (add_right_cancel (h2.symm.trans h3))
      rw [pow_succ', LinearIsometryEquiv.coe_mul, comp_apply]
    have hin : ⟪N w, u⟫ = (p : ℝ) * ⟪w, u⟫ := by
      simp only [N, sum_inner]
      rw [sum_congr rfl fun i _ => show ⟪(r ^ i) w, u⟫ = ⟪w, u⟫ by
        conv_lhs => rw [← hrpow i]
        exact (r ^ i).inner_map_map w u, sum_const, card_range, nsmul_eq_mul]
    rw [← hin]
    exact eq_smul_of_fixed (hdet g) hg hu hru hfix
  -- the translations along the axis
  let S : AddSubgroup ℝ :=
    { carrier := {t | ∃ h, L h = 1 ∧ a h = t • u}
      zero_mem' := ⟨1, map_one L, by simpa using ha 1 1⟩
      add_mem' := fun {s t} ⟨h, hh, hs⟩ ⟨k, hk, ht⟩ => ⟨h * k, by rw [map_mul, hh, hk, mul_one],
        by rw [ha, hh, hs, ht, add_smul]; rfl⟩
      neg_mem' := fun {t} ⟨h, hh, ht⟩ => ⟨h⁻¹, by rw [map_inv, hh, inv_one],
        by rw [translation_inv ha, map_inv, hh, inv_one, ht, neg_smul]; rfl⟩ }
  have hvS : ‖v‖ ∈ S := ⟨g ^ p, by rw [map_pow]; exact hgp, hvu⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, S = AddSubgroup.closure {α} := by
    refine (AddSubgroup.dense_or_cyclic S).resolve_left fun hd => ?_
    choose! h hh ha' using fun t (ht : t ∈ S) => (ht : ∃ h, L h = 1 ∧ a h = t • u)
    have hnu : ‖u‖ = 1 := by rw [norm_eq_sqrt_real_inner, hu, Real.sqrt_one]
    have hF : ({t : ℝ | t ∈ S ∧ |t| ≤ 1}).Finite :=
      Set.Finite.of_finite_image ((hfin 1).subset (image_subset_iff.2 fun t ht => by
        show ‖a (h t)‖ ≤ 1
        rw [ha' t ht.1, norm_smul, hnu, mul_one]
        exact ht.2)) fun s hs t ht hst => by
          have h1 := ha' s hs.1
          rw [hst, ha' t ht.1] at h1
          exact smul_left_injective ℝ (fun h0 => by simp [h0] at hu) h1.symm
    obtain ⟨t, ht, htS⟩ := hd.exists_mem_open (isOpen_Ioo.sdiff hF.isClosed)
      ((Ioo_infinite (zero_lt_one' ℝ)).sdiff hF).nonempty
    exact htS.2 ⟨ht, abs_le.2 ⟨by linarith [htS.1.1], htS.1.2.le⟩⟩
  have hαS : α ∈ S := hα ▸ AddSubgroup.subset_closure rfl
  have hmul : ∀ t ∈ S, ∃ k : ℤ, t = k * α := fun t ht => by
    rw [hα, AddSubgroup.mem_closure_singleton] at ht
    obtain ⟨k, hk⟩ := ht
    exact ⟨k, by rw [← hk, zsmul_eq_mul]⟩
  obtain ⟨m, hm⟩ := hmul _ hvS
  have hα0 : α ≠ 0 := fun h => hvn (by rw [hm, h, mul_zero])
  -- the images of the axis are equal or orthogonal to it
  have hT : ∀ x h, L h = 1 → L (x * h * x⁻¹) = 1 ∧ a (x * h * x⁻¹) = L x (a h) := fun x h hh => by
    refine ⟨by rw [map_mul, map_mul, hh, mul_one, map_inv, mul_inv_cancel], ?_⟩
    rw [ha, ha, map_mul, hh, mul_one, translation_inv ha, map_neg, map_inv,
      LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
    abel
  have hpow : ∀ h, L h = 1 → a ((h⁻¹ * g) ^ p) = v - N (a h) := fun h hh => by
    have hr : L (h⁻¹ * g) = r := by rw [map_mul, map_inv, hh, inv_one, one_mul]
    rw [translation_pow ha, show v = ∑ i ∈ range p, (r ^ i) (a g) from translation_pow ha g p]
    simp only [N, hr, ← sum_sub_distrib, ← map_sub]
    refine sum_congr rfl fun i _ => congrArg _ ?_
    rw [ha, translation_inv ha, map_inv, hh, inv_one]
    show -a h + a g = a g - a h
    abel
  have hcos : ∀ x, ⟪L x u, u⟫ = 1 ∨ ⟪L x u, u⟫ = -1 ∨ ⟪L x u, u⟫ = 0 := by
    intro x
    obtain ⟨h₁, hh₁, ha₁⟩ : ∃ h, L h = 1 ∧ a h = α • u := hαS
    obtain ⟨hh₂, ha₂⟩ := hT x h₁ hh₁
    set h₂ := x * h₁ * x⁻¹
    have hNS : ∀ h, L h = 1 → (p : ℝ) * ⟪a h, u⟫ ∈ S := fun h hh => by
      have h2 := hpow h hh
      have h3 : (p : ℝ) * ⟪a h, u⟫ = ‖v‖ - (‖v‖ - (p : ℝ) * ⟪a h, u⟫) := by ring
      rw [h3]
      refine S.sub_mem hvS ⟨(h⁻¹ * g) ^ p, ?_, ?_⟩
      · rw [map_pow, map_mul, map_inv, hh, inv_one, one_mul]
        exact hgp
      · rw [h2, hN, sub_smul, ← hvu]
    obtain ⟨k, hk⟩ := hmul _ (hNS h₂ hh₂)
    rw [ha₂, ha₁, map_smul, real_inner_smul_left] at hk
    set c := ⟪L x u, u⟫
    have hkc : (k : ℝ) = p * c := mul_right_cancel₀ hα0 (by rw [← hk]; ring)
    have hc : |c| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by
      rw [LinearIsometryEquiv.norm_map, norm_eq_sqrt_real_inner, hu, Real.sqrt_one, mul_one])
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
    by_cases hdvd : (p : ℤ) ∣ k
    · obtain ⟨q, rfl⟩ := hdvd
      have hqc : (q : ℝ) = c := mul_left_cancel₀ hp0.ne' (by rw [← hkc]; push_cast; ring)
      have hq : |q| ≤ 1 := by rw [← hqc] at hc; exact_mod_cast hc
      rw [← hqc]
      rcases abs_le.1 hq with ⟨h1, h2⟩
      interval_cases q <;> simp
    · exfalso
      obtain ⟨s, t, hst⟩ : IsCoprime (p : ℤ) k :=
        (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hdvd
      obtain ⟨hh₁', ha₁'⟩ : L (h₁ ^ (m * s)) = 1 ∧ a (h₁ ^ (m * s)) = ((m * s : ℤ) : ℝ) • a h₁ :=
        ⟨by rw [map_zpow, hh₁, one_zpow], translation_zpow ha hh₁ _⟩
      obtain ⟨hh₂', ha₂'⟩ : L (h₂ ^ (m * t)) = 1 ∧ a (h₂ ^ (m * t)) = ((m * t : ℤ) : ℝ) • a h₂ :=
        ⟨by rw [map_zpow, hh₂, one_zpow], translation_zpow ha hh₂ _⟩
      set h := h₁ ^ (m * s) * h₂ ^ (m * t)
      have hh : L h = 1 := by rw [map_mul, hh₁', hh₂', one_mul]
      have hNv : N (a h) = v := by
        rw [hN, ha, hh₁', ha₁', ha₂', ha₂, ha₁, hvu, hm]
        simp only [LinearIsometryEquiv.coe_one, id_eq, map_smul, inner_add_left,
          real_inner_smul_left, hu]
        congr 1
        calc (p : ℝ) * (((m * s : ℤ) : ℝ) * (α * 1) + ((m * t : ℤ) : ℝ) * (α * c))
            = (m : ℝ) * α * ((s * p + t * k : ℤ) : ℝ) := by push_cast; rw [hkc]; ring
          _ = (m : ℝ) * α := by rw [hst]; simp
      refine hg ?_
      have hr : L (h⁻¹ * g) = r := by rw [map_mul, map_inv, hh, inv_one, one_mul]
      have h1 := (translation_pow_fixed ha hker hp.pos (g := h⁻¹ * g) (by rw [hr]; exact hgp)
        hfree).2 (by rw [hpow h hh, hNv, sub_self])
      rw [← hr, h1, map_one]
  refine ⟨u, hu, hru, fun x => ?_⟩
  have hunit : ∀ x, ⟪L x u, L x u⟫ = (1 : ℝ) := fun x => by rw [(L x).inner_map_map, hu]
  have heq : ∀ y z : Space 3, ⟪y, y⟫ = (1 : ℝ) → ⟪z, z⟫ = (1 : ℝ) → ⟪y, z⟫ = 1 → y = z :=
    fun y z hy hz hyz => sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 (by
      rw [inner_sub_sub_self, hy, hz, hyz, real_inner_comm, hyz]; ring))
  rcases hcos x with h | h | h
  · exact Or.inl (heq _ _ (hunit x) hu h)
  · exact Or.inr (heq _ _ (hunit x) (by rw [inner_neg_neg, hu])
      (by rw [inner_neg_right, h, neg_neg]))
  exfalso
  -- the rotation moves an orthogonal image of the axis to one orthogonal to it
  have hpair : ∀ y z, ⟪L y u, L z u⟫ = 1 ∨ ⟪L y u, L z u⟫ = -1 ∨ ⟪L y u, L z u⟫ = 0 := fun y z => by
    have h' := hcos (y⁻¹ * z)
    rw [map_mul, LinearIsometryEquiv.coe_mul, comp_apply] at h'
    rw [show ⟪L y u, L z u⟫ = ⟪L y⁻¹ (L z u), u⟫ by
      conv_rhs => rw [← (L y).inner_map_map]
      rw [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply,
        real_inner_comm]]
    exact h'
  set w := L x u
  have hw : ⟪w, w⟫ = (1 : ℝ) := hunit x
  have hperp : ⟪r w, u⟫ = 0 ∧ ⟪r (r w), u⟫ = 0 := by
    constructor
    · rw [← h, ← r.inner_map_map w u, hru]
    · rw [← h, ← r.inner_map_map w u, ← r.inner_map_map (r w), hru, hru]
  have hrw : ⟪r w, w⟫ = 0 := by
    have hgx : r w = L (g * x) u := by rw [map_mul]; rfl
    rcases hpair (g * x) x with h' | h' | h'
    · have e : r w = w := heq _ _ (by rw [r.inner_map_map, hw]) hw (by rw [hgx]; exact h')
      have := eq_smul_of_fixed (hdet g) hg hu hru e
      rw [h, zero_smul] at this
      simp [this] at hw
    · have e : r w = -w := heq _ _ (by rw [r.inner_map_map, hw]) (by rw [inner_neg_neg, hw])
        (by rw [inner_neg_right, hgx, h', neg_neg])
      have he : ∀ i : ℕ, (r ^ i) w = (-1 : ℝ) ^ i • w := fun i => by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ', LinearIsometryEquiv.coe_mul, comp_apply, ih, map_smul, e, smul_neg,
            pow_succ, mul_neg_one, neg_smul]
      have hp1 := he p
      rw [hgp, hodd.neg_one_pow, LinearIsometryEquiv.coe_one, id_eq, neg_one_smul] at hp1
      have : ⟪w, w⟫ = -⟪w, w⟫ := by nth_rewrite 1 [hp1]; rw [inner_neg_left]
      linarith [hw]
    · rw [hgx]; exact h'
  have hrrw : ⟪r (r w), r w⟫ = 0 := by rw [r.inner_map_map, hrw]
  have hggx : r (r w) = L (g * (g * x)) u := by rw [map_mul, map_mul]; rfl
  rcases em (⟪r (r w), w⟫ = 0) with h0 | h0
  · -- four orthogonal vectors
    have hz : ∀ y : Space 3, ⟪y, y⟫ = (1 : ℝ) → y ≠ 0 := fun y hy hy0 => by simp [hy0] at hy
    have hli : LinearIndependent ℝ ![u, w, r w, r (r w)] := by
      refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) fun i j hij => ?_
      · fin_cases i
        exacts [hz u hu, hz w hw, hz (r w) (by rw [r.inner_map_map, hw]),
          hz (r (r w)) (by rw [r.inner_map_map, r.inner_map_map, hw])]
      · obtain ⟨h1, h2⟩ := hperp
        have e1 : ⟪u, w⟫ = (0 : ℝ) := (real_inner_comm _ _).trans h
        have e2 : ⟪u, r w⟫ = (0 : ℝ) := (real_inner_comm _ _).trans h1
        have e3 : ⟪u, r (r w)⟫ = (0 : ℝ) := (real_inner_comm _ _).trans h2
        have e4 : ⟪w, r w⟫ = (0 : ℝ) := (real_inner_comm _ _).trans hrw
        have e5 : ⟪w, r (r w)⟫ = (0 : ℝ) := (real_inner_comm _ _).trans h0
        have e6 : ⟪r w, r (r w)⟫ = (0 : ℝ) := (real_inner_comm _ _).trans hrrw
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | assumption
    have := hli.fintype_card_le_finrank
    simp at this
  · -- the square keeps a line orthogonal to the axis
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, r (r w) = ε • w := by
      have hww : ∀ y, ⟪y, y⟫ = (1 : ℝ) → ⟪r (r w), y⟫ = 1 → r (r w) = y := fun y =>
        heq _ _ (by rw [r.inner_map_map, r.inner_map_map, hw])
      rcases hpair (g * (g * x)) x with h' | h' | h'
      · exact ⟨1, by rw [one_smul]; exact hww w hw (by rw [hggx]; exact h')⟩
      · refine ⟨-1, ?_⟩
        rw [neg_one_smul]
        exact hww (-w) (by rw [inner_neg_neg, hw]) (by rw [inner_neg_right, hggx, h', neg_neg])
      · exact absurd (hggx ▸ h') h0
    have he : ∀ i : ℕ, (r ^ (2 * i)) w = ε ^ i • w := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [mul_add, mul_one, pow_succ' r (2 * i + 1), pow_succ' r (2 * i)]
        simp only [LinearIsometryEquiv.coe_mul, comp_apply, ih, map_smul, hε, smul_smul, pow_succ]
    obtain ⟨j, rfl⟩ := hodd
    have hp1 : w = ε ^ j • r w := by
      rw [← map_smul, ← he, ← comp_apply (f := r), ← LinearIsometryEquiv.coe_mul, ← pow_succ', hgp]
      rfl
    have : ⟪w, w⟫ = 0 := by
      nth_rewrite 1 [hp1]
      rw [real_inner_smul_left, hrw, mul_zero]
    linarith [hw]

include ha hfin in
/-- A cocompact group of motions with finitely many rotation parts has translations in every
direction. -/
private theorem span_translations {R : ℝ} (hR : ∀ x, ∃ g, ‖a g - x‖ ≤ R) :
    Submodule.span ℝ {w | ∃ h, L h = 1 ∧ a h = w} = ⊤ := by
  set W := Submodule.span ℝ {w | ∃ h, L h = 1 ∧ a h = w}
  by_contra hW
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.1 hW)
  have : Finite (range L) := (finite_range_rotation ha hfin hR).to_subtype
  choose rep hrep using fun r : range L => r.2
  obtain ⟨C, hC⟩ := (Set.finite_range fun r => ‖a (rep r)‖).bddAbove
  set t := ((C + |R|) * ‖n‖ + 1) / ‖n‖ ^ 2
  obtain ⟨g, hg⟩ := hR (t • n)
  set r : range L := ⟨L g, mem_range_self g⟩
  have hh : L (g * (rep r)⁻¹) = 1 := by rw [map_mul, map_inv, hrep, mul_inv_cancel]
  have hdec : a g = a (g * (rep r)⁻¹) + a (rep r) := by
    have h := ha (g * (rep r)⁻¹) (rep r)
    rwa [inv_mul_cancel_right, hh] at h
  have h1 : ⟪a (g * (rep r)⁻¹), n⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).1 hn _ (Submodule.subset_span ⟨_, hh, rfl⟩)
  have h2 : ⟪a (rep r), n⟫ - t * ‖n‖ ^ 2 = ⟪a g - t • n, n⟫ := by
    rw [inner_sub_left, hdec, inner_add_left, h1, real_inner_smul_left, real_inner_self_eq_norm_sq,
      zero_add]
  have h3 : -(|R| * ‖n‖) ≤ ⟪a g - t • n, n⟫ := (abs_le.1 ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hg.trans (le_abs_self R)) (norm_nonneg n)))).1
  have h4 : ⟪a (rep r), n⟫ ≤ C * ‖n‖ := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hC ⟨r, rfl⟩) (norm_nonneg n)))
  have h5 : t * ‖n‖ ^ 2 = (C + |R|) * ‖n‖ + 1 :=
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hn0))
  linarith

/-- Two independent vectors in a set whose span is not a line. -/
private theorem exists_pair_of_span {s : Set (Space 3)}
    (hs : ∀ n : Space 3, ¬ s ⊆ ↑(ℝ ∙ n)) : ∃ u ∈ s, ∃ v ∈ s, LinearIndependent ℝ ![u, v] := by
  obtain ⟨u, hu, hu0⟩ := not_subset.1 (hs 0)
  obtain ⟨v, hv, hvu⟩ := not_subset.1 (hs u)
  have hu0' : u ≠ 0 := fun h => hu0 (by simp [h])
  exact ⟨u, hu, v, hv, (LinearIndependent.pair_iff' hu0').2 fun c hc =>
    hvu (Submodule.mem_span_singleton.2 ⟨c, hc⟩)⟩

include ha hker hdet hfree hfin in
/-- An invariant axis, for the rotation and translation parts. -/
private theorem exists_axis {R : ℝ} (hR : ∀ x, ∃ g, ‖a g - x‖ ≤ R) :
    ∃ n u v : Space 3, ⟪n, n⟫ = (1 : ℝ) ∧ ⟪u, n⟫ = 0 ∧ ⟪v, n⟫ = 0 ∧
      LinearIndependent ℝ ![u, v] ∧ (∃ h, L h = 1 ∧ a h = u) ∧ (∃ h, L h = 1 ∧ a h = v) ∧
      ∀ g, L g n = n ∨ L g n = -n := by
  set T := {w | ∃ h, L h = 1 ∧ a h = w}
  have hspan : Submodule.span ℝ T = ⊤ := span_translations ha hfin hR
  have hfs : ∀ n : Space 3, finrank ℝ ↥(ℝ ∙ n) ≤ 1 := fun n =>
    (finrank_span_le_card ({n} : Set (Space 3))).trans (by simp)
  have hline : ∀ n : Space 3, (⊤ : Submodule ℝ (Space 3)) ≠ ℝ ∙ n := fun n h => by
    have h1 := hfs n
    rw [← h, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  have hTline : ∀ n : Space 3, ¬ T ⊆ ↑(ℝ ∙ n) := fun n h =>
    hline n ((top_le_iff.1 (hspan.ge.trans (Submodule.span_le.2 h))).symm)
  by_cases hall : ∀ g, L g = 1
  · obtain ⟨u, hu, v, hv, hli⟩ := exists_pair_of_span hTline
    obtain ⟨n, hn, hun, hvn⟩ := exists_unit_normal hli
    exact ⟨n, u, v, hn, hun, hvn, hli, hu, hv, fun g => .inl (by simp [hall g])⟩
  push Not at hall
  obtain ⟨g₁, hg₁⟩ := hall
  have : Finite L.range := (finite_range_rotation ha hfin hR).to_subtype
  have : Nontrivial L.range :=
    ⟨⟨⟨_, g₁, rfl⟩, 1, fun h => hg₁ (congrArg Subtype.val h)⟩⟩
  obtain ⟨g₀, n, hg₀, hn, hg₀n, hinv⟩ : ∃ g₀ n, L g₀ ≠ 1 ∧ ⟪n, n⟫ = (1 : ℝ) ∧ L g₀ n = n ∧
      ∀ x, L x n = n ∨ L x n = -n := by
    by_cases hodd : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card L.range
    · obtain ⟨p, hp, hpo, hdvd⟩ := hodd
      have := Fact.mk hp
      obtain ⟨⟨_, g, rfl⟩, hord⟩ := exists_prime_orderOf_dvd_card' p hdvd
      have hgp : L g ^ p = 1 := congrArg Subtype.val (hord ▸ pow_orderOf_eq_one _)
      have hg : L g ≠ 1 := fun h => hp.one_lt.ne' (hord ▸ orderOf_eq_one_iff.2 (Subtype.ext h))
      obtain ⟨u, hu, hgu, hinv⟩ := axis_invariant_of_prime ha hker hdet hfree hfin hp hpo hgp hg
      exact ⟨g, u, hg, hu, hgu, hinv⟩
    · push Not at hodd
      have h2 : IsPGroup 2 L.range :=
        IsPGroup.of_card (n := (Nat.card L.range).primeFactorsList.length) (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {d} hd hdd =>
          hd.eq_two_or_odd'.resolve_right fun h => hodd d hd h hdd)
      have := Fact.mk Nat.prime_two
      have := h2.center_nontrivial
      obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center L.range)
      obtain ⟨g, hg⟩ := z.2
      have hgne : L g ≠ 1 := fun h => hz1 (Subtype.ext (Subtype.ext (hg ▸ h)))
      obtain ⟨k, hk⟩ := h2 z
      have hgk : L g ^ 2 ^ k = 1 := by rw [hg]; exact congrArg Subtype.val hk
      obtain ⟨hfix, h0⟩ := translation_pow_fixed ha hker (pow_pos two_pos k) hgk hfree
      set v := a (g ^ 2 ^ k)
      have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hgne (by rw [h0 h, map_one])
      have hn : ⟪‖v‖⁻¹ • v, ‖v‖⁻¹ • v⟫ = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv, one_pow]
      have hgn : L g (‖v‖⁻¹ • v) = ‖v‖⁻¹ • v := by rw [map_smul, hfix]
      refine ⟨g, _, hgne, hn, hgn, fun x => ?_⟩
      set n := ‖v‖⁻¹ • v
      have hcomm : L g * L x = L x * L g := by
        have := congrArg Subtype.val ((Subgroup.mem_center_iff.1 hz) ⟨_, x, rfl⟩)
        rw [hg]
        exact this.symm
      have hfixx : L g (L x n) = L x n := by
        have := congrArg (fun A : Space 3 ≃ₗᵢ[ℝ] Space 3 => A n) hcomm
        simp only [LinearIsometryEquiv.coe_mul, comp_apply, hgn] at this
        exact this
      obtain ⟨c, he⟩ : ∃ c : ℝ, L x n = c • n :=
        ⟨_, eq_smul_of_fixed (hdet g) hgne hn hgn hfixx⟩
      have hsq : c * c = 1 := by
        have := (L x).inner_map_map n n
        rwa [he, real_inner_smul_left, real_inner_smul_right, hn, mul_one] at this
      rcases mul_self_eq_one_iff.1 hsq with h | h <;> rw [he, h]
      · exact .inl (one_smul _ _)
      · exact .inr (neg_one_smul _ _)
  let D : Space 3 →ₗ[ℝ] Space 3 :=
    ((L g₀).toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) - LinearMap.id
  have hker' : LinearMap.ker D ≤ ℝ ∙ n := fun w hw => Submodule.mem_span_singleton.2
    ⟨_, (eq_smul_of_fixed (hdet g₀) hg₀ hn hg₀n (sub_eq_zero.1 hw)).symm⟩
  have hDline : ∀ m : Space 3, ¬ D '' T ⊆ ↑(ℝ ∙ m) := fun m h => by
    have h1 : LinearMap.range D ≤ ℝ ∙ m := by
      rw [← Submodule.map_top, ← hspan, Submodule.map_span]
      exact Submodule.span_le.2 h
    have h2 := LinearMap.finrank_range_add_finrank_ker D
    rw [finrank_euclideanSpace_fin] at h2
    have := (Submodule.finrank_mono h1).trans (hfs m)
    have := (Submodule.finrank_mono hker').trans (hfs n)
    omega
  obtain ⟨_, ⟨w₁, ⟨k₁, hk₁, rfl⟩, rfl⟩, _, ⟨w₂, ⟨k₂, hk₂, rfl⟩, rfl⟩, hli⟩ :=
    exists_pair_of_span hDline
  have hTD : ∀ k, L k = 1 → ∃ h, L h = 1 ∧ a h = D (a k) := fun k hk =>
    ⟨g₀ * k * g₀⁻¹ * k⁻¹, by rw [map_mul, map_mul, map_mul, hk, map_inv, map_inv, hk]; simp, by
      simp only [ha, translation_inv ha, map_mul, map_inv, map_neg, hk, mul_one, mul_inv_cancel,
        inv_one, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.coe_one, id_eq,
        LinearIsometryEquiv.apply_symm_apply]
      show a g₀ + L g₀ (a k) + -a g₀ + -a k = L g₀ (a k) - a k
      abel⟩
  have hperp : ∀ w, ⟪D w, n⟫ = 0 := fun w => by
    show ⟪L g₀ w - w, n⟫ = 0
    rw [inner_sub_left, ← (L g₀).inner_map_map w n, hg₀n, sub_self]
  exact ⟨n, _, _, hn, hperp _, hperp _, hli, hTD _ hk₁, hTD _ hk₂, hinv⟩

/-- **An invariant axis.**  Some unit vector is kept up to sign by the linear parts of a free,
proper and cocompact group of orientation preserving motions of three-space, and is normal to two
independent translations. -/
theorem exists_invariant_axis (ψ : Γ →* (Space 3 ≃ᵢ Space 3))
    (hfin : ∀ R : ℝ, {g : Γ | dist (ψ g 0) 0 ≤ R}.Finite) {R : ℝ}
    (hR : ∀ x, ∃ g : Γ, dist (ψ g 0) x ≤ R) (hfree : ∀ g x, ψ g x = x → g = 1)
    (hdet : ∀ g, 0 < LinearMap.det
      ((ψ g).toRealLinearIsometryEquiv.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)) :
    ∃ (n u v : Space 3) (a b : Γ), ⟪n, n⟫ = (1 : ℝ) ∧ ⟪u, n⟫ = 0 ∧ ⟪v, n⟫ = 0 ∧
      LinearIndependent ℝ ![u, v] ∧ (∀ x, ψ a x = x + u) ∧ (∀ x, ψ b x = x + v) ∧
      ∀ g, (ψ g).toRealLinearIsometryEquiv n = n ∨ (ψ g).toRealLinearIsometryEquiv n = -n := by
  have hψ : ∀ g x, ψ g x = (ψ g).toRealLinearIsometryEquiv x + ψ g 0 := fun g x => by simp
  let L : Γ →* (Space 3 ≃ₗᵢ[ℝ] Space 3) := MonoidHom.mk'
    (fun g => (ψ g).toRealLinearIsometryEquiv) fun g h => LinearIsometryEquiv.ext fun x => by
      have h1 : ψ (g * h) x = ψ g (ψ h x) := by rw [map_mul, IsometryEquiv.mul_apply]
      have h2 : ψ (g * h) 0 = ψ g (ψ h 0) := by rw [map_mul, IsometryEquiv.mul_apply]
      rw [hψ g, hψ h x, map_add, hψ (g * h), add_assoc] at h1
      rw [hψ g] at h2
      rw [h2, ← add_assoc, add_assoc] at h1
      exact add_right_cancel h1
  have ha : ∀ g h, ψ (g * h) 0 = ψ g 0 + L g (ψ h 0) := fun g h => by
    rw [map_mul, IsometryEquiv.mul_apply, hψ g (ψ h 0), add_comm]; rfl
  have hmove : ∀ g, L g = 1 → ∀ x, ψ g x = x + ψ g 0 := fun g hg x => by
    rw [hψ, show (ψ g).toRealLinearIsometryEquiv = 1 from hg]; rfl
  obtain ⟨n, u, v, hn, hun, hvn, hli, ⟨p, hp, hpu⟩, ⟨q, hq, hqv⟩, hinv⟩ :=
    exists_axis (L := L) (a := fun g => ψ g 0) ha
      (fun g hg h0 => hfree g 0 (by simpa using (hmove g hg 0).trans (by rw [h0, add_zero])))
      hdet (fun g ⟨x, hx⟩ => hfree g x ((hψ g x).trans hx))
      (fun S => by simpa [dist_eq_norm] using hfin S) (R := R)
      (fun x => (hR x).imp fun g hg => by rwa [← dist_eq_norm])
  exact ⟨n, u, v, p, q, hn, hun, hvn, hli, fun x => (hmove p hp x).trans (by rw [← hpu]),
    fun x => (hmove q hq x).trans (by rw [← hqv]), hinv⟩

/-- **A slab.**  In suitable coordinates `((s, t), h)` the elements that bring two points of the
slab `|h| < 1` together are the integral translations of the first two coordinates. -/
theorem exists_slab_coordinates (ψ : Γ →* (Space 3 ≃ᵢ Space 3))
    (hfin : ∀ R : ℝ, {g : Γ | dist (ψ g 0) 0 ≤ R}.Finite) {R : ℝ}
    (hR : ∀ x, ∃ g : Γ, dist (ψ g 0) x ≤ R) (hfree : ∀ g x, ψ g x = x → g = 1)
    (hdet : ∀ g, 0 < LinearMap.det
      ((ψ g).toRealLinearIsometryEquiv.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)) :
    ∃ Ψ : Space 3 ≃ₜ (ℝ × ℝ) × ℝ,
      (∀ g x, |(Ψ x).2| < 1 → |(Ψ (ψ g x)).2| < 1 →
        ∃ i j : ℤ, ∀ y, Ψ (ψ g y) = Ψ y + (((i : ℝ), (j : ℝ)), 0)) ∧
      ∀ i j : ℤ, ∃ g, ∀ x, Ψ (ψ g x) = Ψ x + (((i : ℝ), (j : ℝ)), 0) := by
  classical
  obtain ⟨n, u, v, p, q, hn, hun, hvn, hli, hp, hq, hinv⟩ :=
    exists_invariant_axis ψ hfin hR hfree hdet
  have hperp : ∀ w : Space 3, ⟪w, n⟫ = 0 → ∃ s t : ℝ, s • u + t • v = w := fun w hw => by
    have hli3 : LinearIndependent ℝ ![n, u, v] := linearIndependent_finCons.2
      ⟨hli, fun hmem => by
        rw [Matrix.range_cons_cons_empty] at hmem
        obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hmem
        have h := hn
        nth_rewrite 1 [← hst] at h
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hun, hvn] at h
        simp at h⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      ((hli3.span_eq_top_of_card_eq_finrank (by simp)).ge (Submodule.mem_top (x := w)))
    simp only [Fin.sum_univ_three, Matrix.cons_val] at hc
    refine ⟨c 1, c 2, ?_⟩
    have h0 : c 0 = 0 := by
      rw [← hc] at hw
      simpa only [inner_add_left, real_inner_smul_left, hn, hun, hvn, mul_one, mul_zero,
        add_zero] using hw
    rw [← hc, h0, zero_smul, zero_add]
  have hlin : ∀ g x, ψ g x = (ψ g).toRealLinearIsometryEquiv x + ψ g 0 := fun g x => by simp
  have hkind : ∀ g x, ⟪ψ g x, n⟫ = ⟪x, n⟫ + ⟪ψ g 0, n⟫ ∨
      ⟪ψ g x, n⟫ = -⟪x, n⟫ + ⟪ψ g 0, n⟫ := fun g x => by
    have h1 := (ψ g).toRealLinearIsometryEquiv.inner_map_map x n
    rw [hlin g x, inner_add_left]
    rcases hinv g with h | h <;> rw [h] at h1
    · exact Or.inl (by rw [h1])
    · exact Or.inr (by rw [← h1, inner_neg_right, neg_neg])
  -- only finitely many heights of bounded size are those of images of the origin
  have hF : {d : ℝ | |d| ≤ 1 ∧ ∃ g, ⟪ψ g 0, n⟫ = d}.Finite := by
    refine ((hfin (1 + (‖u‖ + ‖v‖))).image fun g => ⟪ψ g 0, n⟫).subset ?_
    rintro _ ⟨hd, g, rfl⟩
    set y := ψ g 0
    set c := ⟪y, n⟫
    obtain ⟨s, t, hst⟩ := hperp (y - c • n) (by
      rw [inner_sub_left, real_inner_smul_left, hn, mul_one, sub_self])
    refine ⟨p ^ (-⌊s⌋) * (q ^ (-⌊t⌋) * g), ?_, ?_⟩
    · show dist _ _ ≤ _
      rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
        apply_zpow_of_translation ψ hp, apply_zpow_of_translation ψ hq, dist_zero_right]
      have hy : ψ g 0 + ((-⌊t⌋ : ℤ) : ℝ) • v + ((-⌊s⌋ : ℤ) : ℝ) • u =
          c • n + (Int.fract s • u + Int.fract t • v) := by
        show y + _ + _ = _
        rw [← Int.self_sub_floor, ← Int.self_sub_floor, sub_smul, sub_smul,
          show y = c • n + (s • u + t • v) by rw [hst]; abel]
        push_cast
        module
      rw [hy]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
      · rw [norm_smul, show ‖n‖ = 1 by rw [norm_eq_sqrt_real_inner, hn, Real.sqrt_one], mul_one]
        exact hd
      · refine add_le_add ?_ ?_ <;>
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)] <;>
          exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
    · show ⟪_, n⟫ = c
      rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
        apply_zpow_of_translation ψ hp, apply_zpow_of_translation ψ hq, inner_add_left,
        inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hun, hvn, mul_zero, mul_zero, add_zero, add_zero]
  set F := hF.toFinset
  -- the height of the plane and the thickness of the slab
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧ ∀ d ∈ F, d - 2 * r ≠ 0 := by
    obtain ⟨r, hr, hrF⟩ := ((Set.Ioo_infinite (show (0 : ℝ) < 1 / 4 by norm_num)).sdiff
      ((F.finite_toSet).image fun d => d / 2)).nonempty
    exact ⟨r, hr, fun d hd h => hrF ⟨d, hd, by linarith⟩⟩
  let Z : Finset ℝ :=
    insert (1 / 4) (((F.filter (· ≠ 0)).image fun d => |d| / 2) ∪ F.image fun d => |d - 2 * r| / 2)
  have hZne : Z.Nonempty := insert_nonempty _ _
  set δ := Z.min' hZne
  have hδ4 : δ ≤ 1 / 4 := Z.min'_le _ (mem_insert_self _ _)
  have hδ : 0 < δ := by
    refine (lt_min'_iff _ hZne).2 fun z hz => ?_
    simp only [Z, Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_filter] at hz
    rcases hz with rfl | ⟨d, ⟨-, hd⟩, rfl⟩ | ⟨d, hd, rfl⟩
    · norm_num
    · exact div_pos (abs_pos.2 hd) two_pos
    · exact div_pos (abs_pos.2 (hr' d hd)) two_pos
  obtain ⟨Ψ, hΨ, htrans, hint⟩ :=
    exists_coordinates_of_normal ψ hfin hfree hdet hn hun hvn hli hp hq hinv r
  let Ψ' : Space 3 ≃ₜ (ℝ × ℝ) × ℝ :=
    Ψ.trans ((Homeomorph.refl (ℝ × ℝ)).prodCongr (Homeomorph.mulRight₀ δ⁻¹ (inv_ne_zero hδ.ne')))
  have hΨ' : ∀ x, Ψ' x = ((Ψ x).1, (Ψ x).2 * δ⁻¹) := fun x => rfl
  have hadd : ∀ (g : Γ) (i j : ℤ), (∀ y, Ψ (ψ g y) = Ψ y + (((i : ℝ), (j : ℝ)), 0)) →
      ∀ y, Ψ' (ψ g y) = Ψ' y + (((i : ℝ), (j : ℝ)), 0) := fun g i j h y => by
    simp [hΨ', h y]
  refine ⟨Ψ', fun g x hx hgx => ?_, fun i j => (hint i j).imp fun g => hadd g i j⟩
  have hlt : ∀ y, |(Ψ' y).2| < 1 → |⟪y, n⟫ - r| < δ := fun y hy => by
    rw [hΨ', hΨ, abs_mul, abs_inv, abs_of_pos hδ] at hy
    simpa using (mul_inv_lt_iff₀ hδ).1 hy
  obtain ⟨h1, h1'⟩ := abs_lt.1 (hlt x hx)
  obtain ⟨h2, h2'⟩ := abs_lt.1 (hlt _ hgx)
  set d := ⟪ψ g 0, n⟫
  obtain ⟨hr0, hr4⟩ := hr
  suffices h : ∀ y, ⟪ψ g y, n⟫ = ⟪y, n⟫ by
    obtain ⟨i, j, hij⟩ := htrans g h
    exact ⟨i, j, hadd g i j hij⟩
  rcases hkind g x with hgxn | hgxn
  · have hd : |d| < 2 * δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have hd0 : d = 0 := by
      by_contra hne
      have hmem : |d| / 2 ∈ Z :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2
        ⟨d, mem_filter.2 ⟨hF.mem_toFinset.2 ⟨by linarith, g, rfl⟩, hne⟩, rfl⟩))
      linarith [Z.min'_le _ hmem]
    intro y
    rcases hinv g with h | h
    · rw [hlin g y, inner_add_left, show ⟪ψ g 0, n⟫ = (0 : ℝ) from hd0, add_zero]
      conv_lhs => rw [← h]
      exact (ψ g).toRealLinearIsometryEquiv.inner_map_map y n
    · -- a reflection that keeps the height of a point fixes the middle plane
      exfalso
      have h3 := (ψ g).toRealLinearIsometryEquiv.inner_map_map x n
      rw [h, inner_neg_right] at h3
      rw [hlin g x, inner_add_left] at hgxn
      have hx0 : ⟪x, n⟫ = (0 : ℝ) := by linarith
      have hmem : |d - 2 * r| / 2 ∈ Z :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨d, hF.mem_toFinset.2 ⟨by linarith, g, rfl⟩, rfl⟩))
      have h5 : |d - 2 * r| / 2 < δ := by
        rw [hd0, zero_sub, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 2 * r)]
        linarith
      linarith [Z.min'_le _ hmem]
  · exfalso
    have hd : |d - 2 * r| < 2 * δ := abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨h3, h4⟩ := abs_lt.1 hd
    have hd1 : |d| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have hmem : |d - 2 * r| / 2 ∈ Z :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨d, hF.mem_toFinset.2 ⟨hd1, g, rfl⟩, rfl⟩))
    linarith [Z.min'_le _ hmem]

end LocalModels
