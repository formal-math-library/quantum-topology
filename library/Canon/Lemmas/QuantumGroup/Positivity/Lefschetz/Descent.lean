/-
Descent of mixed Hodge–Riemann to nef classes.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.Face
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Descent of the mixed Hodge–Riemann property

If `A / ann C` has the mixed Hodge–Riemann property then so does `A / ann (C c)` for every nef
class `c`, and the graded space of the weight filtration of `c` has hard Lefschetz and
Hodge–Riemann.  The statements are proved together, by induction on the socle degree.

* `HodgeRiemann.IsMixedHR.descent`: the descent.
* `HodgeRiemann.IsMixedHR.hasGradedHL`, `HodgeRiemann.IsMixedHR.hasGradedHR`,
  `HodgeRiemann.IsMixedHR.hasFaceShift`: the properties of the graded space.
-/

namespace HodgeRiemann

open AddMonoidAlgebra (single)
open Filter Topology

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {L : LefschetzAlgebra A} {C c x : A} {K : Set A} {e i k : ℕ}

/-- For a symmetric form a functional that vanishes on the kernel is in the range. -/
theorem mem_range_of_symm {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] Module.Dual ℝ V) (hB : ∀ u v, B u v = B v u) {ψ : Module.Dual ℝ V}
    (hψ : ∀ u, B u = 0 → ψ u = 0) : ψ ∈ LinearMap.range B := by
  have hle : LinearMap.range B ≤ (LinearMap.ker B).dualAnnihilator := by
    rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    rw [hB, LinearMap.mem_ker.1 hv, LinearMap.zero_apply]
  have heq : LinearMap.range B = (LinearMap.ker B).dualAnnihilator := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker B
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker B)
    omega
  rw [heq, Submodule.mem_dualAnnihilator]
  exact fun u hu => hψ u (LinearMap.mem_ker.1 hu)

/-- The mixed Hodge–Riemann property passes to a class of the cone. -/
theorem IsMixedHR.mul_mem_cone (h : IsMixedHR L K C (e + 1)) {l : A} (hl : l ∈ K) :
    IsMixedHR L K (C * l) e := by
  intro i j hij ℓ hℓ x hx
  obtain ⟨h1, h2⟩ := h i (j + 1) (by omega) (Fin.cons l ℓ)
    (Fin.cases (by simpa using hl) (by simpa using hℓ)) x hx
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc] at h1 h2
  refine ⟨fun h0 => ?_, fun l₀ hl₀ h0 => ⟨(h2 l₀ hl₀ h0).1, fun hz => ?_⟩⟩
  · rw [mul_right_comm, h1 h0, zero_mul]
  · rw [mul_right_comm, (h2 l₀ hl₀ h0).2 hz, zero_mul]

/-- The mixed Hodge–Riemann property passes to products of classes of the cone. -/
theorem IsMixedHR.mul_prod :
    ∀ {k : ℕ} {C : A} (ℓ : Fin k → A), (∀ t, ℓ t ∈ K) → IsMixedHR L K C (e + k) →
      IsMixedHR L K (C * ∏ t, ℓ t) e
  | 0, C, ℓ, _, h => by simpa using h
  | k + 1, C, ℓ, hℓ, h => by
    rw [Fin.prod_univ_succ, ← mul_assoc]
    exact IsMixedHR.mul_prod _ (fun t => hℓ t.succ) (IsMixedHR.mul_mem_cone h (hℓ 0))

theorem IsWeightDatum.mul_prod :
    ∀ {k : ℕ} {C : A} (ℓ : Fin k → A), (∀ t, ℓ t ∈ L.gr 1) → IsWeightDatum L C c (e + k) →
      IsWeightDatum L (C * ∏ t, ℓ t) c e
  | 0, C, ℓ, _, hd => by simpa using hd
  | k + 1, C, ℓ, hℓ, hd => by
    rw [Fin.prod_univ_succ, ← mul_assoc]
    exact IsWeightDatum.mul_prod _ (fun t => hℓ t.succ) (IsWeightDatum.mul_class hd (hℓ 0))

namespace IsWeightDatum

/-- Semidefiniteness at the boundary, as a limit from the cone. -/
theorem semidefinite_boundary {r : ℕ} (hK : IsOpenCone L K)
    (hd : IsWeightDatum L C c (2 * i + (r + 1))) (h : IsMixedHR L K C (2 * i + (r + 1)))
    (hc : IsNef L K c) {l : A} (hl : l ∈ K)
    (hHL : 1 ≤ i → HasGradedHL L K (C * l * l) c (2 * i + (r + 1) - 2))
    (hx : x ∈ L.gr i) (h0 : C * c * l * x = 0) :
    0 ≤ (-1) ^ i * L.deg (C * c ^ (r + 1) * x * x) := by
  have hl1 := hK.subset hl
  have hpow : ∀ (s : ℝ) (p : ℕ),
      C * (c + s • l) ^ (p + 1) * l * x = s ^ (p + 1) • (C * l ^ (p + 2) * x) := by
    intro s p
    induction p with
    | zero =>
      rw [pow_one, pow_one, mul_add, add_mul, add_mul, h0, zero_add]
      simp only [mul_smul_comm, smul_mul_assoc]
      congr 1
      ring
    | succ p ih =>
      rw [pow_succ', show C * ((c + s • l) * (c + s • l) ^ (p + 1)) * l * x =
        (c + s • l) * (C * (c + s • l) ^ (p + 1) * l * x) by ring, ih, mul_smul_comm, add_mul,
        show c * (C * l ^ (p + 2) * x) = l ^ (p + 1) * (C * c * l * x) by ring, h0, mul_zero,
        zero_add, smul_mul_assoc, smul_smul, ← pow_succ]
      congr 1
      ring
  suffices H : ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 (L.deg (C * c ^ (r + 1) * x * x))) ∧
      ∀ᶠ t in 𝓝[>] 0, 0 ≤ (-1) ^ i * g t by
    obtain ⟨g, hg, hev⟩ := H
    exact ge_of_tendsto (hg.const_mul _) hev
  have hcone : ∀ t : ℝ, 0 < t → c + t ^ 2 • l ∈ K := fun t ht => by
    simpa using hc.2 1 zero_le_one _ (hK.smul_mem _ (pow_pos ht 2) l hl)
  have hHR : ∀ t : ℝ, 0 < t → ∀ p ∈ L.gr i, C * (c + t ^ 2 • l) ^ (r + 1) * l * p = 0 →
      0 ≤ (-1) ^ i * L.deg (C * (c + t ^ 2 • l) ^ (r + 1) * p * p) := fun t ht p hp hp0 => by
    have := ((h i (r + 1) rfl (fun _ => c + t ^ 2 • l) (fun _ => hcone t ht) p hp).2 l hl
      (by simpa using hp0)).1
    simpa using this
  have hcont : Continuous fun t : ℝ =>
      L.deg (C * (c + t ^ 2 • l) ^ (r + 1) * x * x) := by
    have hexp : ∀ t : ℝ, L.deg (C * (c + t ^ 2 • l) ^ (r + 1) * x * x) =
        ∑ a ∈ Finset.range (r + 1 + 1), (t ^ 2) ^ a *
          L.deg (C * (c ^ (r + 1 - a) * l ^ a * ((r + 1).choose a : A)) * x * x) := fun t => by
      rw [add_comm c, add_pow]
      simp only [Finset.mul_sum, Finset.sum_mul, map_sum, smul_pow, smul_mul_assoc, mul_smul_comm,
        map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ => by ring_nf
    simp only [hexp]
    fun_prop
  rcases i with _ | i
  · refine ⟨_, tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine hHR t ht x hx ?_
    rw [hpow, L.eq_zero_of_dim_lt (L.mul_mem (L.mul_mem hd.base_mem
      (n := r + 2) (b := l ^ (r + 2)) ?_) hx) (by have := hd.le_dim; omega), smul_zero]
    exact (IsWeightDatum.pow_mem ⟨hd.le_dim, hd.base_mem, hl1⟩ :)
  -- the correction `z` solves `(c + t² l) ^ (r + 1) z = t ^ (2 r + 2) l ^ r x` modulo `C l²`
  have he : 2 * (i + 1) + (r + 1) - 2 = 2 * i + (r + 1) := by omega
  have hd' : IsWeightDatum L (C * l * l) c (2 * i + (r + 1)) := by
    refine IsWeightDatum.mul_class (IsWeightDatum.mul_class ?_ hl1) hl1
    rwa [show 2 * i + (r + 1) + 1 + 1 = 2 * (i + 1) + (r + 1) by omega]
  have hHL' := hHL (by omega)
  rw [he] at hHL'
  have hlr : l ^ r ∈ L.gr r := (IsWeightDatum.pow_mem ⟨hd.le_dim, hd.base_mem, hl1⟩ :)
  have hξ : l ^ r * x ∈ weightPiece L (C * l * l) c 0 (r + 1 + i) := by
    refine mem_weightPiece_zero ?_ ?_
    · rw [show r + 1 + i = r + (i + 1) by omega]
      exact L.mul_mem hlr hx
    · rw [show C * l * l * c * (l ^ r * x) = l ^ (r + 1) * (C * c * l * x) by ring, h0, mul_zero]
  obtain ⟨ι, _, b, hb, hmono⟩ := hd'.exists_gradedBasis i
  obtain ⟨s, hs, heq, -, -⟩ := hd'.exists_solution (q := r + 1) rfl
    ((gradedOperator_isGradedMultiplier hd' hl1).pow _) (hHL' l hl i _ rfl) hb hmono
    (P := single 0 (l ^ r * x)) (single_mem_gradedClasses hξ)
  set Φ : ℝ → ℝ := fun t => ∑ j, s j t *
    L.deg (C * l * l * evalInv t (single 0 (l ^ r * x) * b j)) with hΦdef
  have hΦ : ContinuousAt Φ 0 := tendsto_finsetSum _ fun j _ =>
    (hs j).mul (continuousAt_deg_evalInv_mul (single_mem_gradedClasses hξ) (hb.mem j))
  refine ⟨fun t => L.deg (C * (c + t ^ 2 • l) ^ (r + 1) * x * x) - (t ^ 2) ^ (r + 1) * Φ t,
    ?_, ?_⟩
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa [Pi.sub_def, Pi.mul_def, Pi.pow_def] using (hcont.continuousAt.sub
      (((continuous_pow 2).pow (r + 1)).continuousAt.mul hΦ)).tendsto
  filter_upwards [self_mem_nhdsWithin, heq.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)]
    with t ht hsol
  have ht0 : t ≠ 0 := ne_of_gt ht
  set z := evalInv t (∑ j, s j t • b j) with hzdef
  set S := (c + t ^ 2 • l) ^ (r + 1) with hS
  have hev : S = (t ^ 2) ^ (r + 1) • evalInv t (gradedOperator c l ^ (r + 1)) := by
    rw [evalInv_pow ht0, ← smul_pow, evalInv_gradedOperator ht0]
  have hz : C * l * l * (S * z) = (t ^ 2) ^ (r + 1) • (C * l * l * (l ^ r * x)) := by
    rw [map_sub, mul_sub, sub_eq_zero, evalInv_mul ht0, evalInv_single, neg_zero, zpow_zero,
      one_smul] at hsol
    rw [hev, smul_mul_assoc, mul_smul_comm, hsol]
  have hzmem : z ∈ L.gr i := evalInv_mem (hb.sum_mem fun j => s j t) t
  have hp0 : C * S * l * (x - l * z) = 0 := by
    rw [mul_sub, show C * S * l * (l * z) = C * l * l * (S * z) by ring, hz, hS, hpow,
      show C * l * l * (l ^ r * x) = C * l ^ (r + 2) * x by ring, sub_self]
  have hlz : l * z ∈ L.gr (i + 1) := by
    rw [Nat.add_comm i 1]
    exact L.mul_mem hl1 hzmem
  have hval : L.deg (C * S * x * x) - (t ^ 2) ^ (r + 1) * Φ t =
      L.deg (C * S * (x - l * z) * (x - l * z)) := by
    have hsplit : C * S * x * x = C * S * (x - l * z) * (x - l * z) +
        (C * S * l * (x - l * z) * z + C * S * l * (x - l * z) * z + C * l * l * (S * z) * z) := by
      ring
    rw [hsplit, hp0, hz, zero_mul, zero_add, zero_add, map_add, smul_mul_assoc, map_smul,
      smul_eq_mul]
    have hΦz : L.deg (C * l * l * (l ^ r * x) * z) = Φ t := by
      simp only [hΦdef, hzdef, evalInv_mul ht0, evalInv_single, neg_zero, zpow_zero, one_smul,
        map_sum, map_smul, Finset.mul_sum, mul_smul_comm, smul_eq_mul, mul_assoc]
    rw [hΦz]
    ring
  rw [hval]
  exact hHR t ht _ (sub_mem hx hlz) hp0

/-- The inductive step of the descent. -/
theorem descent_step (hK : IsOpenCone L K) (hd : IsWeightDatum L C c (e + 1))
    (h : IsMixedHR L K C (e + 1)) (hc : IsNef L K c)
    (ih : ∀ e' < e + 1, ∀ C', IsWeightDatum L C' c e' → IsMixedHR L K C' e' →
      HasGradedHL L K C' c e' ∧ ∀ e'', e'' + 1 = e' → IsMixedHR L K (C' * c) e'') :
    IsMixedHR L K (C * c) e := by
  have := L.finite
  have hprodmem : ∀ {k : ℕ} (ℓ : Fin k → A), (∀ t, ℓ t ∈ K) → ∏ t, ℓ t ∈ L.gr k :=
    fun ℓ hℓ => L.prod_mem fun t => hK.subset (hℓ t)
  -- hard Lefschetz in degree `i` for at least two slots
  have hHL2 : ∀ i k, 2 * i + (k + 2) = e → ∀ ℓ : Fin (k + 2) → A, (∀ t, ℓ t ∈ K) →
      ∀ x ∈ L.gr i, C * c * (∏ t, ℓ t) * x = 0 → C * c * x = 0 := by
    intro i k hik ℓ hℓ x hx h0
    have hC1 := hd.mul_class (hK.subset (hℓ 0))
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨2 * i + k + 1, by omega⟩
    have hdesc := (ih (e' + 1) (by omega) _ hC1 (h.mul_mem_cone (hℓ 0))).2 e' rfl
    have h1 := (hdesc i (k + 1) (by omega) _ (fun t => hℓ t.succ) x hx).1 (by
      rw [Fin.prod_univ_succ] at h0
      rw [← h0]
      ring)
    have h2 := (h (i + 1) (k + 1) (by omega) (fun _ => ℓ 0) (fun _ => hℓ 0) (c * x)
      (by rw [Nat.add_comm i 1]; exact L.mul_mem hd.class_mem hx)).1
    rw [mul_assoc C c x]
    refine h2 ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show C * ℓ 0 ^ (k + 1) * (c * x) = ℓ 0 ^ k * (C * ℓ 0 * c * x) by ring, h1, mul_zero]
  have hsemi : ∀ {i k : ℕ}, 2 * i + k = e → ∀ ℓ : Fin k → A, (∀ t, ℓ t ∈ K) → ∀ l₀ ∈ K,
      ∀ x ∈ L.gr i, C * c * (∏ t, ℓ t) * l₀ * x = 0 →
        0 ≤ (-1) ^ i * L.deg (C * c * (∏ t, ℓ t) * x * x) := by
    intro i k hik ℓ hℓ l₀ hl₀ x hx h0
    have he : e + 1 = 2 * i + (0 + 1) + k := by omega
    have hd1 : IsWeightDatum L (C * ∏ t, ℓ t) c (2 * i + (0 + 1)) :=
      IsWeightDatum.mul_prod ℓ (fun t => hK.subset (hℓ t)) (he ▸ hd)
    have h1 : IsMixedHR L K (C * ∏ t, ℓ t) (2 * i + (0 + 1)) :=
      IsMixedHR.mul_prod ℓ hℓ (he ▸ h)
    have := semidefinite_boundary hK hd1 h1 hc hl₀ (fun hi => ?_) hx
      (by rw [← h0]; ring)
    · rw [zero_add, pow_one, show C * (∏ t, ℓ t) * c = C * c * ∏ t, ℓ t by ring] at this
      exact this
    · have he2 : 2 * i + (0 + 1) = 2 * i + (0 + 1) - 2 + 1 + 1 := by omega
      exact (ih _ (by omega) _
        (((he2 ▸ hd1 :) : IsWeightDatum L _ c (2 * i + (0 + 1) - 2 + 1 + 1)).mul_class
          (hK.subset hl₀) |>.mul_class (hK.subset hl₀))
        (((he2 ▸ h1 :) : IsMixedHR L K _ (2 * i + (0 + 1) - 2 + 1 + 1)).mul_mem_cone hl₀
          |>.mul_mem_cone hl₀)).1
  have hHL : ∀ i k, 2 * i + k = e → ∀ ℓ : Fin k → A, (∀ t, ℓ t ∈ K) → ∀ x ∈ L.gr i,
      C * c * (∏ t, ℓ t) * x = 0 → C * c * x = 0 := by
    intro i k hik ℓ hℓ x hx h0
    rcases k with _ | _ | k
    · simpa using h0
    · have hl := hℓ 0
      have h0' : C * c * ℓ 0 * x = 0 := by simpa using h0
      have he : e + 1 = 2 * i + (1 + 1) := by omega
      have hs := semidefinite_boundary hK (he ▸ hd) (he ▸ h) hc hl (fun hi => ?_) hx h0'
      · have hy : c * x ∈ L.gr (i + 1) := by
          rw [Nat.add_comm i 1]
          exact L.mul_mem hd.class_mem hx
        have hyR := (h (i + 1) 0 (by omega) Fin.elim0 (fun t => t.elim0) (c * x) hy).2 _ hl
          (by simpa [mul_assoc, mul_left_comm _ c] using h0')
        rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
          show C * (c * x) * (c * x) = C * c ^ (1 + 1) * x * x by ring, pow_succ, mul_neg_one,
          neg_mul] at hyR
        rw [mul_assoc]
        refine hyR.2 ?_
        have := le_antisymm (a := (-1 : ℝ) ^ i * L.deg (C * c ^ (1 + 1) * x * x))
          (by linarith [hyR.1]) hs
        simpa using this
      · have he2 : e + 1 = 2 * i + (1 + 1) - 2 + 1 + 1 := by omega
        exact (ih _ (by omega) _
          (((he2 ▸ hd :) : IsWeightDatum L C c (2 * i + (1 + 1) - 2 + 1 + 1)).mul_class
            (hK.subset hl) |>.mul_class (hK.subset hl))
          (((he2 ▸ h :) : IsMixedHR L K C (2 * i + (1 + 1) - 2 + 1 + 1)).mul_mem_cone hl
            |>.mul_mem_cone hl)).1
    · exact hHL2 i k hik ℓ hℓ x hx h0
  intro i k hik ℓ hℓ x hx
  set P := ∏ t, ℓ t with hP
  refine ⟨hHL i k hik ℓ hℓ x hx, fun l₀ hl₀ h0 => ⟨hsemi hik ℓ hℓ l₀ hl₀ x hx h0, fun hzero => ?_⟩⟩
  refine hHL i k hik ℓ hℓ x hx ?_
  have hdeg : C * c * P * x ∈ L.gr (L.dim - (e + 1) + 1 + k + i) :=
    L.mul_mem (L.mul_mem (L.mul_mem hd.base_mem hd.class_mem) (hprodmem ℓ hℓ)) hx
  refine L.eq_zero_of_deg_mul_eq_zero hdeg (m := i) (by have := hd.le_dim; omega) fun w hw => ?_
  have hprim : ∀ p ∈ L.gr i, C * c * P * l₀ * p = 0 → L.deg (C * c * P * x * p) = 0 := by
    intro p hp hp0
    have hineq : ∀ s : ℝ, 0 ≤ s * ((-1) ^ i * (2 * L.deg (C * c * P * x * p))) +
        s * s * ((-1) ^ i * L.deg (C * c * P * p * p)) := fun s => by
      have h1 := hsemi hik ℓ hℓ l₀ hl₀ (x + s • p) (add_mem hx (Submodule.smul_mem _ s hp))
        (by rw [mul_add, mul_smul_comm, hp0, smul_zero, add_zero]; exact h0)
      rw [show C * c * P * (x + s • p) * (x + s • p) = C * c * P * x * x +
        s • (C * c * P * x * p) + s • (C * c * P * x * p) + (s * s) • (C * c * P * p * p) by
          simp only [Algebra.smul_def, map_mul]; ring] at h1
      simp only [map_add, map_smul, hzero, smul_eq_mul] at h1
      linarith
    simpa using eq_zero_of_quadratic_nonneg hineq
  rcases i with _ | i
  · exact hprim w hw (L.eq_zero_of_dim_lt (L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem hd.base_mem
      hd.class_mem) (hprodmem ℓ hℓ)) (hK.subset hl₀)) hw) (by have := hd.le_dim; omega))
  -- split `w` into a primitive class and a multiple of `l₀`
  set B : L.gr i →ₗ[ℝ] Module.Dual ℝ (L.gr i) :=
    ((LinearMap.mul ℝ A).compr₂ L.deg).compl₁₂
      ((LinearMap.mulLeft ℝ (C * c * P * l₀ * l₀)) ∘ₗ (L.gr i).subtype) (L.gr i).subtype with hB
  set ψ : Module.Dual ℝ (L.gr i) :=
    L.deg ∘ₗ LinearMap.mulLeft ℝ (C * c * P * l₀ * w) ∘ₗ (L.gr i).subtype with hψ
  obtain ⟨⟨z, hz⟩, hBz⟩ := mem_range_of_symm B
    (fun u v => by simp [hB]; ring_nf) (ψ := ψ) fun u hu => by
      have hu0 : C * c * P * l₀ * l₀ * (u : A) = 0 :=
        L.eq_zero_of_deg_mul_eq_zero (m := i)
          (L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem hd.base_mem hd.class_mem)
            (hprodmem ℓ hℓ)) (hK.subset hl₀)) (hK.subset hl₀)) u.2)
          (by have := hd.le_dim; omega)
          fun v hv => by simpa [hB, mul_assoc] using LinearMap.congr_fun hu ⟨v, hv⟩
      have hu1 := hHL2 i k (by omega) (Fin.cons l₀ (Fin.cons l₀ ℓ))
        (Fin.cases (by simpa using hl₀) (Fin.cases (by simpa using hl₀) (by simpa using hℓ)))
        u u.2 (by
          simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hP]
          rw [← hu0]; ring)
      simp only [hψ, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply]
      rw [show C * c * P * l₀ * w * (u : A) = P * l₀ * w * (C * c * u) by ring, hu1, mul_zero,
        map_zero]
  have hlz : l₀ * z ∈ L.gr (i + 1) := by
    rw [Nat.add_comm i 1]
    exact L.mul_mem (hK.subset hl₀) hz
  have hp0 : C * c * P * l₀ * (w - l₀ * z) = 0 := by
    refine L.eq_zero_of_deg_mul_eq_zero (m := i) (L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem
      hd.base_mem hd.class_mem) (hprodmem ℓ hℓ)) (hK.subset hl₀)) (sub_mem hw hlz))
      (by have := hd.le_dim; omega) fun v hv => ?_
    have h2 : L.deg (C * c * P * l₀ * l₀ * z * v) = L.deg (C * c * P * l₀ * w * v) := by
      simpa [hB, hψ, mul_assoc] using LinearMap.congr_fun hBz ⟨v, hv⟩
    rw [show C * c * P * l₀ * (w - l₀ * z) * v =
      C * c * P * l₀ * w * v - C * c * P * l₀ * l₀ * z * v by ring, map_sub, h2, sub_self]
  have h3 := hprim _ (sub_mem hw hlz) hp0
  rwa [mul_sub, show C * c * P * x * (l₀ * z) = C * c * P * l₀ * x * z by ring, h0, zero_mul,
    sub_zero] at h3

/-- The properties of the graded space, together with the descent. -/
theorem boundary (hK : IsOpenCone L K) (hc : IsNef L K c) :
    ∀ e C, IsWeightDatum L C c e → IsMixedHR L K C e →
      (HasGradedHL L K C c e ∧ HasGradedHR L K C c e ∧ HasFaceShift L K C c) ∧
        ∀ e', e' + 1 = e → IsMixedHR L K (C * c) e' := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro C hd h
  have hdesc : ∀ e', e' + 1 = e → IsMixedHR L K (C * c) e' := by
    rintro e' rfl
    exact descent_step hK hd h hc fun e'' he'' C' hd' h' =>
      ⟨(ih e'' he'' C' hd' h').1.1, (ih e'' he'' C' hd' h').2⟩
  have hbelow : ∀ e', e' + 1 = e → ∀ l, l = c ∨ l ∈ K →
      HasGradedHR L K (C * l) c e' ∧ HasFaceShift L K (C * l) c := by
    rintro e' rfl l hl
    have hl1 : l ∈ L.gr 1 := hl.elim (fun h => h ▸ hd.class_mem) fun h => hK.subset h
    have hh : IsMixedHR L K (C * l) e' :=
      hl.elim (fun h' => h' ▸ hdesc e' rfl) h.mul_mem_cone
    exact (ih e' (by omega) _ (hd.mul_class hl1) hh).1.2
  have hHL := hd.hasGradedHL hK h fun e' he =>
    ⟨(hbelow e' he c (Or.inl rfl)).1, fun l hl => (hbelow e' he l (Or.inr hl)).1⟩
  have hHR := hd.hasGradedHR hK h hc hHL
  exact ⟨⟨hHL, hHR, hd.hasFaceShift hK h hHL hHR fun e' he =>
    ⟨(hbelow e' he c (Or.inl rfl)).2, fun l hl => (hbelow e' he l (Or.inr hl)).2⟩⟩, hdesc⟩

end IsWeightDatum

variable {m : ℕ}

theorem isWeightDatum_of_mem (hC : C ∈ L.gr m) (hm : m + e = L.dim) (hc : c ∈ L.gr 1) :
    IsWeightDatum L C c e :=
  ⟨by omega, by rwa [show L.dim - e = m by omega], hc⟩

/-- The mixed Hodge–Riemann property descends to nef classes. -/
theorem IsMixedHR.descent (hK : IsOpenCone L K) (hC : C ∈ L.gr m) (hm : m + (e + 1) = L.dim)
    (h : IsMixedHR L K C (e + 1)) (hc : IsNef L K c) : IsMixedHR L K (C * c) e :=
  (IsWeightDatum.boundary hK hc _ _ (isWeightDatum_of_mem hC hm hc.1) h).2 e rfl

/-- Hard Lefschetz on the graded space at a nef class. -/
theorem IsMixedHR.hasGradedHL (hK : IsOpenCone L K) (hd : IsWeightDatum L C c e)
    (h : IsMixedHR L K C e) (hc : IsNef L K c) : HasGradedHL L K C c e :=
  (IsWeightDatum.boundary hK hc _ _ hd h).1.1

/-- Hodge–Riemann on the graded space at a nef class. -/
theorem IsMixedHR.hasGradedHR (hK : IsOpenCone L K) (hd : IsWeightDatum L C c e)
    (h : IsMixedHR L K C e) (hc : IsNef L K c) : HasGradedHR L K C c e :=
  (IsWeightDatum.boundary hK hc _ _ hd h).1.2.1

/-- Classes of the face of a nef class raise its weights by two. -/
theorem IsMixedHR.hasFaceShift (hK : IsOpenCone L K) (hd : IsWeightDatum L C c e)
    (h : IsMixedHR L K C e) (hc : IsNef L K c) : HasFaceShift L K C c :=
  (IsWeightDatum.boundary hK hc _ _ hd h).1.2.2

end HodgeRiemann
