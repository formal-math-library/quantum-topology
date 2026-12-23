import Canon.Other.Proofs.Lemmas.Manifold.PL
import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Chains of sign cells

The signs of finitely many affine functions cut a set that is closed for their faces and has
bounded cells into open cells. With a point chosen in each cell, every point is in exactly one way
a convex combination of the points of a chain of cells ordered by the face relation.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The signs of finitely many affine functions at a point. -/
noncomputable def signVector (L : Finset (E →ᴬ[ℝ] ℝ)) (y : E) : L → SignType :=
  fun ℓ ↦ SignType.sign ((ℓ : E →ᴬ[ℝ] ℝ) y)

/-- A sign vector is a face of another if each of its non-zero entries agrees with the other. -/
def IsSignFace {ι : Type*} (σ τ : ι → SignType) : Prop :=
  ∀ i, σ i = 0 ∨ σ i = τ i

variable {ι : Type*} {σ τ υ : ι → SignType}

/-- A sign vector is a face of itself. -/
theorem IsSignFace.refl (σ : ι → SignType) : IsSignFace σ σ := fun _ ↦ Or.inr rfl

/-- Faces of faces are faces. -/
theorem IsSignFace.trans (h : IsSignFace σ τ) (h' : IsSignFace τ υ) : IsSignFace σ υ := fun i ↦ by
  rcases h i with h | h
  · exact Or.inl h
  · rcases h' i with h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inr (h.trans h')

/-- A proper face has fewer non-zero entries. -/
theorem IsSignFace.card_lt [Fintype ι] (h : IsSignFace σ τ) (hne : σ ≠ τ) :
    (Finset.univ.filter fun i ↦ σ i ≠ 0).card < (Finset.univ.filter fun i ↦ τ i ≠ 0).card := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hσ : σ i = 0 := (h i).resolve_right hi
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj ↦ ?_).2
    ⟨i, by simpa using fun h' ↦ hi (hσ.trans h'.symm), by simp [hσ]⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact fun hτ ↦ hj ((h j).elim id fun h' ↦ h'.trans hτ)

/-- Among finitely many sign vectors that are pairwise comparable, one has all others as faces. -/
theorem exists_top_signVector [Fintype ι] {V : Type*} {c : V → ι → SignType} {s : Finset V}
    (hs : s.Nonempty) (hch : ∀ u ∈ s, ∀ v ∈ s, IsSignFace (c u) (c v) ∨ IsSignFace (c v) (c u)) :
    ∃ t ∈ s, ∀ v ∈ s, IsSignFace (c v) (c t) := by
  obtain ⟨t, ht, hmax⟩ :=
    s.exists_max_image (fun v ↦ (Finset.univ.filter fun i ↦ c v i ≠ 0).card) hs
  refine ⟨t, ht, fun v hv ↦ (hch v hv t ht).elim id fun h ↦ ?_⟩
  by_cases heq : c t = c v
  · exact heq ▸ IsSignFace.refl _
  · exact absurd (h.card_lt heq) (not_lt.2 (hmax v hv))

/-- A combination with one non-zero weight. -/
theorem sum_single_smul {V : Type*} [Fintype V] [DecidableEq V] (t : V) (a : ℝ) (p : V → E) :
    ∑ v, (Pi.single t a : V → ℝ) v • p v = a • p t := by
  rw [Finset.sum_eq_single t (fun v _ h ↦ by simp [h]) (by simp), Pi.single_eq_same]

variable {L : Finset (E →ᴬ[ℝ] ℝ)}

/-- An affine function along a ray. -/
theorem affine_apply_ray (ℓ : E →ᴬ[ℝ] ℝ) (c y : E) (r : ℝ) :
    ℓ (c + r • (y - c)) = ℓ c + r * (ℓ y - ℓ c) := by
  have h : ∀ x, ℓ x = ℓ.contLinear x + ℓ 0 := fun x ↦ congrFun ℓ.decomp x
  rw [h (c + _), h y, h c]
  simp only [map_add, map_smul, map_sub, smul_eq_mul]
  ring

/-- A convex combination of points of faces of a cell, with a positive share of a point of that
cell, lies in the cell. -/
theorem signVector_sum_eq {V : Type*} [Fintype V] {w : V → ℝ} {p : V → E} {τ : L → SignType}
    (hw₀ : ∀ v, 0 ≤ w v) (hw : ∑ v, w v = 1)
    (hp : ∀ v, w v ≠ 0 → IsSignFace (signVector L (p v)) τ) {t : V} (ht : w t ≠ 0)
    (htop : signVector L (p t) = τ) : signVector L (∑ v, w v • p v) = τ := by
  funext ℓ
  have hℓ : SignType.sign (ℓ.1 (p t)) = τ ℓ := congrFun htop ℓ
  have hv : ∀ v, w v ≠ 0 →
      SignType.sign (ℓ.1 (p v)) = 0 ∨ SignType.sign (ℓ.1 (p v)) = τ ℓ := fun v h ↦ hp v h ℓ
  have hpos : 0 < w t := (hw₀ t).lt_of_ne' ht
  change SignType.sign (ℓ.1 (∑ v, w v • p v)) = τ ℓ
  simp only [affine_map_finsetSum _ _ hw, smul_eq_mul]
  rcases hτ : τ ℓ with _ | _ | _
  · rw [hτ] at hv hℓ
    refine sign_eq_zero_iff.2 (Finset.sum_eq_zero fun v _ ↦ ?_)
    by_cases h : w v = 0
    · simp [h]
    · rw [sign_eq_zero_iff.1 ((hv v h).elim id id), mul_zero]
  · rw [hτ] at hv hℓ
    refine sign_eq_neg_one_iff.2 (Finset.sum_neg' (fun v _ ↦ ?_)
      ⟨t, Finset.mem_univ t, mul_neg_of_pos_of_neg hpos (sign_eq_neg_one_iff.1 hℓ)⟩)
    by_cases h : w v = 0
    · simp [h]
    · refine mul_nonpos_of_nonneg_of_nonpos (hw₀ v) ((hv v h).elim
        (fun e ↦ (sign_eq_zero_iff.1 e).le) fun e ↦ (sign_eq_neg_one_iff.1 e).le)
  · rw [hτ] at hv hℓ
    refine sign_eq_one_iff.2 (Finset.sum_pos' (fun v _ ↦ ?_)
      ⟨t, Finset.mem_univ t, mul_pos hpos (sign_eq_one_iff.1 hℓ)⟩)
    by_cases h : w v = 0
    · simp [h]
    · exact mul_nonneg (hw₀ v) ((hv v h).elim
        (fun e ↦ (sign_eq_zero_iff.1 e).ge) fun e ↦ (sign_eq_one_iff.1 e).le)

/-- A ray starting in a bounded cell through another of its points leaves it at a point of a
proper face. -/
theorem exists_ray_exit {c y : E} (hne : y ≠ c) (hc : signVector L c = signVector L y)
    (hbdd : Bornology.IsBounded {z | signVector L z = signVector L y}) :
    ∃ r : ℝ, 1 < r ∧ IsSignFace (signVector L (c + r • (y - c))) (signVector L y) ∧
      signVector L (c + r • (y - c)) ≠ signVector L y := by
  classical
  let f : L → ℝ → ℝ := fun ℓ r ↦ ℓ.1 c + r * (ℓ.1 y - ℓ.1 c)
  have hf : ∀ (ℓ : L) r, ℓ.1 (c + r • (y - c)) = f ℓ r := fun ℓ r ↦ affine_apply_ray _ _ _ _
  have hsame : ∀ ℓ : L, SignType.sign (ℓ.1 c) = SignType.sign (ℓ.1 y) := fun ℓ ↦ congrFun hc ℓ
  -- the functions which would change sign further along the ray
  let B : Finset L := Finset.univ.filter fun ℓ ↦ ℓ.1 c * (ℓ.1 y - ℓ.1 c) < 0
  have hkey : ∀ ℓ ∉ B, ∀ r, 0 ≤ r → SignType.sign (f ℓ r) = SignType.sign (ℓ.1 y) := by
    intro ℓ hℓ r hr
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hℓ
    rw [← hsame ℓ]
    rcases lt_trichotomy (ℓ.1 c) 0 with h | h | h
    · have hd : ℓ.1 y - ℓ.1 c ≤ 0 := nonpos_of_mul_nonneg_right hℓ h
      rw [sign_neg h, sign_neg]
      change ℓ.1 c + r * _ < 0
      nlinarith
    · have h' := hsame ℓ
      rw [h, sign_zero] at h'
      simp [f, h, sign_eq_zero_iff.1 h'.symm]
    · have hd : 0 ≤ ℓ.1 y - ℓ.1 c := nonneg_of_mul_nonneg_right hℓ h
      rw [sign_pos h, sign_pos]
      change 0 < ℓ.1 c + r * _
      nlinarith
  have hB : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hB
    obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le.1 hbdd)
    have hpos : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (R + ‖c‖ + 1) / ‖y - c‖ ≤ r ∧ 0 ≤ r :=
      ⟨max ((R + ‖c‖ + 1) / ‖y - c‖) 0, le_max_left _ _, le_max_right _ _⟩
    have hmem : signVector L (c + r • (y - c)) = signVector L y := funext fun ℓ ↦ by
      change SignType.sign _ = SignType.sign _
      rw [hf]
      exact hkey ℓ (by simp [hB]) r hr.2
    have h1 := hR _ hmem
    have h2 : r * ‖y - c‖ ≤ ‖c + r • (y - c)‖ + ‖c‖ := by
      have := norm_sub_le (c + r • (y - c)) c
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.2] at this
    rw [div_le_iff₀ hpos] at hr
    linarith [hr.1]
  let s : L → ℝ := fun ℓ ↦ ℓ.1 c / (ℓ.1 c - ℓ.1 y)
  obtain ⟨m, hm, hmin⟩ := B.exists_min_image s hB
  have hB' : ∀ ℓ ∈ B, ℓ.1 c * (ℓ.1 y - ℓ.1 c) < 0 := fun ℓ h ↦ (Finset.mem_filter.1 h).2
  have hfs : ∀ ℓ ∈ B, ∀ r, f ℓ r = (ℓ.1 c - ℓ.1 y) * (s ℓ - r) := by
    intro ℓ hℓ r
    have : ℓ.1 c - ℓ.1 y ≠ 0 := fun h ↦ by
      have := hB' ℓ hℓ
      rw [show ℓ.1 y - ℓ.1 c = 0 by linarith, mul_zero] at this
      exact lt_irrefl _ this
    simp only [f, s]
    field_simp
    ring
  have hsgn : ∀ ℓ ∈ B, (0 < ℓ.1 c ∧ 0 < ℓ.1 c - ℓ.1 y ∧ 0 < ℓ.1 y) ∨
      (ℓ.1 c < 0 ∧ ℓ.1 c - ℓ.1 y < 0 ∧ ℓ.1 y < 0) := by
    intro ℓ hℓ
    have h := hsame ℓ
    rcases mul_neg_iff.1 (hB' ℓ hℓ) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, by linarith, sign_eq_one_iff.1 (h.symm.trans (sign_pos h1))⟩
    · exact .inr ⟨h1, by linarith, sign_eq_neg_one_iff.1 (h.symm.trans (sign_neg h1))⟩
  have hs1 : 1 < s m := by
    rcases hsgn m hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact (one_lt_div h2).2 (by linarith)
    · exact (one_lt_div_of_neg h2).2 (by linarith)
  refine ⟨s m, hs1, fun ℓ ↦ ?_, fun h ↦ ?_⟩
  · change SignType.sign _ = 0 ∨ SignType.sign _ = SignType.sign _
    rw [hf]
    by_cases hℓ : ℓ ∈ B
    · rw [hfs ℓ hℓ]
      rcases (hmin ℓ hℓ).eq_or_lt with h | h
      · exact .inl (by simp [h])
      · rcases hsgn ℓ hℓ with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
        · exact .inr (by rw [sign_pos h3, sign_pos (mul_pos h2 (sub_pos.2 h))])
        · exact .inr (by rw [sign_neg h3, sign_neg (mul_neg_of_neg_of_pos h2 (sub_pos.2 h))])
    · exact .inr (hkey ℓ hℓ _ (by linarith))
  · have h' : SignType.sign (m.1 (c + s m • (y - c))) = SignType.sign (m.1 y) := congrFun h m
    rw [hf, hfs m hm, sub_self, mul_zero, sign_zero, eq_comm, sign_eq_zero_iff] at h'
    rcases hsgn m hm with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ <;> linarith

variable {V : Type*} [Fintype V] {U : Set E} {p : V → E}

/-- A combination of the chosen points over a chain of cells lies in the cell of its top. -/
theorem exists_top_of_chain {w : V → ℝ} (hw₀ : ∀ v, 0 ≤ w v) (hw : ∑ v, w v = 1)
    (hch : ∀ u v, w u ≠ 0 → w v ≠ 0 → IsSignFace (signVector L (p u)) (signVector L (p v)) ∨
      IsSignFace (signVector L (p v)) (signVector L (p u))) :
    ∃ t, w t ≠ 0 ∧ (∀ v, w v ≠ 0 → IsSignFace (signVector L (p v)) (signVector L (p t))) ∧
      signVector L (∑ v, w v • p v) = signVector L (p t) := by
  classical
  obtain ⟨t, ht, htop⟩ := exists_top_signVector (c := fun v ↦ signVector L (p v))
    (s := Finset.univ.filter fun v ↦ w v ≠ 0)
    (by
      by_contra h
      simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Finset.mem_univ,
        not_not, true_imp_iff] at h
      simp [h] at hw)
    fun u hu v hv ↦ hch u v (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2
  have ht' : w t ≠ 0 := (Finset.mem_filter.1 ht).2
  have htop' : ∀ v, w v ≠ 0 → IsSignFace (signVector L (p v)) (signVector L (p t)) :=
    fun v hv ↦ htop v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
  exact ⟨t, ht', htop', signVector_sum_eq hw₀ hw htop' ht' rfl⟩

variable (hbdd : ∀ y ∈ U, Bornology.IsBounded {z | signVector L z = signVector L y})
  (hclosed : ∀ y ∈ U, ∀ z, IsSignFace (signVector L z) (signVector L y) → z ∈ U)
  (hsurj : ∀ y ∈ U, ∃ v, signVector L (p v) = signVector L y)

include hbdd hclosed hsurj in
/-- Every point of the union is a combination of chosen points over a chain of faces of its
cell. -/
theorem exists_weights (y : E) (hy : y ∈ U) : ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧
    (∀ u v, w u ≠ 0 → w v ≠ 0 → IsSignFace (signVector L (p u)) (signVector L (p v)) ∨
      IsSignFace (signVector L (p v)) (signVector L (p u))) ∧
    (∀ v, w v ≠ 0 → IsSignFace (signVector L (p v)) (signVector L y)) ∧
    ∑ v, w v • p v = y := by
  classical
  induction hn : (Finset.univ.filter fun i ↦ signVector L y i ≠ 0).card
    using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    subst hn
    obtain ⟨t, ht⟩ := hsurj y hy
    rcases eq_or_ne y (p t) with rfl | hne
    · refine ⟨Pi.single t 1, fun v ↦ ?_, by simp, fun u v hu hv ↦ ?_, fun v hv ↦ ?_, ?_⟩
      · by_cases h : v = t <;> simp [h]
      · obtain rfl : u = t := by_contra fun h ↦ hu (by simp [h])
        obtain rfl : v = u := by_contra fun h ↦ hv (by simp [h])
        exact .inl (IsSignFace.refl _)
      · obtain rfl : v = t := by_contra fun h ↦ hv (by simp [h])
        exact IsSignFace.refl _
      · simp
    obtain ⟨r, hr, hface, hfne⟩ := exists_ray_exit hne ht (hbdd y hy)
    set z := p t + r • (y - p t) with hz
    obtain ⟨w, hw₀, hw, hch, hle, hwz⟩ :=
      ih _ (hface.card_lt hfne) z (hclosed y hy z hface) rfl
    have hr0 : 0 < r := by linarith
    have hr1 : 0 ≤ 1 - r⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hr.le)
    refine ⟨fun v ↦ r⁻¹ * w v + (Pi.single t (1 - r⁻¹) : V → ℝ) v, fun v ↦ ?_, ?_,
      fun u v hu hv ↦ ?_,
      fun v hv ↦ ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (inv_nonneg.2 hr0.le) (hw₀ v))
        (by by_cases h : v = t <;> simp [h, hr1])
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw]
    · by_cases hu' : u = t
      · subst hu'
        by_cases hv' : v = u
        · exact .inl (hv' ▸ IsSignFace.refl _)
        · exact .inr (ht ▸ (hle v fun h ↦ hv (by simp [h, hv'])).trans hface)
      · have huz := hle u fun h ↦ hu (by simp [h, hu'])
        by_cases hv' : v = t
        · exact .inl (hv' ▸ ht ▸ huz.trans hface)
        · exact hch u v (fun h ↦ hu (by simp [h, hu'])) fun h ↦ hv (by simp [h, hv'])
    · by_cases hv' : v = t
      · exact hv' ▸ ht ▸ IsSignFace.refl _
      · exact (hle v fun h ↦ hv (by simp [h, hv'])).trans hface
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hwz]
      rw [sum_single_smul, hz, smul_add, inv_smul_smul₀ hr0.ne', sub_smul, one_smul]
      abel

/-- Combinations of chosen points over chains of distinct cells are equal only if the weights
are. -/
theorem weights_eq (hinj : Function.Injective fun v ↦ signVector L (p v)) (w w' : V → ℝ)
    (hw₀ : ∀ v, 0 ≤ w v) (hw₀' : ∀ v, 0 ≤ w' v) (hw : ∑ v, w v = 1) (hw' : ∑ v, w' v = 1)
    (hch : ∀ u v, w u ≠ 0 → w v ≠ 0 → IsSignFace (signVector L (p u)) (signVector L (p v)) ∨
      IsSignFace (signVector L (p v)) (signVector L (p u)))
    (hch' : ∀ u v, w' u ≠ 0 → w' v ≠ 0 → IsSignFace (signVector L (p u)) (signVector L (p v)) ∨
      IsSignFace (signVector L (p v)) (signVector L (p u)))
    (heq : ∑ v, w v • p v = ∑ v, w' v • p v) : w = w' := by
  classical
  induction hn : (Finset.univ.filter fun v ↦ w v ≠ 0).card using Nat.strong_induction_on
    generalizing w w' with
  | _ n ih =>
    subst hn
    obtain ⟨t, ht, -, hy⟩ := exists_top_of_chain hw₀ hw hch
    obtain ⟨t', ht', -, hy'⟩ := exists_top_of_chain hw₀' hw' hch'
    obtain rfl : t = t' := hinj (hy.symm.trans ((congrArg (signVector L) heq).trans hy'))
    -- off the top, the remaining weights give a point of a lower cell on the ray
    let rest : (V → ℝ) → V → ℝ := fun u v ↦ if v = t then 0 else (1 - u t)⁻¹ * u v
    have hrest : ∀ u : V → ℝ, (∀ v, 0 ≤ u v) → ∑ v, u v = 1 → u t ≠ 1 →
        (∀ a b, u a ≠ 0 → u b ≠ 0 → IsSignFace (signVector L (p a)) (signVector L (p b)) ∨
          IsSignFace (signVector L (p b)) (signVector L (p a))) →
        0 < 1 - u t ∧ (∀ v, 0 ≤ rest u v) ∧ ∑ v, rest u v = 1 ∧
        (∀ v, rest u v ≠ 0 → u v ≠ 0 ∧ v ≠ t) ∧
        signVector L (∑ v, rest u v • p v) ≠ signVector L (p t) ∧
        ∑ v, rest u v • p v = p t + (1 - u t)⁻¹ • ((∑ v, u v • p v) - p t) := by
      intro u hu₀ hu hut hchu
      have hle : u t ≤ 1 := hu ▸ Finset.single_le_sum (fun v _ ↦ hu₀ v) (Finset.mem_univ t)
      have hpos : 0 < 1 - u t := sub_pos.2 (lt_of_le_of_ne hle hut)
      have hrw : rest u = fun v ↦ (1 - u t)⁻¹ * u v - (Pi.single t ((1 - u t)⁻¹ * u t) : V →
        ℝ) v := by
        funext v
        by_cases hv : v = t <;> simp [rest, hv]
      have h0 : ∀ v, 0 ≤ rest u v := fun v ↦ by
        by_cases hv : v = t <;> simp [rest, hv, mul_nonneg (inv_nonneg.2 hpos.le) (hu₀ v)]
      have h1 : ∑ v, rest u v = 1 := by
        simp only [hrw, Finset.sum_sub_distrib, ← Finset.mul_sum, hu, Finset.sum_pi_single',
          Finset.mem_univ, if_true]
        rw [mul_one]
        field_simp
      have hsupp : ∀ v, rest u v ≠ 0 → u v ≠ 0 ∧ v ≠ t := fun v hv ↦ by
        by_cases hvt : v = t <;> simp_all [rest]
      refine ⟨hpos, h0, h1, hsupp, ?_, ?_⟩
      · obtain ⟨s, hs, -, hys⟩ := exists_top_of_chain h0 h1
          fun a b ha hb ↦ hchu a b (hsupp a ha).1 (hsupp b hb).1
        exact fun h ↦ (hsupp s hs).2 (hinj (hys.symm.trans h))
      · simp only [hrw, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
        rw [sum_single_smul]
        have h := inv_mul_cancel₀ hpos.ne'
        match_scalars <;> linarith
    have hsingle : ∀ u : V → ℝ, (∀ v, 0 ≤ u v) → ∑ v, u v = 1 → u t = 1 →
        u = Pi.single t 1 := by
      intro u hu₀ hu hut
      funext v
      by_cases hv : v = t
      · simp [hv, hut]
      · have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ t)
        rw [hu, hut, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hu₀ v] at this
        simp [hv, this v (Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩)]
    have hray : ∀ a b : ℝ, 0 < a → a < b → ∀ y : E,
        IsSignFace (signVector L (p t + b • (y - p t))) (signVector L (p t)) →
        signVector L (p t + a • (y - p t)) = signVector L (p t) := by
      intro a b ha hab y hface
      have hb : 0 < b := ha.trans hab
      have h := signVector_sum_eq (L := L) (w := ![1 - a / b, a / b])
        (p := ![p t, p t + b • (y - p t)]) (τ := signVector L (p t)) (t := 0)
        (fun v ↦ by
          fin_cases v
          · exact sub_nonneg.2 ((div_le_one hb).2 hab.le)
          · exact (div_pos ha hb).le)
        (by simp)
        (fun v _ ↦ by
          fin_cases v
          · exact IsSignFace.refl _
          · exact hface)
        (sub_ne_zero.2 ((div_lt_one hb).2 hab).ne') rfl
      rw [← h]
      congr 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add,
        smul_smul, div_mul_cancel₀ a hb.ne', sub_smul, one_smul]
      abel
    have hface : ∀ u : V → ℝ, (∀ v, 0 ≤ u v) → ∑ v, u v = 1 → u t ≠ 1 → u t ≠ 0 →
        (∀ a b, u a ≠ 0 → u b ≠ 0 → IsSignFace (signVector L (p a)) (signVector L (p b)) ∨
          IsSignFace (signVector L (p b)) (signVector L (p a))) →
        signVector L (∑ v, u v • p v) = signVector L (p t) →
        IsSignFace (signVector L (∑ v, rest u v • p v)) (signVector L (p t)) := by
      intro u hu₀ hu hut hu0 hchu hyu
      obtain ⟨-, h0, h1, hsupp, -, -⟩ := hrest u hu₀ hu hut hchu
      obtain ⟨s, hs, -, hys⟩ := exists_top_of_chain h0 h1
        fun a b ha hb ↦ hchu a b (hsupp a ha).1 (hsupp b hb).1
      obtain ⟨m, hm, hmtop, hym⟩ := exists_top_of_chain hu₀ hu hchu
      exact hys ▸ hym.symm.trans hyu ▸ hmtop s (hsupp s hs).1
    have hy2 : signVector L (∑ v, w' v • p v) = signVector L (p t) := hy'
    rcases eq_or_ne (w t) 1 with h1 | h1 <;> rcases eq_or_ne (w' t) 1 with h1' | h1'
    · rw [hsingle w hw₀ hw h1, hsingle w' hw₀' hw' h1']
    · obtain ⟨-, -, -, -, hne', hval'⟩ := hrest w' hw₀' hw' h1' hch'
      have hwp : ∑ v, w v • p v = p t := by
        rw [hsingle w hw₀ hw h1, sum_single_smul, one_smul]
      rw [← heq, hwp, sub_self, smul_zero, add_zero] at hval'
      exact absurd (by rw [hval']) hne'
    · obtain ⟨-, -, -, -, hne', hval⟩ := hrest w hw₀ hw h1 hch
      have hwp : ∑ v, w' v • p v = p t := by
        rw [hsingle w' hw₀' hw' h1', sum_single_smul, one_smul]
      rw [heq, hwp, sub_self, smul_zero, add_zero] at hval
      exact absurd (by rw [hval]) hne'
    · obtain ⟨hp1, h0, hs1, hsupp, hne₁, hval⟩ := hrest w hw₀ hw h1 hch
      obtain ⟨hp2, h0', hs1', hsupp', hne₂, hval'⟩ := hrest w' hw₀' hw' h1' hch'
      have hf := hface w hw₀ hw h1 ht hch hy
      have hf' := hface w' hw₀' hw' h1' ht' hch' hy2
      rw [← heq] at hval'
      rw [hval] at hne₁ hf
      rw [hval'] at hne₂ hf'
      have hab : (1 - w t)⁻¹ = (1 - w' t)⁻¹ := by
        rcases lt_trichotomy (1 - w t)⁻¹ (1 - w' t)⁻¹ with h | h | h
        · exact absurd (hray _ _ (inv_pos.2 hp1) h _ hf') hne₁
        · exact h
        · exact absurd (hray _ _ (inv_pos.2 hp2) h _ hf) hne₂
      have hwt : w t = w' t := by linarith [inv_injective hab]
      have hrec := ih _ ?_ (rest w) (rest w') h0 h0' hs1 hs1'
        (fun a b ha hb ↦ hch a b (hsupp a ha).1 (hsupp b hb).1)
        (fun a b ha hb ↦ hch' a b (hsupp' a ha).1 (hsupp' b hb).1)
        (by rw [hval, hval', hwt]) rfl
      · funext v
        by_cases hv : v = t
        · exact hv ▸ hwt
        · have := congrFun hrec v
          simp only [rest, if_neg hv, hwt] at this
          exact mul_left_cancel₀ (inv_ne_zero hp2.ne') this
      · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun v hv ↦ ?_).2
          ⟨t, by simp [ht], by simp [rest]⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact (hsupp v hv).1

end Canon
