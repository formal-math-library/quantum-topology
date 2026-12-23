import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Regions

/-!
# The level set inside a simplex, projected onto the boundary

Along a segment from the barycentre of a simplex height and drop grow linearly, so a point of
height `c` is projected to one boundary point of height at least `c`. The part of drop at most `d`
becomes the boundary of the simplex less the points of height under `c` and those where `c` times
the drop exceeds `d` times the height; where a coordinate vanishes the projection is the identity.

## Main definitions

* `Canon.CraneYetter.blockExterior`: the projected part;
* `Canon.CraneYetter.simplexProj`: the projection, and `levelPoint`, its inverse;
* `Canon.CraneYetter.simplexHomeomorph`: the part inside a simplex as the projected part.

## Main results

* `Canon.CraneYetter.simplexHomeomorph_apply`;
* `Canon.CraneYetter.eq_zero_iff_simplexProj`: the faces;
* `Canon.CraneYetter.drop_eq_iff_simplexProj`: the rims of the parts over the triangles.
-/

open Finset

noncomputable section

namespace Canon.CraneYetter

variable {ι : Type*} [Fintype ι]

/-- The boundary of a simplex less the neighbourhood of its graph of centres of facets and of
triangles. -/
def blockExterior (c d : ℝ) : Set (ι → ℝ) :=
  {y | y ∈ stdSimplex ℝ ι ∧ (∃ i, y i = 0) ∧ c ≤ height y ∧ c * drop y ≤ d * height y}

/-- The points of a simplex of height `c` and drop at most `d`. -/
def simplexRegion (c d : ℝ) : Set (ι → ℝ) :=
  {x | x ∈ stdSimplex ℝ ι ∧ height x = c ∧ drop x ≤ d}

/-- The least coordinate. -/
def least (x : ι → ℝ) : ℝ := ranked (Fintype.card ι - 1) x

/-- The radial projection from the barycentre onto the boundary. -/
def simplexProj (x : ι → ℝ) (i : ι) : ℝ := (x i - least x) / (1 - Fintype.card ι * least x)

/-- The point of height `c` on the segment from the barycentre. -/
def levelPoint (c : ℝ) (y : ι → ℝ) (i : ι) : ℝ :=
  c / height y * y i + (1 - c / height y) / Fintype.card ι

variable {c d : ℝ} {x y : ι → ℝ}

/-- The least coordinate is at most each, and is one of them. -/
theorem least_le (hι : 0 < Fintype.card ι) (x : ι → ℝ) :
    (∀ i, least x ≤ x i) ∧ ∃ i, x i = least x := by
  have hk : Fintype.card ι - 1 + 1 ≤ Fintype.card ι := by omega
  obtain ⟨s, hs, h⟩ := (le_ranked_iff hk).1 (le_refl (least x))
  have hu : s = univ := eq_univ_of_card _ (by omega)
  obtain ⟨i, -, hi⟩ := (ranked_le_iff hk).1 (le_refl (least x)) univ (by rw [card_univ]; omega)
  exact ⟨fun i => h i (hu ▸ mem_univ i), i, hi.antisymm (h i (hu ▸ mem_univ i))⟩

/-- Non-negative coordinates one of which is zero have least zero. -/
theorem least_eq_zero (h0 : ∀ i, 0 ≤ x i) {i : ι} (hi : x i = 0) : least x = 0 := by
  obtain ⟨hle, j, hj⟩ := least_le (Fintype.card_pos_iff.2 ⟨i⟩) x
  exact le_antisymm (hi ▸ hle i) (hj ▸ h0 j)

/-- The least coordinate is continuous. -/
theorem continuous_least : Continuous (least : (ι → ℝ) → ℝ) := continuous_ranked _

/-- Coordinates with positive height are not all equal. -/
theorem card_mul_least_lt_one (hι : 3 ≤ Fintype.card ι) (hx : x ∈ stdSimplex ℝ ι)
    (hh : 0 < height x) : (Fintype.card ι : ℝ) * least x < 1 := by
  obtain ⟨hle, -⟩ := least_le (by omega) x
  refine lt_of_le_of_ne ?_ fun he => ?_
  · have := card_nsmul_le_sum univ x (least x) fun i _ => hle i
    rwa [nsmul_eq_mul, card_univ, hx.2] at this
  · have hall : ∀ i, x i = least x := fun i => by
      have := (sum_eq_sum_iff_of_le (s := univ) (f := fun _ => least x) (g := x)
        fun i _ => hle i).1 (by rw [sum_const, nsmul_eq_mul, card_univ, hx.2, he])
      exact (this i (mem_univ i)).symm
    have hx0 : x = fun i => (0 : ℝ) * x i + least x := funext fun i => by simp [hall i]
    rw [hx0, height_smul_add hι le_rfl, zero_mul] at hh
    exact lt_irrefl _ hh

/-- Height and drop of the projection. -/
theorem height_drop_simplexProj (hι : 4 ≤ Fintype.card ι)
    (ht : (Fintype.card ι : ℝ) * least x < 1) :
    height (simplexProj x) = height x / (1 - Fintype.card ι * least x) ∧
      drop (simplexProj x) = drop x / (1 - Fintype.card ι * least x) := by
  have h : simplexProj x = fun i => (1 - Fintype.card ι * least x)⁻¹ * x i +
      -(least x / (1 - Fintype.card ι * least x)) := funext fun i => by
    rw [simplexProj, sub_div]; ring
  have ht' : 0 ≤ (1 - (Fintype.card ι : ℝ) * least x)⁻¹ := inv_nonneg.2 (by linarith)
  rw [h, height_smul_add (by omega) ht', drop_smul_add hι ht']
  constructor <;> ring

/-- The projection of a point of height `c` lies in the projected part. -/
theorem simplexProj_mem (hι : 4 ≤ Fintype.card ι) (hc : 0 < c) (hx : x ∈ simplexRegion c d) :
    simplexProj x ∈ blockExterior c d := by
  obtain ⟨hx, hh, hd⟩ := hx
  obtain ⟨hle, j, hj⟩ := least_le (by omega) x
  have ht := card_mul_least_lt_one (by omega) hx (hh ▸ hc)
  have htp : 0 < 1 - (Fintype.card ι : ℝ) * least x := by linarith
  have hm : 0 ≤ least x := hj ▸ hx.1 j
  obtain ⟨hg, hdr⟩ := height_drop_simplexProj hι ht
  refine ⟨⟨fun i => div_nonneg (by linarith [hle i]) htp.le, ?_⟩, ⟨j, ?_⟩, ?_, ?_⟩
  · simp only [simplexProj, ← sum_div, sum_sub_distrib, hx.2, sum_const, card_univ, nsmul_eq_mul]
    exact div_self htp.ne'
  · rw [simplexProj, hj, sub_self, zero_div]
  · rw [hg, hh, le_div_iff₀ htp]
    exact mul_le_of_le_one_right hc.le (by nlinarith)
  · rw [hg, hdr, hh, ← mul_div_assoc, ← mul_div_assoc, mul_comm d]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc.le) htp.le

/-- Height and drop of the point of height `c`. -/
theorem height_drop_levelPoint (hι : 4 ≤ Fintype.card ι) (hc : 0 < c) (hy : c ≤ height y) :
    height (levelPoint c y) = c ∧ drop (levelPoint c y) = c * drop y / height y := by
  have hg : 0 < height y := hc.trans_le hy
  have h : levelPoint c y = fun i => c / height y * y i + (1 - c / height y) / Fintype.card ι :=
    rfl
  rw [h, height_smul_add (by omega) (div_pos hc hg).le, drop_smul_add hι (div_pos hc hg).le]
  exact ⟨div_mul_cancel₀ c hg.ne', by rw [div_mul_eq_mul_div]⟩

/-- The point of height `c` over a point of the projected part lies in the part. -/
theorem levelPoint_mem (hι : 4 ≤ Fintype.card ι) (hc : 0 < c) (hy : y ∈ blockExterior c d) :
    levelPoint c y ∈ simplexRegion c d := by
  obtain ⟨hy, -, hg, hd⟩ := hy
  have hgp : 0 < height y := hc.trans_le hg
  obtain ⟨hh, hdr⟩ := height_drop_levelPoint hι hc hg
  have hs : c / height y ≤ 1 := (div_le_one hgp).2 hg
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  refine ⟨⟨fun i => add_nonneg (mul_nonneg (div_pos hc hgp).le (hy.1 i))
    (div_nonneg (by linarith) hn.le), ?_⟩, hh, ?_⟩
  · simp only [levelPoint, sum_add_distrib, ← mul_sum, hy.2, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  · rwa [hdr, div_le_iff₀ hgp]

/-- The projection of the point of height `c` is the point one started from. -/
theorem simplexProj_levelPoint (hc : 0 < c) (hy : y ∈ blockExterior c d) :
    simplexProj (levelPoint c y) = y := by
  obtain ⟨hy, ⟨j, hj⟩, hg, -⟩ := hy
  have hgp : 0 < height y := hc.trans_le hg
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨j⟩
  have hn' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hl : least (levelPoint c y) = (1 - c / height y) / Fintype.card ι := by
    rw [least, show levelPoint c y = fun i => c / height y * y i +
      (1 - c / height y) / Fintype.card ι from rfl,
      ranked_smul_add (by omega) (div_pos hc hgp).le,
      show ranked (Fintype.card ι - 1) y = 0 from least_eq_zero hy.1 hj]
    ring
  funext i
  rw [simplexProj, hl, mul_div_cancel₀ _ hn']
  simp only [levelPoint, sub_sub_cancel, add_sub_cancel_right]
  rw [mul_div_cancel_left₀ _ (div_pos hc hgp).ne']

/-- The point of height `c` over the projection is the point one started from. -/
theorem levelPoint_simplexProj (hι : 4 ≤ Fintype.card ι) (hc : 0 < c)
    (hx : x ∈ simplexRegion c d) : levelPoint c (simplexProj x) = x := by
  obtain ⟨hx, hh, -⟩ := hx
  have ht := card_mul_least_lt_one (by omega) hx (hh ▸ hc)
  have htp : 1 - (Fintype.card ι : ℝ) * least x ≠ 0 := by linarith
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card ι ≠ 0 by omega)
  funext i
  rw [levelPoint, (height_drop_simplexProj hι ht).1, hh, div_div_cancel₀ hc.ne', simplexProj,
    mul_div_cancel₀ _ htp]
  field_simp
  ring

/-- Where a coordinate vanishes the projection is the identity. -/
theorem simplexProj_eq_self (h0 : ∀ i, 0 ≤ x i) {i : ι} (hi : x i = 0) : simplexProj x = x :=
  funext fun j => by simp [simplexProj, least_eq_zero h0 hi]

/-- The facets: a coordinate vanishes where it does on the projection at height exactly `c`. -/
theorem eq_zero_iff_simplexProj (hι : 4 ≤ Fintype.card ι) (hc : 0 < c)
    (hx : x ∈ simplexRegion c d) (i : ι) :
    x i = 0 ↔ simplexProj x i = 0 ∧ height (simplexProj x) = c := by
  obtain ⟨hs, hh, -⟩ := hx
  refine ⟨fun hi => ?_, fun ⟨hi, hg⟩ => ?_⟩
  · rw [simplexProj_eq_self hs.1 hi]
    exact ⟨hi, hh⟩
  · have ht := card_mul_least_lt_one (by omega) hs (hh ▸ hc)
    rw [(height_drop_simplexProj hι ht).1, hh, div_eq_iff (by linarith)] at hg
    have hm : least x = 0 := by
      have h : (Fintype.card ι : ℝ) * least x = 0 := by nlinarith
      exact (mul_eq_zero.1 h).resolve_left
        (by exact_mod_cast (show Fintype.card ι ≠ 0 by omega))
    simpa [simplexProj, hm] using hi

/-- The rims: the drop is `d` where `c` times that of the projection is `d` times its height. -/
theorem drop_eq_iff_simplexProj (hι : 4 ≤ Fintype.card ι) (hc : 0 < c)
    (hx : x ∈ simplexRegion c d) :
    drop x = d ↔ c * drop (simplexProj x) = d * height (simplexProj x) := by
  obtain ⟨hs, hh, -⟩ := hx
  have ht := card_mul_least_lt_one (by omega) hs (hh ▸ hc)
  have htp : 1 - (Fintype.card ι : ℝ) * least x ≠ 0 := by linarith
  obtain ⟨hg, hd⟩ := height_drop_simplexProj hι ht
  rw [hg, hd, hh, ← mul_div_assoc, ← mul_div_assoc, div_left_inj' htp, mul_comm d,
    mul_right_inj' hc.ne']

section Simplex

open PLSmoothing (nonneg_of_mem sum_eq_one_of_mem mem_geometricRealization)

variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

omit [DecidableEq V] in
/-- Coordinates carried by some vertices have the ranks of those on these vertices. -/
theorem ranked_comp {t : ι → V} (ht : Function.Injective t) {z : V → ℝ} (h0 : ∀ v, 0 ≤ z v)
    (hz : ∀ v, v ∉ Set.range t → z v = 0) {k : ℕ} (hk : k + 1 ≤ Fintype.card ι) :
    ranked k z = ranked k (z ∘ t) := by
  obtain ⟨p, hp, hanti, htop, hr⟩ := exists_ranking (z ∘ t) (n := Fintype.card ι) le_rfl
  have := ranked_eq_of_ranking (x := z) (p := t ∘ p) (ht.comp hp) hanti (fun u hu i => ?_)
    ⟨k, by omega⟩
  · rw [this, show ranked k (z ∘ t) = (z ∘ t) (p ⟨k, by omega⟩) from hr ⟨k, by omega⟩]
    rfl
  · have hsurj : Function.Surjective p :=
      ((Fintype.bijective_iff_injective_and_card p).2 ⟨hp, Fintype.card_fin _⟩).2
    have : u ∉ Set.range t := fun ⟨a, ha⟩ => hu (by
      obtain ⟨b, rfl⟩ := hsurj a
      exact ⟨b, ha⟩)
    exact (hz u this).le.trans (h0 _)

/-- The part of the level set inside a simplex, in the coordinates of the simplex. -/
def pieceCoord (hι : 4 ≤ Fintype.card ι) (t : ι ↪ V) (hf : univ.map t ∈ K.faces) :
    simplexPiece K c d (univ.map t) ≃ₜ (simplexRegion c d : Set (ι → ℝ)) where
  toFun x := ⟨x.1 ∘ t, by
    obtain ⟨⟨hx, hh⟩, hd, hz⟩ := x.2
    have hz' : ∀ v, v ∉ Set.range t → x.1 v = 0 := fun v hv => hz v (by simpa using hv)
    have hr := fun {k : ℕ} (hk : k + 1 ≤ Fintype.card ι) =>
      ranked_comp t.injective (nonneg_of_mem hx) hz' hk
    refine ⟨⟨fun i => nonneg_of_mem hx _, ?_⟩, ?_, ?_⟩
    · rw [← sum_eq_one_of_mem hx, ← sum_subset (subset_univ (univ.map t)) fun v _ hv => hz v hv,
        sum_map]
      rfl
    · rw [height, hr (k := 0) (by omega), hr (k := 1) (by omega), hr (k := 2) (by omega)] at hh
      exact hh
    · rwa [drop, hr (k := 2) (by omega), hr (k := 3) (by omega)] at hd⟩
  invFun y := ⟨Function.extend t y.1 0, by
    obtain ⟨hy, hh, hd⟩ := y.2
    have hz : ∀ v, v ∉ univ.map t → Function.extend t y.1 0 v = 0 := fun v hv =>
      Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hv (ha ▸ mem_map_of_mem t (mem_univ a))
    have h0 : ∀ v, 0 ≤ Function.extend t y.1 0 v := fun v => by
      by_cases hv : v ∈ univ.map t
      · obtain ⟨a, -, rfl⟩ := mem_map.1 hv
        rw [t.injective.extend_apply]
        exact hy.1 a
      · exact (hz v hv).ge
    have hc : Function.extend t y.1 0 ∘ t = y.1 := funext fun a => t.injective.extend_apply _ _ a
    have hr := fun {k : ℕ} (hk : k + 1 ≤ Fintype.card ι) =>
      (ranked_comp t.injective h0 (fun v hv => hz v (by simpa using hv)) hk).trans
        (congrArg (ranked k) hc)
    refine ⟨⟨mem_geometricRealization hf h0 ?_ hz, ?_⟩, ?_, hz⟩
    · rw [← sum_subset (subset_univ (univ.map t)) fun v _ hv => hz v hv, sum_map]
      exact (congrArg (fun f => ∑ i, f i) hc).trans hy.2
    · rw [height, hr (k := 0) (by omega), hr (k := 1) (by omega), hr (k := 2) (by omega)]
      exact hh
    · rw [drop, hr (k := 2) (by omega), hr (k := 3) (by omega)]
      exact hd⟩
  left_inv x := Subtype.ext <| funext fun v => by
    show Function.extend t (x.1 ∘ t) 0 v = x.1 v
    by_cases hv : v ∈ univ.map t
    · obtain ⟨a, -, rfl⟩ := mem_map.1 hv
      rw [t.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hv (ha ▸ mem_map_of_mem t (mem_univ a))]
      exact (x.2.2.2 v hv).symm
  right_inv y := Subtype.ext <| funext fun a => t.injective.extend_apply _ _ a
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact (continuous_apply (t a)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    by_cases hv : v ∈ Set.range t
    · obtain ⟨a, rfl⟩ := hv
      simp only [t.injective.extend_apply]
      exact (continuous_apply a).comp continuous_subtype_val
    · simp only [Function.extend_apply' _ _ _ hv]
      exact continuous_const

/-- The part of the level set inside a simplex is the boundary of the simplex less a neighbourhood
of its graph, by the radial projection from the barycentre. -/
def simplexHomeomorph (hι : 4 ≤ Fintype.card ι) (hc : 0 < c) (t : ι ↪ V)
    (hf : univ.map t ∈ K.faces) :
    simplexPiece K c d (univ.map t) ≃ₜ (blockExterior c d : Set (ι → ℝ)) :=
  (pieceCoord hι t hf).trans
    { toFun := fun x => ⟨simplexProj x.1, simplexProj_mem hι hc x.2⟩
      invFun := fun y => ⟨levelPoint c y.1, levelPoint_mem hι hc y.2⟩
      left_inv := fun x => Subtype.ext (levelPoint_simplexProj hι hc x.2)
      right_inv := fun y => Subtype.ext (simplexProj_levelPoint hc y.2)
      continuous_toFun := by
        have hl : Continuous fun x : (simplexRegion c d : Set (ι → ℝ)) => least x.1 :=
          continuous_least.comp continuous_subtype_val
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        refine (((continuous_apply i).comp continuous_subtype_val).sub hl).div
          (continuous_const.sub (continuous_const.mul hl)) fun x => ?_
        obtain ⟨hx, hh, -⟩ := x.2
        exact (sub_pos.2 (card_mul_least_lt_one (by omega) hx (by rw [hh]; exact hc))).ne'
      continuous_invFun := by
        have hs : Continuous fun y : (blockExterior c d : Set (ι → ℝ)) => c / height y.1 :=
          continuous_const.div (continuous_height.comp continuous_subtype_val)
            fun y => (hc.trans_le y.2.2.2.1).ne'
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact (hs.mul ((continuous_apply i).comp continuous_subtype_val)).add
          ((continuous_const.sub hs).div_const _) }

@[simp]
theorem simplexHomeomorph_apply (hι : 4 ≤ Fintype.card ι) (hc : 0 < c) (t : ι ↪ V)
    (hf : univ.map t ∈ K.faces) (x : simplexPiece K c d (univ.map t)) :
    (simplexHomeomorph hι hc t hf x).1 = simplexProj (x.1 ∘ t) := rfl

end Simplex

end Canon.CraneYetter
