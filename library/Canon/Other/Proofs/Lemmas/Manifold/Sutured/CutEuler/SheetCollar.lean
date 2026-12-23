import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Slab

/-!
# The sheet near the edge

Below the depth of the collar the sheet is the product of the rim and the levels, so its part
above a small height has the Euler characteristic of the sheet, and its part between two small
heights that of the rim.

## Main results

* `Canon.Sutured.CutCollar.nonempty_homotopyEquiv_sheet_above`
* `Canon.Sutured.CutCollar.hasEulerChar_sheet_between`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff unitInterval ContinuousMap

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- A point of the sheet below the depth lies over a point of the rim. -/
theorem exists_collar_eq_of_mem_sheet {z : N} (hz : z ∈ P.sheet φ) (hd : P.height z < C.depth) :
    ∃ x : P.edge, φ x.1 = 1 ∧ ∃ t, 0 ≤ t.1 ∧ C.collar (x, t) = z := by
  obtain ⟨⟨x, t⟩, rfl⟩ := C.mem_range_collar z hz.1 hd
  have ht : 0 ≤ t.1 := by
    have h := hz.1
    rw [C.height_collar] at h
    exact nonneg_of_mul_nonneg_right h C.depth_pos
  refine ⟨x, ?_, t, ht, rfl⟩
  by_cases hx : x ∈ range C.window
  · rw [← C.apply_collar_of_mem hx ht]
    exact hz.2
  · have := C.gauge_collar x t hx ht
    rw [cutGauge, hz.2, sub_self, map_zero] at this
    nlinarith [pow_pos C.width_pos 2]

/-- Over the rim the collar is in the sheet. -/
theorem collar_mem_sheet {x : P.edge} (hx : φ x.1 = 1) {t : Ioo (-1 : ℝ) 1} (ht : 0 ≤ t.1) :
    C.collar (x, t) ∈ P.sheet φ := by
  refine ⟨C.height_nonneg x ht, ?_⟩
  rw [C.apply_collar_of_mem ((C.mem_range_window_iff x).2
    ⟨by rw [hx]; simpa using C.width_pos, by rw [hx]; norm_num⟩) ht, hx]

/-- The part of the sheet at heights in a set below the depth is a product with the rim. -/
theorem nonempty_homeomorph_sheet {J : Set ℝ} (hJ : J ⊆ Ico 0 C.depth) :
    Nonempty ({z | z ∈ P.sheet φ ∧ P.height z ∈ J} ≃ₜ
      P.rim φ × {t : Ioo (-1 : ℝ) 1 | C.depth * t.1 ∈ J}) := by
  set Y := {z | z ∈ P.sheet φ ∧ P.height z ∈ J}
  have hex : ∀ z : Y, ∃ x : P.edge, φ x.1 = 1 ∧ ∃ t, 0 ≤ t.1 ∧ C.collar (x, t) = z := fun z =>
    C.exists_collar_eq_of_mem_sheet z.2.1 (hJ z.2.2).2
  choose x hx t ht hxt using hex
  have hJt : ∀ z : Y, C.depth * (t z).1 ∈ J := fun z => by
    rw [← C.height_collar (x z) (t z), hxt]
    exact z.2.2
  have hp : Continuous fun z => (x z, t z) := C.isOpenEmbedding_collar.isEmbedding.continuous_iff.2
    (continuous_subtype_val.congr fun z => (hxt z).symm)
  have hnn : ∀ p : {t : Ioo (-1 : ℝ) 1 | C.depth * t.1 ∈ J}, 0 ≤ p.1.1 := fun p =>
    nonneg_of_mul_nonneg_right (hJ p.2).1 C.depth_pos
  have hmem : ∀ p : P.rim φ × {t : Ioo (-1 : ℝ) 1 | C.depth * t.1 ∈ J},
      C.collar (⟨p.1.1, p.1.2.1⟩, p.2.1) ∈ Y := fun p =>
    ⟨C.collar_mem_sheet (x := ⟨p.1.1, p.1.2.1⟩) p.1.2.2 (hnn p.2), by
      rw [C.height_collar]; exact p.2.2⟩
  exact ⟨{
    toFun := fun z => (⟨(x z).1, (x z).2, hx z⟩, ⟨t z, hJt z⟩)
    invFun := fun p => ⟨_, hmem p⟩
    left_inv := fun z => Subtype.ext (hxt z)
    right_inv := fun p => by
      have := C.isOpenEmbedding_collar.injective (hxt ⟨_, hmem p⟩)
      exact Prod.ext (Subtype.ext (congrArg (fun q => (q.1 : N)) this))
        (Subtype.ext (congrArg Prod.snd this))
    continuous_toFun := ((continuous_subtype_val.comp hp.fst).subtype_mk _).prodMk
      (hp.snd.subtype_mk _)
    continuous_invFun := (C.isOpenEmbedding_collar.continuous.comp (by fun_prop)).subtype_mk _ }⟩

/-- The part of the sheet at heights in an interval below the depth has the Euler characteristic
of the rim. -/
theorem hasEulerChar_sheet_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ C.depth)
    {χ : ℤ} (hrim : HasEulerChar (P.rim φ) χ) :
    HasEulerChar ↥{z | z ∈ P.sheet φ ∧ P.height z ∈ Ioo a b} χ := by
  obtain ⟨e⟩ := C.nonempty_homeomorph_sheet (J := Ioo a b)
    (fun r hr => ⟨ha.trans hr.1.le, hr.2.trans_le hb⟩)
  have hd := C.depth_pos
  have : ContractibleSpace {t : Ioo (-1 : ℝ) 1 | C.depth * t.1 ∈ Ioo a b} := by
    refine (Homeomorph.contractibleSpace_iff ?_).2
      ((convex_Ioo (a / C.depth) (b / C.depth)).contractibleSpace
        (nonempty_Ioo.2 (by rwa [div_lt_div_iff_of_pos_right hd])))
    have hmem : ∀ r ∈ Ioo (a / C.depth) (b / C.depth), r ∈ Ioo (-1 : ℝ) 1 := fun r hr =>
      ⟨lt_of_lt_of_le (by norm_num) ((div_nonneg ha hd.le).trans hr.1.le),
        hr.2.trans_le ((div_le_one hd).2 hb)⟩
    exact
      { toFun := fun t => ⟨t.1.1, (div_lt_iff₀' hd).2 t.2.1, (lt_div_iff₀' hd).2 t.2.2⟩
        invFun := fun r => ⟨⟨r.1, hmem r r.2⟩, (div_lt_iff₀' hd).1 r.2.1, (lt_div_iff₀' hd).1 r.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact hrim.prod_contractible.of_homeomorph e.symm

/-- Above any upward closed set of heights that holds the small height `c` the sheet shrinks onto
its part from `c` on. -/
theorem nonempty_homotopyEquiv_sheet_above {c : ℝ} (hc : c < C.depth) {J : Set ℝ}
    (hcJ : c ∈ J) (hup : IsUpperSet J) :
    Nonempty ({z | z ∈ P.sheet φ ∧ c ≤ P.height z} ≃ₕ {z | z ∈ P.sheet φ ∧ P.height z ∈ J}) := by
  have hd := C.depth_pos
  set Y := {z | z ∈ P.sheet φ ∧ P.height z ∈ J}
  set A : Set Y := {z | c ≤ P.height z.1}
  set B : Set Y := {z | P.height z.1 ≤ c}
  have hh : Continuous fun z : Y => P.height z.1 := P.continuous_height.comp continuous_subtype_val
  have hex : ∀ z : B, ∃ x : P.edge, φ x.1 = 1 ∧ ∃ t, 0 ≤ t.1 ∧ C.collar (x, t) = z.1.1 :=
    fun z => C.exists_collar_eq_of_mem_sheet z.1.2.1 (lt_of_le_of_lt z.2 hc)
  choose x hx t ht hxt using hex
  have hp : Continuous fun z => (x z, t z) := C.isOpenEmbedding_collar.isEmbedding.continuous_iff.2
    ((continuous_subtype_val.comp continuous_subtype_val).congr fun z => (hxt z).symm)
  have hth : ∀ z, C.depth * (t z).1 = P.height z.1.1 := fun z => by
    rw [← C.height_collar (x z) (t z), hxt]
  have hc1 : c / C.depth < 1 := (div_lt_one hd).2 hc
  have htc : ∀ z, (t z).1 ≤ c / C.depth := fun z => by
    rw [le_div_iff₀' hd, hth]
    exact z.2
  let lev : I × B → Ioo (-1 : ℝ) 1 := fun q =>
    ⟨(t q.2).1 + q.1.1 * (c / C.depth - (t q.2).1),
      lt_of_lt_of_le (t q.2).2.1 (le_add_of_nonneg_right
        (mul_nonneg q.1.2.1 (sub_nonneg.2 (htc _)))),
      lt_of_le_of_lt (by nlinarith [q.1.2.2, htc q.2]) hc1⟩
  have hlev : ∀ q, (t q.2).1 ≤ (lev q).1 ∧ C.depth * (lev q).1 ≤ c := fun q => by
    refine ⟨le_add_of_nonneg_right (mul_nonneg q.1.2.1 (sub_nonneg.2 (htc _))), ?_⟩
    rw [← le_div_iff₀' hd]
    show (t q.2).1 + q.1.1 * (c / C.depth - (t q.2).1) ≤ c / C.depth
    nlinarith [q.1.2.2, htc q.2]
  have hY : ∀ q : I × B, C.collar (x q.2, lev q) ∈ Y := fun q =>
    ⟨C.collar_mem_sheet (hx _) ((ht _).trans (hlev q).1), by
      rw [C.height_collar]
      exact hup (mul_le_mul_of_nonneg_left (hlev q).1 hd.le) ((hth q.2).symm ▸ q.2.1.2.2)⟩
  let G : C(I × B, B) := ⟨fun q => ⟨⟨_, hY q⟩, by
      show P.height (C.collar (x q.2, lev q)) ≤ c
      rw [C.height_collar]
      exact (hlev q).2⟩, by
    have h1 : Continuous fun q : I × B => (x q.2, t q.2) := hp.comp continuous_snd
    have h2 : Continuous lev := Continuous.subtype_mk ((continuous_subtype_val.comp h1.snd).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.sub (continuous_subtype_val.comp h1.snd)))) _
    exact ((C.isOpenEmbedding_collar.continuous.comp (h1.fst.prodMk h2)).subtype_mk hY).subtype_mk
      _⟩
  obtain ⟨E⟩ := exists_homotopyEquiv_of_part (A := A) (P := B)
    (isClosed_le continuous_const hh) (isClosed_le hh continuous_const)
    (eq_univ_of_forall fun z => le_total c (P.height z.1)) G
    (fun z => Subtype.ext (Subtype.ext (by
      show C.collar (x z, lev (0, z)) = z.1.1
      rw [show lev (0, z) = t z from Subtype.ext (by simp [lev]), hxt])))
    (fun z => by
      show c ≤ P.height (C.collar (x z, lev (1, z)))
      rw [C.height_collar, ← div_le_iff₀' hd]
      simp [lev])
    fun s z hz => Subtype.ext (Subtype.ext (by
      show C.collar (x z, lev (s, z)) = z.1.1
      have hz' : (t z).1 = c / C.depth := le_antisymm (htc z) (by
        rw [div_le_iff₀' hd, hth]
        exact hz)
      rw [show lev (s, z) = t z from Subtype.ext (by simp [lev, hz']), hxt]))
  have hAY : {z | z ∈ P.sheet φ ∧ c ≤ P.height z} ⊆ Y := fun z hz => ⟨hz.1, hup hz.2 hcJ⟩
  exact ⟨((subsetHomeomorph hAY).trans (Homeomorph.setCongr
    (Set.ext fun z => ⟨fun h => h.2, fun h => ⟨z.2.1, h⟩⟩))).toHomotopyEquiv.trans E⟩

end Canon.Sutured.CutCollar

end
