import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.GrowTaming
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.LeafBend
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.LeafModel
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Column

/-!
# The new leaf after a bend

A bend stands the last new disk-leaf of a grown tree upright over the window of lines. A shear
along the vertical lines makes its chart a product there, and the rest of the bent tree has
nothing over the rectangle of the leaf before the joint.

## Main definitions

* `Canon.LeafFrame.Bend.leafMap`: the maps of the coordinates of the bent leaf

## Main results

* `Canon.LeafFrame.Bend.exists_verticalShear`
* `Canon.LeafFrame.Bend.exists_eqOn_leafMap`
* `Canon.LeafFrame.Bend.planRect_leafMap_subset`
* `Canon.LeafFrame.Bend.mem_newLeaf_of_shadow_mem`
-/

noncomputable section

open Set Function
open scoped ContDiff Manifold

namespace Canon.LeafFrame.Bend

open Clasper
open UnknotTube (V)
open PlaneMotion (shadow)
open ClaspModel (clamp clamp_props contDiff_clamp exists_hasDerivAt_clamp)
open ClasperModels (starChart starChart_succ starEdge coord_of_mem_edge coord_of_mem_outer
  nodeTurn_zero nodeTurn_one nodeTurn_two)

variable {F : LeafFrame} {z₀ z₁ : ℝ} (B : F.Bend z₀ z₁)

/-- The maps of the coordinates of the leaf across the last axis of the star after the squeeze,
the bend and a shear along the vertical lines. -/
def leafMap (δ : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun t => B.Xhi - B.β * (clamp 2 (2 + δ) (20 - t) - B.low),
    fun t => F.shift + clamp 2 (2 + δ) t,
    fun t => B.Za + (t - B.φ B.Za - B.Xhi) / B.β]

/-- Smooth maps of the coordinates. -/
theorem contDiff_leafMap (δ : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (B.leafMap δ i) := by
  have h₁ : ContDiff ℝ ∞ (clamp 2 (2 + δ)) := contDiff_clamp
  fin_cases i
  · exact contDiff_const.sub (contDiff_const.mul
      ((h₁.comp (contDiff_const.sub contDiff_id)).sub contDiff_const))
  · exact contDiff_const.add h₁
  · exact contDiff_const.add (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const _)

/-- Increasing maps of the coordinates. -/
theorem deriv_leafMap_pos {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) (t : ℝ) :
    0 < deriv (B.leafMap δ i) t := by
  have hβ := B.β_pos
  fin_cases i
  · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp (b := 2) (B := 2 + δ) (by norm_num)
      (by linarith) (20 - t)
    have h' : HasDerivAt (B.leafMap δ 0) (B.β * d) t := by
      simpa [leafMap] using ((((h.comp t ((hasDerivAt_id t).const_sub 20)).sub_const
        B.low).const_mul B.β).const_sub B.Xhi)
    exact h'.deriv.symm ▸ mul_pos hβ hd
  · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp (b := 2) (B := 2 + δ) (by norm_num)
      (by linarith) t
    have h' : HasDerivAt (B.leafMap δ 1) d t := by simpa [leafMap] using h.const_add F.shift
    exact h'.deriv.symm ▸ hd
  · have h' : HasDerivAt (B.leafMap δ 2) (1 / B.β) t := by
      simpa [leafMap] using ((((hasDerivAt_id t).sub_const (B.φ B.Za)).sub_const
        B.Xhi).div_const B.β).const_add B.Za
    exact h'.deriv.symm ▸ one_div_pos.2 hβ

/-- A shear along the vertical lines, the identity outside the box of the bend, which moves the
window of the bent leaf linearly in the abscissa. -/
theorem exists_verticalShear :
    ∃ Sh : AmbientIsotopy, (∀ t p, shadow (Sh.toFun t p) = shadow p) ∧
      (∃ C, IsCompact C ∧ C ⊆ F.box ∧ ∀ p ∉ C, ∀ t, Sh.toFun t p = p ∧ Sh.invFun t p = p) ∧
      ∀ X ∈ Icc B.Xlo B.Xhi, ∀ y ∈ Icc F.ya F.yb, ∀ Z ∈ Icc B.Za B.Zb,
        Sh.toFun 1 !₂[X, y + F.shift, Z] = !₂[X, y + F.shift, Z + (X - B.Xhi) / B.β] := by
  have hβ := B.β_pos
  set O : Set (ℝ × ℝ) := Ioo F.x₅ F.xR ×ˢ Ioo (F.ya' + F.shift) (F.yb' + F.shift) with hO
  obtain ⟨χ, N, hχ, -, hSN, hN, hsupp, -⟩ := exists_cutoff_of_isCompact (E := ℝ × ℝ)
    (S := Icc B.Xlo B.Xhi ×ˢ Icc (F.ya + F.shift) (F.yb + F.shift))
    (isCompact_Icc.prod isCompact_Icc) (G := O) (isOpen_Ioo.prod isOpen_Ioo) (by
      rintro ⟨X, Y⟩ ⟨hX, hY⟩
      obtain ⟨h1, h2⟩ := B.Icc_subset hX
      exact ⟨⟨by linarith [F.le_j₀], by linarith [F.j₁_le, F.x₄_lt, F.x₀_lt, F.x₁_lt]⟩,
        by linarith [hY.1, F.ya'_lt], by linarith [hY.2, F.yb_lt]⟩)
  have hχc : HasCompactSupport χ :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
      (hsupp.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  set a := B.Za - (B.Xhi - B.Xlo) / B.β with ha
  have hza : F.zc < a := by linarith [B.lt_low, B.high_lt, B.zt_lt_Za]
  have hZb : B.Zb < F.top := by linarith [B.Zb_le, B.Zc_lt, B.Zd_lt]
  set l := (F.zc + a) / 2 with hl
  set u := (B.Zb + F.top) / 2 with hu
  obtain ⟨Sh, hhor, hfix, hshift⟩ := exists_columnShift
    (s := fun v : ℝ × ℝ => χ v * ((v.1 - B.Xhi) / B.β))
    ((contMDiff_iff_contDiff.1 hχ).mul ((contDiff_fst.sub contDiff_const).div_const _))
    hχc.mul_right (l := l) (a := a) (b := B.Zb) (u := u) (by linarith) (by linarith)
  refine ⟨Sh, fun t p => Complex.ext (hhor t p).1 (hhor t p).2, ⟨_,
    ((hχc.prod (isCompact_Icc (a := l) (b := u))).image
      (f := fun v : (ℝ × ℝ) × ℝ => (!₂[v.1.1, v.1.2, v.2] : V)) (by fun_prop)), ?_,
    fun p hp t => ?_⟩, fun X hX y hy Z hZ => ?_⟩
  · rintro _ ⟨⟨v, z⟩, ⟨hv, hz⟩, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsupp hv
    refine ⟨⟨by simpa using h1, by simpa using h2⟩, ?_, ?_⟩ <;> simp
    · exact ⟨by linarith [min_le_left F.shift 0], by linarith [le_max_left F.shift 0]⟩
    · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · have h : Sh.toFun t p = p := by
      refine hfix t p (or_iff_not_imp_left.2 fun h0 hz => hp ?_)
      refine ⟨((p 0, p 1), p 2), ⟨subset_tsupport _ ?_, Ioo_subset_Icc_self hz⟩,
        by ext i; fin_cases i <;> simp⟩
      exact fun e => h0 (mul_eq_zero_of_left e _)
    refine ⟨h, ?_⟩
    conv_lhs => rw [← h]
    exact Sh.left_inv t p
  · have hs : χ (X, y + F.shift) = 1 :=
      hN _ (hSN ⟨hX, by linarith [hy.1], by linarith [hy.2]⟩)
    have hd₀ : (X - B.Xhi) / B.β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hX.2]) hβ.le
    have hd₁ : -((B.Xhi - B.Xlo) / B.β) ≤ (X - B.Xhi) / B.β := by
      rw [← neg_div]
      gcongr
      linarith [hX.1]
    rw [hshift 1 _ fun v hv => ?_]
    · ext i
      fin_cases i <;> simp [hs]
    · rw [uIcc_of_le zero_le_one] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hs, one_mul]
      simp only [Matrix.cons_val]
      constructor <;> nlinarith [hv.1, hv.2, hZ.1, hZ.2]

/-- The squeezed leaf across the last axis of the star, in coordinates. -/
private theorem boxSqueeze_starChart (δ : ℝ) (p : V) :
    boxSqueeze δ (starChart 3 p) = !₂[clamp (9 / 2) (9 / 2 + δ) (p 2 - 3 / 2) + 3 / 2,
      clamp 2 (2 + δ) (p 1), clamp 2 (2 + δ) (20 - p 0)] := by
  rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, starChart_succ, nodeTurn_two]
  ext i
  fin_cases i <;> simp [boxSqueeze]

/-- A level of the leaf is that of one abscissa of the window. -/
private theorem abscissa_mem {c : ℝ} (h₀ : B.low < c) (h₁ : c < B.low + (B.Xhi - B.Xlo) / B.β) :
    B.Xhi - B.β * (c - B.low) ∈ Ioo B.Xlo B.Xhi ∧
      B.low + (B.Xhi - (B.Xhi - B.β * (c - B.low))) / B.β = c := by
  have hβ := B.β_pos
  have h : c - B.low < (B.Xhi - B.Xlo) / B.β := by linarith
  rw [lt_div_iff₀ hβ] at h
  exact ⟨⟨by linarith, by linarith [mul_pos hβ (sub_pos.2 h₀)]⟩, by field_simp; ring⟩

/-- The plan of a part of the bent leaf whose levels the bend covers lies over the window, at the
shifted width. -/
theorem planRect_leafMap_subset {δ a b c d : ℝ} (hδ : 0 < δ)
    (hb : z₀ ≤ clamp 2 (2 + δ) (20 - b)) (ha : clamp 2 (2 + δ) (20 - a) ≤ z₁) :
    planRect (B.leafMap δ) a b c d ⊆
      {w | w.re ∈ Ioo B.Xlo B.Xhi ∧ |w.im - F.shift| < 2 + δ} := by
  have h₀ : (0 : ℝ) ≤ 2 := by norm_num
  have h₂ : (2 : ℝ) < 2 + δ := by linarith
  have hm : StrictMono (clamp 2 (2 + δ)) := strictMono_of_deriv_pos fun x => by
    obtain ⟨e, he, h⟩ := exists_hasDerivAt_clamp h₀ h₂ x
    rwa [h.deriv]
  rintro _ ⟨⟨t, u⟩, ⟨⟨ht, ht'⟩, -⟩, rfl⟩
  exact ⟨(B.abscissa_mem (B.low_lt.trans_le (hb.trans (hm.monotone (by linarith))))
      (((hm.monotone (by linarith)).trans ha).trans_lt B.z₁_lt)).1,
    by simpa [leafMap] using (clamp_props h₀ h₂ u).2⟩

variable {δ : ℝ} (hx₀ : F.x₀ ≤ -2) (hx₁ : 2 ≤ F.x₁) (hz₀ : z₀ ≤ clamp 2 (2 + δ) 14)

include hx₀ hx₁ hz₀ in
/-- Near its box the squeezed, bent and sheared leaf is the product of the maps of its
coordinates. -/
theorem exists_eqOn_leafMap (hδ : 0 < δ) (hya : F.ya < -2) (hyb : 2 < F.yb)
    (hz₁ : clamp 2 (2 + δ) 23 ≤ z₁) {Sh : AmbientIsotopy}
    (hSh : ∀ X ∈ Icc B.Xlo B.Xhi, ∀ y ∈ Icc F.ya F.yb, ∀ Z ∈ Icc B.Za B.Zb,
      Sh.toFun 1 !₂[X, y + F.shift, Z] = !₂[X, y + F.shift, Z + (X - B.Xhi) / B.β]) :
    ∃ W₀ : Set V, IsOpen W₀ ∧ slab ⊆ W₀ ∧
      EqOn (Sh.toFun 1 ∘ B.isotopy.toFun 1 ∘ boxSqueeze δ ∘ starChart 3)
        (productMap (B.leafMap δ)) W₀ := by
  have hβ := B.β_pos
  have hb : (0 : ℝ) ≤ 2 := by norm_num
  have hB : (2 : ℝ) < 2 + δ := by linarith
  have hc₁ : ContDiff ℝ ∞ (clamp 2 (2 + δ)) := contDiff_clamp
  have hm : StrictMono (clamp 2 (2 + δ)) := strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp hb hB x
    rwa [h.deriv]
  refine ⟨(fun p : V => clamp 2 (2 + δ) (20 - p 0)) ⁻¹'
      Ioo B.low (B.low + (B.Xhi - B.Xlo) / B.β) ∩
      (fun p : V => clamp 2 (2 + δ) (p 1)) ⁻¹' Ioo F.ya F.yb ∩
      (fun p : V => p 2) ⁻¹' (Ioo (-3 : ℝ) 6 ∩ Ioo B.xa B.xb),
    ((isOpen_Ioo.preimage (hc₁.continuous.comp (by fun_prop))).inter
      (isOpen_Ioo.preimage (hc₁.continuous.comp (by fun_prop)))).inter
        ((isOpen_Ioo.inter isOpen_Ioo).preimage (by fun_prop)),
    fun p ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩ => ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩,
    fun p ⟨⟨⟨hlo, hhi⟩, hy, hy'⟩, hx, hxa, hxb⟩ => ?_⟩
  · exact (B.low_lt.trans_le hz₀).trans_le (hm.monotone (by linarith))
  · exact ((hm.monotone (by linarith)).trans hz₁).trans_lt B.z₁_lt
  · rw [mem_preimage, (clamp_props hb hB _).1 (abs_le.2 ⟨h1, h1'⟩)]
    exact ⟨by linarith, by linarith⟩
  · linarith
  · linarith
  · linarith [B.xa_mem.2]
  · linarith [B.xb_mem.1]
  · obtain ⟨hX, hlev⟩ := B.abscissa_mem hlo hhi
    rw [comp_apply, comp_apply, comp_apply, boxSqueeze_starChart,
      (clamp_props (b := 9 / 2) (by norm_num) (by linarith) _).1
        (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩), sub_add_cancel]
    set c := clamp 2 (2 + δ) (20 - p 0) with hc
    set x := p 2 with hxdef
    set X := B.Xhi - B.β * (c - B.low) with hXdef
    obtain ⟨hca, hcb⟩ := B.span_covered X (Ioo_subset_Icc_self hX)
    set Z := B.Za + (x - X - B.φ B.Za) / B.β with hZdef
    have hφb := B.φ_window B.Zb ⟨B.Za_lt.le, le_rfl⟩
    have hZ : Z ∈ Icc B.Za B.Zb :=
      ⟨le_add_of_nonneg_right (div_nonneg (by linarith) hβ.le),
        by rw [hZdef, ← le_sub_iff_add_le', div_le_iff₀ hβ]; linarith⟩
    have hφ : B.φ Z = x - X := by
      rw [B.φ_window Z hZ, hZdef]
      field_simp
      ring
    have hw : B.isotopy.toFun 1 !₂[x, clamp 2 (2 + δ) (p 1), c] =
        !₂[X, clamp 2 (2 + δ) (p 1) + F.shift, Z] := by
      have e := B.invFun_line X (Ioo_subset_Icc_self hX) (clamp 2 (2 + δ) (p 1))
        ⟨hy.le, hy'.le⟩ Z
      rw [B.level_eq X (Ioo_subset_Icc_self hX) Z hZ, hlev, B.κ_window Z hZ, hφ,
        add_sub_cancel, sub_self, mul_zero, add_zero] at e
      rw [← e, B.isotopy.right_inv]
    rw [hw, hSh X (Ioo_subset_Icc_self hX) _ ⟨hy.le, hy'.le⟩ Z hZ]
    ext i
    fin_cases i <;> simp [productMap, leafMap, ← hc, ← hXdef]
    · ring
    · rw [hZdef, hxdef]
      ring

include hx₀ hx₁ hz₀ in
/-- Over the rectangle of the new leaf before the joint the bent tree has nothing but that leaf,
if the bend passes high over the tree and starts far out. -/
theorem mem_newLeaf_of_shadow_mem (M : LeafModel) (hδ : M.δ = δ) (hzc : 2 ≤ F.zc)
    (hzt : M.hi ≤ F.zt) (hhigh : M.hi ≤ F.high) (hx₅ : -49 / 10 ≤ F.x₅) (hxR : F.xR ≤ 3)
    (hshift : F.shift ≤ -5) (hC : ∀ w : ℂ, w.im ≤ F.shift + 3 → w ∉ M.C) {p : V}
    (hp : p ∈ M.region ∪ boxSqueeze δ '' growPieces) {a c d : ℝ}
    (ha : clamp 2 (2 + δ) (20 - a) ≤ z₁) (hcd : ∀ s ∈ Icc c d, clamp 2 (2 + δ) s ∈ Icc F.ya F.yb)
    (hs : shadow (B.isotopy.toFun 1 p) ∈ planRect (B.leafMap δ) a 3 c d) :
    p ∈ boxSqueeze δ '' (starChart 3 '' slab) := by
  subst hδ
  obtain ⟨hδ0, hδ1⟩ := M.delta_mem
  have hhi := M.lt_hi
  have hb : (0 : ℝ) ≤ 2 := by norm_num
  have hB : (2 : ℝ) < 2 + M.δ := by linarith
  have hm : StrictMono (clamp 2 (2 + M.δ)) := strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp hb hB x
    rwa [h.deriv]
  obtain ⟨⟨t, s⟩, ⟨⟨hta, ht⟩, hsm⟩, e⟩ := hs
  simp only [leafMap, Matrix.cons_val_zero, Matrix.cons_val_one, shadow, Complex.ext_iff] at e
  obtain ⟨e0, e1⟩ := e
  set k := clamp 2 (2 + M.δ) (20 - t) with hk
  set y := clamp 2 (2 + M.δ) s
  obtain ⟨hy₀, hy₁⟩ := abs_lt.1 (clamp_props hb hB s).2
  have hk₀ : clamp 2 (2 + M.δ) 17 ≤ k := hm.monotone (by linarith)
  obtain ⟨hX, hlev⟩ := B.abscissa_mem
    ((B.low_lt.trans_le hz₀).trans_le ((hm.monotone (by norm_num)).trans hk₀))
    (((hm.monotone (by linarith)).trans ha).trans_lt B.z₁_lt)
  set X := B.Xhi - B.β * (k - B.low)
  set Z := B.isotopy.toFun 1 p 2
  -- the point is on a bent line of the window
  have hline : B.isotopy.invFun 1 !₂[X, y + F.shift, Z] = p := by
    have : (!₂[X, y + F.shift, Z] : V) = B.isotopy.toFun 1 p := by
      ext i
      fin_cases i <;> simp [e0, e1, add_comm y, Z]
    rw [this, B.isotopy.left_inv]
  rw [B.invFun_line X (Ioo_subset_Icc_self hX) y (hcd s hsm) Z] at hline
  have p0 : p 0 = X + B.φ Z := by rw [← hline]; simp
  have p1 : p 1 = y + F.shift * (1 - B.κ Z) := by rw [← hline]; simp
  have p2 : p 2 = Z - B.ψ (X + B.φ Z) := by rw [← hline]; simp
  have hφ0 : B.φ Z = 0 → p 2 = Z := fun h => by
    rw [p2, h, add_zero, B.ψ_eq_zero X (by
      linarith [(B.Icc_subset (Ioo_subset_Icc_self hX)).2, F.j₁_le]), sub_zero]
  -- far out, high up, or in the column above the box and not at low heights but at the level
  obtain hfar | hup | ⟨hcol, hz, hwin⟩ : p 1 ≤ F.shift + (2 + M.δ) ∨ M.hi < p 2 ∨
      shadow p ∈ leafColumn ∧ 2 < p 2 ∧ (|p 0| ≤ 2 → p 2 = k ∨ M.hi < p 2) := by
    by_cases hZ : Z ∈ Ioo F.zt F.top
    · by_cases hφ : B.φ Z = 0
      · exact .inr (.inl (by rw [hφ0 hφ]; linarith [hZ.1]))
      refine .inr (.inr ⟨?_, ?_, fun h => ?_⟩)
      · obtain ⟨h1, h2⟩ := B.x_mem X (Ioo_subset_Icc_self hX) Z
        exact ⟨⟨by simp [shadow, p0]; linarith, by simp [shadow, p0]; linarith⟩,
          by simp [shadow, p1, B.κ_eq_one Z hφ, abs_le]; constructor <;> linarith⟩
      · linarith [(B.z_mem X (Ioo_subset_Icc_self hX) Z hZ).1]
      · rw [p0] at h
        obtain ⟨h1, h2⟩ := abs_le.1 h
        rcases B.clear_of_span X (Ioo_subset_Icc_self hX) Z
            ⟨by linarith [B.xa_mem.2], by linarith [B.xb_mem.1]⟩ with hw | ⟨-, hw⟩
        · exact .inl (by rw [p2, B.level_eq X (Ioo_subset_Icc_self hX) Z hw, hlev])
        · exact .inr (by rw [p2]; linarith)
    · exact .inl (by rw [p1, B.κ_eq_zero Z hZ]; linarith)
  · rcases hp with hp | ⟨q, -, rfl⟩
    · exact absurd (M.region_subset p hp).1 (hC _ (by simp [shadow]; linarith))
    · linarith [((boxSqueeze_props hδ0).2.1 q).2.2.1.1]
  · rcases hp with hp | ⟨q, -, rfl⟩
    · linarith [(M.region_subset p hp).2.2]
    · linarith [((boxSqueeze_props hδ0).2.1 q).2.2.2.2]
  · rcases hp with hp | ⟨q, hq, rfl⟩
    · linarith [(M.column_subset p hp hcol).2.2.2]
    -- of the pieces only the leaf reaches the levels
    suffices h : q ∈ starChart 3 '' slab ∨ |q 2| ≤ 2 ∨ |q 0| ≤ 2 ∧ q 2 ≤ 16 by
      have r2 : boxSqueeze M.δ q 2 = clamp 2 (2 + M.δ) (q 2) := by simp [boxSqueeze]
      rcases h with h | h | ⟨h0, h2⟩
      · exact mem_image_of_mem _ h
      · rw [r2, (clamp_props hb hB _).1 h] at hz
        linarith [(abs_le.1 h).2]
      · have r0 : boxSqueeze M.δ q 0 = q 0 := by
          obtain ⟨h0', h0''⟩ := abs_le.1 h0
          simp only [boxSqueeze, PiLp.toLp_apply, Matrix.cons_val_zero]
          rw [(clamp_props (by norm_num) (by linarith) _).1
            (abs_le.2 ⟨by linarith, by linarith⟩)]
          ring
        rw [r0] at hwin
        rcases hwin h0 with e | e <;> rw [r2] at e
        · linarith [hm.monotone h2, hm (show (16 : ℝ) < 17 by norm_num)]
        · linarith [(abs_lt.1 (clamp_props hb hB (q 2)).2).2]
    rcases hq with hq | hq
    · obtain ⟨i, r, ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩, rfl⟩ := mem_iUnion.1 hq
      fin_cases i
      · exact .inr (.inl (by simpa [nodeTurn_zero, abs_le] using ⟨h2, h2'⟩))
      · exact .inr (.inl (by simpa [nodeTurn_one, abs_le] using ⟨h1, h1'⟩))
      · exact .inr (.inr ⟨by simpa [nodeTurn_two, abs_le] using ⟨h1, h1'⟩,
          by simp [nodeTurn_two]; linarith⟩)
    · obtain ⟨j, hj | hj⟩ := mem_iUnion.1 hq <;> fin_cases j
      · exact .inr (.inl ((coord_of_mem_outer (k := .diskLeaf) (by decide) hj).2 2 (by decide)))
      · exact .inl hj
      · exact .inr (.inl ((coord_of_mem_edge hj).2.2 2 (by decide)))
      · obtain ⟨-, hhi', hc⟩ := coord_of_mem_edge hj
        exact .inr (.inr ⟨hc 0 (by decide), hhi'⟩)

end Canon.LeafFrame.Bend
