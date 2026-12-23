/-
An isotopy of a regular level extended along the band flow.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandFlow
import Canon.Topology.IsotopyClasses

/-!
# Moves of a regular level

An isotopy of a level set that starts at the identity extends to a homeomorphism of the space
that keeps every level and every point outside a band of the height: on the level at distance
`s` from the given one it is the isotopy at the time that falls off linearly with `|s|`, carried
by the flow of the band.

## Main results

* `Manifold3.SeifertIsotopy.exists_homeomorph_extend_level`
* `Manifold3.SeifertIsotopy.exists_isotopicThrough_extend_level`: the same, isotopic to the
  identity.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]

/-- The time of the move at distance `s` from the level. -/
private def fade (δ s : ℝ) : I :=
  projIcc 0 1 zero_le_one (1 - |s| / δ)

open Classical in
/-- The move with the family `f` on the levels of the band, carried by the flow. -/
private def bandMove (h : M → ℝ) (Θ : ℝ → M → M) (t δ : ℝ) (f : I → {x // h x = t} → M)
    (x : M) : M :=
  if hx : h (Θ (t - h x) x) = t ∧ |h x - t| ≤ δ then
    Θ (h x - t) (f (fade δ (h x - t)) ⟨_, hx.1⟩)
  else x

variable {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ}

omit [T2Space M] [CompactSpace M] in
private theorem height_foot (hΘ : Thin.IsBandFlow h Θ t δ) {x : M} (hx : |h x - t| ≤ δ) :
    h (Θ (t - h x) x) = t := by
  rw [hΘ.height _ x hx (by simp [hΘ.pos.le])]
  ring

omit [T2Space M] [CompactSpace M] in
private theorem height_carry (hΘ : Thin.IsBandFlow h Θ t δ) {y : M} (hy : h y = t) {s : ℝ}
    (hs : |s| ≤ δ) : h (Θ s y) = t + s := by
  rw [hΘ.height s y (by simp [hy, hΘ.pos.le]) (by simpa [hy] using hs), hy]

omit [T2Space M] [CompactSpace M] in
private theorem height_bandMove (hΘ : Thin.IsBandFlow h Θ t δ) {f : I → {x // h x = t} → M}
    (hf : ∀ u y, h (f u y) = t) (x : M) : h (bandMove h Θ t δ f x) = h x := by
  rw [bandMove]
  split_ifs with hx
  · rw [height_carry hΘ (hf _ _) hx.2]
    ring
  · rfl

omit [T2Space M] [CompactSpace M] in
private theorem bandMove_of_le (hΘ : Thin.IsBandFlow h Θ t δ) {f : I → {x // h x = t} → M}
    (h0 : ∀ y, f 0 y = y) {x : M} (hx : δ ≤ |h x - t|) : bandMove h Θ t δ f x = x := by
  rw [bandMove]
  split_ifs with hx'
  · have : fade δ (h x - t) = 0 := (projIcc_eq_left zero_lt_one).2 <| by
      linarith [(le_div_iff₀ hΘ.pos).2 (by linarith : 1 * δ ≤ |h x - t|)]
    rw [this, h0, ← hΘ.map_add]
    simp [hΘ.map_zero]
  · rfl

omit [T2Space M] [CompactSpace M] in
private theorem bandMove_bandMove (hΘ : Thin.IsBandFlow h Θ t δ)
    {f g : I → {x // h x = t} → {x // h x = t}} (hfg : ∀ u y, f u (g u y) = y) (x : M) :
    bandMove h Θ t δ (fun u y => (f u y : M)) (bandMove h Θ t δ (fun u y => (g u y : M)) x) = x := by
  by_cases hx : |h x - t| ≤ δ
  · have hfoot := height_foot hΘ hx
    have hg : bandMove h Θ t δ (fun u y => (g u y : M)) x =
        Θ (h x - t) (g (fade δ (h x - t)) ⟨_, hfoot⟩) := dif_pos ⟨hfoot, hx⟩
    set y := g (fade δ (h x - t)) ⟨_, hfoot⟩
    have hy : h (Θ (h x - t) y) = h x := by
      rw [height_carry hΘ y.2 hx]
      ring
    have hback : Θ (t - h (Θ (h x - t) y)) (Θ (h x - t) y) = y := by
      rw [hy, ← hΘ.map_add]
      simp [hΘ.map_zero]
    rw [hg, bandMove, dif_pos ⟨by rw [hback]; exact y.2, by rw [hy]; exact hx⟩]
    simp only [hy] at hback ⊢
    simp only [hback]
    rw [hfg, ← hΘ.map_add]
    simp [hΘ.map_zero]
  · rw [show bandMove h Θ t δ (fun u y => (g u y : M)) x = x from dif_neg fun hh => hx hh.2]
    exact dif_neg fun hh => hx hh.2

omit [T2Space M] [CompactSpace M] in
private theorem continuous_bandMove {P : Type*} [TopologicalSpace P] (hh : Continuous h)
    (hΘ : Thin.IsBandFlow h Θ t δ) {F : P → I → {x // h x = t} → M}
    (hc : Continuous fun q : P × I × {x // h x = t} => F q.1 q.2.1 q.2.2)
    (h0 : ∀ p y, F p 0 y = y) : Continuous fun q : P × M => bandMove h Θ t δ (F q.1) q.2 := by
  have hsub : Continuous fun q : P × M => |h q.2 - t| :=
    ((hh.comp continuous_snd).sub continuous_const).abs
  rw [← continuousOn_univ, ← union_compl_self {q : P × M | |h q.2 - t| ≤ δ}]
  refine ContinuousOn.mono (?_ : ContinuousOn _
    ({q : P × M | |h q.2 - t| ≤ δ} ∪ {q | δ ≤ |h q.2 - t|})) (union_subset_union_right _
      fun q hq => (not_le.1 (show ¬|h q.2 - t| ≤ δ from hq)).le)
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hsub continuous_const)
    (isClosed_le continuous_const hsub)
  · rw [continuousOn_iff_continuous_domRestrict]
    set Q := {q : P × M | |h q.2 - t| ≤ δ}
    have hx : Continuous fun q : Q => (q : P × M).2 := continuous_snd.comp continuous_subtype_val
    have hd : Continuous fun q : Q => h (q : P × M).2 - t := (hh.comp hx).sub continuous_const
    have hfoot : Continuous fun q : Q =>
        (⟨Θ (t - h (q : P × M).2) (q : P × M).2, height_foot hΘ q.2⟩ : {x // h x = t}) :=
      (hΘ.continuous.comp ((continuous_const.sub (hh.comp hx)).prodMk hx)).subtype_mk _
    refine (hΘ.continuous.comp (hd.prodMk (hc.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (((continuous_projIcc (h := zero_le_one)).comp
          ((continuous_const (y := (1 : ℝ))).sub (hd.abs.div_const δ))).prodMk hfoot))))).congr
      fun q => ?_
    rw [domRestrict_apply, bandMove, dif_pos (⟨height_foot hΘ q.2, q.2⟩ :
      h (Θ (t - h (q : P × M).2) (q : P × M).2) = t ∧ |h (q : P × M).2 - t| ≤ δ)]
    rfl
  · exact continuousOn_snd.congr fun q hq => bandMove_of_le hΘ (h0 q.1) hq

private theorem exists_bandMove_eq (hh : Continuous h) (hΘ : Thin.IsBandFlow h Θ t δ)
    (H : I → {x // h x = t} ≃ₜ {x // h x = t})
    (hc : Continuous fun p : I × {x // h x = t} => H p.1 p.2)
    (h0 : H 0 = Homeomorph.refl _) :
    ∃ k : M ≃ₜ M, ∀ x, k x = bandMove h Θ t δ (fun u y => (H u y : M)) x := by
  set F : I → {x // h x = t} → M := fun u y => (H u y : M) with hF
  have hF0 : ∀ y, F 0 y = y := fun y => by simp [hF, h0]
  have hcont : Continuous (bandMove h Θ t δ F) :=
    (continuous_bandMove hh hΘ (P := Unit) (F := fun _ => F)
      ((continuous_subtype_val.comp hc).comp continuous_snd) fun _ => hF0).comp
      (Continuous.prodMk_right ())
  let e : M ≃ M :=
    { toFun := bandMove h Θ t δ F
      invFun := bandMove h Θ t δ fun u y => ((H u).symm y : M)
      left_inv := fun x => bandMove_bandMove hΘ (f := fun u => (H u).symm) (g := fun u => H u)
        (fun u y => (H u).symm_apply_apply y) x
      right_inv := fun x => bandMove_bandMove hΘ (f := fun u => H u) (g := fun u => (H u).symm)
        (fun u y => (H u).apply_symm_apply y) x }
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hcont, fun _ => rfl⟩

omit [T2Space M] [CompactSpace M] in
private theorem bandMove_of_level (hΘ : Thin.IsBandFlow h Θ t δ) {f : I → {x // h x = t} → M}
    {x : M} (hx : h x = t) : bandMove h Θ t δ f x = f 1 ⟨x, hx⟩ := by
  have hfoot : Θ (t - h x) x = x := by rw [hx, sub_self, hΘ.map_zero]
  rw [bandMove, dif_pos ⟨by rw [hfoot]; exact hx, by simp [hx, hΘ.pos.le]⟩]
  simp only [hx, sub_self, fade, abs_zero, zero_div, sub_zero, hΘ.map_zero, projIcc_right]
  rfl

/-- **An isotopy of a level extends** to a homeomorphism that keeps every level and every point
outside the band. -/
theorem exists_homeomorph_extend_level (hh : Continuous h) (hΘ : Thin.IsBandFlow h Θ t δ)
    (H : I → {x // h x = t} ≃ₜ {x // h x = t})
    (hc : Continuous fun p : I × {x // h x = t} => H p.1 p.2)
    (h0 : H 0 = Homeomorph.refl _) :
    ∃ k : M ≃ₜ M, (∀ x, h (k x) = h x) ∧ (∀ x, δ ≤ |h x - t| → k x = x) ∧
      ∀ x (hx : h x = t), k x = H 1 ⟨x, hx⟩ := by
  obtain ⟨k, hk⟩ := exists_bandMove_eq hh hΘ H hc h0
  refine ⟨k, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hk]; exact height_bandMove hΘ (fun u y => (H u y).2) x
  · rw [hk]; exact bandMove_of_le hΘ (fun y => by simp [h0]) hx
  · rw [hk]; exact bandMove_of_level hΘ hx

/-- **An isotopy of a level extends** to a homeomorphism that keeps every level and every point
outside the band and is isotopic to the identity. -/
theorem exists_isotopicThrough_extend_level (hh : Continuous h) (hΘ : Thin.IsBandFlow h Θ t δ)
    (H : I → {x // h x = t} ≃ₜ {x // h x = t})
    (hc : Continuous fun p : I × {x // h x = t} => H p.1 p.2)
    (h0 : H 0 = Homeomorph.refl _) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧ (∀ x, h (k x) = h x) ∧
      (∀ x, δ ≤ |h x - t| → k x = x) ∧ ∀ x (hx : h x = t), k x = H 1 ⟨x, hx⟩ := by
  -- the move with all times scaled by the parameter
  have hmem : ∀ s u : I, (s : ℝ) * u ∈ Icc (0 : ℝ) 1 := fun s u =>
    ⟨mul_nonneg s.2.1 u.2.1, mul_le_one₀ s.2.2 u.2.1 u.2.2⟩
  let scale : I → I → I := fun s u => ⟨(s : ℝ) * u, hmem s u⟩
  have hsc : Continuous fun q : I × I => scale q.1 q.2 := Continuous.subtype_mk (by fun_prop) _
  have hs0 : ∀ s, H (scale s 0) = Homeomorph.refl _ := fun s => by
    rw [show scale s 0 = 0 from Subtype.ext (by simp [scale]), h0]
  have hc' : ∀ s, Continuous fun p : I × {x // h x = t} => H (scale s p.1) p.2 := fun s =>
    hc.comp ((hsc.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  choose k hk using fun s => exists_bandMove_eq hh hΘ (fun u => H (scale s u)) (hc' s) (hs0 s)
  have hH0 : ∀ (s : I) y, (H (scale s 0) y : M) = y := fun s y => by simp [hs0]
  have hF : Continuous fun q : I × M =>
      bandMove h Θ t δ (fun u y => (H (scale q.1 u) y : M)) q.2 :=
    continuous_bandMove hh hΘ (F := fun s u y => (H (scale s u) y : M))
      (continuous_subtype_val.comp (hc.comp ((hsc.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))) hH0
  refine ⟨k 1, (Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hF⟩, fun x => ?_, fun x => (hk 1 x).symm,
    fun s => ⟨k s, Subgroup.mem_top _, hk s⟩⟩).symm, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show bandMove h Θ t δ (fun u y => (H (scale 0 u) y : M)) x = x
    have hz : ∀ u, scale 0 u = 0 := fun u => Subtype.ext (by simp [scale])
    by_cases hx : |h x - t| ≤ δ
    · rw [bandMove, dif_pos ⟨height_foot hΘ hx, hx⟩, hz, h0]
      show Θ (h x - t) (Θ (t - h x) x) = x
      rw [← hΘ.map_add, show h x - t + (t - h x) = 0 by ring, hΘ.map_zero]
    · exact dif_neg fun hh => hx hh.2
  · rw [hk]; exact height_bandMove hΘ (fun u y => (H (scale 1 u) y).2) x
  · rw [hk]; exact bandMove_of_le hΘ (hH0 1) hx
  · rw [hk, show (fun u y => (H (scale 1 u) y : M)) = fun u y => (H u y : M) by
      funext u y; rw [show scale 1 u = u from Subtype.ext (by simp [scale])]]
    exact bandMove_of_level hΘ hx

end Manifold3.SeifertIsotopy
