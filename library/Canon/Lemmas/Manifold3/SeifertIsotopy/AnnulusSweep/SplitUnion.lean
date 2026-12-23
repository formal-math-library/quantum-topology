/-
The group of the exterior of a knot below a level is the image of the group above.
-/
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelFlow

/-!
# The side above a level fills the exterior of a knot below it

Let a knot lie below a level with a band, and let the loops of the level fill the side below off
the knot. A thickened lower side and the open upper side cover the exterior and meet in a product
with the level, so the loops above the level fill the exterior.

## Main results

* `Manifold3.SeifertIsotopy.isPathConnected_superlevel`
* `Manifold3.SeifertIsotopy.surjective_map_upper_compl`
-/

open Set Function Topology FundamentalGroup
open Path.Homotopic.Quotient renaming mk → qmk
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ u : ℝ} {K : Set M}

/-- Above a path connected level of a path connected space all is path connected. -/
theorem isPathConnected_superlevel [PathConnectedSpace M] (hh : Continuous h)
    (hS : IsPathConnected {x | h x = u}) : IsPathConnected {x | u ≤ h x} := by
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  refine ⟨x₀, (le_of_eq hx₀.out.symm : u ≤ h x₀), fun {y} hy => ?_⟩
  have key : ∃ z, h z = u ∧ JoinedIn {x | u ≤ h x} z y := by
    let p : Path y x₀ := PathConnectedSpace.somePath y x₀
    set T : Set I := {s | h (p s) ≤ u} with hT
    have hTc : IsClosed T := isClosed_le (hh.comp p.continuous) continuous_const
    have hne : T.Nonempty := ⟨1, by simp [hT, hx₀.out]⟩
    obtain ⟨s, hs, hmin⟩ := hTc.isCompact.exists_isLeast hne
    have hbefore : ∀ r, r ≤ s → u ≤ h (p r) := by
      intro r hr
      by_contra hlt
      rw [not_le] at hlt
      have hrs : r = s := le_antisymm hr (hmin hlt.le)
      obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc' (f := fun w : I => h (p w))
        (show (0 : I) ≤ r from bot_le) (hh.comp p.continuous).continuousOn
        (show u ∈ Icc (h (p r)) (h (p 0)) from ⟨hlt.le, by rw [p.source]; exact hy⟩)
      have : s ≤ w := hmin (le_of_eq hw')
      have hwr : w = r := le_antisymm hw.2 (hrs ▸ this)
      simp only [hwr] at hw'
      exact hlt.ne hw'
    refine ⟨p s, le_antisymm hs (hbefore s le_rfl), ?_⟩
    refine JoinedIn.symm ⟨(p.subpath 0 s).cast p.source.symm rfl, fun r => ?_⟩
    have hr := mem_range_self (f := p.subpath 0 s) r
    rw [Path.range_subpath_of_le p 0 s bot_le] at hr
    obtain ⟨v, hv, hv'⟩ := hr
    show u ≤ h (p.subpath 0 s r)
    rw [← hv']
    exact hbefore v hv.2
  obtain ⟨z, hz, hj⟩ := key
  exact ((hS.joinedIn x₀ hx₀ z hz).mono fun x hx => (le_of_eq hx.out.symm : u ≤ h x)).trans hj

/-- **The loops above fill the exterior.** -/
theorem surjective_map_upper_compl [PathConnectedSpace M] (hh : Continuous h)
    (hΘ : Thin.IsBandFlow h Θ t δ) (hu : u ∈ Ioo (t - δ) (t + δ))
    (hK : ∀ x ∈ K, h x < u) (hS : IsPathConnected {x | h x = u})
    (hA : IsPathConnected ({x | h x ≤ u} \ K))
    (hsurj : ∀ x, Surjective (FundamentalGroup.map (ContinuousMap.inclusion
      (fun y (hy : h y = u) => ⟨hy.le, fun hk => (hK y hk).ne hy⟩) :
        C({y | h y = u}, ↥({y | h y ≤ u} \ K))) x))
    (x : {y | h y = u}) :
    Surjective (FundamentalGroup.map (ContinuousMap.inclusion
      (fun y (hy : u ≤ h y) hk => (hK y hk).not_ge hy) : C({y | u ≤ h y}, ↥Kᶜ))
        ⟨x, x.2.ge⟩) := by
  set η := (t + δ - u) / 2 with hη
  have hη0 : 0 < η := by linarith [hu.2]
  set b := u + 2 * η with hb
  have hband : ∀ {r}, r ∈ Icc u b → r ∈ Icc (t - δ) (t + δ) := fun hr =>
    ⟨hu.1.le.trans hr.1, hr.2.trans (by linarith)⟩
  have hpush : ∀ y r, h y ∈ Icc u b → h y + r ∈ Icc u b → h (Θ r y) = h y + r := fun y r h1 h2 =>
    hΘ.height_of_mem (hband h1) (hband h2)
  have hKn : ∀ y, u ≤ h y → y ∉ K := fun y hy hk => (hK y hk).not_ge hy
  -- the two open sets
  let U : Set ↥Kᶜ := {y | h y < b}
  let V : Set ↥Kᶜ := {y | u < h y}
  let incl : C({y | u ≤ h y}, ↥Kᶜ) :=
    ContinuousMap.inclusion fun y hy hk => (hK y hk).not_ge hy
  let x' : ↥Kᶜ := incl ⟨x, x.2.ge⟩
  -- the base point in the band
  have hxh : h x ∈ Icc u b := ⟨x.2.ge, x.2.le.trans (by linarith)⟩
  have hpx : ∀ s : I, h (Θ ((s : ℝ) * η) x) = u + s * η := fun s => by
    have h1 := s.2.1
    have h2 := s.2.2
    rw [hpush x _ hxh ⟨by rw [x.2.out]; nlinarith, by rw [x.2.out]; nlinarith⟩, x.2.out]
  let w : ↥Kᶜ := ⟨Θ η x, hKn _ (by have := hpx 1; simp only [Icc.coe_one, one_mul] at this
                                   linarith)⟩
  let P : Path x' w :=
    { toFun := fun s => ⟨Θ ((s : ℝ) * η) x, hKn _ (by rw [hpx]; nlinarith [s.2.1])⟩
      continuous_toFun := (hΘ.continuous.comp (((continuous_subtype_val.mul
        continuous_const)).prodMk continuous_const)).subtype_mk _
      source' := Subtype.ext (by simp [hΘ.map_zero, x']; rfl)
      target' := Subtype.ext (by simp [w]) }
  have hwU : w ∈ U ∩ V := by
    have := hpx 1
    simp only [Icc.coe_one, one_mul] at this
    exact ⟨show h (Θ η x) < b by linarith, show u < h (Θ η x) by linarith⟩
  have hPU : ∀ s, P s ∈ U := fun s => by
    show h (Θ _ _) < b
    rw [hpx]; nlinarith [s.2.2]
  have hPu : ∀ s, u ≤ h (P s) := fun s => by
    show u ≤ h (Θ _ _)
    rw [hpx]; nlinarith [s.2.1]
  let e := fundamentalGroupMulEquivOfPath P
  let S : Subgroup (FundamentalGroup ↥Kᶜ w) :=
    (FundamentalGroup.map incl ⟨x, x.2.ge⟩).range.map e.toMonoidHom
  have hback : ∀ q : Path w w,
      e (fromPath (qmk ((P.trans q).trans P.symm))) = fromPath (qmk q) := fun q => by
    show fundamentalGroupMulEquivOfPath P _ = _
    rw [fundamentalGroupMulEquivOfPath_apply]
    show (qmk P.symm).trans ((qmk ((P.trans q).trans P.symm)).trans (qmk P)) = qmk q
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have hmem : ∀ q : Path w w, fromPath (qmk ((P.trans q).trans P.symm)) ∈
      (FundamentalGroup.map incl ⟨x, x.2.ge⟩).range → fromPath (qmk q) ∈ S := fun q hq =>
    ⟨_, hq, hback q⟩
  -- loops of the upper side
  have hSV : ∀ q : Path w w, (∀ s, q s ∈ V) → fromPath (qmk q) ∈ S := by
    intro q hq
    refine hmem q ?_
    have hall : ∀ s, u ≤ h ((P.trans q).trans P.symm s) := fun s => by
      have hs := mem_range_self (f := (P.trans q).trans P.symm) s
      rw [Path.trans_range, Path.trans_range, Path.symm_range] at hs
      rcases hs with (⟨r, e⟩ | ⟨r, e⟩) | ⟨r, e⟩
      · exact e ▸ hPu r
      · exact e ▸ (hq r).out.le
      · exact e ▸ hPu r
    let q' : Path (⟨x, x.2.ge⟩ : {y | u ≤ h y}) ⟨x, x.2.ge⟩ :=
      { toFun := fun s => ⟨((P.trans q).trans P.symm s : ↥Kᶜ), hall s⟩
        continuous_toFun := (continuous_subtype_val.comp (Path.continuous _)).subtype_mk _
        source' := Subtype.ext (congrArg (Subtype.val (p := (· ∈ Kᶜ)))
          ((P.trans q).trans P.symm).source :)
        target' := Subtype.ext (congrArg (Subtype.val (p := (· ∈ Kᶜ)))
          ((P.trans q).trans P.symm).target :) }
    refine ⟨fromPath (qmk q'), ?_⟩
    exact congrArg (fun p : Path x' x' => fromPath (qmk p))
      (Path.ext (funext fun s => Subtype.ext rfl))
  -- the thickened lower side
  have hAC : ({y | h y ≤ u} \ K) ⊆ {y | h y < b} \ K := fun y hy =>
    ⟨hy.1.out.trans_lt (by linarith), hy.2⟩
  have hmove : ∀ y, u < h y → h y < b → ∀ s : I,
      h (Θ ((s : ℝ) * (u - h y)) y) = h y + s * (u - h y) ∧
        h y + (s : ℝ) * (u - h y) ∈ Icc u (h y) := fun y h1 h2 s => by
    have h3 : h y + (s : ℝ) * (u - h y) ∈ Icc u (h y) :=
      ⟨by nlinarith [s.2.2], by nlinarith [s.2.1]⟩
    exact ⟨hpush y _ ⟨h1.le, h2.le⟩ ⟨h3.1, h3.2.trans h2.le⟩, h3⟩
  have hdown : ∀ y, y ∉ K → h y < b → ∀ s : I,
      Θ ((s : ℝ) * min 0 (u - h y)) y ∈ {y | h y < b} \ K := by
    intro y hyK hyb s
    rcases le_or_gt (h y) u with h1 | h1
    · rw [min_eq_left (sub_nonneg.2 h1), mul_zero, hΘ.map_zero]
      exact ⟨hyb, hyK⟩
    · rw [min_eq_right (by linarith)]
      obtain ⟨he, hr⟩ := hmove y h1 hyb s
      exact ⟨show h _ < b by rw [he]; linarith [hr.2], hKn _ (by rw [he]; exact hr.1)⟩
  have hret : ∀ y, y ∉ K → h y < b → Θ (min 0 (u - h y)) y ∈ {y | h y ≤ u} \ K := by
    intro y hyK hyb
    rcases le_or_gt (h y) u with h1 | h1
    · rw [min_eq_left (sub_nonneg.2 h1), hΘ.map_zero]
      exact ⟨h1, hyK⟩
    · obtain ⟨he, -⟩ := hmove y h1 hyb 1
      rw [Icc.coe_one, one_mul] at he
      rw [min_eq_right (by linarith)]
      exact ⟨show h _ ≤ u by rw [he]; linarith, hKn _ (by rw [he]; linarith)⟩
  have hbij := bijective_map_inclusion_of_push hAC
    (g := fun y => min 0 (u - h y)) (by fun_prop) hΘ.continuous hΘ.map_zero
    (fun y hy => min_eq_left (sub_nonneg.2 hy.1)) (fun y hy => hdown y hy.2 hy.1)
    (fun y hy => hret y hy.2 hy.1) ⟨x, x.2.le, hKn _ x.2.ge⟩
  have hSU : ∀ q : Path w w, (∀ s, q s ∈ U) → fromPath (qmk q) ∈ S := by
    intro q hq
    refine hmem q ?_
    have hall : ∀ s, (P.trans q).trans P.symm s ∈ U := fun s => by
      have hs := mem_range_self (f := (P.trans q).trans P.symm) s
      rw [Path.trans_range, Path.trans_range, Path.symm_range] at hs
      rcases hs with (⟨r, e⟩ | ⟨r, e⟩) | ⟨r, e⟩
      · exact e ▸ hPU r
      · exact e ▸ hq r
      · exact e ▸ hPU r
    let C := {y | h y < b} \ K
    let jC : C(↥C, ↥Kᶜ) := ContinuousMap.inclusion fun y hy => hy.2
    let q' : Path (⟨x, hAC ⟨x.2.le, hKn _ x.2.ge⟩⟩ : ↥C) ⟨x, hAC ⟨x.2.le, hKn _ x.2.ge⟩⟩ :=
      { toFun := fun s => ⟨((P.trans q).trans P.symm s : ↥Kᶜ),
          hall s, ((P.trans q).trans P.symm s).2⟩
        continuous_toFun := (continuous_subtype_val.comp (Path.continuous _)).subtype_mk _
        source' := Subtype.ext (congrArg (Subtype.val (p := (· ∈ Kᶜ)))
          ((P.trans q).trans P.symm).source :)
        target' := Subtype.ext (congrArg (Subtype.val (p := (· ∈ Kᶜ)))
          ((P.trans q).trans P.symm).target :) }
    obtain ⟨a, ha⟩ := hbij.2 (fromPath (qmk q'))
    obtain ⟨l, hl⟩ := hsurj x a
    refine ⟨FundamentalGroup.map (ContinuousMap.inclusion
      (fun y (hy : h y = u) => hy.ge) : C({y | h y = u}, {y | u ≤ h y})) x l, ?_⟩
    have h2 : FundamentalGroup.map jC _ (fromPath (qmk q')) =
        fromPath (qmk ((P.trans q).trans P.symm)) :=
      congrArg (fun p : Path x' x' => fromPath (qmk p))
        (Path.ext (funext fun s => Subtype.ext rfl))
    have h3 := congrArg (FundamentalGroup.map jC _)
      ((congrArg (FundamentalGroup.map (ContinuousMap.inclusion hAC) _) hl).trans ha)
    exact Eq.trans ((map_comp_apply incl _ x l).symm.trans
      (by rw [← map_comp_apply, ← map_comp_apply]; rfl)) (h3.trans h2)
  -- the two sets are path connected
  have hUc : IsPathConnected U := by
    refine ⟨x', show h x < b by rw [x.2.out]; linarith, fun {y} hy => ?_⟩
    have hj : JoinedIn U ⟨Θ (min 0 (u - h y)) y, (hret y y.2 hy).2⟩ y := JoinedIn.symm
      ⟨{ toFun := fun s => ⟨Θ ((s : ℝ) * min 0 (u - h y)) y, (hdown y y.2 hy s).2⟩
         continuous_toFun := (hΘ.continuous.comp ((continuous_subtype_val.mul
           continuous_const).prodMk continuous_const)).subtype_mk _
         source' := Subtype.ext (by simp [hΘ.map_zero])
         target' := Subtype.ext (by simp) }, fun s => (hdown y y.2 hy s).1⟩
    obtain ⟨p, hp⟩ := hA.joinedIn x ⟨x.2.le, hKn _ x.2.ge⟩ _ (hret y y.2 hy)
    refine JoinedIn.trans ⟨{
      toFun := fun s => ⟨p s, (hp s).2⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }, fun s => show h (p s) < b from
        (hp s).1.out.trans_lt (by linarith)⟩ hj
  have hW : IsPathConnected (U ∩ V) := by
    refine ⟨w, hwU, fun {y} ⟨hy1, hy2⟩ => ?_⟩
    have hyh : h y ∈ Icc u b := ⟨hy2.le, hy1.le⟩
    have hz : h (Θ (u - h y) y) = u := by
      rw [hpush y _ hyh (by rw [add_sub_cancel]; exact ⟨le_rfl, by linarith⟩), add_sub_cancel]
    obtain ⟨p, hp⟩ := hS.joinedIn x x.2 _ hz
    let r : C(I, ℝ) := ⟨fun s => (1 - (s : ℝ)) * η + s * (h y - u), by fun_prop⟩
    have hr : ∀ s, u + r s ∈ Ioo u b := fun s => by
      have h1 := s.2.1
      have h2 := s.2.2
      show u + ((1 - (s : ℝ)) * η + s * (h y - u)) ∈ Ioo u b
      have e1 : (0 : ℝ) < η ∧ η < b - u := ⟨hη0, by linarith⟩
      have e2 : (0 : ℝ) < h y - u ∧ h y - u < b - u :=
        ⟨by linarith [hy2.out], by linarith [hy1.out]⟩
      have := (convex_Ioo (0 : ℝ) (b - u)) e1 e2 (show (0 : ℝ) ≤ 1 - s by linarith) h1 (by ring)
      simp only [smul_eq_mul, mem_Ioo] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hh' : ∀ s, h (Θ (r s) (p s)) = u + r s := fun s => by
      rw [hpush (p s) _ ⟨(hp s).out.ge, (hp s).out.le.trans (by linarith)⟩
        (by rw [(hp s).out]; exact Ioo_subset_Icc_self (hr s)), (hp s).out]
    refine ⟨{
      toFun := fun s => ⟨Θ (r s) (p s), hKn _ (by rw [hh']; exact (hr s).1.le)⟩
      continuous_toFun := (hΘ.continuous.comp ((map_continuous r).prodMk p.continuous)).subtype_mk _
      source' := Subtype.ext (by simp [r, w, p.source])
      target' := Subtype.ext ?_ }, fun s => ⟨show h (Θ (r s) (p s)) < b by
          linarith [hh' s, (hr s).2],
        show u < h (Θ (r s) (p s)) by linarith [hh' s, (hr s).1]⟩⟩
    show Θ ((1 - ((1 : I) : ℝ)) * η + ((1 : I) : ℝ) * (h y - u)) (p 1) = y
    rw [p.target, Icc.coe_one, ← hΘ.map_add]
    ring_nf
    exact hΘ.map_zero _
  have hV : IsPathConnected V := by
    refine ⟨w, hwU.2, fun {y} hy => ?_⟩
    by_cases hyb : h y < b
    · exact (hW.joinedIn w hwU y ⟨hyb, hy⟩).mono inter_subset_right
    obtain ⟨p, hp⟩ := (isPathConnected_superlevel hh hS).joinedIn x x.2.ge y hy.out.le
    -- lifted clear of the level
    let g : M → ℝ := fun z => max 0 (u + η - h z)
    have hg : ∀ s, u + η ≤ h (Θ (g (p s)) (p s)) := fun s => by
      rcases le_or_gt (u + η) (h (p s)) with h1 | h1
      · rw [show g (p s) = 0 from max_eq_left (by linarith), hΘ.map_zero]
        exact h1
      · rw [show g (p s) = u + η - h (p s) from max_eq_right (by linarith),
          hpush _ _ ⟨hp s, by linarith⟩ (by rw [add_sub_cancel]; exact ⟨by linarith, by linarith⟩),
          add_sub_cancel]
    refine ⟨{
      toFun := fun s => ⟨Θ (g (p s)) (p s), hKn _ (by linarith [hg s])⟩
      continuous_toFun := (hΘ.continuous.comp (((continuous_const.max
        (continuous_const.sub hh)).comp p.continuous).prodMk p.continuous)).subtype_mk _
      source' := Subtype.ext ?_
      target' := Subtype.ext ?_ }, fun s => show u < h (Θ (g (p s)) (p s)) by linarith [hg s]⟩
    · show Θ (g (p 0)) (p 0) = Θ η x
      rw [p.source, show g x = η from by simp [g, x.2.out, hη0.le]]
    · show Θ (g (p 1)) (p 1) = y
      rw [p.target, show g y = 0 from max_eq_left (by linarith), hΘ.map_zero]
  have hcov : U ∪ V = univ := eq_univ_of_forall fun y =>
    (lt_or_ge (h y) b).imp id fun h1 => show u < h y by linarith
  have key := eq_top_of_isOpen_union (isOpen_lt (hh.comp continuous_subtype_val) continuous_const)
    (isOpen_lt continuous_const (hh.comp continuous_subtype_val)) hcov hUc hV hW hwU S hSU hSV
  intro z
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := (key.symm ▸ Subgroup.mem_top (e z) : e z ∈ S)
  exact ⟨l, e.injective hl⟩

end Manifold3.SeifertIsotopy

end
