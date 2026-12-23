/-
The groups of the sides move along a band of regular values.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Cabling
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelFlow
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.SideLoops
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.PuncturedBand

/-!
# Moving a level of genus two along a band

A level of a band with sides free of rank two makes every level of the band one, and a power of a
primitive below a level is one below each higher level.

## Main results

* `Manifold3.SeifertIsotopy.GenusTwoSides.shift`
* `Manifold3.SeifertIsotopy.IsPrimitivePowerIn.shift`
-/

open Set Function Topology FundamentalGroup Surface
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ a b : ℝ}

/-- The level of a band keeps filling the side below it. -/
theorem surjective_lo_shift (hh : Continuous h) (hΘ : Thin.IsBandFlow h Θ t δ)
    (ha : a ∈ Icc (t - δ) (t + δ)) (hb : b ∈ Icc (t - δ) (t + δ))
    (hs : ∀ x, Surjective (FundamentalGroup.map (ContinuousMap.inclusion
      (fun y (hy : h y = a) => hy.le) : C({y | h y = a}, {y | h y ≤ a})) x))
    (x : {y | h y = b}) :
    Surjective (FundamentalGroup.map (ContinuousMap.inclusion
      (fun y (hy : h y = b) => hy.le) : C({y | h y = b}, {y | h y ≤ b})) x) := by
  obtain ⟨y, rfl⟩ := (levelHomeo hΘ ha hb).surjective x
  let ia : C({y | h y = a}, {y | h y ≤ a}) := ContinuousMap.inclusion fun y (hy : h y = a) => hy.le
  let ib : C({y | h y = b}, {y | h y ≤ b}) := ContinuousMap.inclusion fun y (hy : h y = b) => hy.le
  let ja : C({y | h y ≤ a}, {y | h y ≤ max a b}) :=
    ContinuousMap.inclusion fun y (hy : h y ≤ a) => hy.trans (le_max_left _ _)
  let jb : C({y | h y ≤ b}, {y | h y ≤ max a b}) :=
    ContinuousMap.inclusion fun y (hy : h y ≤ b) => hy.trans (le_max_right _ _)
  let φ : C({y | h y = a}, {y | h y = b}) := levelHomeo hΘ ha hb
  have hc : max a b ∈ Icc (t - δ) (t + δ) := ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hb.2⟩
  have hmem : ∀ p : I × {y | h y = a}, h (Θ ((p.1 : ℝ) * (b - a)) p.2) ≤ max a b := fun p => by
    have hp : h (p.2 : M) = a := p.2.2
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have hle : a + (p.1 : ℝ) * (b - a) ≤ max a b := by
      rcases le_total a b with hab | hab
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
    have hge : t - δ ≤ a + (p.1 : ℝ) * (b - a) := by nlinarith [ha.1, hb.1]
    rw [hΘ.height_of_mem (hp.symm ▸ ha) (by rw [hp]; exact ⟨hge, hle.trans hc.2⟩), hp]
    exact hle
  let H : (ja.comp ia).Homotopy (jb.comp (ib.comp φ)) :=
    { toFun := fun p => ⟨Θ ((p.1 : ℝ) * (b - a)) p.2, hmem p⟩
      continuous_toFun := (hΘ.continuous.comp (Continuous.prodMk (by fun_prop)
        (by fun_prop))).subtype_mk _
      map_zero_left := fun y => Subtype.ext (by simp [hΘ.map_zero]; rfl)
      map_one_left := fun y => Subtype.ext (by simp; rfl) }
  intro w
  have hja := bijective_map_lower hh hΘ ha hc (le_max_left _ _) (ia y)
  have hjb := bijective_map_lower hh hΘ hb hc (le_max_right _ _) (ib (φ y))
  obtain ⟨v, hv⟩ := hja.2 ((fundamentalGroupMulEquivOfPath (H.evalAt y)).symm
    (FundamentalGroup.map jb (ib (φ y)) w))
  obtain ⟨u, rfl⟩ := hs y v
  refine ⟨FundamentalGroup.map φ y u, hjb.1 ?_⟩
  have e : FundamentalGroup.map (jb.comp (ib.comp φ)) y u =
      FundamentalGroup.map jb (ib (φ y)) w := by
    rw [map_eq_mulEquivOfPath_evalAt H y u, map_comp_apply]
    exact (congrArg _ hv).trans (MulEquiv.apply_symm_apply _ _)
  rw [← e, map_comp_apply, map_comp_apply]
  rfl

/-- The sides below the levels of a band have free groups of rank two together. -/
theorem free_lo_shift (hh : Continuous h) (hΘ : Thin.IsBandFlow h Θ t δ)
    (ha : a ∈ Icc (t - δ) (t + δ)) (hb : b ∈ Icc (t - δ) (t + δ))
    (hf : ∀ x : {y | h y ≤ a}, Nonempty (FundamentalGroup {y | h y ≤ a} x ≃* FreeGroup (Fin 2)))
    (x : {y | h y ≤ b}) : Nonempty (FundamentalGroup {y | h y ≤ b} x ≃* FreeGroup (Fin 2)) := by
  rcases le_total b a with hba | hab
  · let j : C({y | h y ≤ b}, {y | h y ≤ a}) :=
      ContinuousMap.inclusion fun y (hy : h y ≤ b) => hy.trans hba
    obtain ⟨e⟩ := hf (j x)
    exact ⟨(MulEquiv.ofBijective _ (bijective_map_lower hh hΘ hb ha hba x)).trans e⟩
  -- a point of the higher side is pushed into the lower
  let g : M → ℝ := fun y => min 0 (a - h y)
  have hg : ∀ y, h y ≤ b → ∀ s : I, h (Θ ((s : ℝ) * g y) y) = h y + (s : ℝ) * g y := by
    intro y hy s
    rcases le_or_gt (h y) a with h1 | h1
    · simp [g, min_eq_left (sub_nonneg.2 h1), hΘ.map_zero]
    · rw [show g y = a - h y from min_eq_right (by linarith)]
      exact hΘ.height_of_mem ⟨ha.1.trans h1.le, hy.trans hb.2⟩
        ⟨by nlinarith [s.2.1, s.2.2, ha.1], by nlinarith [s.2.1, s.2.2, hb.2]⟩
  have hg1 : ∀ y, h y ≤ b → h (Θ (g y) y) ≤ a := fun y hy => by
    have := hg y hy 1
    simp only [Icc.coe_one, one_mul] at this
    rw [this]
    linarith [min_le_right 0 (a - h y)]
  let j : C({y | h y ≤ a}, {y | h y ≤ b}) :=
    ContinuousMap.inclusion fun y (hy : h y ≤ a) => hy.trans hab
  let x' : {y | h y ≤ a} := ⟨Θ (g x) x, hg1 x x.2⟩
  have hmem : ∀ s : I, h (Θ ((s : ℝ) * g x) x) ≤ b := fun s => by
    have hx : h (x : M) ≤ b := x.2
    rw [hg x hx s]
    have : g x ≤ 0 := min_le_left _ _
    nlinarith [s.2.1]
  let p : Path x (j x') :=
    { toFun := fun s => ⟨Θ ((s : ℝ) * g x) x, hmem s⟩
      continuous_toFun := (hΘ.continuous.comp
        (f := fun s : I => ((s : ℝ) * g x, (x : M))) (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [hΘ.map_zero])
      target' := Subtype.ext (by simp; rfl) }
  obtain ⟨e⟩ := hf x'
  exact ⟨((fundamentalGroupMulEquivOfPath p).trans
    (MulEquiv.ofBijective _ (bijective_map_lower hh hΘ ha hb hab x')).symm).trans e⟩

/-- **The levels of a band have sides free of rank two together.** -/
theorem GenusTwoSides.shift (hG : GenusTwoSides h a) (hh : Continuous h)
    (hΘ : Thin.IsBandFlow h Θ t δ) (ha : a ∈ Icc (t - δ) (t + δ))
    (hb : b ∈ Icc (t - δ) (t + δ)) : GenusTwoSides h b := by
  have ha' : -a ∈ Icc (-t - δ) (-t + δ) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : -b ∈ Icc (-t - δ) (-t + δ) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have e : {x | -h x = -b} = {x | h x = b} := Set.ext fun x => neg_inj
  have e' : {x | -h x ≤ -b} = {x | b ≤ h x} := Set.ext fun x => by simp
  refine ⟨hG.isOfType.of_homeomorph (levelHomeo hΘ ha hb),
    surjective_lo_shift hh hΘ ha hb hG.surjective_lo,
    surjective_map_inclusion_congr e e' _
      (surjective_lo_shift (h := fun y => -h y) hh.neg hΘ.neg ha' hb' hG.neg.surjective_lo),
    free_lo_shift hh hΘ ha hb hG.free_lo, ?_⟩
  have := free_lo_shift (h := fun y => -h y) hh.neg hΘ.neg ha' hb' hG.neg.free_lo
  rw [e'] at this
  exact this

/-- **A power of a primitive below a level is one below each higher level.** -/
theorem IsPrimitivePowerIn.shift {γ : Circle → M} {k : ℤ}
    (hγ : IsPrimitivePowerIn {y | h y ≤ a} γ k) (hh : Continuous h)
    (hΘ : Thin.IsBandFlow h Θ t δ) (ha : a ∈ Icc (t - δ) (t + δ))
    (hb : b ∈ Icc (t - δ) (t + δ)) (hab : a ≤ b) : IsPrimitivePowerIn {y | h y ≤ b} γ k := by
  obtain ⟨ρ, hρ, e, he⟩ := hγ
  let j : C({y | h y ≤ a}, {y | h y ≤ b}) :=
    ContinuousMap.inclusion fun y (hy : h y ≤ a) => hy.trans hab
  let E := MulEquiv.ofBijective _ (bijective_map_lower hh hΘ ha hb hab (ρ 1))
  refine isPrimitivePowerIn_of_representsLoop (ρ := j.comp ρ) hρ (E.symm.trans e)
    ((representsLoop_circleClass ρ).map j) (φ := MulEquiv.refl _) (i := 0) (v := 1) ?_
  show e (E.symm (E (circleClass ρ))) = _
  rw [MulEquiv.symm_apply_apply, he]
  simp

end Manifold3.SeifertIsotopy

end
