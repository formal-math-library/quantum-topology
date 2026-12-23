import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.HalfInjective
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.SeamCollar
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Seamed
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.SeamedInjective
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Line surfaces in the parts of a split exterior

An exterior split into two, with a line surface in each part, is an instance of seamed lines as
soon as the two traces agree on the seam. They do for staircase shapes with one number of lines:
the first climbs only over `Re z ≤ 0` and the second only over `Re z ≥ 0`, so the trace of the glued
surface on the outer torus has as slope the sum of the two slopes.

## Main results

* `Canon.ConnectedSumSurface.speed_eq_of_seamShape`
* `Canon.IsExteriorSplitting.seamedLines`
* `Canon.IsExteriorSplitting.exists_seamedLines_collar`
* `Canon.IsExteriorSplitting.outer_mem_glued_iff`
-/

noncomputable section

open Set Topology Real
open scoped unitInterval ComplexConjugate
open Canon.TorusExamples (expPair continuous_expPair)

namespace Canon

namespace ConnectedSumSurface

/-- The offset of the staircase of a side. -/
def seamOffset (s : Bool) : ℝ := bif s then 0 else π

/-- A staircase: it gains a turn in each turn and is constant on the seam of its side. -/
def seamStair (s : Bool) (u : ℝ) : ℝ := u - seamOffset s - arcsin (sin (u - seamOffset s))

/-- The staircase shape of height `C` and slope `r` on a side. -/
def seamShape (s : Bool) (r C : ℝ) : C(ℝ, ℝ) :=
  ⟨fun u => C + r * seamStair s u, by unfold seamStair; fun_prop⟩

theorem seamShape_add (s : Bool) (r C u : ℝ) :
    seamShape s r C (u + 2 * π) = seamShape s r C u + 2 * π * r := by
  simp only [seamShape, seamStair, ContinuousMap.coe_mk]
  rw [show u + 2 * π - seamOffset s = u - seamOffset s + 2 * π by ring, sin_add_two_pi]
  ring

/-- Over the seam of its side a staircase is a whole number of turns. -/
theorem exists_seamStair_eq (s : Bool) {u : ℝ} (hu : 0 ≤ SeamPaths.sideSign s * cos u) :
    ∃ m : ℤ, seamStair s u = m * (2 * π) := by
  set v := u - seamOffset s
  have hv : 0 ≤ cos v := by
    cases s <;> simpa [v, seamOffset, SeamPaths.sideSign, cos_sub] using hu
  have hθ : |Complex.arg (Circle.exp v : ℂ)| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 (by
    rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re])
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp v)).symm
  refine ⟨m, ?_⟩
  rw [seamStair]
  rw [show sin v = sin (Complex.arg (Circle.exp v : ℂ)) from
      (congrArg sin hm).trans (sin_periodic.int_mul m _),
    arcsin_sin (abs_le.1 hθ).1 (abs_le.1 hθ).2]
  linarith

/-- A shape is `C` up to whole gaps over the seam of its side. -/
theorem exists_seamShape_eq (s : Bool) {r : ℚ} {N : ℕ} (hN : 0 < N) (hr : r.den ∣ N) (C : ℝ)
    {u : ℝ} (hu : 0 ≤ SeamPaths.sideSign s * cos u) :
    ∃ j : ℤ, seamShape s r C u = C + j * (2 * π / N) := by
  obtain ⟨m, hm⟩ := exists_seamStair_eq s hu
  obtain ⟨g, rfl⟩ := hr
  refine ⟨m * r.num * g, ?_⟩
  have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_ne_zero
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left hN).ne'
  have hrn : (r : ℝ) * r.den = r.num := by exact_mod_cast r.mul_den_eq_num
  show C + (r : ℝ) * seamStair s u = _
  rw [hm]
  push_cast
  rw [← hrn]
  field_simp

/-- Shapes that differ by whole gaps have the same lines. -/
theorem exists_line_congr {g a b v : ℝ} (h : ∃ j : ℤ, a = b + j * g) :
    (∃ k : ℤ, v = a + k * g) ↔ ∃ k : ℤ, v = b + k * g := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨fun ⟨k, hk⟩ => ⟨j + k, by rw [hk]; push_cast; ring⟩,
    fun ⟨k, hk⟩ => ⟨k - j, by rw [hk]; push_cast; ring⟩⟩

/-- The side of a split exterior. -/
abbrev SplitSide (τ₁ τ₂ : SolidTorus → SphereThree) (b : Bool) : Type :=
  knotExterior (bif b then τ₁ else τ₂)

/-- Line surfaces of the sides that have staircase shapes and one number of lines agree on the
seam. -/
theorem mem_iff_of_seamShape {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (P₁ : LineSurface X) (P₂ : LineSurface Y) {r₁ r₂ : ℚ} {C : ℝ} {N : ℕ} (hN : 0 < N)
    (hr₁ : r₁.den ∣ N) (hr₂ : r₂.den ∣ N) (hn₁ : P₁.num = N) (hn₂ : P₂.num = N)
    (hs₁ : ∀ u, P₁.shape u = seamShape true r₁ C u)
    (hs₂ : ∀ u, P₂.shape u = seamShape false r₂ C u) (z : Torus) (hz : 0 ≤ seamSign true z) :
    P₁.torus z ∈ P₁.carrier ↔ P₂.torus (seamFlip z) ∈ P₂.carrier := by
  obtain ⟨u, hu⟩ := Circle.exp_surjective z.1
  obtain ⟨v, hv⟩ := Circle.exp_surjective z.2
  obtain rfl : z = expPair (u, v) := Prod.ext hu.symm hv.symm
  have hu₂ : 0 ≤ SeamPaths.sideSign false * cos (π - u) := by
    rw [← seamSign_expPair false (π - u, v), ← seamFlip_expPair (u, v),
      ← Bool.not_true, seamSign_seamFlip]
    exact hz
  rw [seamSign_expPair] at hz
  rw [seamFlip_expPair, P₁.mem_iff, P₂.mem_iff, hn₁, hn₂, hs₁, hs₂]
  exact (exists_line_congr (exists_seamShape_eq true hN hr₁ C hz)).trans
    (exists_line_congr (exists_seamShape_eq false hN hr₂ C hu₂)).symm

/-- Line surfaces with staircase shapes whose speeds alternate along the lines have equal speeds on
the seam, when the number of lines is even over each denominator. -/
theorem speed_eq_of_seamShape {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (P₁ : LineSurface X) (P₂ : LineSurface Y) {r₁ r₂ : ℚ} {C κ : ℝ} {M : ℕ} (hM : 0 < M)
    (hr₁ : r₁.den ∣ M) (hr₂ : r₂.den ∣ M) (hn₁ : P₁.num = 2 * M) (hn₂ : P₂.num = 2 * M)
    (hs₁ : ∀ u, P₁.shape u = seamShape true r₁ C u)
    (hs₂ : ∀ u, P₂.shape u = seamShape false r₂ C u)
    (hv₁ : ∀ (k : ℤ) u, P₁.speed (expPair (P₁.linePoint k u)) = (-1) ^ k * κ)
    (hv₂ : ∀ (k : ℤ) u, P₂.speed (expPair (P₂.linePoint k u)) = (-1) ^ k * κ)
    (z : Torus) (hz : 0 ≤ seamSign true z) (hzm : P₁.torus z ∈ P₁.carrier) :
    P₁.speed z = P₂.speed (seamFlip z) := by
  obtain ⟨u, hu⟩ := Circle.exp_surjective z.1
  obtain ⟨v, hv⟩ := Circle.exp_surjective z.2
  obtain rfl : z = expPair (u, v) := Prod.ext hu.symm hv.symm
  rw [seamSign_expPair] at hz
  have hu₂ : 0 ≤ SeamPaths.sideSign false * cos (π - u) := by
    rw [cos_pi_sub]
    simpa [SeamPaths.sideSign] using hz
  obtain ⟨k, hk⟩ := (P₁.mem_iff (u, v)).1 hzm
  obtain ⟨j₁, hj₁⟩ := exists_seamShape_eq true hM hr₁ C hz
  obtain ⟨j₂, hj₂⟩ := exists_seamShape_eq false hM hr₂ C hu₂
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have e₁ : P₁.linePoint k u = (u, v) := Prod.ext rfl hk.symm
  have e₂ : P₂.linePoint (k + 2 * (j₁ - j₂)) (π - u) = (π - u, v) := by
    refine Prod.ext rfl ?_
    show P₂.shape (π - u) + ((k + 2 * (j₁ - j₂) : ℤ) : ℝ) * (2 * π / P₂.num) = v
    dsimp only at hk
    rw [hk, hs₁, hs₂, hj₁, hj₂, hn₁, hn₂]
    push_cast
    field_simp
    ring
  have q₁ := hv₁ k u
  have q₂ := hv₂ (k + 2 * (j₁ - j₂)) (π - u)
  rw [e₁] at q₁
  rw [e₂] at q₂
  rw [seamFlip_expPair, q₁, q₂, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
  norm_num

end ConnectedSumSurface

open ConnectedSumSurface

variable {τ₁ τ₂ τ : SolidTorus → SphereThree} {h₁ : IsTube τ₁} {h₂ : IsTube τ₂} {h : IsTube τ}
  {i₁ : knotExterior τ₁ → knotExterior τ} {i₂ : knotExterior τ₂ → knotExterior τ}
  (s : IsExteriorSplitting h₁ h₂ h i₁ i₂)
  (P₁ : LineSurface (knotExterior τ₁)) (P₂ : LineSurface (knotExterior τ₂))
  (ht₁ : ∀ z, P₁.torus z = h₁.isTubeFamily.boundaryTorus () z)
  (ht₂ : ∀ z, P₂.torus z = h₂.isTubeFamily.boundaryTorus () z)
  (hmem : ∀ z, 0 ≤ seamSign true z →
    (P₁.torus z ∈ P₁.carrier ↔ P₂.torus (seamFlip z) ∈ P₂.carrier))

namespace IsExteriorSplitting

/-- Line surfaces in the two parts that agree on the seam, as seamed lines. -/
def seamedLines : SeamedLines (SplitSide τ₁ τ₂) (knotExterior τ) where
  surface := fun b => match b with
    | true => P₁
    | false => P₂
  incl := fun b => match b with
    | true => ⟨i₁, s.isClosedEmbedding_left.continuous⟩
    | false => ⟨i₂, s.isClosedEmbedding_right.continuous⟩
  isClosedEmbedding_incl := fun b => match b with
    | true => s.isClosedEmbedding_left
    | false => s.isClosedEmbedding_right
  range_union := s.range_union_range
  eq_iff x y := by
    refine (s.eq_iff x y).trans ⟨?_, ?_⟩
    · rintro ⟨z, z', w, hz, hzz, rfl, rfl⟩
      refine ⟨(z, w), by simpa [seamSign, SeamPaths.sideSign] using hz, (ht₁ _).symm, ?_⟩
      show _ = P₂.torus _
      rw [ht₂]
      obtain rfl : z' = (seamFlip (z, w)).1 := Subtype.ext (hzz.trans (coe_seamFlip (z, w)).symm)
      rfl
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨z.1, (seamFlip z).1, z.2, by simpa [seamSign, SeamPaths.sideSign] using hz,
        coe_seamFlip z, ht₁ z, ht₂ (seamFlip z)⟩
  outer := ⟨h.isTubeFamily.boundaryTorus (), h.continuous_boundaryTorus⟩
  isEmbedding_outer := (h.continuous_boundaryTorus.isClosedEmbedding fun _ _ e =>
    SolidTorus.boundaryMap_injective (h.isEmbedding.injective (congrArg Subtype.val e))).isEmbedding
  incl_torus := fun b z hz => by
    cases b
    · show i₂ (P₂.torus z) = _
      rw [ht₂]
      exact s.right_boundaryTorus z.1 z.2 (by simpa [seamSign, SeamPaths.sideSign] using hz)
    · show i₁ (P₁.torus z) = _
      rw [ht₁]
      exact s.left_boundaryTorus z.1 z.2 (by simpa [seamSign, SeamPaths.sideSign] using hz)
  mem_iff := hmem

/-- The seam of seamed lines in a split exterior has a bicollar whose positive side is the first
part. -/
theorem exists_seamedLines_collar :
    ∃ c : (s.seamedLines P₁ P₂ ht₁ ht₂ hmem).seam × Ioo (-1 : ℝ) 1 → knotExterior τ,
      IsOpenEmbedding c ∧ (∀ x, c (x, ⟨0, by simp⟩) = x) ∧
      ∀ b, ∀ z ∈ range c, z ∈ (s.seamedLines P₁ P₂ ht₁ ht₂ hmem).half b ↔
        0 ≤ SeamPaths.sideSign b * TwoSidedLift.height c z := by
  obtain ⟨γ, c, hγ, hrange, -, hc, hc0, hl, hr, -⟩ := s.exists_seamCollar
  let e : SeamAnnulus ≃ₜ (s.seamedLines P₁ P₂ ht₁ ht₂ hmem).seam :=
    hγ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let c' : (s.seamedLines P₁ P₂ ht₁ ht₂ hmem).seam × Ioo (-1 : ℝ) 1 → knotExterior τ :=
    fun p => c (e.symm p.1, p.2)
  have hc' : IsOpenEmbedding c' :=
    hc.comp (e.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding
  refine ⟨c', hc', fun x => ?_, ?_⟩
  · show c (e.symm x, _) = x
    rw [hc0, show γ (e.symm x) = (e (e.symm x) : knotExterior τ) from rfl, e.apply_symm_apply]
  · rintro b _ ⟨p, rfl⟩
    rw [TwoSidedLift.height_apply hc'.injective]
    cases b
    · show c _ ∈ range i₂ ↔ _
      rw [hr]
      simp [SeamPaths.sideSign]
    · show c _ ∈ range i₁ ↔ _
      rw [hl]
      simp [SeamPaths.sideSign]

/-- Paths of a side that are homotopic in the whole are homotopic there, given meridian angles. -/
theorem homotopic_seamedLines_incl (ψ₁ : C(knotExterior τ₁, Circle))
    (hψ₁ : ∀ t, ψ₁ (h₁.isTubeFamily.boundaryTorus () t) = t.2)
    (ψ₂ : C(knotExterior τ₂, Circle))
    (hψ₂ : ∀ t, ψ₂ (h₂.isTubeFamily.boundaryTorus () t) = t.2)
    (b : Bool) {x y : SplitSide τ₁ τ₂ b} (γ δ : Path x y)
    (hγ : (γ.map ((s.seamedLines P₁ P₂ ht₁ ht₂ hmem).incl b).continuous).Homotopic
      (δ.map ((s.seamedLines P₁ P₂ ht₁ ht₂ hmem).incl b).continuous)) : γ.Homotopic δ := by
  cases b
  · exact s.homotopic_of_map_right ψ₁ hψ₁ hγ
  · exact s.homotopic_of_map_left ψ₂ hψ₂ hγ

/-- Homotopic paths on the torus of a side, lifted from one point, end at the same height. -/
theorem snd_eq_seamedLines (ψ₁ : C(knotExterior τ₁, Circle))
    (hψ₁ : ∀ t, ψ₁ (h₁.isTubeFamily.boundaryTorus () t) = t.2)
    (ψ₂ : C(knotExterior τ₂, Circle))
    (hψ₂ : ∀ t, ψ₂ (h₂.isTubeFamily.boundaryTorus () t) = t.2)
    (b : Bool) {x y : SplitSide τ₁ τ₂ b} (γ γ' : Path x y) (L L' : C(I, ℝ × ℝ))
    (h0 : L 0 = L' 0)
    (hL : ∀ t, ((s.seamedLines P₁ P₂ ht₁ ht₂ hmem).surface b).plane (L t) = γ t)
    (hL' : ∀ t, ((s.seamedLines P₁ P₂ ht₁ ht₂ hmem).surface b).plane (L' t) = γ' t)
    (hγ : γ.Homotopic γ') : (L 1).2 = (L' 1).2 := by
  cases b
  · exact P₂.snd_eq_of_homotopic ψ₂ (fun z => by rw [ht₂, hψ₂]) γ γ' L L' h0 hL hL' hγ
  · exact P₁.snd_eq_of_homotopic ψ₁ (fun z => by rw [ht₁, hψ₁]) γ γ' L L' h0 hL hL' hγ

/-- For staircase shapes the trace on the outer torus is a family of graphs of slope `r₁ + r₂`. -/
theorem outer_mem_glued_iff {r₁ r₂ : ℚ} {C : ℝ} {N : ℕ} (hN : 0 < N) (hr₁ : r₁.den ∣ N)
    (hr₂ : r₂.den ∣ N) (hn₁ : P₁.num = N) (hn₂ : P₂.num = N)
    (hs₁ : ∀ u, P₁.shape u = seamShape true r₁ C u)
    (hs₂ : ∀ u, P₂.shape u = seamShape false r₂ C u) (z : Torus) :
    h.isTubeFamily.boundaryTorus () z ∈ (s.seamedLines P₁ P₂ ht₁ ht₂ hmem).glued ↔
      ∃ w : ℝ × ℝ, expPair w = z ∧ ∃ k : ℤ,
        w.2 = seamShape true r₁ C w.1 + (seamShape false r₂ C w.1 - C) + k * (2 * π / N) := by
  set S := s.seamedLines P₁ P₂ ht₁ ht₂ hmem
  have key : ∀ w : ℝ × ℝ, h.isTubeFamily.boundaryTorus () (expPair w) ∈ S.glued ↔ ∃ k : ℤ,
      w.2 = seamShape true r₁ C w.1 + (seamShape false r₂ C w.1 - C) + k * (2 * π / N) := by
    intro w
    have hout : ∀ b, seamSign b (expPair w) ≤ 0 →
        (h.isTubeFamily.boundaryTorus () (expPair w) ∈ S.glued ↔
          (S.surface b).torus (expPair w) ∈ (S.surface b).carrier) := fun b hb => by
      rw [show h.isTubeFamily.boundaryTorus () (expPair w) = S.outer (expPair w) from rfl,
        ← S.incl_torus b _ hb]
      exact ⟨S.mem_carrier_of_mem_glued b, fun hx => (S.toGlued b ⟨_, hx⟩).2⟩
    rcases le_total (cos w.1) 0 with hc | hc
    · rw [hout true (by rw [seamSign_expPair]; simpa [SeamPaths.sideSign] using hc)]
      refine ((P₁.mem_iff w).trans (by rw [hn₁, hs₁])).trans (exists_line_congr ?_).symm
      obtain ⟨j, hj⟩ := exists_seamShape_eq false hN hr₂ C (u := w.1)
        (by simpa [SeamPaths.sideSign] using hc)
      exact ⟨j, by rw [hj]; ring⟩
    · rw [hout false (by rw [seamSign_expPair]; simpa [SeamPaths.sideSign] using hc)]
      refine ((P₂.mem_iff w).trans (by rw [hn₂, hs₂])).trans (exists_line_congr ?_).symm
      obtain ⟨j, hj⟩ := exists_seamShape_eq true hN hr₁ C (u := w.1)
        (by simpa [SeamPaths.sideSign] using hc)
      exact ⟨j, by rw [hj]; ring⟩
  constructor
  · intro hz
    obtain ⟨u, hu⟩ := Circle.exp_surjective z.1
    obtain ⟨v, hv⟩ := Circle.exp_surjective z.2
    obtain rfl : z = expPair (u, v) := Prod.ext hu.symm hv.symm
    exact ⟨(u, v), rfl, (key (u, v)).1 hz⟩
  · rintro ⟨w, rfl, hw⟩
    exact (key w).2 hw

end IsExteriorSplitting

end Canon

end
