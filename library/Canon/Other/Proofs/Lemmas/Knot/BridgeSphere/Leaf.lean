import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Column
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Position

/-!
# Leaves of a position

A leaf is a region of the sphere above a saddle that holds one critical point, a maximum, and is
not all of what lies above the saddle there. A leaf is flat when, in the coordinates of
`polar`, the sphere near it is the graph of a function with two critical points which a change
supported in the chosen window removes, nothing else is above the graph save a vertical piece of
the knot, and what is below is over a compact set and may be pushed through a vertical slab.

## Main definitions

* `Canon.BridgeSphere.directedHeight`, `Canon.BridgeSphere.directedPolar`: heights and
  coordinates counted towards either pole.
* `Canon.BridgeSphere.IsLeaf`, `Canon.BridgeSphere.IsOuter`, `Canon.BridgeSphere.DescendsInside`,
  `Canon.BridgeSphere.IsFlatLeaf`.

## Main statements

* `Canon.BridgeSphere.exists_polarConj`: isotopies of compact support in the coordinates of
  `polar` act on space.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The sign of a direction: `-1` towards the origin, `1` away from it. -/
def sign (down : Bool) : ℝ := if down then -1 else 1

/-- The height of a position in a direction. -/
def directedHeight (down : Bool) (φ : AmbientIsotopy) (x : E) : ℝ :=
  sign down * radialHeight φ x

/-- The half turn about the first axis for the direction towards the origin, the identity for the
other. -/
def flip (down : Bool) (p : E) : E := !₂[p 0, sign down * p 1, sign down * p 2]

lemma sign_mul_self (down : Bool) : sign down * sign down = 1 := by cases down <;> norm_num [sign]

lemma flip_flip (down : Bool) (p : E) : flip down (flip down p) = p := by
  ext i; fin_cases i <;> simp [flip, ← mul_assoc, sign_mul_self]

lemma contDiff_flip (down : Bool) : ContDiff ℝ ∞ (flip down) :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [flip] <;> fun_prop

/-- The coordinates of `polar` with the height counted in a direction. -/
def directedPolar (down : Bool) (p : E) : E := polar (flip down p)

lemma contDiff_directedPolar (down : Bool) : ContDiff ℝ ∞ (directedPolar down) :=
  contDiff_polar.comp (contDiff_flip down)

lemma range_directedPolar (down : Bool) : range (directedPolar down) = range polar :=
  (Function.Surjective.range_comp (fun p => ⟨flip down p, flip_flip down p⟩) polar)

lemma norm_directedPolar (down : Bool) (p : E) :
    ‖directedPolar down p‖ = Real.exp (sign down * p 2) := by
  simp [directedPolar, norm_polar, flip]

/-- `D` is a leaf of the function `g` on the unit sphere at the saddle `σ`, with summit `m`: a
component of the part above `σ` that holds one critical point and has `σ` in its closure, another
such component reaching `σ` as well. -/
structure IsLeaf (g : E → ℝ) (σ m : E) (D : Set E) : Prop where
  saddle : σ ∈ sphereCritical g
  component : D = connectedComponentIn {x | ‖x‖ = 1 ∧ g σ < g x} m
  critical : sphereCritical g ∩ D = {m}
  mem_closure : σ ∈ closure D
  twin : ∃ y, y ∉ D ∧ ‖y‖ = 1 ∧ g σ < g y ∧
    σ ∈ closure (connectedComponentIn {x | ‖x‖ = 1 ∧ g σ < g x} y)

/-- A part of space reaches the pole of a direction: the origin downwards, infinity upwards. -/
def ReachesPole (down : Bool) (W : Set E) : Prop :=
  if down then (0 : E) ∈ closure W else ¬ Bornology.IsBounded W

/-- What lies beyond the level of the saddle, off the placed leaf. -/
def beyond (down : Bool) (φ : AmbientIsotopy) (σ : E) (D : Set E) : Set E :=
  {z | directedHeight down φ σ < sign down * ‖z‖ ^ 2} \ φ.toFun 1 '' D

/-- The near side of the leaf: what lies beyond the level of the saddle and off the placed leaf,
in components that do not reach the pole. -/
def nearSide (down : Bool) (φ : AmbientIsotopy) (σ : E) (D : Set E) : Set E :=
  {z ∈ beyond down φ σ D | ¬ ReachesPole down (connectedComponentIn (beyond down φ σ D) z)}

/-- The twin of the leaf `D` of the directed height of `φ` at `σ` lies on the far side: its part
above the saddle is placed in a component that reaches the pole. So the near side holds neither
pole and is bounded by the leaf and the level of the saddle. -/
def IsOuter (down : Bool) (φ : AmbientIsotopy) (σ : E) (D : Set E) : Prop :=
  ∃ y, y ∉ D ∧ ‖y‖ = 1 ∧ directedHeight down φ σ < directedHeight down φ y ∧
    σ ∈ closure (connectedComponentIn
      {x | ‖x‖ = 1 ∧ directedHeight down φ σ < directedHeight down φ x} y) ∧
    ReachesPole down (connectedComponentIn (beyond down φ σ D) (φ.toFun 1 y))

/-- From each puncture of the leaf the knot descends into the near side. -/
def DescendsInside (down : Bool) (M : Knot) (φ : AmbientIsotopy) (σ : E) (D : Set E) : Prop :=
  ∀ t, M.curve t ∈ closure D → ∀ᶠ u in 𝓝 t,
    (φ.toFun 1 (M.curve u) ∈ nearSide down φ σ D ↔
      directedHeight down φ (M.curve u) < directedHeight down φ (M.curve t))

/-- A set of space placed by a position and read in the directed polar coordinates. -/
def placed (down : Bool) (φ : AmbientIsotopy) (A : Set E) : Set E :=
  directedPolar down ⁻¹' (φ.toFun 1 '' A)

/-- The part of coordinate space over `Ω` with heights in `I`. -/
def column (Ω : Set (ℝ × ℝ)) (I : Set ℝ) : Set E := {p | (p 0, p 1) ∈ Ω ∧ p 2 ∈ I}

/-- A flat leaf: over the open set `Ω` the placed sphere has, within `ε` of its graph `P`, the graph
alone, and `P` has exactly two critical points there, which a lowering by `d`, supported in `Ω`,
removes; the knot is vertical there, over at most one point; between `lo` and the graph everything
lies over the compact set `C`; and the slab from `lo'` to `lo` is vertical. -/
structure IsFlatLeaf (M : Knot) (down : Bool) (φ : AmbientIsotopy) (Ω C : Set (ℝ × ℝ))
    (P d : ℝ × ℝ → ℝ) (lo' lo hi ε : ℝ) : Prop where
  isOpen : IsOpen Ω
  isCompact : IsCompact C
  subset : C ⊆ Ω
  lt : lo' < lo
  pos : 0 < ε
  smooth : ContDiff ℝ ∞ P
  smooth_change : ContDiff ℝ ∞ d
  compact_change : HasCompactSupport d
  support_change : tsupport d ⊆ Ω
  mem_window : ∀ x ∈ Ω, lo < P x ∧ P x < hi
  change_nonpos : ∀ x, d x ≤ 0
  lt_change : ∀ x ∈ Ω, lo < P x + d x
  critical : {x ∈ Ω | fderiv ℝ P x = 0}.ncard = 2
  critical_change : ∀ x ∈ Ω, fderiv ℝ (fun y => P y + d y) x ≠ 0
  graph : ∀ p : E, (p 0, p 1) ∈ Ω → P (p 0, p 1) - ε ≤ p 2 → p 2 ≤ P (p 0, p 1) + ε →
    (p ∈ placed down φ (Metric.sphere 0 1) ↔ p 2 = P (p 0, p 1))
  knot : ∃ Z : Set (ℝ × ℝ), Z.Subsingleton ∧
    ∀ p : E, (p 0, p 1) ∈ Ω → P (p 0, p 1) - ε ≤ p 2 → p 2 ≤ P (p 0, p 1) + ε →
      (p ∈ placed down φ (range M.curve) ↔ (p 0, p 1) ∈ Z)
  below : ∀ p : E, (p 0, p 1) ∈ Ω → lo ≤ p 2 → p 2 < P (p 0, p 1) →
    p ∈ placed down φ (Metric.sphere 0 1) ∪ placed down φ (range M.curve) → (p 0, p 1) ∈ C
  slab_sphere : VerticalOn (placed down φ (Metric.sphere 0 1)) (column Ω (Icc lo' lo))
  slab_knot : VerticalOn (placed down φ (range M.curve)) (column Ω (Icc lo' lo))

lemma polar_mem_range_iff {y : E} : y ∈ range polar ↔ 0 < ‖y‖ + y 2 :=
  ⟨by rintro ⟨x, rfl⟩; exact norm_add_polar_two_pos x, fun h => ⟨_, polar_polarInv h⟩⟩

/-- An isotopy that is the identity off a compact set of coordinate space acts on space by
`polar`, fixing what lies off the image of that set. -/
theorem exists_polarConj (ψ : AmbientIsotopy) {S : Set E} (hS : IsCompact S)
    (hψ : ∀ t p, p ∉ S → ψ.toFun t p = p) :
    ∃ Ψ : AmbientIsotopy, (∀ t p, Ψ.toFun t (polar p) = polar (ψ.toFun t p)) ∧
      ∀ t y, y ∉ polar '' S → Ψ.toFun t y = y := by
  classical
  have hcl : IsClosed (polar '' S) := (hS.image contDiff_polar.continuous).isClosed
  have hopen : IsOpen {y : E | 0 < ‖y‖ + y 2} :=
    isOpen_lt continuous_const
      (continuous_norm.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hinv : ∀ t p, p ∉ S → ψ.invFun t p = p := fun t p hp => by
    conv_lhs => rw [← hψ t p hp]
    exact ψ.left_inv t p
  let lift : (ℝ → E → E) → ℝ → E → E := fun f t y =>
    if 0 < ‖y‖ + y 2 then polar (f t (polarInv y)) else y
  have hlift : ∀ f : ℝ → E → E, ContDiff ℝ ∞ (uncurry f) → (∀ t p, p ∉ S → f t p = p) →
      ContDiff ℝ ∞ (uncurry (lift f)) ∧ (∀ t p, lift f t (polar p) = polar (f t p)) ∧
        ∀ t y, y ∉ polar '' S → lift f t y = y := by
    intro f hf hfS
    have hval : ∀ t p, lift f t (polar p) = polar (f t p) := fun t p => by
      simp only [lift, norm_add_polar_two_pos p, if_true, polarInv_polar]
    have hoff : ∀ t y, y ∉ polar '' S → lift f t y = y := fun t y hy => by
      simp only [lift]
      split_ifs with h
      · rw [hfS t _ fun hm => hy ⟨_, hm, polar_polarInv h⟩, polar_polarInv h]
      · rfl
    refine ⟨contDiff_iff_contDiffAt.2 fun ⟨t, y⟩ => ?_, hval, hoff⟩
    by_cases h : y ∈ polar '' S
    · have hy : 0 < ‖y‖ + y 2 := by
        obtain ⟨x, -, rfl⟩ := h; exact norm_add_polar_two_pos x
      have hev : uncurry (lift f) =ᶠ[𝓝 (t, y)] fun q => polar (f q.1 (polarInv q.2)) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hopen.mem_nhds hy)]
          with q hq
        simp only [uncurry, lift, show 0 < ‖q.2‖ + q.2 2 from hq, if_true]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact contDiff_polar.contDiffAt.comp _ (hf.contDiffAt.comp (f := fun q : ℝ × E =>
        (q.1, polarInv q.2)) (t, y) (contDiffAt_fst.prodMk
          (ContDiffAt.comp (g := polarInv) (f := fun q : ℝ × E => q.2) (t, y)
            (contDiffAt_polarInv hy) contDiffAt_snd)))
    · have hev : uncurry (lift f) =ᶠ[𝓝 (t, y)] Prod.snd := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (hcl.isOpen_compl.mem_nhds h)] with q hq
        exact hoff q.1 q.2 hq
      exact contDiffAt_snd.congr_of_eventuallyEq hev
  obtain ⟨hF, hFv, hFo⟩ := hlift ψ.toFun ψ.smooth hψ
  obtain ⟨hG, hGv, hGo⟩ := hlift ψ.invFun ψ.smooth_inv hinv
  have key : ∀ (f g : ℝ → E → E), (∀ t p, g t (f t p) = p) →
      (∀ t p, lift f t (polar p) = polar (f t p)) → (∀ t p, lift g t (polar p) = polar (g t p)) →
      ∀ t y, lift g t (lift f t y) = y := by
    intro f g hgf hf hg t y
    by_cases h : 0 < ‖y‖ + y 2
    · obtain ⟨x, rfl⟩ := polar_mem_range_iff.2 h
      rw [hf, hg, hgf]
    · simp [lift, h]
  exact ⟨⟨lift ψ.toFun, lift ψ.invFun, hF, hG, key _ _ ψ.left_inv hFv hGv,
    key _ _ ψ.right_inv hGv hFv, fun y => by
      by_cases h : 0 < ‖y‖ + y 2
      · obtain ⟨x, rfl⟩ := polar_mem_range_iff.2 h
        rw [hFv, ψ.map_zero]
      · simp [lift, h]⟩, hFv, hFo⟩

/-- The same in directed coordinates. -/
theorem exists_directedPolarConj (down : Bool) (ψ : AmbientIsotopy) {S : Set E} (hS : IsCompact S)
    (hψ : ∀ t p, p ∉ S → ψ.toFun t p = p) :
    ∃ Ψ : AmbientIsotopy,
      (∀ t p, Ψ.toFun t (directedPolar down p) = directedPolar down (ψ.toFun t p)) ∧
      ∀ t y, y ∉ directedPolar down '' S → Ψ.toFun t y = y := by
  have hc : ∀ f : ℝ → E → E, ContDiff ℝ ∞ (uncurry f) →
      ContDiff ℝ ∞ (uncurry fun t p => flip down (f t (flip down p))) := fun f hf =>
    (contDiff_flip down).comp
      (hf.comp (contDiff_fst.prodMk ((contDiff_flip down).comp contDiff_snd)))
  let ψ' : AmbientIsotopy :=
    ⟨fun t p => flip down (ψ.toFun t (flip down p)),
      fun t p => flip down (ψ.invFun t (flip down p)),
      hc _ ψ.smooth, hc _ ψ.smooth_inv, fun t p => by simp [flip_flip, ψ.left_inv],
      fun t p => by simp [flip_flip, ψ.right_inv], fun p => by simp [ψ.map_zero, flip_flip]⟩
  obtain ⟨Ψ, hΨ, hΨo⟩ :=
    exists_polarConj ψ' (hS.image (contDiff_flip down).continuous) fun t p hp => by
    show flip down (ψ.toFun t (flip down p)) = p
    rw [hψ t _ fun h => hp ⟨_, h, flip_flip down p⟩, flip_flip]
  refine ⟨Ψ, fun t p => ?_, fun t y hy => hΨo t y ?_⟩
  · rw [directedPolar, directedPolar, hΨ]
    show polar (flip down (ψ.toFun t (flip down (flip down p)))) = _
    rw [flip_flip]
  · rwa [← image_comp]

end Canon.BridgeSphere
