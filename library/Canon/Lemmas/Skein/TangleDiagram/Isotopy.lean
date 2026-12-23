/-
Isotopies of a surface and the tangles over a diagram.
-/
import Canon.Lemmas.Skein.TangleDiagram.Examples

/-!
# Isotopies of a surface and the tangles over a diagram

An ambient isotopy of a space `S` is taken here as a level-preserving homeomorphism `h` of
`[0, 1] × S`, that is, one with `h (t, x) = (t, h_t x)`: its stages `h_t` are homeomorphisms of
`S`, and they and their inverses depend continuously on the time.  A diagram on a surface is
carried to another one by a homeomorphism `φ` of the surface when a homeomorphism `Φ` of the
thickened surface over `φ`, increasing on every vertical line, carries the tangle over the first
onto the tangle over the second.

## Main definitions

* `Skein.LevelHomeomorph.stage h hlev t`: the stage `h_t`, as a homeomorphism of `S`.
* `Skein.HalfPlaneBoundary.heightShear a b`: the shear of the thickened half-plane that moves
  the vertical line over `(x₀, x₁)` up by `a + b x₁`.
* `Skein.HalfPlaneBoundary.shiftedUTurnTangle c h₀ h₁ hh ε₀ ε₁`: the U-turn tangle moved along
  the boundary line by `c`.
* `Skein.HalfPlaneBoundary.shiftIsotopy c`: the isotopy that moves the half-plane along its
  boundary line by `c`, and `Skein.HalfPlaneBoundary.shiftLift c`, the translation of the
  thickened half-plane over its last stage.

## Main statements

* `Skein.LevelHomeomorph.mk_stage_eq`: an isotopy that maps a subset into itself at every time
  keeps every point of the subset in its connected component of the subset.
* `Skein.LevelHomeomorph.over_symm`, `Skein.LevelHomeomorph.strictMono_over_symm`: the inverse
  of a homeomorphism over the last stage that is increasing on the vertical lines.
* `Skein.mem_doublePoints_of_image`: double points go to double points.
* `Skein.HalfPlaneBoundary.stage_val_one_lt`: an isotopy of the half-plane keeps the order of
  the points of the boundary line.
* `Skein.HalfPlaneBoundary.heightShear_image_uTurnTangle`: a shear changes the heights of the
  ends of the U-turn.
* `Skein.HalfPlaneBoundary.isInDiagramPosition_shiftedUTurn`: the moved U-turn stands in diagram
  position.
* `Skein.HalfPlaneBoundary.shiftLift_image_uTurnTangle`: the translation carries the U-turn onto
  the moved U-turn.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

namespace LevelHomeomorph

variable {S : Type*} [TopologicalSpace S] {h : unitInterval × S ≃ₜ unitInterval × S}

/-- A level-preserving homeomorphism of `[0, 1] × S` sends `(t, x)` to `(t, h_t x)`. -/
theorem apply_eq (hlev : ∀ t x, (h (t, x)).1 = t) (t : unitInterval) (x : S) :
    h (t, x) = (t, (h (t, x)).2) :=
  Prod.ext (hlev t x) rfl

/-- The inverse of a level-preserving homeomorphism of `[0, 1] × S` preserves the levels. -/
theorem symm_fst (hlev : ∀ t x, (h (t, x)).1 = t) (t : unitInterval) (y : S) :
    (h.symm (t, y)).1 = t := by
  have e := hlev (h.symm (t, y)).1 (h.symm (t, y)).2
  rw [Prod.mk.eta, h.apply_symm_apply] at e
  exact e.symm

/-- The stages of the inverse of a level-preserving homeomorphism are inverse to its stages on
the left. -/
theorem symm_stage (hlev : ∀ t x, (h (t, x)).1 = t) (t : unitInterval) (x : S) :
    (h.symm (t, (h (t, x)).2)).2 = x := by
  rw [← apply_eq hlev t x, h.symm_apply_apply]

/-- The stages of the inverse of a level-preserving homeomorphism are inverse to its stages on
the right. -/
theorem stage_symm (hlev : ∀ t x, (h (t, x)).1 = t) (t : unitInterval) (y : S) :
    (h (t, (h.symm (t, y)).2)).2 = y := by
  rw [← apply_eq (symm_fst hlev) t y, h.apply_symm_apply]

/-- The stages of a level-preserving homeomorphism are injective. -/
theorem stage_injective (hlev : ∀ t x, (h (t, x)).1 = t) (t : unitInterval) :
    Function.Injective fun x => (h (t, x)).2 := by
  intro x y e
  have := symm_stage hlev t x
  rw [show (h (t, x)).2 = (h (t, y)).2 from e, symm_stage hlev t y] at this
  exact this.symm

/-- The stage at the time `t` of a level-preserving homeomorphism of `[0, 1] × S`, as a
homeomorphism of `S`. -/
def stage (h : unitInterval × S ≃ₜ unitInterval × S) (hlev : ∀ t x, (h (t, x)).1 = t)
    (t : unitInterval) : S ≃ₜ S where
  toFun x := (h (t, x)).2
  invFun y := (h.symm (t, y)).2
  left_inv x := symm_stage hlev t x
  right_inv y := stage_symm hlev t y
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Every stage of a level-preserving homeomorphism of `[0, 1] × S` that starts at the identity
and maps a subset `B` of `S` into itself at every time keeps every point of `B` in its connected
component of `B`: the point moves along a path in `B`. -/
theorem mk_stage_eq {B : Set S} (h0 : ∀ x, (h (0, x)).2 = x)
    (hB : ∀ t, ∀ x ∈ B, (h (t, x)).2 ∈ B) (t : unitInterval) {x : S} (hx : x ∈ B) :
    ConnectedComponents.mk (⟨(h (t, x)).2, hB t x hx⟩ : B) = ConnectedComponents.mk ⟨x, hx⟩ := by
  let γ : unitInterval → B := fun s => ⟨(h (s, x)).2, hB s x hx⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h0' : γ 0 = ⟨x, hx⟩ := Subtype.ext (h0 x)
  rw [← h0']
  refine ConnectedComponents.coe_eq_coe'.2 ?_
  exact (isPreconnected_range hγ).subset_connectedComponent (mem_range_self 0) (mem_range_self t)

variable {Φ : S × ℝ ≃ₜ S × ℝ}

/-- A homeomorphism of `S × ℝ` over the last stage `h₁` sends `(x, z)` to a point over
`h₁ x`. -/
theorem over_apply (hΦ : ∀ x z, (Φ (x, z)).1 = (h (1, x)).2) (x : S) (z : ℝ) :
    Φ (x, z) = ((h (1, x)).2, (Φ (x, z)).2) :=
  Prod.ext (hΦ x z) rfl

/-- The inverse of a homeomorphism of `S × ℝ` over the last stage `h₁` of a level-preserving
homeomorphism lies over the inverse of `h₁`. -/
theorem over_symm (hlev : ∀ t x, (h (t, x)).1 = t) (hΦ : ∀ x z, (Φ (x, z)).1 = (h (1, x)).2)
    (y : S) (w : ℝ) : (Φ.symm (y, w)).1 = (h.symm (1, y)).2 := by
  have e := hΦ (Φ.symm (y, w)).1 (Φ.symm (y, w)).2
  rw [Prod.mk.eta, Φ.apply_symm_apply] at e
  calc (Φ.symm (y, w)).1 = (h.symm (1, (h (1, (Φ.symm (y, w)).1)).2)).2 :=
        (symm_stage hlev 1 _).symm
    _ = (h.symm (1, y)).2 := by rw [← e]

/-- The inverse of a homeomorphism of `S × ℝ` over `h₁` that is increasing on every vertical
line is increasing on every vertical line. -/
theorem strictMono_over_symm (hlev : ∀ t x, (h (t, x)).1 = t)
    (hΦ : ∀ x z, (Φ (x, z)).1 = (h (1, x)).2) (hmono : ∀ x, StrictMono fun z => (Φ (x, z)).2)
    (y : S) : StrictMono fun w => (Φ.symm (y, w)).2 := by
  intro w w' hw
  by_contra hle
  have hle' : (Φ.symm (y, w')).2 ≤ (Φ.symm (y, w)).2 := not_lt.1 hle
  have e : ∀ v, Φ ((h.symm (1, y)).2, (Φ.symm (y, v)).2) = (y, v) := by
    intro v
    rw [← over_symm hlev hΦ y v, Prod.mk.eta, Φ.apply_symm_apply]
  have h1 := (hmono (h.symm (1, y)).2).monotone hle'
  simp only [e] at h1
  exact absurd hw (not_lt.2 h1)

end LevelHomeomorph

section DoublePoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A homeomorphism of `S × ℝ` that lies over a map `φ` of `S`, is increasing on every vertical
line and carries the bands of the tangle `T` onto those of the tangle `T'` sends the double
points of the diagram of `T` to double points of the diagram of `T'`. -/
theorem mem_doublePoints_of_image {X : Set S} {L : Type*} {T T' : StatedTangle I X L}
    {Φ : S × ℝ ≃ₜ S × ℝ} {φ : S → S} (hΦ : ∀ x z, (Φ (x, z)).1 = φ x)
    (hmono : ∀ x, StrictMono fun z => (Φ (x, z)).2) (himg : Φ '' T.1.1 = T'.1.1) {z : S}
    (hz : z ∈ T.doublePoints) : φ z ∈ T'.doublePoints := by
  obtain ⟨a, c, b, hac, hcb, ha, hc, hb⟩ := hz
  have e : ∀ v, Φ (z, v) = (φ z, (Φ (z, v)).2) := fun v => Prod.ext (hΦ z v) rfl
  refine ⟨(Φ (z, a)).2, (Φ (z, c)).2, (Φ (z, b)).2, hmono z hac, hmono z hcb, ?_, ?_, ?_⟩
  · rw [← e, ← himg]
    exact mem_image_of_mem Φ ha
  · rw [← e, ← himg]
    rintro ⟨q, hq, eq⟩
    rw [Φ.injective eq] at hq
    exact hc hq
  · rw [← e, ← himg]
    exact mem_image_of_mem Φ hb

end DoublePoints

namespace HalfPlaneBoundary

section Stage

variable {h : unitInterval × EuclideanHalfSpace 2 ≃ₜ unitInterval × EuclideanHalfSpace 2}

/-- **An isotopy of the half-plane keeps the order of the boundary line.**  Let `h` be a
level-preserving homeomorphism of `[0, 1] × {x₀ ≥ 0}` that starts at the identity and maps the
boundary line into itself at every time.  Then every stage of `h` is increasing on the boundary
line: two points cannot pass each other. -/
theorem stage_val_one_lt (hlev : ∀ t x, (h (t, x)).1 = t) (h0 : ∀ x, (h (0, x)).2 = x)
    (hbd : ∀ t x, x.1 0 = 0 → (h (t, x)).2.1 0 = 0) {u v : ℝ} (huv : u < v) (t : unitInterval) :
    (h (t, bpt u)).2.1 1 < (h (t, bpt v)).2.1 1 := by
  let g : unitInterval → ℝ := fun s => (h (s, bpt v)).2.1 1 - (h (s, bpt u)).2.1 1
  have hg : Continuous g := by
    have hc : ∀ w : ℝ, Continuous fun s : unitInterval => (h (s, bpt w)).2.1 1 := fun w =>
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp
        (continuous_snd.comp (h.continuous.comp (continuous_id.prodMk continuous_const))))
    exact (hc v).sub (hc u)
  have hne : ∀ s, g s ≠ 0 := by
    intro s e
    have e1 : (h (s, bpt u)).2.1 1 = (h (s, bpt v)).2.1 1 := (sub_eq_zero.1 e).symm
    have e2 : (h (s, bpt u)).2 = (h (s, bpt v)).2 := by
      rw [eq_bpt (hbd s _ (bpt_val_zero u)), eq_bpt (hbd s _ (bpt_val_zero v)), e1]
    have e3 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1)
      (LevelHomeomorph.stage_injective hlev s e2)
    simp only [bpt_val_one] at e3
    exact huv.ne e3
  have hg0 : 0 < g 0 := by
    change 0 < (h (0, bpt v)).2.1 1 - (h (0, bpt u)).2.1 1
    rw [h0, h0, bpt_val_one, bpt_val_one]
    linarith
  have hpos : 0 < g t := by
    by_contra hle
    have hle' : g t ≤ 0 := not_lt.1 hle
    obtain ⟨s, hs⟩ := (isPreconnected_range hg).Icc_subset (mem_range_self t) (mem_range_self 0)
      (⟨hle', hg0.le⟩ : (0 : ℝ) ∈ Icc (g t) (g 0))
    exact hne s hs
  exact sub_pos.1 hpos

end Stage

/-- The shear of the thickened half-plane that moves the vertical line over the point
`(x₀, x₁)` up by `a + b x₁`. -/
def heightShear (a b : ℝ) : EuclideanHalfSpace 2 × ℝ ≃ₜ EuclideanHalfSpace 2 × ℝ where
  toFun p := (p.1, p.2 + (a + b * p.1.1 1))
  invFun p := (p.1, p.2 - (a + b * p.1.1 1))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    have hc : Continuous fun p : EuclideanHalfSpace 2 × ℝ => p.1.1 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)
    exact continuous_fst.prodMk (continuous_snd.add (continuous_const.add
      (continuous_const.mul hc)))
  continuous_invFun := by
    have hc : Continuous fun p : EuclideanHalfSpace 2 × ℝ => p.1.1 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)
    exact continuous_fst.prodMk (continuous_snd.sub (continuous_const.add
      (continuous_const.mul hc)))

/-- The shear moves the point `(x, z)` to `(x, z + (a + b x₁))`. -/
theorem heightShear_apply (a b : ℝ) (p : EuclideanHalfSpace 2 × ℝ) :
    heightShear a b p = (p.1, p.2 + (a + b * p.1.1 1)) :=
  rfl

variable {L : Type*} {c h₀ h₁ k₀ k₁ : ℝ}

/-- The points of the U-turn tangle over the boundary point `(0, 0)`: those at a height that
differs from `h₀` by at most `1 / 2`. -/
theorem bpt_zero_mem_uTurnTangle_iff (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) (z : ℝ) :
    (bpt 0, z) ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 ↔ |z - h₀| ≤ 1 / 2 := by
  rw [mem_uTurnTangle_iff]
  constructor
  · rintro ⟨t, -, s, hs, -, e1, e2⟩
    rw [bpt_val_one] at e1
    subst e1
    simp only at e2
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · intro hz
    rw [abs_le] at hz
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, 2 * (z - h₀), ⟨by linarith [hz.1], by linarith [hz.2]⟩,
      ?_, bpt_val_one 0, ?_⟩
    · rw [bpt_val_zero]
      ring
    · simp only
      ring

/-- **Changing the heights of the U-turn.**  A shear of the thickened half-plane carries the
U-turn tangle with the heights `h₀`, `h₁` of its ends onto the one with the heights `k₀`,
`k₁`. -/
theorem heightShear_image_uTurnTangle (hh : 1 < |h₀ - h₁|) (hk : 1 < |k₀ - k₁|) (ε₀ ε₁ : L) :
    heightShear (k₀ - h₀) (k₁ - k₀ - (h₁ - h₀)) '' (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 =
      (uTurnTangle k₀ k₁ hk ε₀ ε₁).1.1 := by
  have key : ∀ p : EuclideanHalfSpace 2 × ℝ, p ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 ↔
      heightShear (k₀ - h₀) (k₁ - k₀ - (h₁ - h₀)) p ∈ (uTurnTangle k₀ k₁ hk ε₀ ε₁).1.1 := by
    intro p
    rw [mem_uTurnTangle_iff, mem_uTurnTangle_iff, heightShear_apply]
    constructor
    · rintro ⟨t, ht, s, hs, e0, e1, e2⟩
      refine ⟨t, ht, s, hs, e0, e1, ?_⟩
      simp only
      rw [e2, show p.1.1 1 = t from e1]
      ring
    · rintro ⟨t, ht, s, hs, e0, e1, e2⟩
      refine ⟨t, ht, s, hs, e0, e1, ?_⟩
      simp only at e2
      rw [show p.1.1 1 = t from e1] at e2
      linarith
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (key q).1 hq
  · intro hp
    refine ⟨(heightShear (k₀ - h₀) (k₁ - k₀ - (h₁ - h₀))).symm p, (key _).2 ?_, ?_⟩
    · rwa [Homeomorph.apply_symm_apply]
    · rw [Homeomorph.apply_symm_apply]

/-! ### The U-turn moved along the boundary -/

/-- The U-turn moved along the boundary line by `c`, the curve `t ↦ (t (1 - t), t + c)`, is
injective. -/
theorem injective_arch_add (c : ℝ) : Function.Injective (arch fun t => t + c) := by
  intro t t' h
  have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) h
  simpa [arch_val_one] using this

/-- The vertical band over the moved U-turn `t ↦ (t (1 - t), t + c)`, with heights going linearly
from `h₀` to `h₁` and half-width `1 / 2`, is a boundary tangle when `1 < |h₀ - h₁|`. -/
theorem isTangleParam_shiftedUTurn (c : ℝ) (hh : 1 < |h₀ - h₁|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch fun t => t + c) (fun t => h₀ + (h₁ - h₀) * t)
        (1 / 2)) :=
  isTangleParam_arch (contDiff_id.add contDiff_const) (by simp) (by norm_num) (by linarith)
    (fun _ _ _ _ e => Or.inl (injective_arch_add c e)) _

/-- The U-turn tangle of the half-plane moved along the boundary line by `c`: the vertical arc
over the embedded arc `t ↦ (t (1 - t), t + c)`, which goes from the boundary point `(0, c)` at
height `h₀`, with label `ε₀`, to the boundary point `(0, 1 + c)` at height `h₁`, with label
`ε₁`. -/
noncomputable def shiftedUTurnTangle (c h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle (isTangleParam_shiftedUTurn c hh) ε₀ ε₁

/-- The points of the moved U-turn tangle: those over the point `(t (1 - t), t + c)` of the
half-plane, `0 ≤ t ≤ 1`, whose height differs from `h₀ + (h₁ - h₀) t` by at most `1 / 2`. -/
theorem mem_shiftedUTurnTangle_iff (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L)
    (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (shiftedUTurnTangle c h₀ h₁ hh ε₀ ε₁).1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1, p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = t + c ∧
        p.2 = h₀ + (h₁ - h₀) * t + 1 / 2 * s := by
  rw [shiftedUTurnTangle, MarkedHalfPlane.arcTangle_arch_fst]
  rfl

/-- The band of the moved U-turn stands in diagram position: its shadow is an embedded arc. -/
theorem isDiagramPosition_shiftedUTurn (c : ℝ) (hh : 1 < |h₀ - h₁|) :
    IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch fun t => t + c) (fun t => h₀ + (h₁ - h₀) * t)
        (1 / 2)) := by
  refine isDiagramPosition_verticalArcs (γ := fun _ => arch fun t => t + c)
    (η := fun _ t => h₀ + (h₁ - h₀) * t) (r := fun _ => 1 / 2) _
    (isTangleParam_shiftedUTurn c hh) ?_ ?_ ?_
  · intro j t ht
    exact mfderivWithin_arch_ne_zero (contDiff_id.add contDiff_const) ht (Or.inr (by simp))
  · refine finite_empty.subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (Prod.ext (Subsingleton.elim _ _) (injective_arch_add c (hz.trans hz'.symm)))
  · intro j j' t ht t' ht' hne heq
    exact absurd (Prod.ext (Subsingleton.elim _ _) (injective_arch_add c heq)) hne

/-- The moved U-turn tangle stands in diagram position. -/
theorem isInDiagramPosition_shiftedUTurn (c : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) :
    (shiftedUTurnTangle c h₀ h₁ hh ε₀ ε₁).IsInDiagramPosition :=
  ⟨0, 1, _, _, _, isDiagramPosition_shiftedUTurn c hh, rfl⟩

/-! ### Moving the half-plane along its boundary -/

/-- The translation of the half-plane by `d` along the boundary line:
`(x₀, x₁) ↦ (x₀, x₁ + d)`. -/
noncomputable def shift (d : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨x.1 + d • EuclideanSpace.single 1 (1 : ℝ), by simpa using x.2⟩

/-- The first coordinate of a translated point. -/
theorem shift_val_zero (d : ℝ) (x : EuclideanHalfSpace 2) : (shift d x).1 0 = x.1 0 := by
  simp [shift]

/-- The second coordinate of a translated point. -/
theorem shift_val_one (d : ℝ) (x : EuclideanHalfSpace 2) : (shift d x).1 1 = x.1 1 + d := by
  simp [shift]

/-- Translating back and forth gives the point back. -/
theorem shift_neg_shift (d : ℝ) (x : EuclideanHalfSpace 2) : shift (-d) (shift d x) = x := by
  apply Subtype.ext
  simp [shift]

/-- The translations of the half-plane along its boundary line depend continuously on the
distance and on the point. -/
theorem continuous_shift {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {g : X → EuclideanHalfSpace 2} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => shift (f p) (g p) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The isotopy of the half-plane that moves it along its boundary line by `c`: at the time `t`
the half-plane is translated by `t c`. -/
noncomputable def shiftIsotopy (c : ℝ) :
    unitInterval × EuclideanHalfSpace 2 ≃ₜ unitInterval × EuclideanHalfSpace 2 where
  toFun p := (p.1, shift ((p.1 : ℝ) * c) p.2)
  invFun p := (p.1, shift (-((p.1 : ℝ) * c)) p.2)
  left_inv p := by simp [shift_neg_shift]
  right_inv p := by
    have := shift_neg_shift (-((p.1 : ℝ) * c)) p.2
    rw [neg_neg] at this
    simp [this]
  continuous_toFun := continuous_fst.prodMk (continuous_shift
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const) continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_shift
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const).neg continuous_snd)

/-- The stage at the time `t` of the isotopy that moves the half-plane by `c`. -/
theorem shiftIsotopy_apply (c : ℝ) (t : unitInterval) (x : EuclideanHalfSpace 2) :
    shiftIsotopy c (t, x) = (t, shift ((t : ℝ) * c) x) :=
  rfl

/-- The translation of the thickened half-plane by `c` along the boundary line, as a
homeomorphism: `((x₀, x₁), z) ↦ ((x₀, x₁ + c), z)`. -/
noncomputable def shiftLift (c : ℝ) : EuclideanHalfSpace 2 × ℝ ≃ₜ EuclideanHalfSpace 2 × ℝ where
  toFun p := (shift c p.1, p.2)
  invFun p := (shift (-c) p.1, p.2)
  left_inv p := by simp [shift_neg_shift]
  right_inv p := by
    have := shift_neg_shift (-c) p.1
    rw [neg_neg] at this
    simp [this]
  continuous_toFun := (continuous_shift continuous_const continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_shift continuous_const continuous_fst).prodMk continuous_snd

/-- The translation of the thickened half-plane moves the point `(x, z)` to
`(shift c x, z)`. -/
theorem shiftLift_apply (c : ℝ) (p : EuclideanHalfSpace 2 × ℝ) :
    shiftLift c p = (shift c p.1, p.2) :=
  rfl

/-- **Moving the U-turn.**  The translation of the thickened half-plane by `c` along the
boundary line carries the U-turn tangle onto the moved U-turn tangle with the same heights. -/
theorem shiftLift_image_uTurnTangle (c : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) :
    shiftLift c '' (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 =
      (shiftedUTurnTangle c h₀ h₁ hh ε₀ ε₁).1.1 := by
  have key : ∀ p : EuclideanHalfSpace 2 × ℝ, p ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 ↔
      shiftLift c p ∈ (shiftedUTurnTangle c h₀ h₁ hh ε₀ ε₁).1.1 := by
    intro p
    rw [mem_uTurnTangle_iff, mem_shiftedUTurnTangle_iff, shiftLift_apply]
    simp only [shift_val_zero, shift_val_one, add_left_inj]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (key q).1 hq
  · intro hp
    refine ⟨(shiftLift c).symm p, (key _).2 ?_, ?_⟩
    · rwa [Homeomorph.apply_symm_apply]
    · rw [Homeomorph.apply_symm_apply]

end HalfPlaneBoundary

end Skein
