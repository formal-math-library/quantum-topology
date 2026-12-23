import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.LegCrossings
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureGauge
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The height near the strands

Round a point of a leg, of an arch or of a block the height on space is smooth, and its derivative
is read off the coordinates there: across a strand it grows away from the middle of the leg.

## Main definitions

* `Canon.ChainMail.smoothRegion`: the open set on which the height is smooth;
* `Canon.ChainMail.legCoord`: the disc coordinates of a point by a leg.

## Main results

* `Canon.ChainMail.legPoint_mem_smoothRegion`, `archPoint_mem_smoothRegion`,
  `upturn_mem_smoothRegion`: points near which the height is smooth;
* `Canon.ChainMail.fderiv_pictureHeight_legPoint`, `fderiv_pictureHeight_archPoint`,
  `fderiv_pictureHeight_upturn`: its derivative there.
-/

open Set Real Filter
open scoped Topology ContDiff

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem hasDerivAt_discGauge_line {u v : ℝ} (a b : ℝ) (h : 0 < u ^ 2 + v ^ 2) :
    HasDerivAt (fun ε => discGauge (u + ε * a) (v + ε * b))
      (8 * (u * a + v * b) / √(u ^ 2 + v ^ 2)) 0 := by
  have h₁ : HasDerivAt (fun ε : ℝ => (u + ε * a) ^ 2 + (v + ε * b) ^ 2) (2 * (u * a + v * b)) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add u).pow 2 |>.add
      ((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add v).pow 2)).congr_deriv (by ring)
  refine ((h₁.sqrt (by simpa using h.ne')).const_mul 8).congr_deriv ?_
  simp only [zero_mul, add_zero]
  ring

theorem contDiffAt_discGauge {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    {x : X} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (h : 0 < f x ^ 2 + g x ^ 2) :
    ContDiffAt ℝ ∞ (fun y => discGauge (f y) (g y)) x :=
  contDiffAt_const.mul (((hf.pow 2).add (hg.pow 2)).sqrt h.ne')

theorem upturn_add_depth (q : E3) (ε : ℝ) :
    upturn (q + ε • !₂[0, 0, 1]) = upturn q + ε • !₂[0, 0, 1] := by
  ext i
  fin_cases i <;> simp [upturn]

variable {V : Type} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)

/-- The interior of the set of points at which the height on space is smooth. -/
def smoothRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  interior {y | y ∈ pictureDomain T ∧ ContDiffAt ℝ ∞ (pictureHeight T) y}

theorem isOpen_smoothRegion : IsOpen (smoothRegion T) := isOpen_interior

variable {T}

theorem smoothRegion_subset : smoothRegion T ⊆ pictureDomain T := fun _ hy =>
  (interior_subset hy).1

theorem contDiffOn_pictureHeight : ContDiffOn ℝ ∞ (pictureHeight T) (smoothRegion T) :=
  fun _ hy => (interior_subset hy).2.contDiffWithinAt

/-- A derivative of the height along a line, read off its values there. -/
theorem fderiv_pictureHeight_eq {y w : E3} (hy : y ∈ smoothRegion T) {γ : ℝ → E3} (h₀ : γ 0 = y)
    (hγ : HasDerivAt γ w 0) {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0)
    (e : ∀ᶠ ε in 𝓝 0, γ ε ∈ pictureDomain T → pictureHeight T (γ ε) = g ε) :
    fderiv ℝ (pictureHeight T) y w = d := by
  subst h₀
  have hF := ((interior_subset hy).2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  refine hF.unique (hg.congr_of_eventuallyEq ?_)
  filter_upwards [e, hγ.continuousAt.eventually_mem (mem_interior_iff_mem_nhds.1
    (show γ 0 ∈ smoothRegion T from hy))] with ε h h'
  exact h h'.1

variable [Nontrivial V]

/-- The disc coordinates of a point by a leg. -/
def legCoord (z : T.Simplex 2 × Bool) (y : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  ((y 0 - legCentre (blockRow T) (capRow T) z (y 1)) / legScale (blockRow T) z (y 1),
    y 2 - legLift (blockRow T) (capRow T) z (y 1))

omit [Nontrivial V] in
theorem legCoord_legPoint (z : T.Simplex 2 × Bool) (h u v : ℝ) :
    legCoord z (legPoint (blockRow T) (capRow T) z h u v) = (u, v) := by
  have hw : legScale (blockRow T) z h ≠ 0 := by linarith [(legScale_mem (L := blockRow T) z h).1]
  simp [legCoord, legPoint, hw]

omit [Nontrivial V] in
theorem legPoint_legCoord (z : T.Simplex 2 × Bool) (y : E3) :
    legPoint (blockRow T) (capRow T) z (y 1) (legCoord z y).1 (legCoord z y).2 = y := by
  have hw : legScale (blockRow T) z (y 1) ≠ 0 := by
    linarith [(legScale_mem (L := blockRow T) z (y 1)).1]
  ext i
  fin_cases i <;> simp [legPoint, legCoord, mul_div_cancel₀ _ hw]

omit [Nontrivial V] in
theorem contDiff_legCoord (z : T.Simplex 2 × Bool) : ContDiff ℝ ∞ (legCoord (T := T) z) := by
  have hc := contDiff_legCentre (L := blockRow T) (L' := capRow T) z
  have hl := contDiff_legLift (L := blockRow T) (L' := capRow T) z
  have hs := contDiff_legScale (L := blockRow T) z
  have hy : ∀ i, ContDiff ℝ ∞ fun y : E3 => y i := fun i => by fun_prop
  exact (((hy 0).sub (hc.comp (hy 1))).div (hs.comp (hy 1)) fun y => (lt_of_lt_of_le
    (by norm_num : (0 : ℝ) < 1 / 2) (legScale_mem (L := blockRow T) z (y 1)).1).ne').prodMk
      ((hy 2).sub (hl.comp (hy 1)))

/-- The part of a leg on which the height is read off the disc coordinates. -/
def IsLegPart (z : T.Simplex 2 × Bool) (h u v : ℝ) : Prop :=
  |u| < 1 / 8 ∧ |v| < 1 / 8 ∧ legHeight (holeOf (blockRow T) z) 1 u < h ∧
    h < archHeight (capRow T) - archRadius ((capRow T).idxOf z) u

omit [Nontrivial V] in
theorem eventually_isLegPart {X : Type*} [TopologicalSpace X] {z : T.Simplex 2 × Bool}
    {f g k : X → ℝ} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hk : ContinuousAt k x)
    (h : IsLegPart z (f x) (g x) (k x)) : ∀ᶠ x' in 𝓝 x, IsLegPart z (f x') (g x') (k x') := by
  obtain ⟨hu, hv, h₀, h₁⟩ := h
  have hl : ∀ k, Continuous fun u => legHeight k 1 u := fun k => by
    fin_cases k <;> simp [legHeight] <;> fun_prop
  have hr : Continuous (archRadius ((capRow T).idxOf z)) := by
    unfold archRadius
    split_ifs <;> fun_prop
  exact (hg.abs.eventually_lt continuousAt_const hu).and <|
    (hk.abs.eventually_lt continuousAt_const hv).and <|
    (((hl _).continuousAt.comp hg).eventually_lt hf h₀).and <|
      hf.eventually_lt (continuousAt_const.sub (hr.continuousAt.comp hg)) h₁

theorem pictureHeight_eventuallyEq_legCoord {z : T.Simplex 2 × Bool} {h u v : ℝ}
    (hp : IsLegPart z h u v)
    (hy : legPoint (blockRow T) (capRow T) z h u v ∈ pictureDomain T) :
    ∀ᶠ y in 𝓝 (legPoint (blockRow T) (capRow T) z h u v), y ∈ pictureDomain T ∧
      pictureHeight T y = discGauge (legCoord z y).1 (legCoord z y).2 := by
  have hc := (contDiff_legCoord z).continuous
  have e := eventually_isLegPart (X := E3) (z := z) (f := fun y => y 1)
    (g := fun y => (legCoord z y).1) (k := fun y => (legCoord z y).2)
    (x := legPoint (blockRow T) (capRow T) z h u v) (by fun_prop) hc.fst.continuousAt
    hc.snd.continuousAt (by rw [legCoord_legPoint]; simpa [legPoint] using hp)
  filter_upwards [e, isOpen_pictureDomain.mem_nhds hy] with y hy' hd
  refine ⟨hd, ?_⟩
  obtain ⟨a, b, c, d⟩ := hy'
  have := pictureHeight_legPoint z a b c.le d.le (by rwa [legPoint_legCoord])
  rwa [legPoint_legCoord] at this

/-- Round a point of a leg off its middle the height is smooth. -/
theorem legPoint_mem_smoothRegion {z : T.Simplex 2 × Bool} {h u v : ℝ} (hp : IsLegPart z h u v)
    (h0 : 0 < u ^ 2 + v ^ 2)
    (hy : legPoint (blockRow T) (capRow T) z h u v ∈ pictureDomain T) :
    legPoint (blockRow T) (capRow T) z h u v ∈ smoothRegion T := by
  have hc := (contDiff_legCoord z).continuous
  have hpos : ∀ᶠ y in 𝓝 (legPoint (blockRow T) (capRow T) z h u v),
      0 < (legCoord z y).1 ^ 2 + (legCoord z y).2 ^ 2 :=
    continuousAt_const.eventually_lt ((hc.fst.pow 2).add (hc.snd.pow 2)).continuousAt
      (by simpa [legCoord_legPoint] using h0)
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [(pictureHeight_eventuallyEq_legCoord hp hy).eventually_nhds, hpos]
    with y he hpos
  refine ⟨he.self_of_nhds.1, ContDiffAt.congr_of_eventuallyEq ?_ (he.mono fun _ h => h.2)⟩
  exact contDiffAt_discGauge (contDiff_legCoord z).contDiffAt.fst
    (contDiff_legCoord z).contDiffAt.snd hpos

/-- **Across a leg the height grows away from its middle.** -/
theorem fderiv_pictureHeight_legPoint {z : T.Simplex 2 × Bool} {h u v : ℝ}
    (hp : IsLegPart z h u v) (h0 : 0 < u ^ 2 + v ^ 2)
    (hy : legPoint (blockRow T) (capRow T) z h u v ∈ pictureDomain T) (a b : ℝ) :
    fderiv ℝ (pictureHeight T) (legPoint (blockRow T) (capRow T) z h u v)
        !₂[legScale (blockRow T) z h * a, 0, b] = 8 * (u * a + v * b) / √(u ^ 2 + v ^ 2) := by
  refine fderiv_pictureHeight_eq (legPoint_mem_smoothRegion hp h0 hy)
    (γ := fun ε => legPoint (blockRow T) (capRow T) z h (u + ε * a) (v + ε * b)) (by simp) ?_
    (hasDerivAt_discGauge_line a b h0) ?_
  · have e : (fun ε => legPoint (blockRow T) (capRow T) z h (u + ε * a) (v + ε * b)) =
        fun ε => legPoint (blockRow T) (capRow T) z h u v +
          ε • !₂[legScale (blockRow T) z h * a, 0, b] := by
      funext ε
      ext i
      fin_cases i <;> simp [legPoint] <;> ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (!₂[legScale (blockRow T) z h * a, 0, b] : E3)).const_add
        (legPoint (blockRow T) (capRow T) z h u v)
  · filter_upwards [eventually_isLegPart (z := z) (f := fun _ : ℝ => h)
      (g := fun ε => u + ε * a) (k := fun ε => v + ε * b) (x := 0) continuousAt_const
      (by fun_prop) (by fun_prop) (by simpa using hp)] with ε hε hd
    exact pictureHeight_legPoint z hε.1 hε.2.1 hε.2.2.1.le hε.2.2.2.le hd

/-- Along the last straight part of a leg the height is constant. -/
theorem fderiv_pictureHeight_legPoint_up {z : T.Simplex 2 × Bool} {h u v : ℝ}
    (hh : stepStart (capRow T).length < h) (hp : IsLegPart z h u v) (h0 : 0 < u ^ 2 + v ^ 2)
    (hy : legPoint (blockRow T) (capRow T) z h u v ∈ pictureDomain T) :
    fderiv ℝ (pictureHeight T) (legPoint (blockRow T) (capRow T) z h u v) !₂[0, 1, 0] = 0 := by
  refine fderiv_pictureHeight_eq (legPoint_mem_smoothRegion hp h0 hy)
    (γ := fun ε => legPoint (blockRow T) (capRow T) z (h + ε) u v) (by simp) ?_
    (hasDerivAt_const (0 : ℝ) (discGauge u v)) ?_
  · have e : (fun ε => legPoint (blockRow T) (capRow T) z (h + ε) u v) =ᶠ[𝓝 0]
        fun ε => legPoint (blockRow T) (capRow T) z h u v + ε • !₂[0, 1, 0] := by
      filter_upwards [(continuousAt_const.add continuousAt_id).eventually_const_lt
        (show stepStart (capRow T).length < h + id (0 : ℝ) by simpa using hh)] with ε hε
      rw [legPoint_final (blockRow_perm_capRow T) z (show stepStart _ ≤ h + ε from le_of_lt hε),
        legPoint_final (blockRow_perm_capRow T) z hh.le]
      ext i
      fin_cases i <;> simp
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[0, 1, 0] : E3)).const_add
      (legPoint (blockRow T) (capRow T) z h u v)
  · filter_upwards [eventually_isLegPart (z := z) (f := fun ε : ℝ => h + ε)
      (g := fun _ => u) (k := fun _ => v) (x := 0) (by fun_prop) continuousAt_const
      continuousAt_const (by simpa using hp)] with ε hε hd
    exact pictureHeight_legPoint z hε.1 hε.2.1 hε.2.2.1.le hε.2.2.2.le hd

/-! ### Arches -/

/-- The arch map is a local diffeomorphism off the centre. -/
theorem exists_hasStrictFDerivAt_arch (c H : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hr : 0 < p 0) :
    ∃ f' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasStrictFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => archPoint c H (q 0) (q 1) (q 2))
        (f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) p := by
  set Φ := fun q : E3 => archPoint c H (q 0) (q 1) (q 2)
  have hC : ContDiff ℝ ∞ Φ := by
    refine contDiff_piLp' 2 fun i => ?_
    have ht : ∀ i, ContDiff ℝ ∞ fun q : E3 => q i := fun i => by fun_prop
    fin_cases i
    · simpa [Φ, archPoint] using contDiff_const.add ((ht 0).mul (contDiff_archTurn.comp (ht 2)))
    · simpa [Φ, archPoint] using contDiff_const.add ((ht 0).mul (contDiff_archRise.comp (ht 2)))
    · simpa [Φ, archPoint] using ht 1
  set D := fderiv ℝ Φ p
  have hline : ∀ (w d : E3), HasDerivAt (fun ε : ℝ => Φ (p + ε • w)) d 0 → D w = d := fun w d hd =>
    HasDerivAt.unique (by
      simpa [Function.comp_def,
        D] using ((hC.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p) (by simp))) hd
  have hD : ∀ w : E3, D w = !₂[w 0 * archTurn (p 2) + p 0 * w 2 * deriv archTurn (p 2),
      w 0 * archRise (p 2) + p 0 * w 2 * deriv archRise (p 2), w 1] := fun w => hline _ _ <| by
    have hb : ∀ (F : ℝ → ℝ) (k : ℝ), Differentiable ℝ F →
        HasDerivAt (fun ε : ℝ => k + (p 0 + ε * w 0) * F (p 2 + ε * w 2))
          (w 0 * F (p 2) + p 0 * w 2 * deriv F (p 2)) 0 := fun F k hF => by
      have h₁ := ((hasDerivAt_id' (0 : ℝ)).mul_const (w 0)).const_add (p 0)
      have h₂ := (hF (p 2)).hasDerivAt.comp_of_eq 0
        (((hasDerivAt_id' (0 : ℝ)).mul_const (w 2)).const_add (p 2)) (by simp)
      exact ((h₁.mul h₂).const_add k).congr_deriv (by simp; ring)
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.2 fun i => ?_) (f := fun ε => WithLp.ofLp (Φ (p + ε • w)))
    fin_cases i
    · simpa [Φ, archPoint] using hb archTurn c (contDiff_archTurn.differentiable (by simp))
    · simpa [Φ, archPoint] using hb archRise H (contDiff_archRise.differentiable (by simp))
    · simpa [Φ, archPoint] using ((hasDerivAt_id' (0 : ℝ)).mul_const (w 1)).const_add (p 1)
  have hinj : Function.Injective D := (injective_iff_map_eq_zero _).2 fun w hw => by
    rw [hD] at hw
    have e₀ := congrArg (fun q : E3 => q 0) hw
    have e₁ := congrArg (fun q : E3 => q 1) hw
    have e₂ := congrArg (fun q : E3 => q 2) hw
    simp at e₀ e₁ e₂
    have hd := (cross_arch_pos (p 2)).ne'
    have h2 : w 2 = 0 := (mul_eq_zero.1 (show (p 0 * (deriv archTurn (p 2) * archRise (p 2) -
        archTurn (p 2) * deriv archRise (p 2))) * w 2 = 0 by
      linear_combination archRise (p 2) * e₀ - archTurn (p 2) * e₁)).resolve_left
        (mul_ne_zero hr.ne' hd)
    have h0 : w 0 = 0 := (mul_eq_zero.1 (show (deriv archTurn (p 2) * archRise (p 2) -
        archTurn (p 2) * deriv archRise (p 2)) * w 0 = 0 by
      linear_combination deriv archTurn (p 2) * e₁ - deriv archRise (p 2) * e₀)).resolve_left hd
    ext i
    fin_cases i <;> assumption
  refine ⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv, ?_⟩
  have hs := hC.contDiffAt.hasStrictFDerivAt (x := p) (by simp)
  exact hs

omit [Nontrivial V] in
theorem discGauge_archRadius (z : T.Simplex 2 × Bool) (u v : ℝ) :
    discGauge (archRadius ((capRow T).idxOf z) u - 8) v = discGauge u v := by
  unfold archRadius
  split_ifs <;> simp [discGauge]

omit [Nontrivial V] in
theorem exists_archRadius_eq (z : T.Simplex 2 × Bool) {r : ℝ} (hr : |r - 8| < 1 / 8) :
    ∃ u, |u| < 1 / 8 ∧ archRadius ((capRow T).idxOf z) u = r := by
  unfold archRadius
  split_ifs
  · exact ⟨8 - r, by rwa [abs_sub_comm], by ring⟩
  · exact ⟨r - 8, hr, by ring⟩

/-- Round a point in the middle of an arch off its middle the height is smooth. -/
theorem archPoint_mem_smoothRegion {z : T.Simplex 2 × Bool} {u v t : ℝ} (hu : |u| < 1 / 8)
    (hv : |v| < 1 / 8) (ht : |t| < 3 / 2) (h0 : 0 < u ^ 2 + v ^ 2)
    (hy : archPoint (archCentre ((capRow T).idxOf z)) (archHeight (capRow T))
      (archRadius ((capRow T).idxOf z) u) v t ∈ pictureDomain T) :
    archPoint (archCentre ((capRow T).idxOf z)) (archHeight (capRow T))
      (archRadius ((capRow T).idxOf z) u) v t ∈ smoothRegion T := by
  set c := archCentre ((capRow T).idxOf z)
  set H := archHeight (capRow T)
  set Φ := fun q : E3 => archPoint c H (q 0) (q 1) (q 2)
  set p : E3 := !₂[archRadius ((capRow T).idxOf z) u, v, t] with hp
  have hΦp : Φ p = archPoint c H (archRadius ((capRow T).idxOf z) u) v t := by simp [Φ, hp]
  set O := {q : E3 | |q 0 - 8| < 1 / 8 ∧ |q 1| < 1 / 8 ∧ |q 2| < 3 / 2 ∧
    0 < (q 0 - 8) ^ 2 + q 1 ^ 2}
  have hO : IsOpen O := by
    have h : ∀ i, Continuous fun q : E3 => q i := fun i => by fun_prop
    exact IsOpen.inter (isOpen_lt ((h 0).sub continuous_const).abs continuous_const) <|
      IsOpen.inter (isOpen_lt (h 1).abs continuous_const) <|
      IsOpen.inter (isOpen_lt (h 2).abs continuous_const) <|
      isOpen_lt continuous_const ((((h 0).sub continuous_const).pow 2).add ((h 1).pow 2))
  have hpO : p ∈ O := by
    have hsq : (archRadius ((capRow T).idxOf z) u - 8) ^ 2 = u ^ 2 := by
      unfold archRadius; split_ifs <;> ring
    refine ⟨?_, by simpa [hp] using hv, by simpa [hp] using ht, by simp [hp, hsq]; exact h0⟩
    simp [hp, archRadius]
    split_ifs <;> simpa using hu
  have hmem : ∀ q ∈ O, Φ q ∈ pictureDomain T →
      pictureHeight T (Φ q) = discGauge (q 0 - 8) (q 1) := fun q ⟨a, b, d, _⟩ hd => by
    obtain ⟨u', hu', e⟩ := exists_archRadius_eq z a
    simp only [Φ, ← e] at hd ⊢
    rw [pictureHeight_archPoint z hu' b d.le hd, discGauge_archRadius]
  have hΦc : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    have := contDiff_archTurn.continuous
    have := contDiff_archRise.continuous
    fin_cases i <;> simp <;> fun_prop
  refine hΦp ▸ mem_interior_iff_mem_nhds.2 ?_
  obtain ⟨f', hf'⟩ := exists_hasStrictFDerivAt_arch c H (p := p)
    (by linarith [(abs_lt.1 hpO.1).1])
  rw [← hf'.map_nhds_eq_of_equiv, mem_map]
  filter_upwards [hO.mem_nhds hpO, (isOpen_pictureDomain.preimage hΦc).mem_nhds
    (show Φ p ∈ pictureDomain T by rwa [hΦp])] with q hq hqd
  refine ⟨hqd, ?_⟩
  obtain ⟨g', hg'⟩ := exists_hasStrictFDerivAt_arch c H (p := q)
    (by linarith [(abs_lt.1 hq.1).1])
  have hC : ContDiffAt ℝ ∞ Φ q := by
    have ht : ∀ i, ContDiff ℝ ∞ fun w : E3 => w i := fun i => by fun_prop
    refine (contDiff_piLp' 2 fun i => ?_).contDiffAt
    fin_cases i
    · simpa [Φ, archPoint] using contDiff_const.add ((ht 0).mul (contDiff_archTurn.comp (ht 2)))
    · simpa [Φ, archPoint] using contDiff_const.add ((ht 0).mul (contDiff_archRise.comp (ht 2)))
    · simpa [Φ, archPoint] using ht 1
  set Ψ := hC.localInverse hg'.hasFDerivAt (by simp)
  have hΨ : ContDiffAt ℝ ∞ Ψ (Φ q) := hC.to_localInverse hg'.hasFDerivAt (by simp)
  have hΨq : Ψ (Φ q) = q := hC.localInverse_apply_image hg'.hasFDerivAt (by simp)
  have hG : ContDiffAt ℝ ∞ (fun w : E3 => discGauge (w 0 - 8) (w 1)) (Ψ (Φ q)) := by
    rw [hΨq]
    exact contDiffAt_discGauge (by fun_prop) (by fun_prop) hq.2.2.2
  refine (hG.comp (Φ q) hΨ).congr_of_eventuallyEq ?_
  filter_upwards [(hC.hasStrictFDerivAt' hg'.hasFDerivAt (by simp)).eventually_right_inverse,
    hΨ.continuousAt.eventually_mem (hΨq.symm ▸ hO.mem_nhds hq),
    isOpen_pictureDomain.mem_nhds hqd] with y hy₁ hy₂ hy₃
  have hy₁' : Φ (Ψ y) = y := hy₁
  have := hmem _ hy₂ (hy₁'.symm ▸ hy₃)
  rwa [hy₁'] at this

/-- **Across an arch the height grows away from the middle of its leg.** -/
theorem fderiv_pictureHeight_archPoint {z : T.Simplex 2 × Bool} {u v t : ℝ} (hu : |u| < 1 / 8)
    (hv : |v| < 1 / 8) (ht : |t| < 3 / 2) (h0 : 0 < u ^ 2 + v ^ 2)
    (hy : archPoint (archCentre ((capRow T).idxOf z)) (archHeight (capRow T))
      (archRadius ((capRow T).idxOf z) u) v t ∈ pictureDomain T) :
    fderiv ℝ (pictureHeight T) (archPoint (archCentre ((capRow T).idxOf z))
      (archHeight (capRow T)) (archRadius ((capRow T).idxOf z) u) v t) !₂[0, 0, 1] =
        8 * v / √(u ^ 2 + v ^ 2) := by
  refine fderiv_pictureHeight_eq (archPoint_mem_smoothRegion hu hv ht h0 hy)
    (γ := fun ε => archPoint (archCentre ((capRow T).idxOf z)) (archHeight (capRow T))
      (archRadius ((capRow T).idxOf z) u) (v + ε) t) (by simp) ?_
    ((hasDerivAt_discGauge_line 0 1 h0).congr_deriv (by ring)) ?_
  · have e : (fun ε => archPoint (archCentre ((capRow T).idxOf z)) (archHeight (capRow T))
        (archRadius ((capRow T).idxOf z) u) (v + ε) t) =
        fun ε => archPoint (archCentre ((capRow T).idxOf z)) (archHeight (capRow T))
          (archRadius ((capRow T).idxOf z) u) v t + ε • !₂[0, 0, 1] := by
      funext ε
      ext i
      fin_cases i <;> simp [archPoint]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[0, 0, 1] : E3)).const_add
      (archPoint (archCentre ((capRow T).idxOf z)) (archHeight (capRow T))
        (archRadius ((capRow T).idxOf z) u) v t)
  · filter_upwards [((continuous_const.add continuous_id).abs.continuousAt (x := (0 : ℝ))
      ).eventually_lt continuousAt_const (show |v + id (0 : ℝ)| < 1 / 8 by simpa using hv)]
      with ε hε hd
    simpa using pictureHeight_archPoint z hu (show |v + ε| < 1 / 8 from hε) ht.le hd

/-! ### Blocks -/

/-- Round a point of a block at positive height the height is the gauge of the model. -/
theorem pictureHeight_eventuallyEq_upturn {t : T.Simplex 3} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ∀ᶠ q' in 𝓝 q, IsModelPoint q')
    (hy : !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn q ∈ pictureDomain T) :
    ∀ᶠ y in 𝓝 (!₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn q),
      y ∈ pictureDomain T ∧ pictureHeight T y =
        blockGauge (upturnSymm (y - !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0])) := by
  set c : E3 := !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0]
  have hcont : Continuous fun y : E3 => upturnSymm (y - c) :=
    contDiff_upturnSymm.continuous.comp (continuous_id.sub continuous_const)
  have hq0 : upturnSymm (c + upturn q - c) = q := by rw [add_sub_cancel_left, upturnSymm_upturn]
  filter_upwards [hcont.continuousAt.eventually (hq0.symm ▸ hq), isOpen_pictureDomain.mem_nhds hy]
    with y hy₁ hd
  refine ⟨hd, ?_⟩
  have e : c + upturn (upturnSymm (y - c)) = y := by
    rw [upturn_upturnSymm, add_sub_cancel]
  have := pictureHeight_upturn t hy₁ (by rwa [e])
  rwa [e] at this

/-- Round a point of a block at positive height the height is smooth. -/
theorem upturn_mem_smoothRegion {t : T.Simplex 3} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ∀ᶠ q' in 𝓝 q, IsModelPoint q') (hpos : 0 < blockGauge q)
    (hy : !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn q ∈ pictureDomain T) :
    !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn q ∈ smoothRegion T := by
  set c : E3 := !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0]
  have hcont : Continuous fun y : E3 => upturnSymm (y - c) :=
    contDiff_upturnSymm.continuous.comp (continuous_id.sub continuous_const)
  have hq0 : upturnSymm (c + upturn q - c) = q := by rw [add_sub_cancel_left, upturnSymm_upturn]
  have hev : ∀ᶠ y in 𝓝 (c + upturn q), 0 < blockGauge (upturnSymm (y - c)) := by
    refine continuousAt_const.eventually_lt
      (ContinuousAt.comp (g := blockGauge) ?_ hcont.continuousAt) (by rw [hq0]; exact hpos)
    rw [hq0]
    exact (contDiffAt_blockGauge hpos).continuousAt
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [(pictureHeight_eventuallyEq_upturn hq hy).eventually_nhds, hev] with y he hp
  refine ⟨he.self_of_nhds.1, ContDiffAt.congr_of_eventuallyEq ?_ (he.mono fun _ h => h.2)⟩
  exact (contDiffAt_blockGauge hp).comp y
    (contDiff_upturnSymm.comp (contDiff_id.sub contDiff_const)).contDiffAt

/-- **Upwards the height in a block grows as the gauge of the model does.** -/
theorem fderiv_pictureHeight_upturn {t : T.Simplex 3} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ∀ᶠ q' in 𝓝 q, IsModelPoint q') (hpos : 0 < blockGauge q)
    (hy : !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn q ∈ pictureDomain T) :
    fderiv ℝ (pictureHeight T) (!₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn q)
        !₂[0, 0, 1] = fderiv ℝ blockGauge q !₂[0, 0, 1] ∧
      fderiv ℝ (pictureHeight T)
        (!₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn q) ≠ 0 := by
  set c : E3 := !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0]
  have key : ∀ (w d : E3), HasDerivAt (fun ε : ℝ => c + upturn (q + ε • w)) d 0 →
      fderiv ℝ (pictureHeight T) (c + upturn q) d = fderiv ℝ blockGauge q w := fun w d hd => by
    have hl : HasDerivAt (fun ε : ℝ => q + ε • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    refine fderiv_pictureHeight_eq (upturn_mem_smoothRegion hq hpos hy)
      (γ := fun ε => c + upturn (q + ε • w)) (by simp [c]) hd
      (((contDiffAt_blockGauge hpos).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hl (by simp)) ?_
    filter_upwards [hl.continuousAt.eventually (show ∀ᶠ q' in 𝓝 (q + (0 : ℝ) • w),
      IsModelPoint q' by simpa using hq)] with ε hε hd'
    exact pictureHeight_upturn t hε hd'
  refine ⟨key _ _ ?_, fun h => ?_⟩
  · have e : (fun ε : ℝ => c + upturn (q + ε • !₂[0, 0, 1])) =
        fun ε => c + upturn q + ε • !₂[0, 0, 1] := funext fun ε => by
      rw [upturn_add_depth, add_assoc]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[0, 0, 1] : E3)).const_add (c + upturn q)
  · have hd : HasDerivAt (fun ε : ℝ => c + upturn (q + ε • q)) (fderiv ℝ upturn q q) 0 := by
      have hl : HasDerivAt (fun ε : ℝ => q + ε • q) q 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add q
      exact ((contDiff_upturn.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hl (by simp)).const_add c
    have := key q _ hd
    rw [h, fderiv_blockGauge_self hpos] at this
    exact hpos.ne this

end Canon.ChainMail

end
