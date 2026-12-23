/-
The inside of a disc, off its border.
-/
import Canon.Lemmas.Links5.Proofs.FlagDisc

/-!
# The border of a disc pushed into the disc

Where each corner of the border of a surface of flags belongs to two polygons, the points with
weight one half on the cells of the border are a copy of the border, pushed half-way into the
surface. In a disc this copy bounds the disc of the points with smaller weight.

## Main definitions

* `Links5.HasSimpleCorners`: each corner of the border belongs to two polygons.
* `Links5.pushedBorder`: the border pushed into the surface.
* `Links5.IsBorderWeight`: the weight of the points of the surface on the border.

## Main results

* `Links5.exists_disc_of_borderWeight`: the disc inside the pushed border.
-/

open Set Metric Topology
open FlagSurface NormalSurfaces.Knottedness StateCircles

namespace Links5

variable {Φ : Type} {r₀ r₁ r₂ : Equiv.Perm Φ}

/-- Each corner of the border belongs to two polygons. -/
structure HasSimpleCorners (r₁ r₂ : Equiv.Perm Φ) : Prop where
  /-- The next side of a polygon at a corner of the border is not in the border. -/
  ne : ∀ x, r₂ x = x → r₂ (r₁ x) ≠ r₁ x
  /-- The side after it in the other polygon is. -/
  eq : ∀ x, r₂ x = x → r₂ (r₁ (r₂ (r₁ x))) = r₁ (r₂ (r₁ x))

/-- The other flag of the border at a simple corner. -/
theorem HasSimpleCorners.otherSide_apply [Finite Φ] (hs : HasSimpleCorners r₁ r₂)
    (h : IsBorderedSurface r₀ r₁ r₂) (x : {x // r₂ x = x}) :
    (otherSide h x).1 = r₁ (r₂ (r₁ x)) :=
  (congrArg Subtype.val ((eq_otherSide_iff h (y := ⟨r₁ (r₂ (r₁ x)), hs.eq x x.2⟩)).2
    ⟨fun e => hs.ne x x.2 (r₁.injective ((congrArg Subtype.val e).trans (h.invol₁ x).symm)),
      Setoid.trans' _ (circleSetoid_left r₁ r₂ x.1) (Setoid.trans' _ (circleSetoid_right r₁ r₂ _)
        (circleSetoid_left r₁ r₂ _))⟩)).symm

/-- The coordinates of a point of the border pushed half-way into the surface. -/
noncomputable def pushIn (z : stdSimplex ℝ (Fin 2)) : stdSimplex ℝ (Fin 3) :=
  ⟨![1 - max (z 1) (1 / 2), max (z 1) (1 / 2) - min (z 1) (1 / 2), min (z 1) (1 / 2)], by
    have h := stdSimplex.add_eq_one z
    have h0 : 0 ≤ z 0 := z.2.1 0
    have h1 : 0 ≤ z 1 := z.2.1 1
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]⟩
    fin_cases i
    · exact sub_nonneg.2 (max_le (by linarith) (by norm_num))
    · exact sub_nonneg.2 min_le_max
    · exact le_min h1 (by norm_num)⟩

variable [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) (hs : HasSimpleCorners r₁ r₂)

/-- The border pushed half-way into the surface. -/
noncomputable def pushedBorder : FlagSpace (borderChanges h) → FlagSpace ![r₀, r₁, r₂] :=
  FlagSpace.lift (F := fun x z => .point _ (if 1 / 2 ≤ z 1 then x.1 else r₁ x.1) (pushIn z))
    fun i x z hz => by
      have h1 := stdSimplex.add_eq_one z
      fin_cases i
      · have hz : z 0 = 0 := hz
        have hz1 : z 1 = 1 := by linarith
        have hge : (1 : ℝ) / 2 ≤ z 1 := by rw [hz1]; norm_num
        simp only [hge, if_true]
        refine FlagSpace.point_step (s := ![r₀, r₁, r₂]) (i := 0) ?_ x.1
        simp [pushIn, hz1]
        norm_num
      · have hz : z 1 = 0 := hz
        have hlt : ¬ (1 : ℝ) / 2 ≤ z 1 := by rw [hz]; norm_num
        simp only [hlt, if_false]
        refine Eq.trans ?_ (FlagSpace.point_step (s := ![r₀, r₁, r₂]) (i := 2) ?_ (r₁ x.1))
        · refine congrArg (fun y => FlagSpace.point _ y _) ?_
          exact (congrArg r₁ (hs.otherSide_apply h x)).trans (h.invol₁ _)
        · simp [pushIn, hz]

/-- The coordinates of the pushed points depend continuously on the points. -/
theorem continuous_pushIn : Continuous pushIn := by
  have h1 : Continuous fun z : stdSimplex ℝ (Fin 2) => z 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact continuous_const.sub (h1.max continuous_const)
  · exact (h1.max continuous_const).sub (h1.min continuous_const)
  · exact h1.min continuous_const

/-- The pushed border is run through continuously. -/
theorem continuous_pushedBorder : Continuous (pushedBorder h hs) := by
  refine FlagSpace.continuous_iff.2 fun x => ?_
  have h1 : Continuous fun z : stdSimplex ℝ (Fin 2) => z 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have := Continuous.if_le ((FlagSpace.continuous_point (s := ![r₀, r₁, r₂]) x.1).comp
    continuous_pushIn) ((FlagSpace.continuous_point (s := ![r₀, r₁, r₂]) (r₁ x.1)).comp
      continuous_pushIn) (continuous_const (y := (1 : ℝ) / 2)) h1 fun z hz =>
        (FlagSpace.point_step (i := 1) (by simp [pushIn, ← hz]) x.1).symm
  refine this.congr fun z => ?_
  show _ = FlagSpace.point _ (if 1 / 2 ≤ z 1 then x.1 else r₁ x.1) (pushIn z)
  split_ifs <;> rfl

/-- The pushed points have different coordinates. -/
theorem pushIn_injective : Function.Injective pushIn := fun z w e => by
  have h0 := congrFun (congrArg Subtype.val e) 0
  have h2 := congrFun (congrArg Subtype.val e) 2
  have h0 : 1 - max (z 1) (1 / 2) = 1 - max (w 1) (1 / 2) := h0
  have h2 : min (z 1) (1 / 2) = min (w 1) (1 / 2) := h2
  have e1 : z 1 = w 1 := by
    have := max_add_min (z 1) (1 / 2)
    have := max_add_min (w 1) (1 / 2)
    linarith
  have hz := stdSimplex.add_eq_one z
  have hw := stdSimplex.add_eq_one w
  ext i
  fin_cases i
  · show z 0 = w 0
    linarith
  · exact e1

/-- The pushed border is a simple curve. -/
theorem pushedBorder_injective : Function.Injective (pushedBorder h hs) := by
  intro p q e
  obtain ⟨x, z, rfl⟩ := FlagSpace.exists_point p
  obtain ⟨y, w, rfl⟩ := FlagSpace.exists_point q
  obtain ⟨e, hxy⟩ := FlagSpace.point_eq_point_iff.1 e
  obtain rfl := pushIn_injective e
  clear e
  refine FlagSpace.point_eq_point_iff.2 ⟨rfl, ?_⟩
  have hsum := stdSimplex.add_eq_one z
  have hz0 : 0 ≤ z 0 := z.2.1 0
  have hz1 : 0 ≤ z 1 := z.2.1 1
  have hne₂ : z 1 ≠ 0 → (pushIn z).1 2 ≠ 0 := fun h =>
    (lt_min (hz1.lt_of_ne' h) (by norm_num)).ne'
  have hne₀ : z 0 ≠ 0 → (pushIn z).1 0 ≠ 0 := fun h =>
    (sub_pos.2 (max_lt (by have := hz0.lt_of_ne' h; linarith) (by norm_num))).ne'
  by_cases hz : 1 / 2 ≤ z 1
  · simp only [if_pos hz] at hxy
    by_cases h0 : z 0 = 0
    · have h1 : z 1 = 1 := by linarith
      have hor := hxy.eq_or_eq_of_forall_ne (i := 0) h.invol₀ fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · simp [pushIn, h1]
          norm_num
        · exact hne₂ (by rw [h1]; norm_num)
      rcases hor with e | e
      · exact Subtype.ext e ▸ .refl _
      · have : y = borderChanges h 0 x := Subtype.ext e
        exact this ▸ .step h0 x
    · have hor := hxy.eq_or_eq_of_forall_ne (i := 1) h.invol₁ fun j hj => by
        fin_cases j
        exacts [hne₀ h0, absurd rfl hj, hne₂ (by linarith)]
      rcases hor with e | e
      · exact Subtype.ext e ▸ .refl _
      · exact absurd (e ▸ y.2) (hs.ne x x.2)
  · simp only [if_neg hz] at hxy
    rw [not_le] at hz
    have h1 : (pushIn z).1 1 ≠ 0 := by
      simp only [pushIn, max_eq_right hz.le, min_eq_left hz.le]
      exact (sub_pos.2 hz).ne'
    by_cases h2 : z 1 = 0
    · have hor := hxy.eq_or_eq_of_forall_ne (i := 2) h.invol₂ fun j hj => by
        fin_cases j
        exacts [hne₀ (by linarith), h1, absurd rfl hj]
      rcases hor with e | e
      · exact Subtype.ext (r₁.injective e) ▸ .refl _
      · have : y = borderChanges h 1 x := Subtype.ext
          ((r₁.injective (e.trans (h.invol₁ _).symm)).trans (hs.otherSide_apply h x).symm)
        exact this ▸ .step h2 x
    · have e := hxy.eq_of_forall_ne fun j => by
        fin_cases j
        exacts [hne₀ (by linarith), h1, hne₂ h2]
      exact Subtype.ext (r₁.injective e) ▸ .refl _

/-- The function `μ` is the weight of points on the cells of the border. -/
structure IsBorderWeight (μ : FlagSpace ![r₀, r₁, r₂] → ℝ) : Prop where
  /-- A side in the border has its corner there. -/
  side : ∀ x z, r₂ x = x → μ (.point _ x z) = z 0 + z 1
  /-- A corner in the border. -/
  corner : ∀ x z, r₂ x ≠ x → r₂ (r₁ x) = r₁ x → μ (.point _ x z) = z 0
  /-- The other flags do not touch the border. -/
  off : ∀ x z, r₂ x ≠ x → r₂ (r₁ x) ≠ r₁ x → μ (.point _ x z) = 0

/-- The pushed border is a level of the weight on the border. -/
theorem range_pushedBorder {μ : FlagSpace ![r₀, r₁, r₂] → ℝ} (hμ : IsBorderWeight μ) :
    range (pushedBorder h hs) = {p | μ p = 1 / 2} := by
  ext p
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨x, z, rfl⟩ := FlagSpace.exists_point p
    show μ (.point _ (if 1 / 2 ≤ z 1 then x.1 else r₁ x.1) (pushIn z)) = 1 / 2
    split_ifs with hz
    · rw [hμ.side _ _ x.2]
      show 1 - max (z 1) (1 / 2) + (max (z 1) (1 / 2) - min (z 1) (1 / 2)) = 1 / 2
      rw [min_eq_right hz]
      ring
    · rw [hμ.corner _ _ (hs.ne x x.2) (by rw [h.invol₁]; exact x.2)]
      show 1 - max (z 1) (1 / 2) = 1 / 2
      rw [max_eq_right (not_le.1 hz).le]
      ring
  · intro hp
    obtain ⟨x, w, rfl⟩ := FlagSpace.exists_point p
    have hsum : w 0 + w 1 + w 2 = 1 := by rw [← w.2.2, Fin.sum_univ_three]; rfl
    have h0 : 0 ≤ w 0 := w.2.1 0
    have h1 : 0 ≤ w 1 := w.2.1 1
    have h2 : 0 ≤ w 2 := w.2.1 2
    have hp : μ _ = 1 / 2 := hp
    -- the point of the border at distance `t` from its corner
    let u : unitInterval → stdSimplex ℝ (Fin 2) := stdSimplexHomeomorphUnitInterval.symm
    have hu : ∀ t, u t 1 = t := fun _ => rfl
    by_cases hx : r₂ x = x
    · rw [hμ.side _ _ hx] at hp
      refine ⟨.point _ ⟨x, hx⟩ (u ⟨w 1 + 1 / 2, by linarith, by linarith⟩), ?_⟩
      have hle : (1 : ℝ) / 2 ≤ w 1 + 1 / 2 := by linarith
      have e : pushIn (u ⟨w 1 + 1 / 2, by linarith, by linarith⟩) = w := by
        ext i
        fin_cases i
        · show 1 - max (w 1 + 1 / 2) (1 / 2) = w 0
          rw [max_eq_left hle]
          linarith
        · show max (w 1 + 1 / 2) (1 / 2) - min (w 1 + 1 / 2) (1 / 2) = w 1
          rw [max_eq_left hle, min_eq_right hle]
          linarith
        · show min (w 1 + 1 / 2) (1 / 2) = w 2
          rw [min_eq_right hle]
          linarith
      show FlagSpace.point _ (if 1 / 2 ≤ w 1 + 1 / 2 then x else r₁ x) (pushIn _) = _
      rw [if_pos hle, e]
    · by_cases hx' : r₂ (r₁ x) = r₁ x
      · rw [hμ.corner _ _ hx hx'] at hp
        refine ⟨.point _ ⟨r₁ x, hx'⟩ (u ⟨w 2, by linarith, by linarith⟩), ?_⟩
        have hle : w 2 ≤ 1 / 2 := by linarith
        have e : pushIn (u ⟨w 2, by linarith, by linarith⟩) = w := by
          ext i
          fin_cases i
          · show 1 - max (w 2) (1 / 2) = w 0
            rw [max_eq_right hle]
            linarith
          · show max (w 2) (1 / 2) - min (w 2) (1 / 2) = w 1
            rw [max_eq_right hle, min_eq_left hle]
            linarith
          · exact min_eq_left hle
        show FlagSpace.point _ (if 1 / 2 ≤ w 2 then r₁ x else r₁ (r₁ x)) (pushIn _) = _
        rw [e]
        split_ifs with hle'
        · exact FlagSpace.point_step (i := 1) (show w 1 = 0 by linarith) x
        · rw [h.invol₁]
      · rw [hμ.off _ _ hx hx'] at hp
        norm_num at hp

include h hs in
/-- **The disc inside the pushed border.** The points of a disc with weight less than one half on
its border are the unit disc in a copy of the plane off the border. -/
theorem exists_disc_of_borderWeight (hc : IsConnected r₀ r₁ r₂) (hχ : eulerChar r₀ r₁ r₂ = 1)
    {x₀ : Φ} (hx₀ : r₂ x₀ = x₀) {μ : FlagSpace ![r₀, r₁, r₂] → ℝ} (hμc : Continuous μ)
    (hμ : IsBorderWeight μ) :
    ∃ φ : ℂ → FlagSpace ![r₀, r₁, r₂], IsOpenEmbedding φ ∧
      range φ ⊆ (border ![r₀, r₁, r₂])ᶜ ∧ {p | μ p ≤ 1 / 2} ⊆ range φ ∧
        ∀ z, (μ (φ z) < 1 / 2 ↔ ‖z‖ < 1) ∧ (μ (φ z) = 1 / 2 ↔ ‖z‖ = 1) := by
  obtain ⟨f, hf, hfo⟩ := exists_isClosedEmbedding_plane h hc hχ hx₀
  obtain ⟨e⟩ := nonempty_circle_homeomorph_border h hc hχ hx₀
  let γ : Circle → FlagSpace ![r₀, r₁, r₂] := fun t => pushedBorder h hs (e t)
  have hγ : range γ = {p | μ p = 1 / 2} := by
    rw [← range_pushedBorder h hs hμ]
    exact e.surjective.range_comp (pushedBorder h hs)
  have hborder : ∀ p, μ p ≤ 1 / 2 → p ∈ (border ![r₀, r₁, r₂])ᶜ := by
    rintro _ hp ⟨x, z, hx, hz, rfl⟩
    have hsum := z.2.2
    rw [Fin.sum_univ_three, hz, add_zero] at hsum
    have e : μ (.point ![r₀, r₁, r₂] x z) = 1 := (hμ.side x z hx).trans hsum
    rw [e] at hp
    norm_num at hp
  have hle : {p | μ p ≤ 1 / 2} = {p | μ p < 1 / 2} ∪ range γ := by
    rw [hγ]
    ext p
    exact le_iff_lt_or_eq (a := μ p)
  obtain ⟨φ, hφ, hφU, hφA, hφγ, hφr⟩ := exists_isOpenEmbedding_of_isOpen hf hfo (γ := γ)
    (A := {p | μ p < 1 / 2}) ((continuous_pushedBorder h hs).comp e.continuous)
    ((pushedBorder_injective h hs).comp e.injective) (isOpen_lt hμc continuous_const)
    ⟨.point _ x₀ (stdSimplex.vertex 2), by
      rw [mem_ofPred_eq, hμ.side _ _ hx₀]
      simp⟩
    (hle ▸ closure_lt_subset_le hμc continuous_const)
    (hγ ▸ disjoint_left.2 fun p hp hp' => hp.ne hp') (hle ▸ hborder)
  refine ⟨φ, hφ, hφU, hle ▸ hφr, fun z => ⟨?_, ?_⟩⟩
  · rw [← mem_ball_zero_iff, ← hφA]
    rfl
  · rw [← mem_sphere_zero_iff_norm, ← hφγ, hγ]
    rfl

end Links5
