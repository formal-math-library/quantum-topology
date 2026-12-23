/-
The loop round the puncture of the flat torus in the winding numbers of a marking.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Surface.PunctureOrientation
import Canon.Lemmas.Surface.PunctureTorusMarking
import Canon.Lemmas.Surface.PuncturedFlatTorus

/-!
# The sign of the loop round the puncture of the flat torus

The positive circle about the puncture of the flat torus is the commutator of the loops along the
two coordinates.  So a marking over the surface group sends it to a generator of the centre whose
power by the determinant of the winding numbers of the closed curves of `a₁` and `b₁` is `J`, and
that determinant is `1` or `-1`.  Some marking sends the loops along the coordinates to `a₁` and
`b₁`, and such a marking sends the circle to `J`.

## Main results

* `Surface.PuncturedFlatTorus.exists_disc_centre_eq_zpow`: the power.
* `Surface.PuncturedFlatTorus.exists_apply_loops`, `exists_disc_apply_eq_centre`: the marking along
  the coordinates.
-/

noncomputable section

namespace Surface.PuncturedFlatTorus

open Surface.PunctureMarking FlatConnection
open Surface.FlatTorusNeg (base)
open Manifold (FlatTorus)
open scoped Real unitInterval Manifold ContDiff

/-- The plane that covers the flat torus. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point of the flat torus with the coordinates `w` about the puncture. -/
private def torusPoint (w : Plane) : FlatTorus 2 := FlatTorus.proj (!₂[1 / 2, 0] + w)

/-- It depends continuously on them. -/
private theorem continuous_torusPoint : Continuous torusPoint :=
  FlatTorus.continuous_proj.comp (continuous_const.add continuous_id)

/-- The lower strip of height one and half of that above it, less the lattice. -/
private def Box (w : Plane) : Prop :=
  -1 / 2 ≤ w 0 ∧ w 0 ≤ 1 / 2 ∧ -1 ≤ w 1 ∧ w 1 < 1 ∧ (w 0 = 0 → w 1 ≠ 0 ∧ w 1 ≠ -1)

/-- The puncture in the coordinates of the plane. -/
private theorem puncture_eq : puncture = FlatTorus.proj !₂[1 / 2, 0] := by
  rw [← FlatTorus.circleProd_symm_exp, puncture]
  norm_num
  congr 3
  ring

/-- There it avoids the puncture. -/
private theorem torusPoint_ne {w : Plane} (h : Box w) : torusPoint w ≠ puncture := by
  obtain ⟨hl, hr, hb, ht, h0⟩ := h
  rw [puncture_eq, torusPoint, Ne, FlatTorus.proj_eq_proj_iff]
  intro e
  obtain ⟨i, hi⟩ := e 0
  obtain ⟨j, hj⟩ := e 1
  simp at hi hj
  have hi0 : i = 0 := by
    have h1 : (i : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < i := by linarith
    have h1' : i < 1 := by exact_mod_cast h1
    have h2' : -1 < i := by exact_mod_cast h2
    omega
  have hj' : j = 0 ∨ j = 1 := by
    have h1 : (j : ℝ) ≤ 1 := by linarith
    have h2 : (-1 : ℝ) < j := by linarith
    have h1' : j ≤ 1 := by exact_mod_cast h1
    have h2' : -1 < j := by exact_mod_cast h2
    omega
  subst hi0
  obtain ⟨h00, h01⟩ := h0 (by push_cast at hi; linarith)
  rcases hj' with rfl | rfl <;> push_cast at hj
  · exact h00 (by linarith)
  · exact h01 (by linarith)

/-- The image in the punctured torus of a path of the plane avoiding the lattice. -/
private def pushPath {u v : Plane} (P : Path u v) (h : ∀ t, Box (P t))
    {x y : ({puncture}ᶜ : Set (FlatTorus 2))} (hu : torusPoint u = x) (hv : torusPoint v = y) :
    Path x y where
  toFun t := ⟨torusPoint (P t), torusPoint_ne (h t)⟩
  continuous_toFun := (continuous_torusPoint.comp P.continuous).subtype_mk _
  source' := Subtype.ext (by simp [hu])
  target' := Subtype.ext (by simp [hv])

/-- Paths joined by segments avoiding the lattice have homotopic images. -/
private theorem pushPath_homotopic {u v : Plane} {P P' : Path u v} (h : ∀ t, Box (P t))
    (h' : ∀ t, Box (P' t)) {x y : ({puncture}ᶜ : Set (FlatTorus 2))} (hu : torusPoint u = x)
    (hv : torusPoint v = y)
    (hs : ∀ s t : I, Box ((1 - (s : ℝ)) • P t + (s : ℝ) • P' t)) :
    (pushPath P h hu hv).Homotopic (pushPath P' h' hu hv) :=
  ⟨{ toFun := fun z => ⟨torusPoint ((1 - (z.1 : ℝ)) • P z.2 + (z.1 : ℝ) • P' z.2),
      torusPoint_ne (hs z.1 z.2)⟩
     continuous_toFun := (continuous_torusPoint.comp (by fun_prop)).subtype_mk _
     map_zero_left := fun t => Subtype.ext (by simp [pushPath])
     map_one_left := fun t => Subtype.ext (by simp [pushPath])
     prop' := fun s t ht => Subtype.ext (by
      rcases ht with rfl | rfl <;> simp [pushPath, ← add_smul, hu, hv]) }⟩

/-- The left and right end of the horizontal diameter, and their translates one unit down. -/
private def corner (a b : ℝ) : Plane := !₂[a, b]

/-- Half of the circle of radius a half about the puncture, from left to right, the upper half
for `ε = 1` and the lower for `ε = -1`, moved up by `j`. -/
private def halfArc (ε j : ℝ) : Path (corner (-1 / 2) j) (corner (1 / 2) j) where
  toFun t := !₂[-Real.cos (π * t) / 2, ε * Real.sin (π * t) / 2 + j]
  continuous_toFun := by fun_prop
  source' := by simp [corner]
  target' := by simp [corner]

/-- Its coordinates. -/
private theorem halfArc_apply (ε j : ℝ) (t : I) :
    halfArc ε j t = !₂[-Real.cos (π * t) / 2, ε * Real.sin (π * t) / 2 + j] :=
  rfl

/-- The vertical segment of length one at abscissa `a`, upwards to height zero. -/
private def verticalEdge (a : ℝ) : Path (corner a (-1)) (corner a 0) where
  toFun t := !₂[a, (t : ℝ) - 1]
  continuous_toFun := by fun_prop
  source' := by simp [corner]
  target' := by simp [corner]

/-- Its coordinates. -/
private theorem verticalEdge_apply (a : ℝ) (t : I) : verticalEdge a t = !₂[a, (t : ℝ) - 1] :=
  rfl

/-- The bounds on the half circles. -/
private theorem halfArc_bounds (t : I) :
    |Real.cos (π * t)| ≤ 1 ∧ 0 ≤ Real.sin (π * t) ∧ Real.sin (π * t) ≤ 1 ∧
      (Real.cos (π * t) = 0 → Real.sin (π * t) = 1) := by
  have hs : 0 ≤ Real.sin (π * t) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le t.2.1) (by nlinarith [t.2.2, Real.pi_pos])
  refine ⟨Real.abs_cos_le_one _, hs, Real.sin_le_one _, fun h => ?_⟩
  nlinarith [Real.sin_sq_add_cos_sq (π * t)]

/-- The half circles avoid the lattice. -/
private theorem box_halfArc {ε j : ℝ} (h : (ε = 1 ∨ ε = -1) ∧ j = 0 ∨ ε = 1 ∧ j = -1) (t : I) :
    Box (halfArc ε j t) := by
  obtain ⟨hc, hs, hs', h0⟩ := halfArc_bounds t
  rw [abs_le] at hc
  simp only [Box, halfArc_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by linarith, by linarith, ?_, ?_, fun e => ?_⟩
  · rcases h with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · rcases h with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · have e' : Real.cos (π * t) = 0 := by linarith
    rcases h with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [h0 e']

/-- The vertical segments avoid the lattice. -/
private theorem box_verticalEdge {a : ℝ} (ha : a = 1 / 2 ∨ a = -1 / 2) (t : I) :
    Box (verticalEdge a t) := by
  have := t.2.1
  have := t.2.2
  simp only [Box, verticalEdge_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases ha with rfl | rfl <;> norm_num <;> constructor <;> linarith

/-- The corners are the base point. -/
private theorem torusPoint_corner {a b : ℝ} (ha : a = 1 / 2 ∨ a = -1 / 2) (hb : b = 0 ∨ b = -1) :
    torusPoint (corner a b) = baseOff.1 := by
  have hbase : (baseOff.1 : FlatTorus 2) = FlatTorus.proj !₂[0, 0] := by
    rw [← FlatTorus.circleProd_symm_exp]
    simp [baseOff, FlatTorusNeg.base]
  rw [hbase, torusPoint, FlatTorus.proj_eq_proj_iff]
  intro i
  fin_cases i
  · rcases ha with rfl | rfl
    · exact ⟨-1, by norm_num [corner]⟩
    · exact ⟨0, by norm_num [corner]⟩
  · rcases hb with rfl | rfl
    · exact ⟨0, by simp [corner]⟩
    · exact ⟨1, by simp [corner]⟩

/-- The loop along the first coordinate, over the puncture. -/
def loopA : Path baseOff baseOff :=
  pushPath (halfArc 1 0) (box_halfArc (.inl ⟨.inl rfl, rfl⟩))
    (torusPoint_corner (.inr rfl) (.inl rfl)) (torusPoint_corner (.inl rfl) (.inl rfl))

/-- The loop along the second coordinate. -/
def loopB : Path baseOff baseOff :=
  pushPath (verticalEdge (1 / 2)) (box_verticalEdge (.inl rfl))
    (torusPoint_corner (.inl rfl) (.inr rfl)) (torusPoint_corner (.inl rfl) (.inl rfl))

/-- The circles of radius at most a half avoid the lattice. -/
private theorem box_circle (z : Circle) {r : ℝ} (h₀ : 0 < r) (h₁ : r ≤ 1 / 2) :
    Box (r • circlePlane z) := by
  have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := Circle.normSq_coe z
  have hre : |(z : ℂ).re| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have him : |(z : ℂ).im| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [abs_le] at hre him
  simp only [Box, circlePlane, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, fun e => ⟨?_, by nlinarith⟩⟩
  refine mul_ne_zero h₀.ne' fun e' => ?_
  rcases mul_eq_zero.1 e with e | e
  · exact h₀.ne' e
  · rw [e, e'] at h
    norm_num at h

/-- The circle of radius a half about the puncture. -/
private def halfCircle : C(Circle, ({puncture}ᶜ : Set (FlatTorus 2))) :=
  ⟨fun z => ⟨torusPoint ((1 / 2 : ℝ) • circlePlane z),
    torusPoint_ne (box_circle z one_half_pos le_rfl)⟩,
    (continuous_torusPoint.comp ((continuous_circlePlane).const_smul (1 / 2 : ℝ))).subtype_mk _⟩

/-- It starts at the base point. -/
private theorem halfCircle_one : halfCircle 1 = baseOff := Subtype.ext (by
  rw [← torusPoint_corner (a := 1 / 2) (b := 0) (.inl rfl) (.inl rfl)]
  simp [halfCircle, circlePlane, corner]
  congr 1
  ext i; fin_cases i <;> simp)

/-- A composite of two paths stays in a set that holds both. -/
private theorem trans_mem {X : Type*} [TopologicalSpace X] {a b c : X} {P : Path a b}
    {P' : Path b c}
    {S : Set X} (h : ∀ t, P t ∈ S) (h' : ∀ t, P' t ∈ S) (t : I) : P.trans P' t ∈ S := by
  rw [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

/-- The lower half circle is `b⁻¹ a b`. -/
private theorem lower_homotopic :
    (pushPath (halfArc (-1) 0) (box_halfArc (.inl ⟨.inr rfl, rfl⟩))
      (torusPoint_corner (.inr rfl) (.inl rfl))
      (torusPoint_corner (.inl rfl) (.inl rfl))).Homotopic
        (loopB.symm.trans (loopA.trans loopB)) := by
  let low : Path (corner (-1 / 2) 0) (corner (1 / 2) 0) :=
    (verticalEdge (-1 / 2)).symm.trans ((halfArc 1 (-1)).trans (verticalEdge (1 / 2)))
  have hlow : ∀ t, Box (low t) := fun t =>
    trans_mem (S := {w | Box w}) (P := (verticalEdge (-1 / 2)).symm)
      (P' := (halfArc 1 (-1)).trans (verticalEdge (1 / 2)))
      (fun s => box_verticalEdge (.inr rfl) (unitInterval.symm s)) (fun s => trans_mem
        (S := {w | Box w}) (P := halfArc 1 (-1)) (P' := verticalEdge (1 / 2))
        (box_halfArc (.inr ⟨rfl, rfl⟩)) (box_verticalEdge (.inl rfl)) s) t
  have hneg : ∀ t, low t 1 ≤ 0 := fun t =>
    trans_mem (S := {w : Plane | w 1 ≤ 0})
      (fun s => by
        have := (unitInterval.symm s).2.2
        simp only [Set.mem_ofPred_eq, Path.symm_apply, Function.comp_apply, verticalEdge_apply,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith)
      (fun s => trans_mem (S := {w : Plane | w 1 ≤ 0})
        (fun s => by
          have := (halfArc_bounds s).2.2.1
          simp only [Set.mem_ofPred_eq, halfArc_apply, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          linarith)
        (fun s => by
          have := s.2.2
          simp only [Set.mem_ofPred_eq, verticalEdge_apply, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          linarith) s) t
  have e : pushPath low hlow (torusPoint_corner (.inr rfl) (.inl rfl))
      (torusPoint_corner (.inl rfl) (.inl rfl)) = loopB.symm.trans (loopA.trans loopB) := by
    ext t : 2
    simp only [pushPath, low, loopA, loopB, Path.trans_apply, Path.coe_mk_mk, Path.symm_apply]
    split_ifs <;> refine Subtype.ext ?_ <;>
      simp only [torusPoint, Function.comp_apply, halfArc_apply, verticalEdge_apply]
    all_goals
      refine FlatTorus.proj_eq_proj_iff.2 ?_
      intro i
      fin_cases i <;> first
        | (refine ⟨0, ?_⟩; simp; done)
        | (refine ⟨1, ?_⟩; simp <;> norm_num)
  rw [← e]
  refine pushPath_homotopic _ _ _ _ fun s t => ?_
  obtain ⟨hl, hr, hb, ht, h0⟩ := hlow t
  obtain ⟨hl', hr', hb', ht', h0'⟩ := box_halfArc (ε := -1) (j := 0) (.inl ⟨.inr rfl, rfl⟩) t
  have hy : halfArc (-1) 0 t 1 ≤ 0 ∧ -1 / 2 ≤ halfArc (-1) 0 t 1 := by
    have := halfArc_bounds t
    simp [halfArc]; constructor <;> linarith
  have := s.2.1; have := s.2.2; have := hneg t
  refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith, by simp; nlinarith,
    fun e' => ?_⟩
  rcases eq_or_lt_of_le s.2.2 with hs | hs
  · simp [hs] at e' ⊢
    exact h0 e'
  by_cases hend : halfArc (-1) 0 t 1 = 0
  · have hsin : Real.sin (π * t) = 0 := by simpa [halfArc] using hend
    have ht01 : t = 0 ∨ t = 1 := by
      rcases eq_or_lt_of_le t.2.1 with h | h
      · exact .inl (Subtype.ext h.symm)
      rcases eq_or_lt_of_le t.2.2 with h1 | h1
      · exact .inr (Subtype.ext h1)
      exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [Real.pi_pos])).ne'
    exfalso
    rcases ht01 with rfl | rfl <;> simp only [Path.source, Path.target] at e' <;>
      simp [corner] at e' <;> linarith
  have hlt : halfArc (-1) 0 t 1 < 0 := lt_of_le_of_ne hy.1 hend
  simp
  constructor <;> intro e'' <;> nlinarith

/-- The unit circle in the plane at an angle. -/
private theorem circlePlane_exp (θ : ℝ) :
    circlePlane (Circle.exp θ) = !₂[Real.cos θ, Real.sin θ] := by
  simp [circlePlane, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The circle about the puncture is the commutator `a⁻¹ b⁻¹ a b`. -/
private theorem loopClass_halfCircle :
    loopClass halfCircle ((Path.refl baseOff).cast halfCircle_one rfl) =
      (FundamentalGroup.Concat.mk loopA)⁻¹ *
        ((FundamentalGroup.Concat.mk loopB)⁻¹ *
          (FundamentalGroup.Concat.mk loopA * FundamentalGroup.Concat.mk loopB)) := by
  have hgen : ∀ {X : Type} [TopologicalSpace X] (c : C(Circle, X)) (x : X) (h : c 1 = x),
      loopClass c ((Path.refl x).cast h rfl) = FundamentalGroup.Concat.mk
        ((FundamentalGroup.circleLoop c).cast h.symm h.symm) := by
    rintro X _ c x rfl
    change MulOpposite.op (FundamentalGroup.fundamentalGroupMulEquivOfPath _ _) = _
    rw [Path.cast_rfl_rfl, Path.cast_rfl_rfl, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
    rfl
  rw [hgen, FundamentalGroup.Concat.inv_mk, FundamentalGroup.Concat.inv_mk,
    FundamentalGroup.Concat.mk_mul_mk, FundamentalGroup.Concat.mk_mul_mk,
    FundamentalGroup.Concat.mk_mul_mk]
  refine Homeomorph.concatMk_eq_concatMk (Eq.trans (congrArg _ (?_ : _ = loopA.symm.trans
    (pushPath (halfArc (-1) 0) (box_halfArc (.inl ⟨.inr rfl, rfl⟩))
      (torusPoint_corner (.inr rfl) (.inl rfl))
      (torusPoint_corner (.inl rfl) (.inl rfl)))))
    (Quotient.sound ((Path.Homotopic.refl _).hcomp lower_homotopic)))
  ext t : 2
  simp only [FundamentalGroup.circleLoop, Path.coe_mk_mk, halfCircle,
    ContinuousMap.coe_mk, Path.trans_apply, loopA, pushPath, Path.symm_apply]
  split_ifs
  · refine Subtype.ext (congrArg torusPoint ?_)
    simp only [halfArc_apply, circlePlane_exp, unitInterval.coe_symm_eq]
    ext i
    fin_cases i <;>
      simp [mul_sub, mul_left_comm π, ← mul_assoc] <;> ring
  · refine Subtype.ext (congrArg torusPoint ?_)
    simp only [halfArc_apply, circlePlane_exp]
    ext i
    fin_cases i <;>
      simp [mul_sub, mul_left_comm π, ← mul_assoc] <;> ring

/-- Winding numbers read off a lift to the plane. -/
private theorem coord_of_lift (P : Path baseOff baseOff) (Γ : C(I, Plane))
    (h : ∀ t, FlatTorus.proj (Γ t) = (P t).1) (k l : ℤ) (hk : Γ 1 0 = Γ 0 0 + k)
    (hl : Γ 1 1 = Γ 0 1 + l) :
    coord (FundamentalGroup.Concat.map (inclusion puncture) rfl (FundamentalGroup.Concat.mk P)) =
      (Multiplicative.ofAdd k, Multiplicative.ofAdd l) := by
  rw [concatMap_mk]
  change FlatTorusShear.coord (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk _)) = _
  rw [FlatTorusShear.coord, MonoidHom.comp_apply]
  erw [FundamentalGroup.mapOfEq_apply]
  simp only [FundamentalGroup.fromPath]
  refine (FundamentalGroup.torusEquiv_apply_eq_iff _ ⟨fun t => 2 * π * Γ t 0, by fun_prop⟩
    ⟨fun t => 2 * π * Γ t 1, by fun_prop⟩ (fun t => ?_) (fun t => ?_) k l).2
    ⟨by simp [hk]; ring, by simp [hl]; ring⟩
  · change Circle.exp _ = (FlatTorus.circleProd (P t).1).1
    rw [← h, FlatTorus.circleProd_proj]
    rfl
  · change Circle.exp _ = (FlatTorus.circleProd (P t).1).2
    rw [← h, FlatTorus.circleProd_proj]
    rfl

/-- The loop `a` winds once along the first coordinate. -/
private theorem coord_loopA :
    coord (FundamentalGroup.Concat.map (inclusion puncture) rfl
      (FundamentalGroup.Concat.mk loopA)) = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) :=
  coord_of_lift _ ⟨fun t => !₂[1 / 2, 0] + halfArc 1 0 t, by fun_prop⟩ (fun _ => rfl) 1 0
    (by simp [halfArc_apply]; norm_num) (by simp [halfArc_apply])

/-- The loop `b` winds once along the second. -/
private theorem coord_loopB :
    coord (FundamentalGroup.Concat.map (inclusion puncture) rfl
      (FundamentalGroup.Concat.mk loopB)) = (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) :=
  coord_of_lift _ ⟨fun t => !₂[1 / 2, 0] + verticalEdge (1 / 2) t, by fun_prop⟩ (fun _ => rfl) 0 1
    (by simp [verticalEdge_apply]) (by simp [verticalEdge_apply])

/-- Disc coordinates about the puncture that preserve the orientation, whose circle is freely
homotopic to the circle of radius a half. -/
private theorem exists_disc :
    ∃ (D : Plane → FlatTorus 2) (c : C(Circle, ({puncture}ᶜ : Set (FlatTorus 2)))),
    Topology.IsOpenEmbedding D ∧ D 0 = puncture ∧
      (Manifold.Orientation.euclidean 2).PreservesAt flatTorusClosedOriented.orientation D 0 ∧
      (∀ z, (c z : FlatTorus 2) = D (circlePlane z)) ∧ c.Homotopic halfCircle := by
  set c₀ : Plane := !₂[1 / 2, 0]
  set u := OpenPartialHomeomorph.univBall c₀ (1 / 4)
  have hu : ∀ v, u v = c₀ + ((1 / 4 : ℝ) * (√(1 + ‖v‖ ^ 2))⁻¹) • v := fun v => by
    simp [u, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.unitBallBall,
      OpenPartialHomeomorph.univUnitBall, add_comm, smul_smul]
  have hmem : ∀ v, u v ∈ Metric.ball c₀ (1 / 4) := fun v => by
    have h := u.map_source (x := v) (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target c₀ (by norm_num)] at h
  have hinj : Function.Injective fun v => FlatTorus.proj (u v) := fun v w e => by
    refine u.injOn (by simp [u]) (by simp [u]) (PiLp.ext fun i => ?_)
    obtain ⟨j, hj⟩ := FlatTorus.proj_eq_proj_iff.1 e i
    have b : ∀ z, |u z i - c₀ i| < 1 / 4 := fun z => lt_of_le_of_lt
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (u z - c₀) i))
      (by simpa [dist_eq_norm] using hmem z)
    have b1 := abs_lt.1 (b v)
    have b2 := abs_lt.1 (b w)
    have h1 : (j : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < j := by linarith
    have h1' : j < 1 := by exact_mod_cast h1
    have h2' : -1 < j := by exact_mod_cast h2
    obtain rfl : j = 0 := by omega
    push_cast at hj; linarith
  have hD : Topology.IsOpenEmbedding fun v => FlatTorus.proj (u v) :=
    (FlatTorus.isLocalHomeomorph_proj.comp (u.isOpenEmbedding (by simp [u])).isLocalHomeomorph
      ).isOpenEmbedding_of_injective hinj
  let ρ : ℝ := 1 / 4 * (√2)⁻¹
  have hρ : 0 < ρ ∧ ρ < 1 / 2 := by
    refine ⟨by positivity, ?_⟩
    have : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    have : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    simp only [ρ]
    linarith
  have hc : ∀ z, FlatTorus.proj (u (circlePlane z)) = torusPoint (ρ • circlePlane z) := fun z => by
    rw [hu, norm_circlePlane, torusPoint]
    norm_num [ρ, c₀]
  refine ⟨fun v => FlatTorus.proj (u v), ⟨fun z => ⟨torusPoint (ρ • circlePlane z),
    torusPoint_ne (box_circle z hρ.1 hρ.2.le)⟩, (continuous_torusPoint.comp
      (continuous_circlePlane.const_smul ρ)).subtype_mk _⟩, hD, ?_, ?_, fun z => (hc z).symm, ⟨?_⟩⟩
  · simp [hu, puncture_eq, c₀]
  · refine Manifold.Orientation.PreservesAt.comp (FlatTorus.preserves_proj 2 (u 0)) ?_
      ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
      ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero
        0).mdifferentiableAt
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    have hd : HasFDerivAt u ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ Plane) 0 := by
      have hs : DifferentiableAt ℝ (fun v : Plane => (1 / 4 : ℝ) * (√(1 + ‖v‖ ^ 2))⁻¹) 0 := by
        exact (((((differentiableAt_id (𝕜 := ℝ) (x := (0 : Plane))).norm_sq ℝ).const_add 1).sqrt
          (by simp)).inv (by simp)).const_mul _
      have := (hs.hasFDerivAt.smul (hasFDerivAt_id (0 : Plane))).const_add c₀
      simpa [funext hu] using this
    rw [hd.fderiv, show (fun j => ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ Plane)
      (EuclideanSpace.single j 1)) = fun j => ((1 / 4 : ℝ) • LinearMap.id : Plane →ₗ[ℝ] Plane)
        (EuclideanSpace.single j 1) from rfl, Manifold.Orientation.basisFun_det_apply_single,
      LinearMap.det_smul]
    simp
  · exact
      { toFun := fun x => ⟨torusPoint (((1 - (x.1 : ℝ)) * ρ + x.1 * (1 / 2)) • circlePlane x.2),
          torusPoint_ne (box_circle _ (by
            rcases eq_or_lt_of_le x.1.2.1 with h | h
            · rw [← h]; linarith [hρ.1]
            · nlinarith [x.1.2.2, hρ.1]) (by nlinarith [x.1.2.1, x.1.2.2, hρ.2]))⟩
        continuous_toFun := (continuous_torusPoint.comp ((by fun_prop : Continuous fun
          x : I × Circle =>
          (1 - (x.1 : ℝ)) * ρ + x.1 * (1 / 2)).smul
            (continuous_circlePlane.comp continuous_snd))).subtype_mk _
        map_zero_left := fun z => Subtype.ext (by simp)
        map_one_left := fun z => Subtype.ext (by simp [halfCircle]) }

/-- In coordinates about the puncture that preserve the orientation, `J` is the power of the
loop round the puncture by the determinant of the winding numbers of a marking, a unit. -/
theorem exists_disc_centre_eq_zpow
    {μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1}
    {m : FundamentalGroup.Concat (FlatTorus 2) baseOff.1 ≃*
      PresentedGroup {FreeGroup.mk (surfaceWord 1)}} (hl : LiesOver μ m) (p q r s : ℤ)
    (ha : coord (m.symm (PresentedGroup.of (0, 0))) =
      (Multiplicative.ofAdd p, Multiplicative.ofAdd q))
    (hb : coord (m.symm (PresentedGroup.of (0, 1))) =
      (Multiplicative.ofAdd r, Multiplicative.ofAdd s)) :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → FlatTorus 2)
      (c : C(Circle, ({puncture}ᶜ : Set (FlatTorus 2))))
      (δ : Path (c 1) baseOff), Topology.IsOpenEmbedding D ∧ D 0 = puncture ∧
      (Manifold.Orientation.euclidean 2).PreservesAt flatTorusClosedOriented.orientation D 0 ∧
      (∀ z, (c z : FlatTorus 2) = D (circlePlane z)) ∧
      SurfaceGroupExtension.centre 1 =
        μ (QuotientGroup.mk (loopClass c δ)) ^ (p * s - q * r) ∧
      (p * s - q * r = 1 ∨ p * s - q * r = -1) := by
  have : T2Space (FlatTorus 2) := inferInstance
  have : PathConnectedSpace ({puncture}ᶜ : Set (FlatTorus 2)) :=
    (flatTorusClosedOriented.isOfType.compl_of_closed (Set.finite_singleton _)).pathConnectedSpace
  obtain ⟨D, c, hD, h0, ho, hc, hom⟩ := exists_disc
  let δ : Path (c 1) baseOff := PathConnectedSpace.somePath _ _
  have hK : loopClass c δ ∈ punctureKernel puncture baseOff :=
    punctureKernel_eq_normalClosure hD h0 c hc δ ▸ Subgroup.subset_normalClosure rfl
  set A := FundamentalGroup.Concat.mk loopA with hA
  set B := FundamentalGroup.Concat.mk loopB with hB
  set w := μ (QuotientGroup.mk (loopClass c δ))
  set α := μ (QuotientGroup.mk A)
  set β := μ (QuotientGroup.mk B)
  have hw : w = α⁻¹ * (β⁻¹ * (α * β)) := by
    simp only [w, mk_loopClass_eq_of_homotopic δ ((Path.refl baseOff).cast halfCircle_one rfl) hK
      hom, loopClass_halfCircle, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv]
    rfl
  have hwc : w ∈ Subgroup.center (SurfaceGroupExtension 1) := Subgroup.mem_center_iff.2 fun x => by
    obtain ⟨z, rfl⟩ := μ.surjective x
    induction z using QuotientGroup.induction_on with
    | _ y => rw [← map_mul, ← map_mul, commute_mk_of_mem_punctureKernel hK y]
  have hwl : ∀ x, w * x = x * w := fun x => (Subgroup.mem_center_iff.1 hwc x).symm
  have hzc : ∀ i : ℤ, ∀ x, w ^ i * x = x * w ^ i := fun i x =>
    (Subgroup.mem_center_iff.1 (zpow_mem hwc i) x).symm
  have hαβ : α * β = w * (β * α) := by rw [hwl, hw]; group
  have conj1 : ∀ i : ℤ, β * α ^ i * β⁻¹ = w ^ (-i) * α ^ i := fun i => by
    rw [← conj_zpow, show β * α * β⁻¹ = w⁻¹ * α by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hαβ, mul_inv_cancel_right]]
    rw [(Commute.inv_left (hwl α)).mul_zpow, inv_zpow, zpow_neg]
  have conj2 : ∀ i j : ℤ, β ^ j * α ^ i = w ^ (-(i * j)) * (α ^ i * β ^ j) := fun i j => by
    have h : (α ^ i)⁻¹ * β * α ^ i = w ^ (-i) * β := by
      rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc (α ^ i), ← hzc, ← conj1,
        inv_mul_cancel_right]
    have := congrArg (fun x => x ^ j) h
    rw [show ((α ^ i)⁻¹ * β * α ^ i) ^ j = (α ^ i)⁻¹ * β ^ j * α ^ i by
      simpa using conj_zpow (a := (α ^ i)⁻¹) (b := β) (i := j),
      (show Commute (w ^ (-i)) β from hzc _ β).mul_zpow, ← zpow_mul, neg_mul] at this
    rw [← mul_assoc, hzc, mul_assoc, ← this]
    group
  have hA' : winding m α = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) := by
    refine (congrArg (fun x => coord (m.symm x)) (hl A)).trans ?_
    exact (congrArg coord (m.symm_apply_apply _)).trans coord_loopA
  have hB' : winding m β = (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) := by
    refine (congrArg (fun x => coord (m.symm x)) (hl B)).trans ?_
    exact (congrArg coord (m.symm_apply_apply _)).trans coord_loopB
  have lift : ∀ x a b, winding m x = (Multiplicative.ofAdd a, Multiplicative.ofAdd b) →
      ∃ i : ℤ, x = SurfaceGroupExtension.centre 1 ^ i * (α ^ a * β ^ b) := by
    intro x a b hx
    have hk : x * (α ^ a * β ^ b)⁻¹ ∈ Subgroup.zpowers (SurfaceGroupExtension.centre 1) := by
      refine ker_toSurfaceGroup_le_zpowers 1 (MonoidHom.mem_ker.2 ?_)
      rw [map_mul, map_inv, mul_inv_eq_one]
      apply m.symm.injective
      apply coord_injective
      change winding m x = winding m (α ^ a * β ^ b)
      rw [hx, map_mul, map_zpow, map_zpow, hA', hB']
      ext <;> simp
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hk
    exact ⟨i, by rw [hi, inv_mul_cancel_right]⟩
  obtain ⟨i, hi⟩ := lift (PresentedGroup.of (some (0, 0))) p q
    ((congrArg (fun x => coord (m.symm x)) (PresentedGroup.toGroup.of _)).trans ha)
  obtain ⟨j, hj⟩ := lift (PresentedGroup.of (some (0, 1))) r s
    ((congrArg (fun x => coord (m.symm x)) (PresentedGroup.toGroup.of _)).trans hb)
  set J := SurfaceGroupExtension.centre 1
  have hJ : J = w ^ (p * s - q * r) := by
    set a₁ : SurfaceGroupExtension 1 := PresentedGroup.of (some (0, 0))
    set b₁ : SurfaceGroupExtension 1 := PresentedGroup.of (some (0, 1))
    have hrel : J = a₁ * b₁ * a₁⁻¹ * b₁⁻¹ := by
      rw [show J = _ from (freeToExtension_word 1).symm,
        show surfaceWord 1 = [((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false)]
          from rfl, freeToExtension, FreeGroup.lift_mk]
      simp [mul_assoc, a₁, b₁]
    have hJc : ∀ (i : ℤ) x, J ^ i * x = x * J ^ i := fun i x =>
      (Subgroup.mem_center_iff.1 (zpow_mem (centre_mem_center 1) i) x).symm
    have hswap : ∀ a b c e : ℤ, α ^ a * β ^ b * (α ^ c * β ^ e) =
        w ^ (-(c * b)) * (α ^ (a + c) * β ^ (b + e)) := fun a b c e => by
      rw [mul_assoc, ← mul_assoc (β ^ b), conj2, zpow_add, zpow_add]
      simp only [← mul_assoc, ← hzc]
    have hpull : ∀ (a b : ℤ) x y,
        J ^ a * x * (J ^ b * y) = J ^ (a + b) * (x * y) := fun a b x y => by
      rw [zpow_add, mul_assoc, ← mul_assoc x, ← hJc b x, mul_assoc, mul_assoc]
    calc J = (a₁ * b₁) * (b₁ * a₁)⁻¹ := by rw [hrel]; group
      _ = (α ^ p * β ^ q * (α ^ r * β ^ s)) * (α ^ r * β ^ s * (α ^ p * β ^ q))⁻¹ := by
        rw [hi, hj, hpull, hpull, add_comm j i, mul_inv_rev (J ^ (i + j))]
        rw [← mul_assoc, mul_assoc (J ^ (i + j)), hJc, mul_inv_cancel_right]
      _ = w ^ (p * s - q * r) := by
        rw [hswap, hswap, add_comm r p, add_comm s q, mul_inv_rev, ← mul_assoc, mul_assoc (w ^ _),
          mul_inv_cancel, mul_one, ← zpow_neg, neg_neg, ← zpow_add]
        ring_nf
  obtain ⟨e, he⟩ : ∃ e : ℤ, J ^ e = w := by
    refine Subgroup.mem_zpowers_iff.1 (ker_toSurfaceGroup_le_zpowers 1 (MonoidHom.mem_ker.2 ?_))
    refine (hl _).trans ?_
    rw [mem_punctureKernel.1 hK]
    exact map_one m
  have hdet : (p * s - q * r) * e = 1 := by
    refine centre_one_zpow_injective ?_
    change J ^ ((p * s - q * r) * e) = J ^ (1 : ℤ)
    rw [mul_comm, zpow_mul, he, zpow_one, ← hJ]
  exact ⟨D, c, δ, hD, h0, ho, hc, hJ, Int.eq_one_or_neg_one_of_mul_eq_one hdet⟩

/-- Some marking of the extension sends `a` to `a₁` and `b` to `b₁`. -/
theorem exists_apply_loops :
    ∃ μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1,
      μ (QuotientGroup.mk (FundamentalGroup.Concat.mk loopA)) = PresentedGroup.of (some (0, 0)) ∧
        μ (QuotientGroup.mk (FundamentalGroup.Concat.mk loopB)) =
          PresentedGroup.of (some (0, 1)) := by
  have : PathConnectedSpace ({puncture}ᶜ : Set (FlatTorus 2)) :=
    (flatTorusClosedOriented.isOfType.compl_of_closed (Set.finite_singleton _)).pathConnectedSpace
  obtain ⟨μ, m, hl⟩ := exists_liesOver one_pos flatTorusClosedOriented.isOfType puncture baseOff
  set α := μ (QuotientGroup.mk (FundamentalGroup.Concat.mk loopA))
  set β := μ (QuotientGroup.mk (FundamentalGroup.Concat.mk loopB))
  have hA : winding m α = (Multiplicative.ofAdd 1, 1) := by
    refine (congrArg (fun x => coord (m.symm x)) (hl _)).trans ?_
    exact (congrArg coord (m.symm_apply_apply _)).trans coord_loopA
  have hB : winding m β = (1, Multiplicative.ofAdd 1) := by
    refine (congrArg (fun x => coord (m.symm x)) (hl _)).trans ?_
    exact (congrArg coord (m.symm_apply_apply _)).trans coord_loopB
  set J := SurfaceGroupExtension.centre 1
  set a : SurfaceGroupExtension 1 := PresentedGroup.of (some (0, 0))
  set b : SurfaceGroupExtension 1 := PresentedGroup.of (some (0, 1))
  have hJ : J = a * b * a⁻¹ * b⁻¹ := by
    rw [show J = _ from (freeToExtension_word 1).symm,
      show surfaceWord 1 = [((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false)]
        from rfl, freeToExtension, FreeGroup.lift_mk]
    simp [mul_assoc, a, b]
  have hker : ∀ x, winding m x = 1 → ∃ i : ℤ, J ^ i = x := fun x hx =>
    Subgroup.mem_zpowers_iff.1 (ker_toSurfaceGroup_le_zpowers 1 (MonoidHom.mem_ker.2
      (m.symm.injective (coord_injective (hx.trans (map_one ((coord.comp m.symm.toMonoidHom))).symm)))))
  have hJc : ∀ (i : ℤ) x, J ^ i * x = x * J ^ i := fun i x =>
    (Subgroup.mem_center_iff.1 (zpow_mem (centre_mem_center 1) i) x).symm
  set w := α * β * α⁻¹ * β⁻¹
  obtain ⟨e, he⟩ : ∃ e : ℤ, J ^ e = w := hker w (by
    simp only [w, map_mul, map_inv]
    rw [mul_comm (winding m α), mul_inv_cancel_right, mul_inv_cancel])
  have hrel : ∀ r ∈ surfaceExtensionRels 1, FreeGroup.lift
      (fun o : Option (Fin 1 × Fin 2) => o.elim w fun x => if x.2 = 0 then α else β) r = 1 := by
    rintro r (rfl | ⟨⟨i, j⟩, rfl⟩)
    · rw [map_mul, map_inv, show surfaceWord 1 = [((0, 0), true), ((0, 1), true), ((0, 0), false),
        ((0, 1), false)] from rfl, FreeGroup.map.mk, FreeGroup.lift_mk, FreeGroup.lift_apply_of,
        mul_inv_eq_one]
      simp [w, mul_assoc]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      change w * _ = _ * w
      rw [← he]
      exact hJc e _
  let Φ := PresentedGroup.toGroup hrel
  have hΦa : Φ a = α := PresentedGroup.toGroup.of hrel
  have hΦb : Φ b = β := PresentedGroup.toGroup.of hrel
  have hΦJ : Φ J = w := PresentedGroup.toGroup.of hrel
  have hkill : SurfaceGroupExtension.toSurfaceGroup 1 J = 1 := PresentedGroup.toGroup.of _
  obtain ⟨m₀, ha₀, hb₀⟩ := FlatTorusShear.exists_marking_coord
  let θ : SurfaceGroupExtension 1 →* Multiplicative ℤ × Multiplicative ℤ :=
    FlatTorusShear.coord.comp
      (m₀.symm.toMonoidHom.comp (SurfaceGroupExtension.toSurfaceGroup 1))
  have hθ : (winding m).comp Φ = θ := by
    refine PresentedGroup.ext fun o => ?_
    rcases o with - | ⟨i, j⟩
    · change winding m (Φ J) = θ J
      rw [hΦJ]
      simp only [w, map_mul, map_inv]
      rw [mul_comm (winding m α), mul_inv_cancel_right, mul_inv_cancel]
      simp only [θ, MonoidHom.comp_apply, hkill, map_one]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      fin_cases j
      · exact (congrArg (winding m) hΦa).trans
          (hA.trans (by simp [θ, ha₀, SurfaceGroupExtension.toSurfaceGroup]))
      · exact (congrArg (winding m) hΦb).trans
          (hB.trans (by simp [θ, hb₀, SurfaceGroupExtension.toSurfaceGroup]))
  have hkerθ : ∀ x, θ x = 1 → ∃ i : ℤ, J ^ i = x := fun x hx =>
    Subgroup.mem_zpowers_iff.1 (ker_toSurfaceGroup_le_zpowers 1 (MonoidHom.mem_ker.2
      (m₀.symm.injective (FlatTorusShear.coord_injective
        (hx.trans (map_one (FlatTorusShear.coord.comp m₀.symm.toMonoidHom)).symm)))))
  have hlift : ∀ x, ∃ (i : ℤ) (y : SurfaceGroupExtension 1), x = J ^ i * Φ y := fun x => by
    let y := a ^ (winding m x).1.toAdd * b ^ (winding m x).2.toAdd
    obtain ⟨i, hi⟩ := hker (x * (Φ y)⁻¹) (by
      rw [map_mul, map_inv, mul_inv_eq_one]
      simp only [y, map_mul, map_zpow, hΦa, hΦb, hA, hB]
      ext <;> simp)
    exact ⟨i, y, by rw [hi, inv_mul_cancel_right]⟩
  obtain ⟨y, hy⟩ : ∃ y, Φ y = J := by
    obtain ⟨i, A, hA'⟩ := hlift a
    obtain ⟨j, B, hB'⟩ := hlift b
    refine ⟨A * B * A⁻¹ * B⁻¹, ?_⟩
    have h₁ : ∀ (n : ℤ) X Z, J ^ n * X * Z * (J ^ n * X)⁻¹ = X * Z * X⁻¹ := fun n X Z => by
      rw [show J ^ n * X * Z = X * Z * J ^ n by rw [mul_assoc, hJc], mul_inv_rev, ← zpow_neg,
        ← hJc (-n) X⁻¹]
      group
    have h₂ : ∀ (n : ℤ) X Z, X * (J ^ n * Z) * X⁻¹ * (J ^ n * Z)⁻¹ = X * Z * X⁻¹ * Z⁻¹ :=
      fun n X Z => by
        rw [show X * (J ^ n * Z) * X⁻¹ = X * Z * X⁻¹ * J ^ n by
          rw [← mul_assoc X, ← hJc n X, ← hJc n (X * Z * X⁻¹)]; simp only [mul_assoc],
          mul_inv_rev, ← zpow_neg, ← hJc (-n) Z⁻¹]
        group
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hJ, hA', hB', h₁, h₂]
  have hbij : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_one Φ).2 fun x hx => ?_, fun x => ?_⟩
    · obtain ⟨i, rfl⟩ := hkerθ x (by rw [← hθ, MonoidHom.comp_apply, hx, map_one])
      obtain ⟨f, rfl⟩ := hkerθ y (by
        rw [← hθ, MonoidHom.comp_apply, hy]
        exact (congrArg (coord.comp m.symm.toMonoidHom) hkill).trans (map_one _))
      rw [map_zpow, hΦJ, ← he, ← zpow_mul] at hx hy
      have hef : e * f = 1 := centre_one_zpow_injective (hy.trans (zpow_one _).symm)
      have hei : e * i = 0 := centre_one_zpow_injective (hx.trans (zpow_zero _).symm)
      rcases mul_eq_zero.1 hei with h | h
      · simp [h] at hef
      · rw [h, zpow_zero]
    · obtain ⟨i, z, rfl⟩ := hlift x
      exact ⟨y ^ i * z, by rw [map_mul, map_zpow, hy]⟩
  refine ⟨μ.trans (MulEquiv.ofBijective Φ hbij).symm, ?_, ?_⟩
  · exact (MulEquiv.ofBijective Φ hbij).symm_apply_eq.2 hΦa.symm
  · exact (MulEquiv.ofBijective Φ hbij).symm_apply_eq.2 hΦb.symm

/-- A marking that sends `a` to `a₁` and `b` to `b₁` sends the circle of some disc about the
puncture that preserves the orientation to `J`. -/
theorem exists_disc_apply_eq_centre
    {μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1}
    (ha : μ (QuotientGroup.mk (FundamentalGroup.Concat.mk loopA)) = PresentedGroup.of (some (0, 0)))
    (hb : μ (QuotientGroup.mk (FundamentalGroup.Concat.mk loopB)) =
      PresentedGroup.of (some (0, 1))) :
    ∃ (D : Plane → FlatTorus 2) (c : C(Circle, ({puncture}ᶜ : Set (FlatTorus 2))))
      (δ : Path (c 1) baseOff), Topology.IsOpenEmbedding D ∧ D 0 = puncture ∧
      (Manifold.Orientation.euclidean 2).PreservesAt flatTorusClosedOriented.orientation D 0 ∧
      (∀ z, (c z : FlatTorus 2) = D (circlePlane z)) ∧
      μ (QuotientGroup.mk (loopClass c δ)) = SurfaceGroupExtension.centre 1 := by
  have : PathConnectedSpace ({puncture}ᶜ : Set (FlatTorus 2)) :=
    (flatTorusClosedOriented.isOfType.compl_of_closed (Set.finite_singleton _)).pathConnectedSpace
  have : T2Space (FlatTorus 2) := inferInstance
  obtain ⟨D, c, hD, h0, ho, hc, hom⟩ := exists_disc
  let δ : Path (c 1) baseOff := PathConnectedSpace.somePath _ _
  have hK : loopClass c δ ∈ punctureKernel puncture baseOff :=
    punctureKernel_eq_normalClosure hD h0 c hc δ ▸ Subgroup.subset_normalClosure rfl
  refine ⟨D, c, δ, hD, h0, ho, hc, ?_⟩
  rw [mk_loopClass_eq_of_homotopic δ ((Path.refl baseOff).cast halfCircle_one rfl) hK hom,
    loopClass_halfCircle]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, ha, hb]
  set a : SurfaceGroupExtension 1 := PresentedGroup.of (some (0, 0))
  set b : SurfaceGroupExtension 1 := PresentedGroup.of (some (0, 1))
  have hJ : SurfaceGroupExtension.centre 1 * (b * a) = a * b := by
    rw [show SurfaceGroupExtension.centre 1 = _ from (freeToExtension_word 1).symm,
      show surfaceWord 1 = [((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false)]
        from rfl, freeToExtension, FreeGroup.lift_mk]
    simp [mul_assoc, a, b]
  rw [← hJ, ← (Subgroup.mem_center_iff.1 (centre_mem_center 1)) (b * a)]
  group

end Surface.PuncturedFlatTorus

end
