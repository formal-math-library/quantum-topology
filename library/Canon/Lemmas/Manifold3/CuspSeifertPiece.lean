/-
A torus between a hyperbolic piece and a Seifert fibred piece.
-/
import Canon.Lemmas.ConfigurationSpace.PuncturedPlaneFree
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Hyperbolic.CentraliserSquares
import Canon.Lemmas.Manifold3.HorotorusDouble
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Lemmas.TopManifold.ProdCircle
import Canon.Lemmas.Topology.DiscBoundary
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A cusp glued to a Seifert fibred piece

A closed end `E : (S¹ × S¹) × [1, ∞) → Y` is glued to the product of the circle and the plane
without the points `0`, `1`, `2`, along a collar of the torus around the puncture `2`. The level
`E (S¹ × S¹ × {2})` becomes a torus `T` with a copy of the complement of the levels from two on
of `Y` on one side and with a piece that is Seifert fibred on the other. If `T` is π₁-injective in `Y`, the
circle factor is nontrivial in the fundamental group of the part of the glued space off its
boundary and commutes with two loops whose squares do not commute, so that part carries no
complete hyperbolic structure at all.

## Main statements

* `Manifold3.CuspSeifertPiece.isEmpty_completeStructure_interior`: no complete hyperbolic
  structure off the boundary.
* `Manifold3.CuspSeifertPiece.nonempty_seifertFibration_component`: the Seifert fibred side.
* `Manifold3.exists_torus_hyperbolic_seifert`: a cusped manifold of finite volume with two
  cusps gives a torus between a hyperbolic and a Seifert fibred piece in a space that is neither.
-/

open Set Topology Function Metric PuncturedPlane

noncomputable section

namespace Manifold3.CuspSeifertPiece

/-- The Seifert piece: the product of the plane without `0`, `1` and `2` and the circle. -/
abbrev Piece : Type := Points 3 × Circle

/-- The radius of the circle around the puncture `2` at height `t`. -/
def radius (t : ℝ) : ℝ := Real.exp t / (4 * (1 + Real.exp t))

/-- The radius is positive. -/
theorem radius_pos (t : ℝ) : 0 < radius t := by unfold radius; positivity

/-- The radius is less than a quarter. -/
theorem radius_lt (t : ℝ) : radius t < 1 / 4 := by
  unfold radius
  have := Real.exp_pos t
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The radius at height zero is an eighth. -/
theorem radius_zero : radius 0 = 1 / 8 := by
  unfold radius
  rw [Real.exp_zero]
  norm_num

/-- The height at a radius. -/
def height (r : ℝ) : ℝ := Real.log (4 * r / (1 - 4 * r))

/-- The height is a left inverse of the radius. -/
theorem height_radius (t : ℝ) : height (radius t) = t := by
  unfold height radius
  have := Real.exp_pos t
  have h : 4 * (Real.exp t / (4 * (1 + Real.exp t))) /
      (1 - 4 * (Real.exp t / (4 * (1 + Real.exp t)))) = Real.exp t := by
    field_simp
    ring
  rw [h, Real.log_exp]

/-- The radius is a left inverse of the height below a quarter. -/
theorem radius_height {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 4) : radius (height r) = r := by
  unfold height radius
  have h : 0 < 1 - 4 * r := by linarith
  rw [Real.exp_log (by positivity)]
  field_simp
  ring

/-- The radius increases with the height. -/
theorem radius_strictMono : StrictMono radius := by
  intro s t h
  unfold radius
  have hs := Real.exp_pos s
  have ht := Real.exp_pos t
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.exp_lt_exp.2 h]

/-- A point at distance less than one from `2` is not `0` or `1`. -/
theorem ne_natCast_of_norm_sub_lt {z : ℂ} (hz : ‖z - 2‖ < 1) : ∀ k : ℕ, k < 2 → z ≠ (k : ℂ) := by
  intro k hk h
  subst h
  interval_cases k <;> norm_num at hz

/-- A point of the punctured disc of radius one around `2` lies in the base. -/
theorem ne_natCast_of_norm_sub {z : ℂ} (h0 : z - 2 ≠ 0) (hz : ‖z - 2‖ < 1) :
    ∀ k : ℕ, k < 3 → z ≠ (k : ℂ) := by
  intro k hk h
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
  · exact ne_natCast_of_norm_sub_lt hz k h' h
  · exact h0 (by rw [h]; norm_num)

/-- A point of the base is not the puncture `2`. -/
theorem sub_two_ne_zero (z : Points 3) : z.1 - 2 ≠ 0 :=
  sub_ne_zero.2 fun h => z.2 2 (by norm_num) (by rw [h]; norm_num)

/-- The norm of a point of the collar. -/
theorem norm_radius_mul (a : Circle) (t : ℝ) : ‖(radius t : ℂ) * a‖ = radius t := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (radius_pos t).le]

/-- The collar of the torus around the puncture `2`. -/
def seam (p : (Circle × Circle) × ℝ) : Piece :=
  (⟨2 + (radius p.2 : ℂ) * p.1.1, ne_natCast_of_norm_sub
    (by rw [add_sub_cancel_left, ← norm_ne_zero_iff, norm_radius_mul]; exact (radius_pos _).ne')
    (by rw [add_sub_cancel_left, norm_radius_mul]; linarith [radius_lt p.2])⟩, p.1.2)

/-- The direction from the puncture `2`. -/
def direction (z : Points 3) : Circle :=
  ⟨(z.1 - 2) / ‖z.1 - 2‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (sub_two_ne_zero z))])⟩

/-- The direction is continuous. -/
theorem continuous_direction : Continuous direction := by
  refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun z => ?_) _
  · fun_prop
  · fun_prop
  · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_two_ne_zero z))

/-- The distance of a collar point from the puncture `2`. -/
theorem norm_seam_sub (p : (Circle × Circle) × ℝ) : ‖(seam p).1.1 - 2‖ = radius p.2 := by
  change ‖2 + (radius p.2 : ℂ) * p.1.1 - 2‖ = _
  rw [add_sub_cancel_left, norm_radius_mul]

/-- The direction of a collar point. -/
theorem direction_seam (p : (Circle × Circle) × ℝ) : direction (seam p).1 = p.1.1 := by
  apply Subtype.ext
  change (2 + (radius p.2 : ℂ) * p.1.1 - 2) / ‖(seam p).1.1 - 2‖ = (p.1.1 : ℂ)
  rw [norm_seam_sub, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (radius_pos _).ne')]

/-- The collar is an open embedding. -/
theorem isOpenEmbedding_seam : IsOpenEmbedding seam := by
  let O : Set Piece := {w | ‖w.1.1 - 2‖ < 1 / 4}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  let e : (Circle × Circle) × ℝ ≃ₜ O :=
    { toFun := fun p => ⟨seam p, (norm_seam_sub p).trans_lt (radius_lt _)⟩
      invFun := fun w => ((direction w.1.1, w.1.2), height ‖w.1.1.1 - 2‖)
      left_inv := fun p => by simp only [direction_seam, norm_seam_sub, height_radius]; rfl
      right_inv := fun w => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        change 2 + (radius (height ‖w.1.1.1 - 2‖) : ℂ) * ((w.1.1.1 - 2) / ‖w.1.1.1 - 2‖) = w.1.1.1
        rw [radius_height (norm_pos_iff.2 (sub_two_ne_zero _)) w.2, mul_div_cancel₀ _
          (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_two_ne_zero _)))]
        ring
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
        · unfold radius
          fun_prop (disch := intro x; positivity)
        · fun_prop
      continuous_invFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (continuous_direction.comp (by fun_prop)).prodMk (by fun_prop)
        · refine Continuous.log (Continuous.div (by fun_prop) (by fun_prop) fun w => ?_) fun w => ?_
          · have hw : ‖w.1.1.1 - 2‖ < 1 / 4 := w.2
            linarith
          · have hw : ‖w.1.1.1 - 2‖ < 1 / 4 := w.2
            have h0 := norm_pos_iff.2 (sub_two_ne_zero w.1.1)
            have h1 : 0 < 1 - 4 * ‖w.1.1.1 - 2‖ := by linarith
            positivity }
  exact hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- The base of the Seifert piece is connected. -/
theorem connectedSpace_piece : ConnectedSpace Piece := by
  have h : IsPathConnected {z : ℂ | ∀ k : ℕ, k < 3 → z ≠ (k : ℂ)} := by
    have h1 : {z : ℂ | ∀ k : ℕ, k < 3 → z ≠ (k : ℂ)} = (((fun k : ℕ => (k : ℂ)) '' Iio 3))ᶜ := by
      ext z
      simp only [mem_ofPred_eq, mem_compl_iff, mem_image, mem_Iio, not_exists, not_and]
      exact forall₂_congr fun k _ => ne_comm
    rw [h1]
    refine ((finite_Iio 3).image _).countable.isPathConnected_compl_of_one_lt_rank ?_
    rw [Complex.rank_real_complex]
    norm_num
  have : ConnectedSpace (Points 3) := isConnected_iff_connectedSpace.1 h.isConnected
  infer_instance

/-- The inclusion of the piece into the open solid torus. -/
theorem isOpenEmbedding_piece :
    IsOpenEmbedding fun w : Piece => ((w.1.1, w.2) : ℂ × Circle) := by
  have h : IsOpen {z : ℂ | ∀ k : ℕ, k < 3 → z ≠ (k : ℂ)} := by
    have h1 : {z : ℂ | ∀ k : ℕ, k < 3 → z ≠ (k : ℂ)} = ⋂ k ∈ Finset.range 3, {(k : ℂ)}ᶜ := by
      ext z
      simp
    rw [h1]
    exact isOpen_biInter_finset fun k _ => isClosed_singleton.isOpen_compl
  exact h.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id

/-- The Seifert piece has no boundary. -/
theorem boundary_piece : TopManifold.boundary 3 Piece = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw => ?_
  have h := (TopManifold.mem_boundary_iff_of_isOpenEmbedding isOpenEmbedding_piece w).2 hw
  rw [StandardTorus.boundary_eq_empty] at h
  exact h

/-- The plane has disc neighbourhoods. -/
theorem hasDiscNhds_complex : HasDiscNhds ℂ := fun x =>
  ⟨fun z => (z : ℂ) + x, (Homeomorph.addRight x).isEmbedding.comp IsEmbedding.subtypeVal,
    Filter.mem_of_superset (closedBall_mem_nhds x one_pos) fun y hy =>
      ⟨⟨y - x, by rwa [mem_closedBall_zero_iff, ← dist_eq_norm]⟩, sub_add_cancel y x⟩⟩

/-- An embedding carries the component of a point in a subset onto the component of its image in
the image. -/
theorem image_connectedComponentIn_of_isEmbedding {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : A → B} (hf : IsEmbedding f) {s : Set A} {x : A} (hx : x ∈ s) :
    f '' connectedComponentIn s x = connectedComponentIn (f '' s) (f x) := by
  refine Subset.antisymm ((isPreconnected_connectedComponentIn.image f
    hf.continuous.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, rfl⟩ (image_mono (connectedComponentIn_subset s x))) ?_
  have h1 : connectedComponentIn (f '' s) (f x) ⊆ range f :=
    (connectedComponentIn_subset _ _).trans (image_subset_range f s)
  have h2 : f '' (f ⁻¹' connectedComponentIn (f '' s) (f x)) =
      connectedComponentIn (f '' s) (f x) := image_preimage_eq_of_subset h1
  rw [← h2]
  refine image_mono (IsPreconnected.subset_connectedComponentIn ?_
    (mem_connectedComponentIn ⟨x, hx, rfl⟩) fun a ha => ?_)
  · rw [← hf.isInducing.isPreconnected_image, h2]
    exact isPreconnected_connectedComponentIn
  · obtain ⟨b, hb, hba⟩ := connectedComponentIn_subset _ _ ha
    rwa [← hf.injective hba]

/-- The Seifert piece is a 3-manifold. -/
theorem isTopologicalManifold_piece : TopManifold.IsTopologicalManifold 3 Piece := by
  have hC : TopManifold.IsTopologicalManifold 3 (ℂ × Circle) :=
    TopManifold.isTopologicalManifold_prod_circle fun _ =>
      ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩
  exact hC.of_isOpenEmbedding isOpenEmbedding_piece

section Glue

open ClosedEnd

variable {Y : Type*} [TopologicalSpace Y] (E : (Circle × Circle) × Ici (1 : ℝ) → Y)

/-- The space glued from `Y` and the Seifert piece. -/
abbrev Glued : Type _ := GluedSpace (collar E) seam

/-- The torus at the middle of the collar. -/
def torus : Set (Glued E) := GluedSpace.inl (collar E) seam '' (E '' {q | (q.2 : ℝ) = 2})

/-- The side of the torus in `Y`. -/
def leftSide : Set (Glued E) := GluedSpace.inl (collar E) seam '' (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ

/-- The Seifert fibred side of the torus. -/
def rightSide : Set (Glued E) := GluedSpace.inr (collar E) seam '' {w | 1 / 8 < ‖w.1.1 - 2‖}

variable {E}

omit [TopologicalSpace Y] in
/-- The torus is the middle of the collar, seen from the Seifert piece. -/
theorem torus_eq : torus E =
    GluedSpace.inr (collar E) seam '' (seam '' {p | p.2 = 0}) := by
  rw [torus, ← range_collar_zero]
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨seam (a, 0), ⟨(a, 0), rfl, rfl⟩, (GluedSpace.inl_seam (a, 0)).symm⟩
  · rintro ⟨_, ⟨⟨a, t⟩, (ht : t = 0), rfl⟩, rfl⟩
    subst ht
    exact ⟨_, ⟨a, rfl⟩, GluedSpace.inl_seam (a, 0)⟩

omit [TopologicalSpace Y] in
/-- The two sides are disjoint. -/
theorem disjoint_sides (hE : Injective E) : Disjoint (leftSide E) (rightSide E) := by
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨w, hw, h⟩
  obtain ⟨⟨a, t⟩, rfl, rfl⟩ := (GluedSpace.inl_eq_inr_iff (collar_injective hE)
    isOpenEmbedding_seam.injective).1 h.symm
  rw [mem_compl_iff, collar_mem_image_le_iff hE] at hy
  rw [mem_ofPred_eq, norm_seam_sub, ← radius_zero, radius_strictMono.lt_iff_lt] at hw
  exact hy hw.le

/-- A point of the piece at most an eighth away from the puncture is in the collar. -/
theorem mem_range_seam {w : Piece} (h : ‖w.1.1 - 2‖ ≤ 1 / 8) :
    ∃ p : (Circle × Circle) × ℝ, seam p = w ∧ p.2 ≤ 0 := by
  have h0 := norm_pos_iff.2 (sub_two_ne_zero w.1)
  refine ⟨((direction w.1, w.2), height ‖w.1.1 - 2‖), Prod.ext (Subtype.ext ?_) rfl, ?_⟩
  · change 2 + (radius (height ‖w.1.1 - 2‖) : ℂ) * ((w.1.1 - 2) / ‖w.1.1 - 2‖) = w.1.1
    rw [radius_height h0 (by linarith), mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.2 h0.ne')]
    ring
  · rw [← radius_strictMono.le_iff_le, radius_height h0 (by linarith), radius_zero]
    exact h

omit [TopologicalSpace Y] in
/-- The complement of the torus is the union of the two sides. -/
theorem compl_torus (hE : Injective E) : (torus E)ᶜ = leftSide E ∪ rightSide E := by
  have hc := collar_injective hE
  ext x
  constructor
  · intro hx
    rcases GluedSpace.exists_inl_or_inr x with ⟨y, rfl⟩ | ⟨w, rfl⟩
    · by_cases hy : y ∈ E '' {q | 2 ≤ (q.2 : ℝ)}
      · obtain ⟨⟨a, t⟩, rfl⟩ := image_le_subset_range_collar E hy
        have ht : 0 < t := lt_of_le_of_ne ((collar_mem_image_le_iff hE).1 hy)
          fun h0 => hx ⟨_, (collar_mem_image_eq_iff hE).2 h0.symm, rfl⟩
        refine Or.inr ⟨seam (a, t), ?_, (GluedSpace.inl_seam (a, t)).symm⟩
        rw [mem_ofPred_eq, norm_seam_sub, ← radius_zero]
        exact radius_strictMono ht
      · exact Or.inl ⟨y, hy, rfl⟩
    · rcases lt_or_ge (1 / 8) ‖w.1.1 - 2‖ with hw | hw
      · exact Or.inr ⟨w, hw, rfl⟩
      · obtain ⟨⟨a, t⟩, rfl, ht⟩ := mem_range_seam hw
        refine Or.inl ⟨collar E (a, t), ?_, GluedSpace.inl_seam (a, t)⟩
        rw [mem_compl_iff, collar_mem_image_le_iff hE]
        intro h
        apply hx
        rw [torus_eq]
        exact ⟨_, ⟨(a, t), le_antisymm ht h, rfl⟩, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨w, hw, rfl⟩) hx
    · obtain ⟨y', hy', h⟩ := hx
      rw [GluedSpace.inl_injective hc isOpenEmbedding_seam.injective h] at hy'
      exact hy (image_eq_subset_image_le E hy')
    · rw [torus_eq] at hx
      obtain ⟨_, ⟨⟨a, t⟩, (ht : t = 0), rfl⟩, h⟩ := hx
      rw [mem_ofPred_eq, ← GluedSpace.inr_injective hc isOpenEmbedding_seam.injective h,
        norm_seam_sub, show ((a, t) : _ × ℝ).2 = 0 from ht, radius_zero] at hw
      exact lt_irrefl _ hw

variable (hE : IsClosedEmbedding E) (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)}))

include hE hopen

/-- The side in `Y` is open. -/
theorem isOpen_leftSide : IsOpen (leftSide E) :=
  (GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding (isOpenEmbedding_collar hE.isEmbedding hopen)
    isOpenEmbedding_seam).isOpenMap _ (hE.isClosedMap _ (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd))).isOpen_compl

/-- The Seifert fibred side is open. -/
theorem isOpen_rightSide : IsOpen (rightSide E) :=
  (GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding (isOpenEmbedding_collar hE.isEmbedding hopen)
    isOpenEmbedding_seam).isOpenMap _ (isOpen_lt continuous_const (by fun_prop))

/-- The glued space is Hausdorff. -/
theorem t2Space [T2Space Y] : T2Space (Glued E) := by
  have ha := isOpenEmbedding_collar hE.isEmbedding hopen
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha isOpenEmbedding_seam
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha isOpenEmbedding_seam
  have left : ∀ p p' : Y, GluedSpace.inl (collar E) seam p ≠ GluedSpace.inl (collar E) seam p' →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ GluedSpace.inl (collar E) seam p ∈ U ∧
        GluedSpace.inl (collar E) seam p' ∈ V ∧ Disjoint U V := by
    intro p p' h
    obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := t2_separation (fun h' => h (congrArg _ h') : p ≠ p')
    exact ⟨_, _, hinl.isOpenMap _ hU, hinl.isOpenMap _ hV, ⟨p, hpU, rfl⟩, ⟨p', hpV, rfl⟩,
      (disjoint_image_iff hinl.injective).2 hUV⟩
  have right : ∀ q q' : Piece,
      GluedSpace.inr (collar E) seam q ≠ GluedSpace.inr (collar E) seam q' →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ GluedSpace.inr (collar E) seam q ∈ U ∧
        GluedSpace.inr (collar E) seam q' ∈ V ∧ Disjoint U V := by
    intro q q' h
    obtain ⟨U, V, hU, hV, hqU, hqV, hUV⟩ := t2_separation (fun h' => h (congrArg _ h') : q ≠ q')
    exact ⟨_, _, hinr.isOpenMap _ hU, hinr.isOpenMap _ hV, ⟨q, hqU, rfl⟩, ⟨q', hqV, rfl⟩,
      (disjoint_image_iff hinr.injective).2 hUV⟩
  have mixed : ∀ (p : Y) (q : Piece),
      GluedSpace.inl (collar E) seam p ≠ GluedSpace.inr (collar E) seam q →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ GluedSpace.inl (collar E) seam p ∈ U ∧
        GluedSpace.inr (collar E) seam q ∈ V ∧ Disjoint U V := by
    intro p q hpq
    by_cases hp : p ∈ range (collar E)
    · obtain ⟨y, rfl⟩ := hp
      rw [GluedSpace.inl_seam y] at hpq ⊢
      exact right (seam y) q hpq
    rcases lt_or_ge (1 / 8) ‖q.1.1 - 2‖ with hq | hq
    · exact ⟨_, _, isOpen_leftSide hE hopen, isOpen_rightSide hE hopen,
        ⟨p, fun h => hp (image_le_subset_range_collar E h), rfl⟩, ⟨q, hq, rfl⟩,
        disjoint_sides hE.injective⟩
    · obtain ⟨y, rfl, -⟩ := mem_range_seam hq
      rw [← GluedSpace.inl_seam y] at hpq ⊢
      exact left p (collar E y) hpq
  refine ⟨fun x y hxy => ?_⟩
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩ <;>
    rcases GluedSpace.exists_inl_or_inr y with ⟨p', rfl⟩ | ⟨q', rfl⟩
  · exact left p p' hxy
  · exact mixed p q' hxy
  · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := mixed p' q hxy.symm
    exact ⟨V, U, hV, hU, hqV, hpU, hUV.symm⟩
  · exact right q q' hxy

/-- The glued space is a 3-manifold. -/
theorem isTopologicalManifold (hY : TopManifold.IsTopologicalManifold 3 Y) :
    TopManifold.IsTopologicalManifold 3 (Glued E) :=
  have := hY.t2Space
  have := t2Space hE hopen
  GluedSpace.isTopologicalManifold_of_isOpenEmbedding (isOpenEmbedding_collar hE.isEmbedding hopen)
    isOpenEmbedding_seam hY isTopologicalManifold_piece

/-- The boundary of the glued space is the boundary of `Y`. -/
theorem boundary_eq : TopManifold.boundary 3 (Glued E) =
    GluedSpace.inl (collar E) seam '' TopManifold.boundary 3 Y := by
  rw [GluedSpace.boundary_eq_of_isOpenEmbedding (isOpenEmbedding_collar hE.isEmbedding hopen)
    isOpenEmbedding_seam, boundary_piece, image_empty, union_empty]

/-- The glued space retracts onto `Y`, up to the levels above two: there is a continuous map to
`Y` that is the identity on the torus and sends the Seifert piece to the levels up to two, with
the direction and the fibre coordinate kept. -/
theorem exists_retraction : ∃ φ : Glued E → Y, Continuous φ ∧
    (∀ y ∈ E '' {q | (q.2 : ℝ) = 2}, φ (GluedSpace.inl (collar E) seam y) = y) ∧
    ∀ w : Piece, 1 / 8 ≤ ‖w.1.1 - 2‖ →
      φ (GluedSpace.inr (collar E) seam w) = collar E ((direction w.1, w.2), 0) := by
  classical
  have hc := isOpenEmbedding_collar hE.isEmbedding hopen
  have hCo : IsOpen (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ :=
    (hE.isClosedMap _ (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd))).isOpen_compl
  set ψ := hc.toOpenPartialHomeomorph (collar E) with hψ
  have hψinv : ∀ p, ψ.symm (collar E p) = p := fun p => hc.toOpenPartialHomeomorph_left_inv
  have hψc : ContinuousOn ψ.symm (range (collar E)) := by
    have h := ψ.continuousOn_symm
    rwa [hψ, IsOpenEmbedding.toOpenPartialHomeomorph_target] at h
  set ρ : Y → Y := fun y =>
    if y ∈ range (collar E) then collar E ((ψ.symm y).1, min (ψ.symm y).2 0) else y with hρ
  have hρc : ∀ a t, ρ (collar E (a, t)) = collar E (a, min t 0) := by
    intro a t
    rw [hρ]
    simp only [mem_range_self, if_true, hψinv]
  have hρid : ∀ y ∉ E '' {q | 2 ≤ (q.2 : ℝ)}, ρ y = y := by
    intro y hy
    by_cases hyr : y ∈ range (collar E)
    · obtain ⟨⟨a, t⟩, rfl⟩ := hyr
      have ht : t < 0 := not_le.1 fun h => hy ((collar_mem_image_le_iff hE.injective).2 h)
      rw [hρc, min_eq_left ht.le]
    · rw [hρ]
      simp only [hyr, if_false]
  have hρcont : Continuous ρ := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ E '' {q | 2 ≤ (q.2 : ℝ)}
    · have h1 : ContinuousOn (fun y => ((ψ.symm y).1, min (ψ.symm y).2 0)) (range (collar E)) :=
        (continuous_fst.comp_continuousOn hψc).prodMk
          ((continuous_id.min continuous_const).comp_continuousOn
            (continuous_snd.comp_continuousOn hψc))
      have h2 : ContinuousOn ρ (range (collar E)) :=
        (hc.continuous.comp_continuousOn h1).congr fun y hy => by
          rw [hρ]
          simp only [hy, if_true, comp_apply]
      exact h2.continuousAt (hc.isOpen_range.mem_nhds (image_le_subset_range_collar E hy))
    · exact continuousAt_id.congr
        (Filter.eventuallyEq_of_mem (hCo.mem_nhds hy) fun y' hy' => (hρid y' hy').symm)
  let g : Piece → Y := fun w =>
    collar E ((direction w.1, w.2), height (min ‖w.1.1 - 2‖ (1 / 8)))
  have hg : Continuous g := by
    refine hc.continuous.comp
      (((continuous_direction.comp continuous_fst).prodMk continuous_snd).prodMk ?_)
    refine Continuous.log (Continuous.div (by fun_prop) (by fun_prop) fun w => ?_) fun w => ?_
    all_goals
      have h1 := min_le_right ‖w.1.1 - 2‖ (1 / 8)
      have h0 : 0 < min ‖w.1.1 - 2‖ (1 / 8) :=
        lt_min (norm_pos_iff.2 (sub_two_ne_zero _)) (by norm_num)
    · linarith
    · have h2 : 0 < 1 - 4 * min ‖w.1.1 - 2‖ (1 / 8) := by linarith
      positivity
  have hseam : ∀ p, ρ (collar E p) = g (seam p) := by
    rintro ⟨a, t⟩
    change ρ (collar E (a, t)) = collar E ((direction (seam (a, t)).1, a.2),
      height (min ‖(seam (a, t)).1.1 - 2‖ (1 / 8)))
    rw [hρc, direction_seam, norm_seam_sub, ← radius_zero,
      ← radius_strictMono.monotone.map_min, height_radius]
  refine ⟨GluedSpace.desc ρ g hseam, GluedSpace.continuous_desc hseam hρcont hg, ?_, ?_⟩
  · intro y hy
    rw [← range_collar_zero] at hy
    obtain ⟨a, rfl⟩ := hy
    rw [GluedSpace.desc_inl, hρc, min_self]
  · intro w hw
    rw [GluedSpace.desc_inr]
    rw [← radius_zero] at hw
    simp only [g, ← radius_zero, min_eq_right hw, height_radius]

/-- The torus satisfies the loop condition of incompressibility if it does in `Y`. -/
theorem isLoopContractible_torus
    (H : ∀ d : closedBall (0 : ℂ) 1 → Y, Continuous d →
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ E '' {q | (q.2 : ℝ) = 2}) →
      ∃ e : closedBall (0 : ℂ) 1 → Y, Continuous e ∧ range e ⊆ E '' {q | (q.2 : ℝ) = 2} ∧
        ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e z = d z) :
    IsLoopContractible (torus E) := by
  obtain ⟨φ, hφc, hφid, -⟩ := exists_retraction hE hopen
  intro d hd hdS
  have hbdry : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ∃ y ∈ E '' {q | (q.2 : ℝ) = 2}, GluedSpace.inl (collar E) seam y = d z := by
    intro z hz
    have hz' : z ∈ d ⁻¹' torus E := by
      rw [hdS]
      exact hz
    exact hz'
  obtain ⟨e, hec, her, hed⟩ := H (fun z => φ (d z)) (hφc.comp hd.continuous) fun z hz => by
    obtain ⟨y, hy, hyd⟩ := hbdry z hz
    rw [← hyd, hφid y hy]
    exact hy
  refine ⟨fun z => GluedSpace.inl (collar E) seam (e z),
    GluedSpace.continuous_inl.comp hec, ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨e z, her ⟨z, rfl⟩, rfl⟩
  · obtain ⟨y, hy, hyd⟩ := hbdry z hz
    change GluedSpace.inl (collar E) seam (e z) = d z
    rw [hed z hz, ← hyd, hφid y hy]

end Glue

section Group

/-- The real part pushed below `3 / 2`, fixed below one. -/
def push (u : ℝ) : ℝ := min u 1 + max (u - 1) 0 / (2 * (1 + max (u - 1) 0))

/-- The push fixes the numbers up to one. -/
theorem push_of_le {u : ℝ} (h : u ≤ 1) : push u = u := by
  simp [push, min_eq_left h, max_eq_right (sub_nonpos.2 h)]

/-- The push keeps the numbers above one above one. -/
theorem one_lt_push {u : ℝ} (h : 1 < u) : 1 < push u := by
  have h1 : 0 < u - 1 := sub_pos.2 h
  rw [push, min_eq_right h.le, max_eq_left h1.le]
  have : 0 < (u - 1) / (2 * (1 + (u - 1))) := div_pos h1 (by linarith)
  linarith

/-- The push has values below `3 / 2`. -/
theorem push_lt (u : ℝ) : push u < 3 / 2 := by
  have h1 : min u 1 ≤ 1 := min_le_right _ _
  have h2 : max (u - 1) 0 / (2 * (1 + max (u - 1) 0)) < 1 / 2 := by
    have := le_max_right (u - 1) 0
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [push]
  linarith

/-- The push is continuous. -/
theorem continuous_push : Continuous push := by
  unfold push
  fun_prop (disch := intro x; have := le_max_right (x - 1) (0 : ℝ); positivity)

/-- The points between a point and its push. -/
def pushSegment (s : ℝ) (z : ℂ) : ℂ := ((1 - s) * push z.re + s * z.re : ℝ) + z.im * Complex.I

/-- The segments to the pushed points avoid the punctures `0` and `1`. -/
theorem pushSegment_ne {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (z : Points 2) :
    ∀ k : ℕ, k < 2 → pushSegment s z.1 ≠ (k : ℂ) := by
  intro k hk h
  have hre : (1 - s) * push z.1.re + s * z.1.re = k := by
    simpa [pushSegment] using congrArg Complex.re h
  have him : z.1.im = 0 := by simpa [pushSegment] using congrArg Complex.im h
  have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hk
  refine z.2 k hk (Complex.ext ?_ (by simpa using him))
  rcases le_or_gt z.1.re 1 with hu | hu
  · rw [push_of_le hu] at hre
    rw [Complex.natCast_re, ← hre]
    ring
  · exfalso
    have := one_lt_push hu
    rcases eq_or_lt_of_le h0 with rfl | hs
    · linarith
    · nlinarith

/-- The pushed point avoids the three punctures and stays away from the puncture `2`. -/
theorem half_lt_norm_pushSegment_zero (z : Points 2) : 1 / 2 < ‖pushSegment 0 z.1 - 2‖ := by
  refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
  have h := push_lt z.1.re
  have h1 : (pushSegment 0 z.1 - 2).re = push z.1.re - 2 := by simp [pushSegment]
  rw [h1, abs_of_neg (by linarith)]
  linarith

/-- The push as a map into the base of the Seifert piece. -/
def pushPoint (z : Points 2) : Points 3 :=
  ⟨pushSegment 0 z.1, fun k hk h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
    · exact pushSegment_ne le_rfl zero_le_one z k h' h
    · have := half_lt_norm_pushSegment_zero z
      rw [h] at this
      norm_num at this⟩

/-- The pushed point depends continuously on the point. -/
theorem continuous_pushPoint : Continuous pushPoint := by
  refine Continuous.subtype_mk ?_ _
  have := continuous_push
  unfold pushSegment
  fun_prop

/-- The plane squeezed so that the disc of radius a quarter around `2` goes to `2`. -/
def squeeze (z : Points 3) : Points 2 :=
  ⟨2 + (max 0 (min 1 (4 * ‖z.1 - 2‖ - 1)) : ℝ) * (z.1 - 2), fun k hk h => by
    rcases le_or_gt (1 / 2) ‖z.1 - 2‖ with hr | hr
    · rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one, one_mul,
        add_sub_cancel] at h
      exact z.2 k (Nat.lt_succ_of_lt hk) h
    · refine ne_natCast_of_norm_sub_lt ?_ k hk h
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_max_left _ _)]
      have h1 : max 0 (min 1 (4 * ‖z.1 - 2‖ - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h0 := norm_nonneg (z.1 - 2)
      nlinarith⟩

/-- The squeeze is continuous. -/
theorem continuous_squeeze : Continuous squeeze :=
  Continuous.subtype_mk (by fun_prop) _

/-- The puncture `2` as a point of the twice-punctured plane. -/
def two : Points 2 := ⟨2, ne_natCast_of_norm_sub_lt (by norm_num)⟩

/-- The squeeze sends the collar to `2`. -/
theorem squeeze_seam (p : (Circle × Circle) × ℝ) : squeeze (seam p).1 = two := by
  apply Subtype.ext
  change 2 + ((max 0 (min 1 (4 * ‖(seam p).1.1 - 2‖ - 1)) : ℝ) : ℂ) * _ = 2
  have h := radius_lt p.2
  rw [norm_seam_sub, max_eq_left ((min_le_right _ _).trans (by linarith))]
  simp

/-- The base point. -/
def base : Points 2 := ⟨-1, fun k _ h => by
  have h1 := congrArg Complex.re h
  simp at h1
  linarith [k.cast_nonneg (α := ℝ)]⟩

/-- A map homotopic to the identity by a homotopy that fixes the base point is the identity on
the fundamental group. -/
theorem mapOfEq_eq_self {A : Type*} [TopologicalSpace A] {x : A} (f : C(A, A)) (h : f x = x)
    (H : f.HomotopyRel (ContinuousMap.id A) {x}) (g : FundamentalGroup A x) :
    FundamentalGroup.mapOfEq f h g = g := by
  revert g
  refine Path.Homotopic.Quotient.ind fun p => ?_
  refine (FundamentalGroup.mapOfEq_apply f h (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk p))).trans ?_
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun q => H (q.1, p q.2)
    continuous_toFun :=
      H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))
    map_zero_left := fun t => H.apply_zero (p t)
    map_one_left := fun t => H.apply_one (p t)
    prop' := fun s t ht => ?_ }⟩
  have ht' : p t ∈ ({x} : Set A) := by
    rcases ht with rfl | rfl
    · exact p.source
    · exact p.target
  exact H.eq_fst s ht'

open ClosedEnd

variable {Y : Type*} [TopologicalSpace Y] {E : (Circle × Circle) × Ici (1 : ℝ) → Y}
  (hE : IsClosedEmbedding E) (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)}))

include hE hopen in
/-- The Seifert piece lies off the boundary of the glued space. -/
theorem inr_notMem_boundary (w : Piece) :
    GluedSpace.inr (collar E) seam w ∈ (TopManifold.boundary 3 (Glued E))ᶜ := fun h => by
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding
    (GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding
      (isOpenEmbedding_collar hE.isEmbedding hopen) isOpenEmbedding_seam), boundary_piece] at h
  exact h

/-- The product of the twice-punctured plane and the circle, mapped into the part of the glued
space off its boundary. -/
def pieceMap : C(Points 2 × Circle, ↥(TopManifold.boundary 3 (Glued E))ᶜ) :=
  ⟨fun q => ⟨_, inr_notMem_boundary hE hopen (pushPoint q.1, q.2)⟩,
    (GluedSpace.continuous_inr.comp
      ((continuous_pushPoint.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩

/-- The loop around the circle. -/
def circleLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The fibre of the Seifert piece in the fundamental group of the part off the boundary. -/
def fibre : FundamentalGroup ↥(TopManifold.boundary 3 (Glued E))ᶜ
    (pieceMap hE hopen (base, 1)) :=
  FundamentalGroup.map (pieceMap hE hopen) (base, 1)
    ((FundamentalGroup.prodMulEquiv base (1 : Circle)).symm
      (1, FundamentalGroup.fromPath ⟦circleLoop⟧))

/-- The fibre is not trivial if the torus is π₁-injective in `Y`: its image in `Y` is a circle
factor of the torus. -/
theorem fibre_ne_one
    (H : ∀ d : closedBall (0 : ℂ) 1 → Y, Continuous d →
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ E '' {q | (q.2 : ℝ) = 2}) →
      ∃ e : closedBall (0 : ℂ) 1 → Y, Continuous e ∧ range e ⊆ E '' {q | (q.2 : ℝ) = 2} ∧
        ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e z = d z) :
    fibre hE hopen ≠ 1 := by
  intro h
  have ha := isOpenEmbedding_collar hE.isEmbedding hopen
  obtain ⟨φ, hφ, -, hφr⟩ := exists_retraction hE hopen
  have hnull : (((Path.refl base).prod circleLoop).map
      (pieceMap hE hopen).continuous).Homotopic (Path.refl _) :=
    Quotient.exact h
  obtain ⟨G, hG⟩ :=
    (hnull.map ⟨fun x => φ x.1, hφ.comp continuous_subtype_val⟩).exists_closedBall_extension
  have hG' : ∀ z : closedBall (0 : ℂ) 1, (hz : ‖(z : ℂ)‖ = 1) →
      G z = collar E ((direction (pushPoint base), Circle.ofNormOne z hz), 0) := by
    intro z hz
    obtain ⟨t, ht⟩ := DiscHomotopy.exists_unitInterval_exp_eq (Circle.ofNormOne z hz)
    have hz' : z = ⟨(Circle.exp (2 * Real.pi * t) : ℂ),
        mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ := by
      apply Subtype.ext
      rw [ht]
      rfl
    rw [← ht]
    refine (congrArg G hz').trans ((hG t).trans ?_)
    exact hφr (pushPoint base, Circle.exp (2 * Real.pi * t))
      (le_of_lt (lt_trans (by norm_num) (half_lt_norm_pushSegment_zero base)))
  obtain ⟨f, hfc, hfr, hfd⟩ := H G G.continuous fun z hz => by
    rw [hG' z hz, ← range_collar_zero]
    exact ⟨_, rfl⟩
  rw [← range_collar_zero] at hfr
  have hfr' : range f ⊆ range (collar E) := hfr.trans fun _ ⟨x, hx⟩ => ⟨(x, 0), hx⟩
  have hcinv : ContinuousOn (ha.toOpenPartialHomeomorph (collar E)).symm (range (collar E)) := by
    have h' := (ha.toOpenPartialHomeomorph (collar E)).continuousOn_symm
    rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target] at h'
  let g : closedBall (0 : ℂ) 1 → ℂ :=
    fun z => (((ha.toOpenPartialHomeomorph (collar E)).symm (f z)).1.2 : Circle)
  have hg : Continuous g := continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp
    (hcinv.comp_continuous hfc fun z => hfr' ⟨z, rfl⟩)))
  have hgb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = z := by
    intro z hz
    simp only [g, hfd z hz, hG' z hz, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    rfl
  obtain ⟨z, hz, hz'⟩ := Complex.exists_div_norm_eq_neg_of_continuous_closedBall hg
    fun z => Circle.coe_ne_zero _
  have hnz : ‖((-z : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by rw [coe_neg_closedBall, norm_neg, hz]
  rw [hgb z hz, hgb (-z) hnz, hz, hnz, Complex.ofReal_one, div_one, div_one,
    coe_neg_closedBall, eq_neg_iff_add_eq_zero, ← two_mul] at hz'
  rw [(mul_eq_zero.1 hz').resolve_left two_ne_zero, norm_zero] at hz
  exact zero_ne_one hz

omit [TopologicalSpace Y] in
/-- The collar is sent to the puncture `2` from both sides. -/
theorem two_eq_squeeze (p : (Circle × Circle) × ℝ) :
    (fun _ : Y => two) (collar E p) = (fun w : Piece => squeeze w.1) (seam p) :=
  (squeeze_seam p).symm

/-- The map of the glued space to the twice-punctured plane: it sends `Y` to the puncture `2`
and squeezes the Seifert piece. -/
def planeMap : Glued E → Points 2 :=
  GluedSpace.desc (fun _ : Y => two) (fun w : Piece => squeeze w.1) (two_eq_squeeze (E := E))

/-- The map to the twice-punctured plane is continuous. -/
theorem continuous_planeMap : Continuous (planeMap (E := E)) :=
  GluedSpace.continuous_desc (f := fun _ : Y => two) (g := fun w : Piece => squeeze w.1)
    (two_eq_squeeze (E := E)) continuous_const (continuous_squeeze.comp continuous_fst)

/-- The projection of the part of the glued space off its boundary to the twice-punctured
plane. -/
def planeProj : C(↥(TopManifold.boundary 3 (Glued E))ᶜ, Points 2) :=
  ⟨fun x => planeMap x.1, continuous_planeMap.comp continuous_subtype_val⟩

/-- On the product the projection is the push. -/
theorem planeProj_pieceMap (q : Points 2 × Circle) :
    (planeProj (pieceMap hE hopen q)).1 = pushSegment 0 q.1.1 := by
  change (squeeze (pushPoint q.1)).1 = _
  have h := half_lt_norm_pushSegment_zero q.1
  change 2 + ((max 0 (min 1 (4 * ‖pushSegment 0 q.1.1 - 2‖ - 1)) : ℝ) : ℂ) *
    (pushSegment 0 q.1.1 - 2) = _
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  simp

/-- The projection fixes the base point. -/
theorem planeProj_base : planeProj (pieceMap hE hopen (base, 1)) = base :=
  Subtype.ext ((planeProj_pieceMap hE hopen _).trans (by
    simp [pushSegment, base, push_of_le]))

/-- The projection is a left inverse of the map of the product on fundamental groups. -/
theorem mapOfEq_planeProj (x : FundamentalGroup (Points 2) base) :
    FundamentalGroup.mapOfEq planeProj (planeProj_base hE hopen)
      (FundamentalGroup.map (pieceMap hE hopen) (base, 1)
        ((FundamentalGroup.prodMulEquiv base (1 : Circle)).symm (x, 1))) = x := by
  let P : C(Points 2, Points 2) :=
    ⟨fun z => planeProj (pieceMap hE hopen (z, 1)), by fun_prop⟩
  let hom : P.HomotopyRel (ContinuousMap.id _) {base} :=
    { toFun := fun q => ⟨pushSegment q.1 q.2.1, pushSegment_ne q.1.2.1 q.1.2.2 q.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have := continuous_push
        unfold pushSegment
        fun_prop
      map_zero_left := fun z => Subtype.ext (planeProj_pieceMap hE hopen (z, 1)).symm
      map_one_left := fun z => Subtype.ext (by simp [pushSegment, Complex.re_add_im])
      prop' := fun s z hz => by
        rw [mem_singleton_iff.1 hz]
        refine Subtype.ext (Eq.trans ?_ (planeProj_pieceMap hE hopen (base, 1)).symm)
        simp [pushSegment, base, push_of_le]
        ring }
  refine Eq.trans ?_ (mapOfEq_eq_self P (planeProj_base hE hopen) hom x)
  revert x
  refine Path.Homotopic.Quotient.ind fun p => ?_
  refine (FundamentalGroup.mapOfEq_apply _ _ _).trans
    (Eq.trans ?_ (FundamentalGroup.mapOfEq_apply P (planeProj_base hE hopen)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))).symm)
  rfl

/-- The part of the glued space off its boundary carries no complete hyperbolic structure if the
torus is π₁-injective in `Y`: the fibre commutes with two loops of the base whose squares do not
commute. -/
theorem isEmpty_completeStructure_interior
    (H : ∀ d : closedBall (0 : ℂ) 1 → Y, Continuous d →
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ E '' {q | (q.2 : ℝ) = 2}) →
      ∃ e : closedBall (0 : ℂ) 1 → Y, Continuous e ∧ range e ⊆ E '' {q | (q.2 : ℝ) = 2} ∧
        ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e z = d z)
    (hE : IsClosedEmbedding E) (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)})) :
    IsEmpty (Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 (Glued E))ᶜ) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨ψ⟩ := exists_mulEquiv_freeGroup base (by simp [base])
  let g : Fin 2 → FundamentalGroup (Points 2) base := fun i => ψ.symm (FreeGroup.of i)
  let y : Fin 2 → FundamentalGroup _ (pieceMap hE hopen (base, 1)) := fun i =>
    FundamentalGroup.map (pieceMap hE hopen) (base, 1)
      ((FundamentalGroup.prodMulEquiv base (1 : Circle)).symm (g i, 1))
  have hcomm : ∀ i, Commute (fibre hE hopen) (y i) := fun i =>
    (Commute.map (show Commute (1, FundamentalGroup.fromPath ⟦circleLoop⟧) (g i, 1) from
      (Commute.one_left _).prod (Commute.one_right _))
      (FundamentalGroup.prodMulEquiv base (1 : Circle)).symm).map
        (FundamentalGroup.map (pieceMap hE hopen) (base, 1))
  have hsq := S.fundamentalGroup_mul_self_comm (fibre_ne_one hE hopen H) (hcomm 0) (hcomm 1)
  have hy : ∀ i, FundamentalGroup.mapOfEq planeProj (planeProj_base hE hopen) (y i) = g i :=
    fun i => mapOfEq_planeProj hE hopen (g i)
  have hfree := congrArg ψ
    (hsq.map (FundamentalGroup.mapOfEq planeProj (planeProj_base hE hopen))).eq
  simp only [map_mul, hy, g, MulEquiv.apply_symm_apply] at hfree
  have h4 := congrArg (FreeGroup.lift ![(Equiv.swap (0 : Fin 4) 1) * Equiv.swap 1 2,
    Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3]) hfree
  simp only [map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one] at h4
  revert h4
  decide

end Group

section Sides

open ClosedEnd

variable {Y : Type*} [TopologicalSpace Y] {E : (Circle × Circle) × Ici (1 : ℝ) → Y}
  (hE : IsClosedEmbedding E) (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)}))

include hE hopen

/-- Every component of the complement of the torus on the Seifert side is Seifert fibred. -/
theorem nonempty_seifertFibration_component {x : Glued E} (hx : x ∈ rightSide E) :
    Nonempty (SeifertFibration ↥(connectedComponentIn (torus E)ᶜ x)) := by
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding
    (isOpenEmbedding_collar hE.isEmbedding hopen) isOpenEmbedding_seam
  have hsub : connectedComponentIn (torus E)ᶜ x = connectedComponentIn (rightSide E) x := by
    have hxc : x ∈ (torus E)ᶜ := by rw [compl_torus hE.injective]; exact Or.inr hx
    refine Subset.antisymm ?_ (connectedComponentIn_mono x
      (by rw [compl_torus hE.injective]; exact subset_union_right))
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxc) ?_
    refine (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_rightSide hE hopen) (isOpen_leftSide hE hopen) (disjoint_sides hE.injective).symm
      ?_ ⟨x, mem_connectedComponentIn hxc, hx⟩)
    rw [union_comm, ← compl_torus hE.injective]
    exact connectedComponentIn_subset _ _
  obtain ⟨w, hw, rfl⟩ := hx
  let f : Piece → ℂ × Circle := fun v => (v.1.1, v.2)
  let V : Set Piece := {v | 1 / 8 < ‖v.1.1 - 2‖}
  let U : Set ℂ := {z | (∀ k : ℕ, k < 3 → z ≠ (k : ℂ)) ∧ 1 / 8 < ‖z - 2‖}
  have hf : f '' V = Prod.fst ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.1.2, hv⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(⟨y.1, h1⟩, y.2), h2, rfl⟩
  have hU : IsOpen U := by
    have h := isOpenEmbedding_piece.isOpenMap V (isOpen_lt continuous_const (by fun_prop))
    rw [hf] at h
    exact h.preimage (show Continuous fun z : ℂ => (z, (1 : Circle)) by fun_prop)
  obtain ⟨F⟩ := nonempty_seifertFibration_connectedComponentIn_preimage_fst hasDiscNhds_complex
    isOrientableManifold_complex_prod_circle hU (f w)
  rw [hsub, rightSide, ← image_connectedComponentIn_of_isEmbedding hinr.isEmbedding hw]
  rw [← hf, ← image_connectedComponentIn_of_isEmbedding isOpenEmbedding_piece.isEmbedding hw] at F
  exact ⟨(F.map (isOpenEmbedding_piece.isEmbedding.homeomorphImage _).symm).map
    (hinr.isEmbedding.homeomorphImage _)⟩

/-- The side in `Y` is one component of the complement of the torus, if it is connected. -/
theorem connectedComponentIn_leftSide
    (hconn : IsPreconnected (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ) {x : Glued E} (hx : x ∈ leftSide E) :
    connectedComponentIn (torus E)ᶜ x = leftSide E := by
  rw [compl_torus hE.injective]
  exact ClosedEnd.connectedComponentIn_eq_of_mem (isOpen_leftSide hE hopen)
    (isOpen_rightSide hE hopen) (disjoint_sides hE.injective)
    (hconn.image _ GluedSpace.continuous_inl.continuousOn) hx

end Sides

end Manifold3.CuspSeifertPiece

namespace Manifold3

open Hyperbolic Hyperbolic.UpperHalfSpace CuspSeifertPiece ClosedEnd

universe u

/-- **A torus between a hyperbolic and a Seifert fibred piece.** A complete hyperbolic 3-manifold
of finite volume with two disjoint cusps gives a connected Hausdorff 3-manifold and a two-sided
incompressible torus in it such that every component of the complement is Seifert fibred or
hyperbolic of finite volume, one component is not Seifert fibred and has the torus in its
closure, and the whole space is neither Seifert fibred nor hyperbolic: its part off the boundary
has no complete hyperbolic structure. -/
theorem exists_torus_hyperbolic_seifert {X : Type u} [TopologicalSpace X] [T2Space X]
    (S : CompleteStructure X) (hvol : S.volume < ⊤) {G : Circle × Circle × Ici (1 : ℝ) → X}
    (hG : IsClosedEmbedding G) {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : S.IsCuspHoroball g) (hdisj : Disjoint (range G) (S.proj '' closedHoroball g)) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (T : Set M), TopManifold.IsTopologicalManifold 3 M ∧
      ConnectedSpace M ∧ Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T ∧
      (∀ x ∉ T, Nonempty (SeifertFibration ↥(connectedComponentIn Tᶜ x)) ∨
        ∃ S' : CompleteStructure
          ↥(connectedComponentIn Tᶜ x \ TopManifold.boundary 3 M), S'.volume < ⊤) ∧
      IsEmpty (SeifertFibration M) ∧
      IsEmpty (CompleteStructure ↥(TopManifold.boundary 3 M)ᶜ) ∧
      ∃ x ∉ T, IsEmpty (SeifertFibration ↥(connectedComponentIn Tᶜ x)) ∧
        T ⊆ closure (connectedComponentIn Tᶜ x) := by
  obtain ⟨E, hE, hopen, hconn, H, hSF, S', hS'⟩ :=
    exists_closedEnd_glued_halfSpace S hG hg hdisj
  have hY := isTopologicalManifold_glued_cuspChart S hG
  have hXc : ConnectedSpace X := S.connectedSpace
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  have hYc : ConnectedSpace (GluedSpace (cuspChart G) toHalfSpace) :=
    GluedSpace.connectedSpace_of_nonempty
  have := connectedSpace_piece
  have ha := isOpenEmbedding_collar hE.isEmbedding hopen
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha isOpenEmbedding_seam
  have he : Nonempty (torus E ≃ₜ Circle × Circle) := by
    rw [torus, ← range_collar_zero, ← range_comp]
    exact ⟨((hinl.isEmbedding.comp
      (ha.isEmbedding.comp (isEmbedding_prodMkLeft 0))).toHomeomorph).symm⟩
  have hts : IsTwoSided (torus E) := by
    rw [torus, ← range_collar_zero, ← range_comp]
    exact isTwoSided_range_of_isOpenEmbedding_real (hinl.comp ha)
  have hleft : ∀ x ∈ leftSide E, connectedComponentIn (torus E)ᶜ x = leftSide E :=
    fun x hx => connectedComponentIn_leftSide hE hopen hconn.isPreconnected hx
  refine ⟨Glued E, inferInstance, torus E, CuspSeifertPiece.isTopologicalManifold hE hopen hY,
    GluedSpace.connectedSpace_of_nonempty, he, hts,
    (isLoopContractible_torus hE hopen H).isIncompressible_of_torus
      (CuspSeifertPiece.isTopologicalManifold hE hopen hY) he,
    fun x hx => ?_, ?_, isEmpty_completeStructure_interior H hE hopen, ?_⟩
  · have hx' : x ∈ (torus E)ᶜ := hx
    rw [compl_torus hE.injective] at hx'
    rcases hx' with hx' | hx'
    · refine Or.inr ?_
      have hset : leftSide E \ TopManifold.boundary 3 (Glued E) =
          GluedSpace.inl (collar E) seam '' ((E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ \
            TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace)) := by
        rw [CuspSeifertPiece.boundary_eq hE hopen, image_sdiff hinl.injective]
        rfl
      rw [hleft x hx', hset]
      exact ⟨S'.transport (hinl.isEmbedding.homeomorphImage _).symm,
        by rw [S'.transport_volume, hS']; exact hvol⟩
    · exact Or.inl (nonempty_seifertFibration_component hE hopen hx')
  · obtain ⟨e⟩ := nonempty_homeomorph_boundary_glued_cuspChart S hG
    exact isEmpty_seifertFibration_of_homeomorph_boundary
      ((Homeomorph.setCongr (CuspSeifertPiece.boundary_eq hE hopen)).trans
        ((hinl.isEmbedding.homeomorphImage _).symm.trans e))
  · obtain ⟨y, hy⟩ := hconn.nonempty
    have hx : GluedSpace.inl (collar E) seam y ∈ leftSide E := ⟨y, hy, rfl⟩
    refine ⟨GluedSpace.inl (collar E) seam y, ?_, ?_⟩
    · have h : GluedSpace.inl (collar E) seam y ∈ (torus E)ᶜ := by
        rw [compl_torus hE.injective]
        exact Or.inl hx
      exact h
    rw [hleft _ hx]
    refine ⟨⟨fun F => hSF.false (F.map (hinl.isEmbedding.homeomorphImage _).symm)⟩, ?_⟩
    rw [torus, ← range_collar_zero]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    have hlim : (fun t : ℝ => GluedSpace.inl (collar E) seam (collar E (p, t))) '' closure (Iio 0) ⊆
        closure (leftSide E) := by
      refine (image_closure_subset_closure_image (GluedSpace.continuous_inl.comp
        (ha.continuous.comp (by fun_prop)))).trans (closure_mono ?_)
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, fun h => not_lt.2 ((collar_mem_image_le_iff hE.injective).1 h) ht, rfl⟩
    exact hlim ⟨0, by simp, rfl⟩

end Manifold3

end
