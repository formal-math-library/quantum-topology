import Canon.Skein.Surface.Triangulation.Ideal
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The four-punctured sphere as the boundary of a tetrahedron

Radial projection carries the boundary of the regular tetrahedron with vertices `corner k` onto the
unit sphere.  Its four faces, without their corners, are an ideal triangulation of the sphere
minus the four directions of the corners: four triangles and six arcs.
-/

noncomputable section

open Set unitInterval CombinatorialTriangulation Topology
open scoped Manifold

namespace TetrahedronTriangulation

/-- Euclidean space of dimension three has dimension `2 + 1`, as the charts of the sphere ask. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- The sphere. -/
abbrev Sphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The four corners of the tetrahedron. -/
def corner : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]]

/-- The point with barycentric coordinates `w`. -/
def bary (w : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w 0 + w 1 - w 2 - w 3, w 0 - w 1 + w 2 - w 3, w 0 - w 1 - w 2 + w 3]

/-- The three corners of the face opposite to the corner `f`, ordered coherently. -/
def vert : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 3, 2], ![0, 1, 3], ![0, 2, 1]]

/-- The tetrahedron as a combinatorial triangulation: four faces, six edges. -/
abbrev tetraΔ : CombinatorialTriangulation where
  Edge := Fin 6
  Face := Fin 4
  side := ![![2, 0, 1], ![3, 0, 4], ![5, 1, 3], ![4, 2, 5]]
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The barycentric coordinates in the tetrahedron of a point of a face. -/
def place (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) : Fin 4 → ℝ :=
  fun k => (if vert f 0 = k then x.1 0 else 0) + (if vert f 1 = k then x.1 1 else 0) +
    if vert f 2 = k then x.1 2 else 0

/-- The sum of the coordinates in a triangle is `1`. -/
theorem sum_three (x : stdSimplex ℝ (Fin 3)) : x.1 0 + x.1 1 + x.1 2 = 1 := by
  have := x.2.2
  rwa [Fin.sum_univ_three] at this

/-- Two points of a triangle with equal coordinates are equal. -/
theorem ext3 {x y : stdSimplex ℝ (Fin 3)} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1)
    (h2 : x.1 2 = y.1 2) : x = y :=
  Subtype.ext (funext fun j => by fin_cases j <;> assumption)

/-- A point of a face has non-negative coordinates of sum one, the opposite one zero. -/
theorem place_mem (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) :
    (∀ k, 0 ≤ place f x k) ∧ place f x f = 0 ∧
      place f x 0 + place f x 1 + place f x 2 + place f x 3 = 1 := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  refine ⟨fun k => ?_, ?_, ?_⟩
  · fin_cases f <;> fin_cases k <;> simp [place, vert] <;> assumption
  · fin_cases f <;> simp [place, vert]
  · fin_cases f <;> simp [place, vert] <;> linarith

/-- The boundary of the tetrahedron misses the centre. -/
theorem bary_ne_zero (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) : bary (place f x) ≠ 0 := by
  intro h
  obtain ⟨-, hf, hs⟩ := place_mem f x
  have e : ∀ i, bary (place f x) i = 0 := fun i => by simp [h]
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  simp [bary] at e0 e1 e2
  fin_cases f <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hf e0 e1 e2 hs <;>
    linarith

/-- The projection of the closed faces onto the sphere. -/
def tetraMap : C(Σ _ : Fin 4, stdSimplex ℝ (Fin 3), Sphere) where
  toFun p := ⟨‖bary (place p.1 p.2)‖⁻¹ • bary (place p.1 p.2),
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (bary_ne_zero p.1 p.2))⟩
  continuous_toFun := by
    refine continuous_sigma fun f => Continuous.subtype_mk ?_ _
    have hc : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    have hb : Continuous fun x => bary (place f x) := by
      unfold bary
      refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
      have hp : ∀ k, Continuous fun x : stdSimplex ℝ (Fin 3) => place f x k := fun k =>
        (((hc 0).if_const _ continuous_const).add ((hc 1).if_const _ continuous_const)).add
          ((hc 2).if_const _ continuous_const)
      have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
      fin_cases i <;> simp <;> fun_prop
    exact (hb.norm.inv₀ fun x => norm_ne_zero_iff.2 (bary_ne_zero f x)).smul hb

/-- Two points of the faces have the same image only if their coordinates agree. -/
theorem place_eq_of_tetraMap_eq {f g : Fin 4} {x y : stdSimplex ℝ (Fin 3)}
    (h : tetraMap ⟨f, x⟩ = tetraMap ⟨g, y⟩) : place f x = place g y := by
  have hb := bary_ne_zero f x
  have hb' := bary_ne_zero g y
  have e : ‖bary (place f x)‖⁻¹ • bary (place f x) = ‖bary (place g y)‖⁻¹ • bary (place g y) :=
    congrArg Subtype.val h
  obtain ⟨c, hc, hcx⟩ : ∃ c : ℝ, 0 < c ∧ bary (place f x) = c • bary (place g y) := by
    refine ⟨‖bary (place f x)‖ * ‖bary (place g y)‖⁻¹, ?_, ?_⟩
    · exact mul_pos (norm_pos_iff.2 hb) (inv_pos.2 (norm_pos_iff.2 hb'))
    · rw [mul_smul, ← e, smul_inv_smul₀ (norm_ne_zero_iff.2 hb)]
  obtain ⟨hx, hxf, hxs⟩ := place_mem f x
  obtain ⟨hy, hyg, hys⟩ := place_mem g y
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hcx
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hcx
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hcx
  simp [bary] at e0 e1 e2
  have key : ∀ k, place f x k - 1 / 4 = c * (place g y k - 1 / 4) := by
    intro k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith
  have hc1 : c = 1 := by
    have h1 := key f
    have h2 := key g
    have := hy f
    have := hx g
    rw [hxf] at h1
    rw [hyg] at h2
    nlinarith
  funext k
  have := key k
  rw [hc1] at this
  linarith

/-- Glued sides have the same coordinates, in the opposite direction. -/
theorem place_glue {f g : Fin 4} {i j : Fin 3} (hne : (f, i) ≠ (g, j))
    (hs : tetraΔ.side f i = tetraΔ.side g j) (t : I) :
    place f (triangleEdge i t) = place g (triangleEdge j (σ t)) := by
  fin_cases f <;> fin_cases g <;> fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hne
      | exact absurd hs (by decide)
      | (funext k; fin_cases k <;> simp [place, vert, triangleEdge])

/-- Two places in one face with the same coordinates are equal. -/
theorem eq_of_place_eq {f : Fin 4} {x y : stdSimplex ℝ (Fin 3)} (h : place f x = place f y) :
    x = y := by
  have e := fun j => congrFun h (vert f j)
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  fin_cases f <;> simp [place, vert] at e0 e1 e2 <;> exact ext3 e0 e1 e2

/-- A point of one side, given by its coordinate at the far end. -/
theorem eq_triangleEdge {x : stdSimplex ℝ (Fin 3)} (i : Fin 3) (hz : x.1 (i + 2) = 0) :
    ∃ t : I, x = triangleEdge i t ∧ (t : ℝ) = x.1 (i + 1) := by
  have := sum_three x
  have h1 := x.2.1 (i + 1)
  have h2 : x.1 (i + 1) ≤ 1 := (Finset.single_le_sum (fun k _ => x.2.1 k)
    (Finset.mem_univ (i + 1))).trans_eq x.2.2
  refine ⟨⟨x.1 (i + 1), h1, h2⟩, ext3 ?_ ?_ ?_, rfl⟩ <;>
    fin_cases i <;> simp [triangleEdge] at * <;> linarith

/-- Two faces meet along glued sides alone. -/
theorem glue_of_place_eq {f g : Fin 4} (hfg : f ≠ g) {x y : stdSimplex ℝ (Fin 3)}
    (h : place f x = place g y) :
    ∃ i j t, tetraΔ.side f i = tetraΔ.side g j ∧ x = triangleEdge i t ∧
      y = triangleEdge j (σ t) := by
  obtain ⟨i, j, hi, hs⟩ : ∃ i j : Fin 3, vert f (i + 2) = g ∧
      tetraΔ.side f i = tetraΔ.side g j := by
    exact (by decide : ∀ f g : Fin 4, f ≠ g → ∃ i j : Fin 3, vert f (i + 2) = g ∧
      tetraΔ.side f i = tetraΔ.side g j) f g hfg
  have hz : x.1 (i + 2) = 0 := by
    have := congrFun h g
    rw [(place_mem g y).2.1] at this
    fin_cases f <;> fin_cases g <;> fin_cases i <;> simp [vert] at hi hfg <;>
      simpa [place, vert] using this
  obtain ⟨t, ht, -⟩ := eq_triangleEdge i hz
  have hne : (f, i) ≠ (g, j) := fun e => hfg (congrArg Prod.fst e)
  refine ⟨i, j, t, hs, ht, eq_of_place_eq (f := g) ?_⟩
  rw [← h, ht, place_glue hne hs t]

/-- The four-punctured sphere: the sphere and the directions of the corners. -/
def puncturedSphere : PuncturedSurface (𝓡 2) Sphere where
  punctures := Finset.univ.image fun k : Fin 4 =>
    (⟨(Real.sqrt 3)⁻¹ • corner k, mem_sphere_zero_iff_norm.2 (by
      have h : ‖corner k‖ = Real.sqrt 3 := by
        rw [EuclideanSpace.norm_eq]
        fin_cases k <;> simp [corner, Fin.sum_univ_three] <;> norm_num
      rw [norm_smul, h, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg 3),
        inv_mul_cancel₀ (by positivity)])⟩ : Sphere)
  meets_boundary x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  finrank_eq := by simp
  compactSpace := inferInstance
  t2Space := inferInstance

/-- A corner goes to its puncture, and nothing else does. -/
theorem tetraMap_mem_punctures_iff (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) :
    tetraMap ⟨f, x⟩ ∈ puncturedSphere.punctures ↔ ∃ j, x.1 j = 1 := by
  have vtx : ∀ g j, (tetraMap ⟨g, ⟨Pi.single j 1, single_mem_stdSimplex ℝ j⟩⟩ : Sphere).1 =
      (Real.sqrt 3)⁻¹ • corner (vert g j) := by
    intro g j
    have hb : bary (place g ⟨Pi.single j 1, single_mem_stdSimplex ℝ j⟩) = corner (vert g j) := by
      ext i
      fin_cases g <;> fin_cases j <;> fin_cases i <;> simp [bary, place, vert, corner]
    have hn : ‖corner (vert g j)‖ = Real.sqrt 3 := by
      rw [EuclideanSpace.norm_eq]
      generalize vert g j = k
      fin_cases k <;> simp [corner, Fin.sum_univ_three] <;> norm_num
    change ‖bary _‖⁻¹ • bary _ = _
    rw [hb, hn]
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
    obtain ⟨g, j, hgj⟩ := (by decide : ∀ k, ∃ g j, vert g j = k) k
    have e : tetraMap ⟨f, x⟩ = tetraMap ⟨g, ⟨Pi.single j 1, single_mem_stdSimplex ℝ j⟩⟩ :=
      Subtype.ext (by rw [vtx, hgj, ← hk])
    have hp := congrFun (place_eq_of_tetraMap_eq e) k
    have h1 : place f x k = 1 := by
      rw [hp, ← hgj]
      fin_cases g <;> fin_cases j <;> simp [place, vert]
    have := x.2.1 0; have := x.2.1 1; have := x.2.1 2
    fin_cases f <;> fin_cases k <;> simp [place, vert] at h1 <;>
      first
        | exact ⟨0, h1⟩
        | exact ⟨1, h1⟩
        | exact ⟨2, h1⟩
  · rintro ⟨j, hj⟩
    have hx : x = ⟨Pi.single j 1, single_mem_stdSimplex ℝ j⟩ := by
      have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
      refine ext3 ?_ ?_ ?_ <;> fin_cases j <;> simp at hj ⊢ <;> linarith
    rw [hx]
    exact Finset.mem_image.2 ⟨vert f j, Finset.mem_univ _, Subtype.ext (vtx f j).symm⟩

/-- Every point of the sphere is the image of a point of a face. -/
theorem tetraMap_surjective : Function.Surjective tetraMap := by
  intro z
  let w : Fin 4 → ℝ := ![z.1 0 + z.1 1 + z.1 2, z.1 0 - z.1 1 - z.1 2,
    -z.1 0 + z.1 1 - z.1 2, -z.1 0 - z.1 1 + z.1 2]
  obtain ⟨f, hf⟩ := Finite.exists_min w
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  have hneg : w f < 0 := by
    by_contra hle
    have hle := not_lt.1 hle
    simp [w] at h0 h1 h2 h3
    have hz : z.1 = 0 := by
      ext i
      fin_cases i <;> simp <;> linarith
    exact ne_zero_of_mem_unit_sphere z hz
  have hne : w f ≠ 0 := hneg.ne
  have hpos : ∀ k, 0 ≤ (1 - w k / w f) / 4 := fun k => by
    have : w k / w f ≤ 1 := (div_le_one_of_neg hneg).2 (hf k)
    linarith
  let x : stdSimplex ℝ (Fin 3) := ⟨fun j => (1 - w (vert f j) / w f) / 4, fun j => hpos _, by
    rw [Fin.sum_univ_three]
    field_simp
    fin_cases f <;> simp [w, vert] <;> ring⟩
  have hb : bary (place f x) = (-1 / w f) • z.1 := by
    ext i
    fin_cases f <;> fin_cases i <;> simp [bary, place, vert, x] <;>
      simp [w] at hne ⊢ <;> field_simp <;> ring
  refine ⟨⟨f, x⟩, Subtype.ext ?_⟩
  change ‖bary _‖⁻¹ • bary _ = z.1
  have hr : 0 < -1 / w f := div_pos_of_neg_of_neg (by norm_num) hneg
  rw [hb, norm_smul, mem_sphere_zero_iff_norm.1 z.2, mul_one, Real.norm_of_nonneg hr.le,
    inv_smul_smul₀ hr.ne']

/-- The open faces inside the closed ones. -/
def incl : tetraΔ.CutSurface → Σ _ : Fin 4, stdSimplex ℝ (Fin 3) :=
  Sigma.map id fun _ => Subtype.val

/-- The gluing map of the four ideal triangles onto the four-punctured sphere. -/
def realMap : C(tetraΔ.CutSurface, puncturedSphere.carrier) where
  toFun p := ⟨tetraMap (incl p), fun h => by
    obtain ⟨j, hj⟩ := (tetraMap_mem_punctures_iff p.1 p.2.1).1 h
    exact p.2.2 j hj⟩
  continuous_toFun := (tetraMap.continuous.comp
    (continuous_sigma_map.2 fun _ => continuous_subtype_val)).subtype_mk _

/-- A point over the punctured sphere lies in an open face. -/
theorem mem_range_incl {k : Σ _ : Fin 4, stdSimplex ℝ (Fin 3)}
    (hk : tetraMap k ∉ puncturedSphere.punctures) : k ∈ range incl :=
  ⟨⟨k.1, k.2, fun j hj => hk ((tetraMap_mem_punctures_iff k.1 k.2).2 ⟨j, hj⟩)⟩, rfl⟩

/-- The gluing map is closed. -/
theorem isClosedMap_realMap : IsClosedMap realMap := by
  intro C hC
  have hi : IsInducing incl :=
    (isInducing_sigmaMap Function.injective_id).2 fun _ => IsInducing.subtypeVal
  have hCK : C = incl ⁻¹' closure (incl '' C) := by
    rw [← hi.closure_eq_preimage_closure_image, hC.closure_eq]
  have e : realMap '' C = Subtype.val ⁻¹' (tetraMap '' closure (incl '' C)) := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨incl c, (Set.ext_iff.1 hCK c).1 hc, rfl⟩
    · rintro ⟨k, hk, hkz⟩
      obtain ⟨c, rfl⟩ := mem_range_incl (hkz ▸ z.2)
      exact ⟨c, (Set.ext_iff.1 hCK c).2 hk, Subtype.ext hkz⟩
  rw [e]
  exact (isClosed_closure.isCompact.image tetraMap.continuous).isClosed.preimage
    continuous_subtype_val

/-- Every point off the punctures is reached. -/
theorem realMap_surjective : Function.Surjective realMap := fun z => by
  obtain ⟨k, hk⟩ := tetraMap_surjective z.1
  obtain ⟨c, rfl⟩ := mem_range_incl (hk ▸ z.2)
  exact ⟨c, Subtype.ext hk⟩

/-- The sphere minus four points is glued from the faces of the tetrahedron. -/
def tetraRealization : tetraΔ.IdealRealization puncturedSphere.carrier where
  toFun := realMap
  isQuotientMap := isClosedMap_realMap.isQuotientMap realMap.continuous realMap_surjective
  apply_eq_iff p q := by
    constructor
    · intro h
      have hp := place_eq_of_tetraMap_eq (congrArg Subtype.val h :)
      obtain ⟨f, x, hx⟩ := p
      obtain ⟨g, y, hy⟩ := q
      rcases eq_or_ne f g with rfl | hfg
      · obtain rfl : x = y := eq_of_place_eq hp
        exact .refl _
      · obtain ⟨i, j, t, hs, ht, ht'⟩ := glue_of_place_eq hfg hp
        exact .rel _ _ ⟨f, g, i, j, t, fun e => hfg (congrArg Prod.fst e), hs, rfl, ht, rfl,
          ht'⟩
    · intro h
      induction h with
      | rel a b hab =>
        obtain ⟨f, g, i, j, t, hne, hs, ha, hta, hb, htb⟩ := hab
        obtain ⟨f', a⟩ := a
        obtain ⟨g', b⟩ := b
        obtain rfl : f' = f := ha
        obtain rfl : g' = g := hb
        have hp : bary (place f' a.1) = bary (place g' b.1) := by
          rw [hta, htb, place_glue hne hs t]
        refine Subtype.ext (Subtype.ext ?_)
        exact congrArg (fun v => ‖v‖⁻¹ • v) hp
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The tetrahedral ideal triangulation of the four-punctured sphere. -/
def tetraIdealTriangulation : puncturedSphere.IdealTriangulation := ⟨tetraΔ, tetraRealization⟩

/-- The sphere has four punctures. -/
theorem card_punctures : puncturedSphere.punctures.card = 4 := by
  rw [puncturedSphere, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro k l h
  have e := congrArg Subtype.val h
  have e' : corner k = corner l :=
    smul_right_injective _ (inv_ne_zero (by positivity : Real.sqrt 3 ≠ 0)) e
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e'
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e'
  fin_cases k <;> fin_cases l <;> simp [corner] at e0 e1 ⊢ <;> norm_num at *

end TetrahedronTriangulation
