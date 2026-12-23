/-
Winding numbers and degrees on the three-torus cut into two slabs.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Lemmas.EulerStructure.FrameField
import Canon.Lemmas.Manifold.TorusFrameHalfSpace
import Canon.Lemmas.Manifold.TorusPeriod
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.SeibergWitten.HalfChernPairing
import Canon.Lemmas.SeibergWitten.PillowClass
import Canon.Lemmas.SeibergWitten.PillowClassHalfSpace
import Canon.Lemmas.SeibergWitten.PillowDegree
import Canon.Lemmas.SeibergWitten.PillowFieldHalfSpace
import Canon.SeibergWitten.TuraevClass
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The three-torus cut into two slabs

The two slabs `0 ≤ q₂ ≤ 1/2` and `1/2 ≤ q₂ ≤ 1` meet along the two-tori at the levels `0` and
`1/2`.  A circle-valued function with real lifts on the two slabs winds along the third
coordinate circle by the difference of the jumps of the lifts at the two levels, and this number
gives its degrees with the coordinate fields and with the pillowcase field.

## Main definitions

* `Manifold.FlatTorus.lowerSlab`, `Manifold.FlatTorus.upperSlab`: the two slabs.
* `Manifold.FlatTorus.levelTorus c`: the two-torus at the level `c`.
* `Manifold.FlatTorus.levelDist`: the distance of the third coordinate from the level zero.

## Main results

* `Manifold.FlatTorus.windingHom_coordSimplex_of_slab_lifts`: the winding number.
* `Manifold.FlatTorus.degree_of_homologous_frame`, `Manifold.FlatTorus.degree_of_homologous_pillowField`:
  the degrees.
-/

open scoped Manifold ContDiff Real
open Set Manifold AlgebraicTopology Module SeibergWitten

noncomputable section

namespace Manifold

namespace FlatTorus

/-- The two-torus at the level `c` of the third coordinate. -/
def levelTorus (c : ℝ) : Set (FlatTorus 3) :=
  proj '' {x | x 2 = c}

/-- The slab `0 ≤ q₂ ≤ 1/2`. -/
def lowerSlab : Set (FlatTorus 3) :=
  proj '' {x | x 2 ∈ Icc (0 : ℝ) (1 / 2)}

/-- The slab `1/2 ≤ q₂ ≤ 1`. -/
def upperSlab : Set (FlatTorus 3) :=
  proj '' {x | x 2 ∈ Icc (1 / 2 : ℝ) 1}

/-- The distance of the third coordinate from the level zero. -/
def levelDist (q : FlatTorus 3) : ℝ :=
  ‖(show UnitAddTorus (Fin 3) from q) 2‖

/-- The distance of the third coordinate from the level zero is continuous. -/
theorem continuous_levelDist : Continuous levelDist :=
  continuous_norm.comp
    (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) (2 : Fin 3))

/-- On the slab `0 ≤ q₂ ≤ 1/2` the distance is the third coordinate. -/
theorem levelDist_proj_of_le {x : EuclideanSpace ℝ (Fin 3)} (h : x 2 ∈ Icc (0 : ℝ) (1 / 2)) :
    levelDist (proj x) = x 2 := by
  show ‖((x 2 : ℝ) : AddCircle (1 : ℝ))‖ = x 2
  rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2
    (by rw [abs_of_nonneg h.1, abs_one]; exact h.2), abs_of_nonneg h.1]

/-- On the slab `1/2 ≤ q₂ ≤ 1` the distance is one less the third coordinate. -/
theorem levelDist_proj_of_ge {x : EuclideanSpace ℝ (Fin 3)} (h : x 2 ∈ Icc (1 / 2 : ℝ) 1) :
    levelDist (proj x) = 1 - x 2 := by
  show ‖((x 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 - x 2
  have e : ((x 2 : ℝ) : AddCircle (1 : ℝ)) = ((x 2 - 1 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  have ha : |x 2 - 1| = 1 - x 2 := by rw [abs_of_nonpos (by linarith [h.2])]; ring
  rw [e, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2
    (by rw [ha, abs_one]; linarith [h.1]), ha]

/-- A level torus is preconnected. -/
theorem isPreconnected_levelTorus (c : ℝ) : IsPreconnected (levelTorus c) := by
  refine IsPreconnected.image (Convex.isPreconnected ?_) _ continuous_proj.continuousOn
  exact convex_hyperplane (f := fun x : EuclideanSpace ℝ (Fin 3) => x 2)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ c

/-- The distance on a level torus. -/
theorem levelDist_eq_of_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 2)) {q : FlatTorus 3}
    (hq : q ∈ levelTorus c) : levelDist q = c := by
  obtain ⟨x, hx, rfl⟩ := hq
  have hx' : x 2 = c := hx
  rw [levelDist_proj_of_le (by rw [hx']; exact hc), hx']

/-- The two slabs meet exactly along the levels `0` and `1/2`. -/
theorem lowerSlab_inter_upperSlab :
    lowerSlab ∩ upperSlab = levelTorus 0 ∪ levelTorus (1 / 2) := by
  ext q
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
    have hx' : x 2 ∈ Icc (0 : ℝ) (1 / 2) := hx
    have hy' : y 2 ∈ Icc (1 / 2 : ℝ) 1 := hy
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 hxy 2
    have h1 : (n : ℝ) ≤ 0 := by rw [← hn]; linarith [hx'.2, hy'.1]
    have h2 : (-1 : ℝ) ≤ n := by rw [← hn]; linarith [hx'.1, hy'.2]
    have h1' : n ≤ 0 := by exact_mod_cast h1
    have h2' : -1 ≤ n := by exact_mod_cast h2
    obtain rfl | rfl : n = -1 ∨ n = 0 := by omega
    · refine Or.inl ⟨x, show x 2 = 0 from ?_, rfl⟩
      push_cast at hn
      linarith [hx'.1, hy'.2]
    · refine Or.inr ⟨x, show x 2 = 1 / 2 from ?_, rfl⟩
      push_cast at hn
      linarith [hx'.2, hy'.1]
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hx' : x 2 = 0 := hx
      refine ⟨⟨x, show x 2 ∈ Icc (0 : ℝ) (1 / 2) by rw [hx']; norm_num, rfl⟩,
        x + EuclideanSpace.single 2 1, show _ ∈ Icc (1 / 2 : ℝ) 1 by simp [hx']; norm_num,
        proj_add_single_one x 2⟩
    · have hx' : x 2 = 1 / 2 := hx
      exact ⟨⟨x, show x 2 ∈ Icc (0 : ℝ) (1 / 2) by rw [hx']; norm_num, rfl⟩,
        x, show x 2 ∈ Icc (1 / 2 : ℝ) 1 by rw [hx']; norm_num, rfl⟩

/-- The origin is on the level zero. -/
theorem zero_mem_levelTorus : proj (0 : EuclideanSpace ℝ (Fin 3)) ∈ levelTorus 0 :=
  ⟨0, rfl, rfl⟩

/-- The middle point of the third coordinate loop is on the level one half. -/
theorem single_mem_levelTorus :
    proj (EuclideanSpace.single 2 (1 / 2 : ℝ)) ∈ levelTorus (1 / 2) :=
  ⟨_, by simp, rfl⟩

/-- The character `exp (2 π i k q₂)` has the lift `k` times the distance on the lower slab and
minus this on the upper slab. -/
theorem torusPhase_single_eq_exp (k : ℤ) {q : FlatTorus 3} :
    (q ∈ lowerSlab →
        torusPhase (Pi.single (2 : Fin 3) k) q = Circle.exp (2 * π * (k * levelDist q))) ∧
      (q ∈ upperSlab →
        torusPhase (Pi.single (2 : Fin 3) k) q = Circle.exp (2 * π * (-(k * levelDist q)))) := by
  have key : ∀ x : EuclideanSpace ℝ (Fin 3), torusPhase (Pi.single (2 : Fin 3) k) (proj x) =
      Circle.exp (2 * π * (k * x 2)) := by
    intro x
    rw [torusPhase_proj, Circle.coe_exp, Finset.sum_eq_single (2 : Fin 3)]
    · simp; ring_nf
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key, levelDist_proj_of_le hx]
  · rintro ⟨x, hx, rfl⟩
    rw [key, levelDist_proj_of_ge hx]
    refine congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_eq_exp.2 ⟨k, ?_⟩)
    ring

/-- A circle-valued function `F` with lifts `f₁`, `f₂` on the two slabs winds along the third
coordinate circle by the jump `f₁ - f₂` at the level `1/2` less the jump at the level `0`. -/
theorem windingHom_coordSimplex_of_slab_lifts {F : FlatTorus 3 → ℂ}
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ}
    (hα : IsWindingHom F α) {f₁ f₂ : FlatTorus 3 → ℝ} (hc₁ : ContinuousOn f₁ lowerSlab)
    (hc₂ : ContinuousOn f₂ upperSlab) (h₁ : ∀ q ∈ lowerSlab, F q = Circle.exp (2 * π * f₁ q))
    (h₂ : ∀ q ∈ upperSlab, F q = Circle.exp (2 * π * f₂ q)) :
    (α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
      (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) : ℝ) =
      (f₁ (proj (EuclideanSpace.single 2 (1 / 2 : ℝ))) -
          f₂ (proj (EuclideanSpace.single 2 (1 / 2 : ℝ)))) -
        (f₁ (proj 0) - f₂ (proj 0)) := by
  set h := proj (EuclideanSpace.single (2 : Fin 3) (1 / 2 : ℝ)) with hh
  let p : ℝ → FlatTorus 3 := fun t => proj (t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hp : Continuous p := continuous_proj.comp (continuous_id.smul continuous_const)
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, p (min t (1 / 2)) ∈ lowerSlab ∧
      p (max t (1 / 2)) ∈ upperSlab := fun t ht =>
    ⟨⟨_, show _ ∈ Icc (0 : ℝ) (1 / 2) by simp; exact ht.1, rfl⟩,
      ⟨_, show _ ∈ Icc (1 / 2 : ℝ) 1 by simp; exact ⟨ht.2, by norm_num⟩, rfl⟩⟩
  have hs : ∀ s : stdSimplex ℝ (Fin 2), (s : Fin 2 → ℝ) 1 ∈ Icc (0 : ℝ) 1 := fun s =>
    mem_Icc_of_mem_stdSimplex s.2 1
  let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun s => f₁ (p (min ((s : Fin 2 → ℝ) 1) (1 / 2))) +
        f₂ (p (max ((s : Fin 2 → ℝ) 1) (1 / 2))) - f₂ h, by
      have hc : Continuous fun s : stdSimplex ℝ (Fin 2) => (s : Fin 2 → ℝ) 1 :=
        (continuous_apply 1).comp continuous_subtype_val
      exact ((hc₁.comp_continuous (hp.comp (hc.min continuous_const)) fun s => (hl _ (hs s)).1).add
        (hc₂.comp_continuous (hp.comp (hc.max continuous_const)) fun s => (hl _ (hs s)).2)).sub
          continuous_const⟩
  have hhalf : p (1 / 2) = h := congrArg proj (by ext i; fin_cases i <;> simp)
  have hu : h ∈ upperSlab := ⟨_, by simp; norm_num, rfl⟩
  have hl' : h ∈ lowerSlab := ⟨_, by simp, rfl⟩
  have hjump : Circle.exp (2 * π * f₁ h) = Circle.exp (2 * π * f₂ h) :=
    Subtype.ext ((h₁ h hl').symm.trans (h₂ h hu))
  have hθ : ∀ s, F (coordSimplex 2 0 s) = Complex.exp (2 * Real.pi * θ s * Complex.I) := by
    intro s
    have he : coordSimplex 2 0 s = p ((s : Fin 2 → ℝ) 1) := by
      show proj (0 + _) = _
      rw [zero_add]
    have hexp : ∀ a : ℝ, Complex.exp (2 * Real.pi * a * Complex.I) = Circle.exp (2 * π * a) :=
      fun a => by rw [Circle.coe_exp]; push_cast; ring_nf
    rw [he, hexp]
    set t := (s : Fin 2 → ℝ) 1 with ht
    show F (p t) = Circle.exp (2 * π * (f₁ (p (min t (1 / 2))) + f₂ (p (max t (1 / 2))) - f₂ h))
    rcases le_total t (1 / 2) with htle | htge
    · rw [max_eq_right htle, min_eq_left htle, hhalf, add_sub_cancel_right]
      exact h₁ _ (min_eq_left htle ▸ (hl t (hs s)).1)
    · rw [max_eq_left htge, min_eq_right htge, hhalf,
        h₂ _ (max_eq_left htge ▸ (hl t (hs s)).2)]
      refine congrArg (fun z : Circle => (z : ℂ)) ?_
      rw [show 2 * π * (f₁ h + f₂ (p t) - f₂ h) =
        2 * π * f₁ h + 2 * π * f₂ (p t) - 2 * π * f₂ h by ring, Circle.exp_sub, Circle.exp_add,
        hjump, mul_div_cancel_left]
  rw [hα.2.2 _ θ (coordSimplex_vertex 2 0) hθ]
  have h0 : p 0 = proj 0 := by simp [p]
  have h1 : p 1 = proj 0 := by
    have e := proj_add_single_one (0 : EuclideanSpace ℝ (Fin 3)) 2
    rw [zero_add] at e
    simpa [p] using e
  have hv1 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by simp [stdSimplex.vertex]
  have hv0 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by simp [stdSimplex.vertex]
  show (f₁ (p (min _ (1 / 2))) + f₂ (p (max _ (1 / 2))) - f₂ h) -
    (f₁ (p (min _ (1 / 2))) + f₂ (p (max _ (1 / 2))) - f₂ h) = _
  rw [hv1, hv0, min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
    max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2), hhalf, h0, h1]
  ring

/-- Every continuous function of modulus one on the torus has a winding homomorphism. -/
theorem exists_isWindingHom {F : FlatTorus 3 → ℂ} (hF : Continuous F) (h1 : ∀ q, ‖F q‖ = 1) :
    ∃ α, IsWindingHom F α := by
  obtain ⟨αc, hαc, -⟩ := exists_windingHom_circle_coe
  have hw : IsWindingHom (fun z : Circle => (z : ℂ)) αc :=
    ⟨continuous_subtype_val, Circle.norm_coe, hαc⟩
  exact ⟨_, hw.comp_continuousMap
    (⟨fun q => ⟨F q, mem_sphere_zero_iff_norm.2 (h1 q)⟩, hF.subtype_mk _⟩ :
      C(FlatTorus 3, Circle))⟩

/-- The pillowcase field is a relative vector field. -/
theorem isRelativeVectorField_pillowField :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3)
      (SeibergWitten.pillowField : (q : FlatTorus 3) → TangentSpace (𝓡 3) q) :=
  ⟨contMDiff_pillowField.continuous, pillowField_ne_zero, fun q hq => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (notMem_empty q)⟩

/-- The class of the first coordinate field. -/
abbrev frameClass : Manifold.VectorFieldClass (𝓡 3) (FlatTorus 3) :=
  Manifold.VectorFieldClass.mk (torusFrame 0)
    (SmoothEulerStructure.isRelativeVectorField_frame isLocalFrameOn_torusFrame 0)

/-- The class of the pillowcase field. -/
abbrev pillowClass : Manifold.VectorFieldClass (𝓡 3) (FlatTorus 3) :=
  Manifold.VectorFieldClass.mk SeibergWitten.pillowField isRelativeVectorField_pillowField

/-- The empty family of circles. -/
abbrev noCircles : Fin 0 → Circle → FlatTorus 3 :=
  Fin.elim0

/-- The function on the points of the two slab boundaries with value zero on the level zero and
`m` elsewhere. -/
abbrev slabDomain (m : ℤ) (q : FlatTorus 3) : ℤ :=
  if levelDist q = 0 then 0 else m

variable {e : Fin 3 → (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (ho : ∀ q, ((he.toBasisAt (mem_univ q)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = (orientation 3).toFun q)
  {θ : FlatTorus 3 → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ q, ‖θ q‖ = 1)
  {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
  (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
  (hu0 : ∀ q, u q ≠ 0)
include ho hθ hθ1 hus hu0

/-- For a field homologous to a coordinate field the degree is zero. -/
theorem degree_of_homologous_frame (j : Fin 3)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u (torusFrame j)) :
    SeibergWitten.IsTuraevClass.degree (orientation 3) he θ u = 0 := by
  borelize (FlatTorus 3)
  have : LocallyConnectedSpace (FlatTorus 3) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have hs : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun q => (⟨q, torusFrame j q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) :=
    contMDiff_torusFrame j
  have h0 : ∀ q, torusFrame j q ≠ 0 := fun q =>
    (SmoothEulerStructure.isRelativeVectorField_frame isLocalFrameOn_torusFrame j).2.1 q
  exact ((SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_homologous (orientation 3) he ho hθ
    hθ1 hus hu0 hs h0 h).trans (SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_frames
      (orientation 3) he ho isLocalFrameOn_torusFrame (orientation_torusFrame 3) hθ hθ1 hs
      h0)).trans
    (SeibergWitten.integral_wedgeOne_halfChernForm_of_direction_const (orientation 3)
      isLocalFrameOn_torusFrame (angularForm (𝓡 3) θ) (torusFrame j) (Pi.single j 1)
      fun y => congrFun (SeibergWitten.direction_frame_eq isLocalFrameOn_torusFrame j) y)

/-- For a field homologous to the pillowcase field the degree is twice the winding number along
the third coordinate circle. -/
theorem degree_eq_two_mul_windingHom
    (h : SmoothEulerStructure.Homologous (𝓡 3) u pillowField)
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ}
    (hα : IsWindingHom θ α) :
    SeibergWitten.IsTuraevClass.degree (orientation 3) he θ u =
      2 * (α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) : ℝ) := by
  borelize (FlatTorus 3)
  have : LocallyConnectedSpace (FlatTorus 3) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  refine ((SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_homologous (orientation 3) he ho
    hθ hθ1 hus hu0 contMDiff_pillowField pillowField_ne_zero h).trans
      (SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_frames (orientation 3) he ho
        isLocalFrameOn_torusFrame (orientation_torusFrame 3) hθ hθ1 contMDiff_pillowField
        pillowField_ne_zero)).trans ?_
  rw [integral_wedgeOne_angularForm_halfChernForm_pillowField isLocalFrameOn_torusFrame
      (((contMDiff_iff_contDiff_comp_proj θ).1 hθ).of_le (by simp)) hα, integral_pillowJacobian]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- For a field homologous to the pillowcase field the degree is twice the jump at the level one
half less the jump at the level zero of lifts on the two slabs. -/
theorem degree_of_homologous_pillowField
    (h : SmoothEulerStructure.Homologous (𝓡 3) u pillowField) {f₁ f₂ : FlatTorus 3 → ℝ}
    (hc₁ : ContinuousOn f₁ lowerSlab) (hc₂ : ContinuousOn f₂ upperSlab)
    (h₁ : ∀ q ∈ lowerSlab, θ q = Circle.exp (2 * π * f₁ q))
    (h₂ : ∀ q ∈ upperSlab, θ q = Circle.exp (2 * π * f₂ q)) :
    SeibergWitten.IsTuraevClass.degree (orientation 3) he θ u =
      2 * ((f₁ (proj (EuclideanSpace.single 2 (1 / 2 : ℝ))) -
          f₂ (proj (EuclideanSpace.single 2 (1 / 2 : ℝ)))) -
        (f₁ (proj 0) - f₂ (proj 0))) := by
  obtain ⟨α, hα⟩ := exists_isWindingHom hθ.continuous hθ1
  rw [degree_eq_two_mul_windingHom he ho hθ hθ1 hus hu0 h hα,
    windingHom_coordSimplex_of_slab_lifts hα hc₁ hc₂ h₁ h₂]

end FlatTorus

end Manifold
