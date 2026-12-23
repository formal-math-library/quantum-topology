/-
Spaces that are not homeomorphic: the 2-sphere, the closed disc, and products with the circle.
-/
import Canon.Lemmas.Manifold3.CircleLoop
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Topology.Separating
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The sphere, the disc and products with the circle are pairwise not homeomorphic

The standard 2-sphere is `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` and the standard disc is
`Metric.closedBall (0 : ℂ) 1`.  These lemmas serve tests that must tell a sphere from a disc and
both from a torus or an annulus.

## Main statements

* `Metric.not_contractibleSpace_sphere_compl_pair`: the 2-sphere minus two points is not
  contractible.
* `Metric.contractibleSpace_closedBall_compl_pair`: the closed disc minus the two boundary points
  `1` and `-1` is contractible.
* `Metric.isEmpty_homeomorph_closedBall_sphere`: the closed disc is not homeomorphic to the
  2-sphere.
* `Circle.not_simplyConnectedSpace_prod`: `X × S¹` is not simply connected for nonempty `X`.
* `Circle.isEmpty_homeomorph_prod_sphere`, `Circle.isEmpty_homeomorph_prod_closedBall`: `X × S¹` is
  homeomorphic neither to the 2-sphere nor to the closed disc.
-/

open Metric Set Topology

namespace Metric

/-- The unit sphere of `ℝ³` with two distinct points removed is not contractible: it retracts onto
a circle around one of the punctures. -/
theorem not_contractibleSpace_sphere_compl_pair
    {a b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hab : a ≠ b) :
    ¬ ContractibleSpace ↥(({a, b} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ) := by
  intro hc
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  set φ := stereographic' 2 a with hφ
  have hsrc : φ.source = {a}ᶜ := stereographic'_source a
  have htgt : φ.target = univ := stereographic'_target a
  set b' := φ b with hb'
  have hbsrc : b ∈ φ.source := by
    rw [hsrc]
    exact fun h => hab h.symm
  -- the circle around the puncture `b`
  have hγmem : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ b' →
      φ.symm y ∈ ({a, b} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ := by
    intro y hy h
    have hys : φ.symm y ∈ φ.source := φ.map_target (by rw [htgt]; trivial)
    rcases h with h | h
    · rw [hsrc] at hys
      exact hys h
    · apply hy
      have : φ (φ.symm y) = y := φ.right_inv (by rw [htgt]; trivial)
      rw [← this, h]
  let v : Circle → EuclideanSpace ℝ (Fin 2) := fun z => !₂[(z : ℂ).re, (z : ℂ).im]
  have hv : Continuous v := by
    have : Continuous fun z : Circle => (![(z : ℂ).re, (z : ℂ).im] : Fin 2 → ℝ) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact Complex.continuous_re.comp continuous_subtype_val
      · exact Complex.continuous_im.comp continuous_subtype_val
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp this
  have hv0 : ∀ z, v z ≠ 0 := by
    intro z h
    have h0 := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) h) 0
    have h1 := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) h) 1
    have : (z : ℂ) = 0 := Complex.ext (by simpa [v] using h0) (by simpa [v] using h1)
    exact z.coe_ne_zero this
  let γ : C(Circle, ↥(({a, b} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ)) :=
    ⟨fun z => ⟨φ.symm (b' + v z), hγmem _ (by simpa using hv0 z)⟩, by
      refine Continuous.subtype_mk ?_ _
      have := φ.continuousOn_symm
      rw [htgt] at this
      exact (continuousOn_univ.1 this).comp (continuous_const.add hv)⟩
  -- the retraction
  have hne : ∀ x : ↥(({a, b} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ),
      φ x - b' ≠ 0 := by
    intro x h
    have hx := x.2
    have hxs : (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ φ.source := by
      rw [hsrc]
      exact fun h' => hx (Or.inl h')
    have : (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = b :=
      φ.injOn hxs hbsrc (sub_eq_zero.1 h)
    exact hx (Or.inr this)
  let c : EuclideanSpace ℝ (Fin 2) → ℂ := fun y => ⟨y 0, y 1⟩
  have hcont : Continuous c := by
    have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 0 := by fun_prop
    have h1 : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 1 := by fun_prop
    exact ((Complex.continuous_ofReal.comp h0).add
      ((Complex.continuous_ofReal.comp h1).mul (continuous_const (y := Complex.I)))).congr
      (fun y => by apply Complex.ext <;> simp [c])
  have hc0 : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 → c y ≠ 0 := by
    intro y hy h
    apply hy
    ext i
    fin_cases i
    · simpa [c] using congrArg Complex.re h
    · simpa [c] using congrArg Complex.im h
  have hcv : ∀ z : Circle, c (v z) = z := by
    intro z
    apply Complex.ext <;> simp [c, v]
  let r : C(↥(({a, b} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ), Circle) :=
    ⟨fun x => ⟨c (φ x - b') / ‖c (φ x - b')‖, by
        refine mem_sphere_zero_iff_norm.2 ?_
        rw [norm_div, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.2 (hc0 _ (hne x)))]⟩, by
      refine Continuous.subtype_mk ?_ _
      have hφc : Continuous fun x : ↥(({a, b} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ) =>
          φ x := by
        refine φ.continuousOn.comp_continuous continuous_subtype_val ?_
        intro x
        rw [hsrc]
        exact fun h' => x.2 (Or.inl h')
      have h1 : Continuous fun x : ↥(({a, b} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ) =>
          c (φ x - b') := hcont.comp (hφc.sub continuous_const)
      refine h1.div (Complex.continuous_ofReal.comp h1.norm) ?_
      intro x
      exact_mod_cast norm_ne_zero_iff.2 (hc0 _ (hne x))⟩
  have hrγ : ∀ z, r (γ z) = z := by
    intro z
    apply Circle.ext
    change c (φ (φ.symm (b' + v z)) - b') / ‖c (φ (φ.symm (b' + v z)) - b')‖ = z
    rw [φ.right_inv (by rw [htgt]; trivial), add_sub_cancel_left, hcv, Circle.norm_coe]
    simp
  exact Circle.not_nullhomotopic_of_comp_eq_id γ r hrγ
    ((id_nullhomotopic _).comp_left γ)

/-- The closed unit disc of `ℂ` with the two boundary points `1` and `-1` removed is star-shaped
about the origin. -/
theorem starConvex_closedBall_diff_pair :
    StarConvex ℝ (0 : ℂ) (closedBall (0 : ℂ) 1 \ {1, -1}) := by
  intro x hx a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  have hx1' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx1
  simp only [smul_zero, zero_add]
  have hb1 : b ≤ 1 := by linarith
  have hn : ‖b • x‖ ≤ b := by
    rw [norm_smul, Real.norm_of_nonneg hb]
    nlinarith
  refine ⟨mem_closedBall_zero_iff.2 (hn.trans hb1), ?_⟩
  rcases eq_or_lt_of_le hb1 with h | h
  · subst h
    simpa using hx2
  · intro hmem
    have : ‖b • x‖ = 1 := by
      rcases hmem with h1 | h1
      · rw [h1]; simp
      · rw [mem_singleton_iff] at h1
        rw [h1]; simp
    linarith

/-- The closed unit disc minus the two boundary points `1` and `-1` is contractible. -/
theorem contractibleSpace_closedBall_compl_pair :
    ContractibleSpace ↥(({⟨1, by simp⟩, ⟨-1, by simp⟩} : Set (closedBall (0 : ℂ) 1))ᶜ) := by
  have h1 : ContractibleSpace ↥(closedBall (0 : ℂ) 1 \ {1, -1}) :=
    starConvex_closedBall_diff_pair.contractibleSpace ⟨0, by simp⟩
  have himg : (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ''
      ({⟨1, by simp⟩, ⟨-1, by simp⟩} : Set (closedBall (0 : ℂ) 1))ᶜ =
      closedBall (0 : ℂ) 1 \ {1, -1} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.2, ?_⟩
      intro h
      apply hw
      rcases h with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h
    · rintro ⟨hz, hz'⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      intro h
      apply hz'
      rcases h with h | h
      · left; exact congrArg Subtype.val h
      · right; exact congrArg Subtype.val h
  have e := (IsEmbedding.subtypeVal (p := fun z : ℂ => z ∈ closedBall (0 : ℂ) 1)).homeomorphImage
    ({⟨1, by simp⟩, ⟨-1, by simp⟩} : Set (closedBall (0 : ℂ) 1))ᶜ
  exact (e.trans (Homeomorph.setCongr himg)).contractibleSpace

/-- The closed unit disc of `ℂ` is not homeomorphic to the unit sphere of `ℝ³`: removing two
suitable points from the disc leaves a contractible space, which never happens for the sphere. -/
theorem isEmpty_homeomorph_closedBall_sphere :
    IsEmpty (closedBall (0 : ℂ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => ?_⟩
  have hpq : (⟨1, by simp⟩ : closedBall (0 : ℂ) 1) ≠ ⟨-1, by simp⟩ := by
    intro h
    have h' : (1 : ℂ) = -1 := congrArg Subtype.val h
    norm_num at h'
  have hc := contractibleSpace_closedBall_compl_pair
  have himg : e '' ({⟨1, by simp⟩, ⟨-1, by simp⟩} : Set (closedBall (0 : ℂ) 1))ᶜ =
      ({e ⟨1, by simp⟩, e ⟨-1, by simp⟩} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ := by
    rw [image_compl_eq e.bijective, image_pair]
  have e' := (e.image ({⟨1, by simp⟩, ⟨-1, by simp⟩} : Set (closedBall (0 : ℂ) 1))ᶜ).trans
    (Homeomorph.setCongr himg)
  exact not_contractibleSpace_sphere_compl_pair (fun h => hpq (e.injective h))
    e'.symm.contractibleSpace

end Metric

namespace Circle

/-- The product of a nonempty space with the circle is not simply connected. -/
theorem not_simplyConnectedSpace_prod (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ¬ SimplyConnectedSpace (X × Circle) := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let p : Path ((x₀, 1) : X × Circle) (x₀, 1) :=
    { toFun := fun t => (x₀, Circle.exp (2 * Real.pi * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  exact Path.not_homotopic_refl_of_circle_exp p ⟨Prod.snd, continuous_snd⟩ (fun _ => rfl)
    (SimplyConnectedSpace.paths_homotopic _ _)

/-- No product of a nonempty space with the circle is homeomorphic to the 2-sphere. -/
theorem isEmpty_homeomorph_prod_sphere (X : Type*) [TopologicalSpace X] [Nonempty X] :
    IsEmpty (X × Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => ?_⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact not_simplyConnectedSpace_prod X e.toHomotopyEquiv.simplyConnectedSpace

/-- No product of a nonempty space with the circle is homeomorphic to the closed disc. -/
theorem isEmpty_homeomorph_prod_closedBall (X : Type*) [TopologicalSpace X] [Nonempty X] :
    IsEmpty (X × Circle ≃ₜ closedBall (0 : ℂ) 1) := by
  refine ⟨fun e => ?_⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  exact not_contractibleSpace_prod X e.contractibleSpace

end Circle
