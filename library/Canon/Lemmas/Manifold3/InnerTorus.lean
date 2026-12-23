/-
A compressible torus: the torus of radius 1/2 inside the solid torus, with its meridian disc.
-/
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.Manifold3.CircleLoop
import Canon.Lemmas.Surface.Circle

/-!
# The torus of radius `1 / 2` in the solid torus is compressible

The solid torus is `D² × S¹`, that is `Metric.closedBall (0 : ℂ) 1 × Circle`.  Inside it lies the
torus `innerTorus = {(z, w) | ‖z‖ = 1 / 2}`, parallel to the boundary torus `{‖z‖ = 1}`.  The
disc `meridianDisc : z ↦ (z / 2, 1)` is embedded, meets the torus exactly along its boundary
circle, and this circle, the meridian `u ↦ (u / 2, 1)`, is not null-homotopic in the torus
although it is in the solid torus.  So the torus is compressible, in the loop form and in the
form that asks for injectivity on fundamental groups.

## Main statements

* `Manifold3.InnerTorus.isEmbedding_meridianDisc`, `meridianDisc_preimage`: the compressing disc.
* `Manifold3.InnerTorus.not_nullhomotopic_meridianLoop`: its boundary is essential in the torus.
* `Manifold3.InnerTorus.not_nullhomotopic_of_range_eq`: so is every parametrisation of it.
* `Manifold3.InnerTorus.nullhomotopic_val_comp_meridianLoop`: it dies in the solid torus.
* `Manifold3.InnerTorus.not_injective_map_fundamentalGroup`: the inclusion of the torus is not
  injective on fundamental groups.
* `Manifold3.InnerTorus.homeomorphTorus`: the torus is homeomorphic to `Circle × Circle`.
-/

open Topology unitInterval

namespace Manifold3

namespace InnerTorus

/-- The torus of radius `1 / 2` in the solid torus `D² × S¹`. -/
def innerTorus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) :=
  {p | ‖(p.1 : ℂ)‖ = 1 / 2}

/-- The meridian disc `z ↦ (z / 2, 1)` of the solid torus, of radius `1 / 2`. -/
noncomputable def meridianDisc :
    C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1 × Circle) where
  toFun z := (⟨(z : ℂ) / 2, by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
    linarith⟩, 1)
  continuous_toFun := by fun_prop

theorem meridianDisc_apply_fst (z : Metric.closedBall (0 : ℂ) 1) :
    ((meridianDisc z).1 : ℂ) = (z : ℂ) / 2 := rfl

theorem meridianDisc_apply_snd (z : Metric.closedBall (0 : ℂ) 1) : (meridianDisc z).2 = 1 := rfl

/-- The meridian disc is injective. -/
theorem injective_meridianDisc : Function.Injective meridianDisc := by
  intro z z' h
  have h1 : ((meridianDisc z).1 : ℂ) = ((meridianDisc z').1 : ℂ) := by rw [h]
  rw [meridianDisc_apply_fst, meridianDisc_apply_fst] at h1
  apply Subtype.ext
  have h2 : (z : ℂ) = 2 * ((z : ℂ) / 2) := by ring
  rw [h2, h1]
  ring

/-- The meridian disc is a topological embedding of the closed unit disc. -/
theorem isEmbedding_meridianDisc : IsEmbedding meridianDisc :=
  (meridianDisc.continuous.isClosedEmbedding injective_meridianDisc).isEmbedding

/-- The meridian disc meets the torus of radius `1 / 2` exactly along its boundary circle. -/
theorem meridianDisc_preimage :
    meridianDisc ⁻¹' innerTorus = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  ext z
  change ‖((meridianDisc z).1 : ℂ)‖ = 1 / 2 ↔ ‖(z : ℂ)‖ = 1
  rw [meridianDisc_apply_fst, norm_div, Complex.norm_ofNat]
  constructor <;> intro h <;> linarith

/-- The boundary circle of the meridian disc, as a loop in the torus: `u ↦ (u / 2, 1)`. -/
noncomputable def meridianLoop : C(Circle, innerTorus) where
  toFun u := ⟨meridianDisc ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, by
    have h : (⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ :
        Metric.closedBall (0 : ℂ) 1) ∈ meridianDisc ⁻¹' innerTorus := by
      rw [meridianDisc_preimage]
      exact Circle.norm_coe u
    exact h⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact meridianDisc.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)

theorem meridianLoop_coe (u : Circle) :
    (meridianLoop u : Metric.closedBall (0 : ℂ) 1 × Circle) =
      meridianDisc ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ := rfl

/-- The angular coordinate `(z, w) ↦ 2 z` of the disc factor, a retraction of the torus onto
the circle. -/
noncomputable def angle : C(innerTorus, Circle) where
  toFun p := ⟨2 * ((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ), by
    have hp : ‖((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1 / 2 := p.2
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_mul, Complex.norm_ofNat, hp]
    norm_num⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

theorem angle_coe (p : innerTorus) :
    (angle p : ℂ) = 2 * ((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) := rfl

theorem angle_meridianLoop (u : Circle) : angle (meridianLoop u) = u := by
  apply Circle.ext
  rw [angle_coe, meridianLoop_coe, meridianDisc_apply_fst]
  ring

/-- The boundary circle of the meridian disc is not null-homotopic in the torus. -/
theorem not_nullhomotopic_meridianLoop : ¬ meridianLoop.Nullhomotopic :=
  Circle.not_nullhomotopic_of_comp_eq_id meridianLoop angle angle_meridianLoop

/-- The meridian loop is injective, hence an embedding of the circle in the torus. -/
theorem isEmbedding_meridianLoop : IsEmbedding meridianLoop := by
  refine (meridianLoop.continuous.isClosedEmbedding ?_).isEmbedding
  intro u v h
  have := congrArg angle h
  rwa [angle_meridianLoop, angle_meridianLoop] at this

/-- No parametrisation of the boundary circle of the meridian disc by an embedding of the circle
is null-homotopic in the torus. -/
theorem not_nullhomotopic_of_range_eq (γ : C(Circle, innerTorus)) (hγ : IsEmbedding γ)
    (h : Set.range γ = Set.range meridianLoop) : ¬ γ.Nullhomotopic := by
  intro hn
  -- `meridianLoop = γ ∘ φ` with `φ = γ⁻¹ ∘ meridianLoop` continuous
  let e := hγ.toHomeomorph
  have hmem : ∀ u, meridianLoop u ∈ Set.range γ := fun u => h ▸ Set.mem_range_self u
  let φ : C(Circle, Circle) :=
    ⟨fun u => e.symm ⟨meridianLoop u, hmem u⟩,
      e.symm.continuous.comp (Continuous.subtype_mk meridianLoop.continuous _)⟩
  have hφ : γ.comp φ = meridianLoop := by
    ext1 u
    have h1 : e (e.symm ⟨meridianLoop u, hmem u⟩) = ⟨meridianLoop u, hmem u⟩ :=
      e.apply_symm_apply _
    have h2 : (e (e.symm ⟨meridianLoop u, hmem u⟩) : innerTorus) = meridianLoop u := by rw [h1]
    exact h2
  exact not_nullhomotopic_meridianLoop (hφ ▸ hn.comp_left φ)

/-- The boundary circle of the meridian disc is null-homotopic in the solid torus. -/
theorem nullhomotopic_val_comp_meridianLoop :
    ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(innerTorus, Metric.closedBall (0 : ℂ) 1 × Circle)).comp meridianLoop).Nullhomotopic :=
  ContinuousMap.nullhomotopic_of_extends_closedBall _ meridianDisc fun _ => rfl

/-- The base point `(1 / 2, 1)` of the torus. -/
noncomputable def basePoint : innerTorus := meridianLoop 1

/-- The boundary circle of the meridian disc as a loop based at `(1 / 2, 1)`:
`t ↦ (exp (2 π i t) / 2, 1)`. -/
noncomputable def meridianPath : Path basePoint basePoint where
  toFun t := meridianLoop (Circle.exp (2 * Real.pi * t))
  continuous_toFun := by fun_prop
  source' := by simp [basePoint]
  target' := by simp [basePoint]

/-- The based meridian loop is not homotopic to the constant loop in the torus. -/
theorem not_homotopic_meridianPath_refl : ¬ meridianPath.Homotopic (Path.refl basePoint) :=
  Path.not_homotopic_refl_of_circle_exp meridianPath angle fun _ => angle_meridianLoop _

/-- The based meridian loop is homotopic to the constant loop in the solid torus. -/
theorem homotopic_map_meridianPath_refl :
    (meridianPath.map continuous_subtype_val).Homotopic
      (Path.refl (basePoint : Metric.closedBall (0 : ℂ) 1 × Circle)) := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  let b : Metric.closedBall (0 : ℂ) 1 :=
    ⟨((1 : Circle) : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe 1).le⟩
  let q : Path b b :=
    { toFun := fun t => ⟨(Circle.exp (2 * Real.pi * t) : ℂ),
        mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
      continuous_toFun := by fun_prop
      source' := by simp [b]
      target' := by simp [b] }
  have hq : q.Homotopic (Path.refl b) := SimplyConnectedSpace.paths_homotopic _ _
  exact hq.map meridianDisc

/-- The inclusion of the torus of radius `1 / 2` in the solid torus is not injective on
fundamental groups: the class of the meridian is a non-trivial element of the kernel. -/
theorem not_injective_map_fundamentalGroup :
    ¬ Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(innerTorus, Metric.closedBall (0 : ℂ) 1 × Circle)) basePoint) :=
  FundamentalGroup.not_injective_map_of_path _ meridianPath not_homotopic_meridianPath_refl
    homotopic_map_meridianPath_refl

/-- The core circle `{0} × S¹` of the solid torus. -/
def core : Set (Metric.closedBall (0 : ℂ) 1 × Circle) :=
  {p | (p.1 : ℂ) = 0}

/-- A continuous map from a preconnected space into the union of the torus of radius `1 / 2`
and the core circle takes all its values in the torus or all its values in the core. -/
theorem forall_mem_innerTorus_or_forall_mem_core {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {f : X → Metric.closedBall (0 : ℂ) 1 × Circle} (hf : Continuous f)
    (h : ∀ x, f x ∈ innerTorus ∪ core) : (∀ x, f x ∈ innerTorus) ∨ ∀ x, f x ∈ core := by
  have hval : ∀ x, ‖((f x).1 : ℂ)‖ = 1 / 2 ∨ ‖((f x).1 : ℂ)‖ = 0 := by
    intro x
    rcases h x with hx | hx
    · exact Or.inl hx
    · right
      have hx' : ((f x).1 : ℂ) = 0 := hx
      rw [hx', norm_zero]
  have hcont : Continuous fun x => ‖((f x).1 : ℂ)‖ := by fun_prop
  by_contra hno
  rw [not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  push Not at h1 h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have ha0 : ‖((f a).1 : ℂ)‖ = 0 := (hval a).resolve_left ha
  have hb1 : ‖((f b).1 : ℂ)‖ = 1 / 2 := by
    rcases hval b with h' | h'
    · exact h'
    · exact absurd (norm_eq_zero.1 h') hb
  have hmem : (1 / 4 : ℝ) ∈ Set.Icc ‖((f a).1 : ℂ)‖ ‖((f b).1 : ℂ)‖ := by
    rw [ha0, hb1]
    constructor <;> norm_num
  obtain ⟨c, hc⟩ := intermediate_value_univ a b hcont hmem
  have hc' : ‖((f c).1 : ℂ)‖ = 1 / 4 := hc
  rcases hval c with h' | h' <;> rw [hc'] at h' <;> norm_num at h'

/-- The radial projection `(z, w) ↦ (z / (2 ‖z‖), w)` of the solid torus without its core onto
the torus of radius `1 / 2`; on the core it takes the value `(0, w)`. -/
noncomputable def radial (p : Metric.closedBall (0 : ℂ) 1 × Circle) :
    Metric.closedBall (0 : ℂ) 1 × Circle :=
  (⟨(p.1 : ℂ) / (2 * ‖(p.1 : ℂ)‖), by
    rw [mem_closedBall_zero_iff, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      norm_norm]
    by_cases h0 : ‖(p.1 : ℂ)‖ = 0
    · rw [h0]
      simp
    · rw [div_le_one (by positivity)]
      have := norm_nonneg (p.1 : ℂ)
      linarith⟩, p.2)

theorem radial_fst (p : Metric.closedBall (0 : ℂ) 1 × Circle) :
    ((radial p).1 : ℂ) = (p.1 : ℂ) / (2 * ‖(p.1 : ℂ)‖) := rfl

theorem radial_snd (p : Metric.closedBall (0 : ℂ) 1 × Circle) : (radial p).2 = p.2 := rfl

/-- Off the core, the radial projection takes its values in the torus of radius `1 / 2`. -/
theorem radial_mem_innerTorus {p : Metric.closedBall (0 : ℂ) 1 × Circle} (hp : (p.1 : ℂ) ≠ 0) :
    radial p ∈ innerTorus := by
  have h0 : ‖(p.1 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 hp
  change ‖((radial p).1 : ℂ)‖ = 1 / 2
  rw [radial_fst, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_norm]
  field_simp

/-- The radial projection fixes the torus of radius `1 / 2`. -/
theorem radial_eq_self {p : Metric.closedBall (0 : ℂ) 1 × Circle} (hp : p ∈ innerTorus) :
    radial p = p := by
  have hp' : ‖(p.1 : ℂ)‖ = 1 / 2 := hp
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [radial_fst, hp']
  push_cast
  ring

/-- The radial projection is continuous along every continuous map that misses the core. -/
theorem continuous_radial_comp {X : Type*} [TopologicalSpace X]
    {f : X → Metric.closedBall (0 : ℂ) 1 × Circle} (hf : Continuous f)
    (h0 : ∀ x, ((f x).1 : ℂ) ≠ 0) : Continuous fun x => radial (f x) := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have : ‖((f x).1 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 (h0 x)
  exact mul_ne_zero two_ne_zero (by exact_mod_cast this)

/-- The projection `(z, w) ↦ (0, w)` of the solid torus onto its core circle. -/
noncomputable def toCore (p : Metric.closedBall (0 : ℂ) 1 × Circle) :
    Metric.closedBall (0 : ℂ) 1 × Circle :=
  (⟨0, mem_closedBall_zero_iff.2 (by simp)⟩, p.2)

theorem toCore_mem_core (p : Metric.closedBall (0 : ℂ) 1 × Circle) : toCore p ∈ core := rfl

theorem toCore_eq_self {p : Metric.closedBall (0 : ℂ) 1 × Circle} (hp : p ∈ core) :
    toCore p = p :=
  Prod.ext (Subtype.ext (Eq.symm hp)) rfl

theorem continuous_toCore : Continuous toCore := by
  unfold toCore
  fun_prop

/-- The angular coordinate on the union of the torus of radius `1 / 2` and the core circle:
`(z, w) ↦ 2 z + (1 - 2 ‖z‖)`, which is `2 z` on the torus and `1` on the core. -/
noncomputable def angleWithCore : C(↥(innerTorus ∪ core), Circle) where
  toFun p := ⟨2 * ((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) +
      ((1 - 2 * ‖((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ : ℝ) : ℂ), by
    refine mem_sphere_zero_iff_norm.2 ?_
    rcases p.2 with hp | hp
    · have hp' : ‖((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1 / 2 := hp
      rw [hp']
      norm_num
      rw [hp']
      norm_num
    · have hp' : ((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) = 0 := hp
      rw [hp']
      simp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- On the torus of radius `1 / 2` the angular coordinate with core is the angular coordinate
of the torus. -/
theorem angleWithCore_inclusion (p : innerTorus) :
    angleWithCore (Set.inclusion Set.subset_union_left p) = angle p := by
  apply Circle.ext
  have hp' : ‖((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1 / 2 := p.2
  change 2 * ((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) +
      ((1 - 2 * ‖((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ : ℝ) : ℂ) = _
  rw [hp', angle_coe]
  norm_num

/-- The inclusion of the union of the torus of radius `1 / 2` and the core circle in the solid
torus is not injective on fundamental groups at the base point `(1 / 2, 1)`. -/
theorem not_injective_map_fundamentalGroup_union_core :
    ¬ Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(innerTorus ∪ core), Metric.closedBall (0 : ℂ) 1 × Circle))
      (Set.inclusion Set.subset_union_left basePoint)) := by
  refine FundamentalGroup.not_injective_map_of_path _
    (meridianPath.map (continuous_inclusion Set.subset_union_left)) ?_ ?_
  · exact Path.not_homotopic_refl_of_circle_exp _ angleWithCore fun t => by
      change angleWithCore (Set.inclusion Set.subset_union_left (meridianPath t)) = _
      rw [angleWithCore_inclusion]
      exact angle_meridianLoop _
  · exact homotopic_map_meridianPath_refl

/-- The torus is homeomorphic to `Circle × Circle`, by `(z, w) ↦ (2 z, w)`. -/
noncomputable def homeomorphTorus : innerTorus ≃ₜ Circle × Circle where
  toFun p := (angle p, (p : Metric.closedBall (0 : ℂ) 1 × Circle).2)
  invFun q := ⟨(⟨(q.1 : ℂ) / 2, by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat, Circle.norm_coe]
    norm_num⟩, q.2), by
    change ‖(q.1 : ℂ) / 2‖ = 1 / 2
    rw [norm_div, Complex.norm_ofNat, Circle.norm_coe]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (angle p : ℂ) / 2 = _
      rw [angle_coe]
      ring
    · rfl
  right_inv q := by
    apply Prod.ext
    · apply Circle.ext
      change 2 * ((q.1 : ℂ) / 2) = _
      ring
    · rfl
  continuous_toFun := by
    refine Continuous.prodMk angle.continuous ?_
    exact continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ continuous_snd
    refine Continuous.subtype_mk ?_ _
    fun_prop

end InnerTorus

end Manifold3
