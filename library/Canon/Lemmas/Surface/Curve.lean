/-
Properties and examples of simple closed curves, curves bounding a disc, contractible curves,
multicurves, isotopy of curves and isotopy classes of multicurves.
-/
import Canon.Surface.Multicurve
import Canon.Knot.Ambient
import Canon.Lemmas.Surface.Circle
import Mathlib.Topology.Homotopy.Basic

/-!
# Lemmas on curves and multicurves

Basic properties of the notions of `Canon.Surface.Curve` and `Canon.Surface.Multicurve`
(compactness, connectedness, behaviour under embeddings and homeomorphisms, independence of the
parametrisation, unions of multicurves, isotopy as an equivalence relation implied by ambient
isotopy, classes and representatives) and a stock of examples in the complex plane `ℂ`, the
punctured plane `{z : ℂ // z ≠ 0}`, the torus `Circle × Circle`, the annulus `Circle × [0, ∞)`,
the real line and the closed unit disc.
-/

namespace Surface

open Topology Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ## Simple closed curves -/

/-- A subset is a simple closed curve exactly when it is homeomorphic to the circle. -/
theorem isSimpleClosedCurve_iff_nonempty_homeomorph (C : Set X) :
    IsSimpleClosedCurve C ↔ Nonempty (Circle ≃ₜ C) := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨hγ.toHomeomorph⟩
  · rintro ⟨e⟩
    refine ⟨fun z => (e z : X), IsEmbedding.subtypeVal.comp e.isEmbedding, ?_⟩
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (e z).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp⟩

/-- In a Hausdorff space the image of an injective loop is a simple closed curve. -/
theorem isSimpleClosedCurve_range_of_injective [T2Space X] (γ : C(Circle, X))
    (hγ : Function.Injective γ) : IsSimpleClosedCurve (range γ) :=
  ⟨γ, (γ.continuous.isClosedEmbedding hγ).isEmbedding, rfl⟩

/-- The unit circle of the complex plane is a simple closed curve. -/
theorem isSimpleClosedCurve_unit_circle : IsSimpleClosedCurve (Metric.sphere (0 : ℂ) 1) :=
  ⟨_, Circle.isEmbedding_coe, Circle.range_coe⟩

/-- Every round circle of positive radius in the plane is a simple closed curve. -/
theorem isSimpleClosedCurve_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsSimpleClosedCurve (Metric.sphere c r) := by
  refine ⟨fun z => c + r * (z : ℂ), ?_, ?_⟩
  · have h : IsEmbedding fun w : ℂ => c + r * w :=
      ((Homeomorph.mulLeft₀ (r : ℂ) (by exact_mod_cast hr.ne')).trans
        (Homeomorph.addLeft c)).isEmbedding
    exact h.comp Circle.isEmbedding_coe
  · ext w
    simp only [mem_range, mem_sphere_iff_norm]
    constructor
    · rintro ⟨z, rfl⟩
      simp [abs_of_pos hr, Circle.norm_coe]
    · intro hw
      have hz : ‖(w - c) / r‖ = 1 := by
        rw [norm_div, hw]
        simp [abs_of_pos hr, hr.ne']
      refine ⟨⟨(w - c) / r, mem_sphere_zero_iff_norm.2 hz⟩, ?_⟩
      show c + (r : ℂ) * ((w - c) / r) = w
      rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)]
      ring

/-- The meridian `{w = 1}` of the torus `Circle × Circle` is a simple closed curve. -/
theorem isSimpleClosedCurve_torus_meridian :
    IsSimpleClosedCurve {p : Circle × Circle | p.2 = 1} := by
  refine ⟨fun z => (z, 1), isEmbedding_prodMkLeft 1, ?_⟩
  ext ⟨z, w⟩
  simp [eq_comm]

/-- The longitude `{z = 1}` of the torus `Circle × Circle` is a simple closed curve. -/
theorem isSimpleClosedCurve_torus_longitude :
    IsSimpleClosedCurve {p : Circle × Circle | p.1 = 1} := by
  refine ⟨fun w => (1, w), isEmbedding_prodMkRight 1, ?_⟩
  ext ⟨z, w⟩
  simp [eq_comm]

/-- The diagonal of the torus (the curve of slope `(1, 1)`) is a simple closed curve. -/
theorem isSimpleClosedCurve_torus_diagonal :
    IsSimpleClosedCurve {p : Circle × Circle | p.1 = p.2} := by
  refine ⟨fun z => (z, z), ?_, ?_⟩
  · exact IsEmbedding.of_comp (by fun_prop) continuous_fst IsEmbedding.id
  · ext ⟨z, w⟩
    simp [eq_comm]

/-- A simple closed curve is compact. -/
theorem IsSimpleClosedCurve.isCompact {C : Set X} (h : IsSimpleClosedCurve C) : IsCompact C := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact isCompact_range hγ.continuous

/-- A simple closed curve is connected. -/
theorem IsSimpleClosedCurve.isConnected {C : Set X} (h : IsSimpleClosedCurve C) :
    IsConnected C := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact isConnected_range hγ.continuous

/-- A simple closed curve has infinitely many points. -/
theorem IsSimpleClosedCurve.infinite {C : Set X} (h : IsSimpleClosedCurve C) : C.Infinite := by
  obtain ⟨γ, hγ, rfl⟩ := h
  have : Infinite Circle := by
    refine Infinite.of_injective (fun n : ℕ => Circle.exp (1 / (n + 1))) ?_
    intro n m hnm
    have h1 : (1 : ℝ) / (n + 1) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (1 : ℝ) / (m + 1) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have h3 := Circle.exp_injOn_Icc (a := 0) (b := 1)
      (by linarith [Real.two_le_pi]) h1 h2 hnm
    have h4 : (n : ℝ) + 1 = m + 1 := by
      field_simp at h3
      linarith
    exact_mod_cast add_right_cancel h4
  exact infinite_range_of_injective hγ.injective

/-- Removing one point from a simple closed curve leaves a connected set. -/
theorem IsSimpleClosedCurve.isConnected_diff_singleton {C : Set X} (h : IsSimpleClosedCurve C)
    {x : X} (hx : x ∈ C) : IsConnected (C \ {x}) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨z, rfl⟩ := hx
  have e : range γ \ {γ z} = γ '' {z}ᶜ := by
    rw [← image_univ, ← image_singleton, ← image_sdiff hγ.injective, compl_eq_univ_sdiff]
  rw [e]
  exact (Circle.isPathConnected_compl_singleton z).isConnected.image _ hγ.continuous.continuousOn

/-- Removing two distinct points from a simple closed curve disconnects it. -/
theorem IsSimpleClosedCurve.not_isPreconnected_diff_pair {C : Set X} (h : IsSimpleClosedCurve C)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : ¬ IsPreconnected (C \ {x, y}) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  have hzw : z ≠ w := fun h => hxy (by rw [h])
  have e : range γ \ {γ z, γ w} = γ '' {z, w}ᶜ := by
    rw [← image_univ, ← image_pair, ← image_sdiff hγ.injective, compl_eq_univ_sdiff]
  rw [e, hγ.isInducing.isPreconnected_image]
  exact Circle.not_isPreconnected_compl_pair hzw

/-- The empty set is not a simple closed curve. -/
theorem not_isSimpleClosedCurve_empty : ¬ IsSimpleClosedCurve (∅ : Set X) := by
  rintro ⟨γ, -, h⟩
  exact (range_nonempty γ).ne_empty h

/-- A single point is not a simple closed curve. -/
theorem not_isSimpleClosedCurve_singleton (x : X) : ¬ IsSimpleClosedCurve ({x} : Set X) := by
  rintro ⟨γ, hγ, h⟩
  have h1 : γ 1 = x := by
    have : γ 1 ∈ ({x} : Set X) := h ▸ mem_range_self 1
    simpa using this
  have h2 : γ (-1) = x := by
    have : γ (-1) ∈ ({x} : Set X) := h ▸ mem_range_self (-1)
    simpa using this
  exact Circle.neg_ne_self 1 (hγ.injective (h2.trans h1.symm))

/-- The real line contains no simple closed curve. -/
theorem not_isSimpleClosedCurve_real (C : Set ℝ) : ¬ IsSimpleClosedCurve C := by
  rintro ⟨γ, hγ, -⟩
  exact Circle.not_injective_of_continuous_real hγ.continuous hγ.injective

/-- In particular a compact interval (an arc) is not a simple closed curve. -/
theorem not_isSimpleClosedCurve_Icc : ¬ IsSimpleClosedCurve (Icc (0 : ℝ) 1) :=
  not_isSimpleClosedCurve_real _

/-- The whole plane is not a simple closed curve. -/
theorem not_isSimpleClosedCurve_univ_complex : ¬ IsSimpleClosedCurve (univ : Set ℂ) := by
  intro h
  exact noncompact_univ ℂ (IsSimpleClosedCurve.isCompact h)

/-- The union of the meridian and the longitude of the torus (a figure eight) is not a simple
closed curve: removing the crossing point disconnects it. -/
theorem not_isSimpleClosedCurve_torus_figure_eight :
    ¬ IsSimpleClosedCurve {p : Circle × Circle | p.1 = 1 ∨ p.2 = 1} := by
  intro h
  have hc := (IsSimpleClosedCurve.isConnected_diff_singleton h
    (x := ((1 : Circle), (1 : Circle))) (by simp)).isPreconnected
  have hU : IsOpen {p : Circle × Circle | p.2 ≠ 1} :=
    (isClosed_eq continuous_snd continuous_const).isOpen_compl
  have hV : IsOpen {p : Circle × Circle | p.1 ≠ 1} :=
    (isClosed_eq continuous_fst continuous_const).isOpen_compl
  have hne : (-1 : Circle) ≠ 1 := Circle.neg_ne_self 1
  obtain ⟨p, ⟨hp, -⟩, hp2, hp1⟩ := hc _ _ hU hV
    (by
      rintro ⟨z, w⟩ ⟨-, hzw⟩
      by_cases hw : w = 1
      · right
        intro hz
        exact hzw (by simp_all)
      · left
        exact hw)
    ⟨((1 : Circle), (-1 : Circle)), ⟨by simp, by simp [hne]⟩, by simpa using hne⟩
    ⟨((-1 : Circle), (1 : Circle)), ⟨by simp, by simp [hne]⟩, by simpa using hne⟩
  rcases hp with hp | hp
  · exact hp1 hp
  · exact hp2 hp

/-- The image of a simple closed curve under an embedding is a simple closed curve. -/
theorem IsSimpleClosedCurve.image {C : Set X} (h : IsSimpleClosedCurve C) {e : X → Y}
    (he : IsEmbedding e) : IsSimpleClosedCurve (e '' C) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨e ∘ γ, he.comp hγ, range_comp e γ⟩

/-- A homeomorphism preserves and reflects simple closed curves. -/
theorem isSimpleClosedCurve_image_homeomorph (e : X ≃ₜ Y) (C : Set X) :
    IsSimpleClosedCurve (e '' C) ↔ IsSimpleClosedCurve C := by
  constructor
  · intro h
    have := IsSimpleClosedCurve.image h e.symm.isEmbedding
    rwa [← image_comp, e.symm_comp_self, image_id] at this
  · intro h
    exact IsSimpleClosedCurve.image h e.isEmbedding

/-! ## Curves bounding a disc -/

/-- A curve that bounds a disc is a simple closed curve. -/
theorem BoundsDisk.isSimpleClosedCurve {C : Set X} (h : BoundsDisk C) :
    IsSimpleClosedCurve C := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨f ∘ Circle.toClosedBall, hf.comp Circle.isEmbedding_toClosedBall, ?_⟩
  rw [range_comp, Circle.range_toClosedBall]

/-- A curve that bounds a disc is contractible: the disc is a null-homotopy. -/
theorem BoundsDisk.isContractibleCurve {C : Set X} (h : BoundsDisk C) :
    IsContractibleCurve C := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨(⟨f, hf.continuous⟩ : C(_, X)).comp Circle.toClosedBall,
    hf.comp Circle.isEmbedding_toClosedBall, ?_, Circle.nullhomotopic_of_extends_closedBall _⟩
  rw [ContinuousMap.coe_comp, range_comp, Circle.range_toClosedBall]
  rfl

/-- The unit circle bounds the unit disc of the plane. -/
theorem boundsDisk_unit_circle : BoundsDisk (Metric.sphere (0 : ℂ) 1) := by
  refine ⟨Subtype.val, IsEmbedding.subtypeVal, ?_⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mem_sphere_zero_iff_norm.2 hz
  · intro hw
    have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    exact ⟨⟨w, mem_closedBall_zero_iff.2 hw'.le⟩, hw', rfl⟩

/-- Inside the closed unit disc, a surface with boundary, the boundary circle bounds a disc. -/
theorem boundsDisk_boundary_closedBall :
    BoundsDisk {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
  ⟨id, IsEmbedding.id, image_id _⟩

/-- The image of a curve bounding a disc under an embedding bounds a disc. -/
theorem BoundsDisk.image {C : Set X} (h : BoundsDisk C) {e : X → Y}
    (he : IsEmbedding e) : BoundsDisk (e '' C) := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨e ∘ f, he.comp hf, image_comp e f _⟩

/-- A homeomorphism preserves and reflects the curves that bound a disc. -/
theorem boundsDisk_image_homeomorph (e : X ≃ₜ Y) (C : Set X) :
    BoundsDisk (e '' C) ↔ BoundsDisk C := by
  constructor
  · intro h
    have := BoundsDisk.image h e.symm.isEmbedding
    rwa [← image_comp, e.symm_comp_self, image_id] at this
  · intro h
    exact BoundsDisk.image h e.isEmbedding

/-- Every round circle of positive radius in the plane bounds a disc. -/
theorem boundsDisk_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) : BoundsDisk (Metric.sphere c r) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := BoundsDisk.image boundsDisk_unit_circle
    ((Homeomorph.mulLeft₀ (r : ℂ) hr').trans (Homeomorph.addLeft c)).isEmbedding
  convert h using 1
  ext w
  simp only [mem_sphere_iff_norm, mem_image, sub_zero, Homeomorph.trans_apply,
    Homeomorph.coe_mulLeft₀, Homeomorph.coe_addLeft]
  constructor
  · intro hw
    refine ⟨(w - c) / r, ?_, ?_⟩
    · rw [norm_div, hw]
      simp [abs_of_pos hr, hr.ne']
    · rw [mul_div_cancel₀ _ hr']
      ring
  · rintro ⟨z, hz, rfl⟩
    simp [hz, abs_of_pos hr]

/-- A small coordinate circle on the torus bounds a disc. -/
theorem boundsDisk_torus_small_circle :
    BoundsDisk ((fun z : ℂ => (Circle.exp z.re, Circle.exp z.im)) '' Metric.sphere (0 : ℂ) 1) := by
  refine ⟨Circle.discToTorus, Circle.isEmbedding_discToTorus, ?_⟩
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    exact ⟨⟨w, mem_closedBall_zero_iff.2 hw'.le⟩, hw', rfl⟩

/-- The empty set does not bound a disc. -/
theorem not_boundsDisk_empty : ¬ BoundsDisk (∅ : Set X) := fun h =>
  not_isSimpleClosedCurve_empty (BoundsDisk.isSimpleClosedCurve h)

/-- A point does not bound a disc. -/
theorem not_boundsDisk_singleton (x : X) : ¬ BoundsDisk ({x} : Set X) := fun h =>
  not_isSimpleClosedCurve_singleton x (BoundsDisk.isSimpleClosedCurve h)

/-! ## Contractible curves -/

/-- A contractible curve is a simple closed curve. -/
theorem IsContractibleCurve.isSimpleClosedCurve {C : Set X} (h : IsContractibleCurve C) :
    IsSimpleClosedCurve C := by
  obtain ⟨γ, hγ, hC, -⟩ := h
  exact ⟨γ, hγ, hC⟩

/-- Contractibility of a curve does not depend on the parametrisation: every parametrisation
of a contractible curve is null-homotopic. -/
theorem isContractibleCurve_iff_forall_parametrisation (C : Set X) :
    IsContractibleCurve C ↔ IsSimpleClosedCurve C ∧
      ∀ γ : C(Circle, X), IsEmbedding γ → range γ = C → γ.Nullhomotopic := by
  constructor
  · intro h
    refine ⟨IsContractibleCurve.isSimpleClosedCurve h, fun γ' hγ' hC' => ?_⟩
    obtain ⟨γ, hγ, hC, hn⟩ := h
    exact Circle.nullhomotopic_of_range_eq hγ hγ' (hC.trans hC'.symm) hn
  · rintro ⟨⟨γ, hγ, hC⟩, h⟩
    exact ⟨⟨γ, hγ.continuous⟩, hγ, hC, h ⟨γ, hγ.continuous⟩ hγ hC⟩

/-- In a contractible space every simple closed curve is contractible. -/
theorem IsSimpleClosedCurve.isContractibleCurve [ContractibleSpace X] {C : Set X}
    (h : IsSimpleClosedCurve C) : IsContractibleCurve C := by
  obtain ⟨γ, hγ, hC⟩ := h
  exact ⟨⟨γ, hγ.continuous⟩, hγ, hC, Circle.nullhomotopic_of_contractibleSpace _⟩

/-- The unit circle is contractible in the plane. -/
theorem isContractibleCurve_unit_circle : IsContractibleCurve (Metric.sphere (0 : ℂ) 1) :=
  IsSimpleClosedCurve.isContractibleCurve isSimpleClosedCurve_unit_circle

/-- An embedded circle that some map to the circle sends identically onto the circle is not
contractible. -/
theorem not_isContractibleCurve_of_retraction (γ : C(Circle, X)) (hγ : IsEmbedding γ)
    (r : C(X, Circle)) (h : ∀ z, r (γ z) = z) : ¬ IsContractibleCurve (range γ) := by
  intro hc
  exact Circle.not_nullhomotopic_of_comp_eq_id γ r h
    (((isContractibleCurve_iff_forall_parametrisation _).1 hc).2 γ hγ rfl)

/-- The unit circle is a simple closed curve in the punctured plane. -/
theorem isSimpleClosedCurve_punctured_plane_unit_circle :
    IsSimpleClosedCurve {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} :=
  ⟨Circle.toNonzero, Circle.isEmbedding_toNonzero, Circle.range_toNonzero⟩

/-- The unit circle is not contractible in the punctured plane. -/
theorem not_isContractibleCurve_punctured_plane_unit_circle :
    ¬ IsContractibleCurve {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} := by
  rw [← Circle.range_toNonzero]
  exact not_isContractibleCurve_of_retraction _ Circle.isEmbedding_toNonzero Circle.ofNonzero
    Circle.ofNonzero_toNonzero

/-- The unit circle does not bound a disc in the punctured plane. -/
theorem not_boundsDisk_punctured_plane_unit_circle :
    ¬ BoundsDisk {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} := fun h =>
  not_isContractibleCurve_punctured_plane_unit_circle (BoundsDisk.isContractibleCurve h)

/-- A level circle `Circle × {y}` of a product `Circle × Y` is a simple closed curve. -/
theorem isSimpleClosedCurve_circle_prod_level (y : Y) :
    IsSimpleClosedCurve {p : Circle × Y | p.2 = y} := by
  refine ⟨fun z => (z, y), isEmbedding_prodMkLeft y, ?_⟩
  ext ⟨z, w⟩
  simp [eq_comm]

/-- A level circle of a product `Circle × Y` is not contractible: project to the circle. -/
theorem not_isContractibleCurve_circle_prod_level (y : Y) :
    ¬ IsContractibleCurve {p : Circle × Y | p.2 = y} := by
  have e : {p : Circle × Y | p.2 = y} =
      range (⟨fun z => (z, y), by fun_prop⟩ : C(Circle, Circle × Y)) := by
    ext ⟨z, w⟩
    simp [eq_comm]
  rw [e]
  exact not_isContractibleCurve_of_retraction _ (isEmbedding_prodMkLeft y)
    ⟨Prod.fst, continuous_fst⟩ fun _ => rfl

/-- The meridian of the torus is not contractible. -/
theorem not_isContractibleCurve_torus_meridian :
    ¬ IsContractibleCurve {p : Circle × Circle | p.2 = 1} := by
  have e : {p : Circle × Circle | p.2 = 1} =
      range (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Circle × Circle)) := by
    ext ⟨z, w⟩
    simp [eq_comm]
  rw [e]
  exact not_isContractibleCurve_of_retraction _ (isEmbedding_prodMkLeft 1)
    ⟨Prod.fst, continuous_fst⟩ fun _ => rfl

/-- The longitude of the torus is not contractible. -/
theorem not_isContractibleCurve_torus_longitude :
    ¬ IsContractibleCurve {p : Circle × Circle | p.1 = 1} := by
  have e : {p : Circle × Circle | p.1 = 1} =
      range (⟨fun w => (1, w), by fun_prop⟩ : C(Circle, Circle × Circle)) := by
    ext ⟨z, w⟩
    simp [eq_comm]
  rw [e]
  exact not_isContractibleCurve_of_retraction _ (isEmbedding_prodMkRight 1)
    ⟨Prod.snd, continuous_snd⟩ fun _ => rfl

/-- The diagonal of the torus is not contractible. -/
theorem not_isContractibleCurve_torus_diagonal :
    ¬ IsContractibleCurve {p : Circle × Circle | p.1 = p.2} := by
  have e : {p : Circle × Circle | p.1 = p.2} =
      range (⟨fun z => (z, z), by fun_prop⟩ : C(Circle, Circle × Circle)) := by
    ext ⟨z, w⟩
    simp [eq_comm]
  rw [e]
  exact not_isContractibleCurve_of_retraction _
    (IsEmbedding.of_comp (by fun_prop) continuous_fst IsEmbedding.id)
    ⟨Prod.fst, continuous_fst⟩ fun _ => rfl

/-- The meridian of the torus does not bound a disc. -/
theorem not_boundsDisk_torus_meridian : ¬ BoundsDisk {p : Circle × Circle | p.2 = 1} := fun h =>
  not_isContractibleCurve_torus_meridian (BoundsDisk.isContractibleCurve h)

/-- The longitude of the torus does not bound a disc. -/
theorem not_boundsDisk_torus_longitude : ¬ BoundsDisk {p : Circle × Circle | p.1 = 1} := fun h =>
  not_isContractibleCurve_torus_longitude (BoundsDisk.isContractibleCurve h)

/-- A small coordinate circle on the torus is contractible. -/
theorem isContractibleCurve_torus_small_circle :
    IsContractibleCurve
      ((fun z : ℂ => (Circle.exp z.re, Circle.exp z.im)) '' Metric.sphere (0 : ℂ) 1) :=
  BoundsDisk.isContractibleCurve boundsDisk_torus_small_circle

/-- The image of a contractible curve under an embedding is contractible. -/
theorem IsContractibleCurve.image {C : Set X} (h : IsContractibleCurve C)
    {e : X → Y} (he : IsEmbedding e) : IsContractibleCurve (e '' C) := by
  obtain ⟨γ, hγ, rfl, hn⟩ := h
  refine ⟨(⟨e, he.continuous⟩ : C(X, Y)).comp γ, he.comp hγ, ?_, hn.comp_right _⟩
  rw [ContinuousMap.coe_comp, range_comp]
  rfl

/-- A homeomorphism preserves and reflects contractible curves. -/
theorem isContractibleCurve_image_homeomorph (e : X ≃ₜ Y) (C : Set X) :
    IsContractibleCurve (e '' C) ↔ IsContractibleCurve C := by
  constructor
  · intro h
    have := IsContractibleCurve.image h e.symm.isEmbedding
    rwa [← image_comp, e.symm_comp_self, image_id] at this
  · intro h
    exact IsContractibleCurve.image h e.isEmbedding

/-! ## Multicurves -/

/-- The empty set is a multicurve. -/
theorem isMulticurve_empty : IsMulticurve (∅ : Set X) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- A single simple closed curve that does not bound a disc is a multicurve. -/
theorem IsSimpleClosedCurve.isMulticurve {C : Set X} (h : IsSimpleClosedCurve C)
    (hC : ¬ BoundsDisk C) : IsMulticurve C :=
  ⟨1, fun _ => C, fun _ => ⟨h, hC⟩, fun i j hij => (hij (Subsingleton.elim i j)).elim,
    (iUnion_const C).symm⟩

/-- A single simple closed curve that is not contractible is a multicurve. -/
theorem IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve {C : Set X} (h : IsSimpleClosedCurve C)
    (hC : ¬ IsContractibleCurve C) : IsMulticurve C :=
  IsSimpleClosedCurve.isMulticurve h fun hd => hC (BoundsDisk.isContractibleCurve hd)

/-- A multicurve is compact. -/
theorem IsMulticurve.isCompact {C : Set X} (h : IsMulticurve C) : IsCompact C := by
  obtain ⟨n, c, hc, -, rfl⟩ := h
  exact isCompact_iUnion fun i => IsSimpleClosedCurve.isCompact (hc i).1

/-- The union of two disjoint multicurves is a multicurve. -/
theorem IsMulticurve.union {C D : Set X} (hC : IsMulticurve C) (hD : IsMulticurve D)
    (hCD : Disjoint C D) : IsMulticurve (C ∪ D) := by
  obtain ⟨n, c, hc, hcd, rfl⟩ := hC
  obtain ⟨m, d, hd, hdd, rfl⟩ := hD
  refine ⟨n + m, Sum.elim c d ∘ finSumFinEquiv.symm, fun i => ?_, ?_, ?_⟩
  · rcases h : finSumFinEquiv.symm i with a | b
    · simpa [h] using hc a
    · simpa [h] using hd b
  · intro i j hij
    have hne : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j := fun h =>
      hij (finSumFinEquiv.symm.injective h)
    show Disjoint (Sum.elim c d (finSumFinEquiv.symm i)) (Sum.elim c d (finSumFinEquiv.symm j))
    revert hne
    generalize finSumFinEquiv.symm i = a
    generalize finSumFinEquiv.symm j = b
    rcases a with a | a <;> rcases b with b | b <;> intro hab
    · exact hcd fun h => hab (by rw [h])
    · exact hCD.mono (subset_iUnion c a) (subset_iUnion d b)
    · exact hCD.symm.mono (subset_iUnion d a) (subset_iUnion c b)
    · exact hdd fun h => hab (by rw [h])
  · rw [← iUnion_sumElim]
    exact (finSumFinEquiv.symm.surjective.iUnion_comp (Sum.elim c d)).symm

/-- In a Hausdorff space a connected multicurve is a single simple closed curve which does not
bound a disc. -/
theorem IsMulticurve.isSimpleClosedCurve_of_isConnected [T2Space X] {C : Set X}
    (h : IsMulticurve C) (hconn : IsConnected C) :
    IsSimpleClosedCurve C ∧ ¬ BoundsDisk C := by
  obtain ⟨n, c, hc, hcd, rfl⟩ := h
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  have hclosed : ∀ j, IsClosed (c j) := fun j =>
    (IsSimpleClosedCurve.isCompact (hc j).1).isClosed
  have hv : IsClosed (⋃ j : {j // j ≠ i}, c j) := isClosed_iUnion_of_finite fun j => hclosed j
  have hsub : (⋃ j, c j) ⊆ c i ∪ ⋃ j : {j // j ≠ i}, c j := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    by_cases hji : j = i
    · left
      rwa [hji] at hj
    · right
      exact mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩
  have hdisj : (⋃ j, c j) ∩ (c i ∩ ⋃ j : {j // j ≠ i}, c j) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨-, hyi, hy⟩
    obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.1 hy
    exact (hcd hji).le_bot ⟨hj, hyi⟩
  have hCi : (⋃ j, c j) = c i := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn.isPreconnected _ _ (hclosed i) hv
      hsub hdisj with h | h
    · exact h.antisymm (subset_iUnion c i)
    · exfalso
      obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.1 (h hx)
      exact (hcd hji).le_bot ⟨hj, hi⟩
  rw [hCi]
  exact hc i

/-- In a Hausdorff space a curve that bounds a disc is not a multicurve. -/
theorem BoundsDisk.not_isMulticurve [T2Space X] {C : Set X}
    (h : BoundsDisk C) : ¬ IsMulticurve C := fun hm =>
  (IsMulticurve.isSimpleClosedCurve_of_isConnected hm
    (IsSimpleClosedCurve.isConnected (BoundsDisk.isSimpleClosedCurve h))).2 h

/-- The unit circle is not a multicurve in the plane: it bounds the unit disc. -/
theorem not_isMulticurve_unit_circle : ¬ IsMulticurve (Metric.sphere (0 : ℂ) 1) :=
  BoundsDisk.not_isMulticurve boundsDisk_unit_circle

/-- The unit circle is a multicurve in the punctured plane. -/
theorem isMulticurve_punctured_plane_unit_circle :
    IsMulticurve {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} := by
  refine IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve ?_
    not_isContractibleCurve_punctured_plane_unit_circle
  exact ⟨Circle.toNonzero, Circle.isEmbedding_toNonzero, Circle.range_toNonzero⟩

/-- A level circle `Circle × {y}` of a product `Circle × Y` is a multicurve. -/
theorem isMulticurve_circle_prod_level (y : Y) : IsMulticurve {p : Circle × Y | p.2 = y} :=
  IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve
    (isSimpleClosedCurve_circle_prod_level y) (not_isContractibleCurve_circle_prod_level y)

/-- The meridian of the torus is a multicurve. -/
theorem isMulticurve_torus_meridian : IsMulticurve {p : Circle × Circle | p.2 = 1} :=
  IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve isSimpleClosedCurve_torus_meridian
    not_isContractibleCurve_torus_meridian

/-- The longitude of the torus is a multicurve. -/
theorem isMulticurve_torus_longitude : IsMulticurve {p : Circle × Circle | p.1 = 1} :=
  IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve isSimpleClosedCurve_torus_longitude
    not_isContractibleCurve_torus_longitude

/-- Two parallel meridians of the torus form a multicurve with two isotopic components. -/
theorem isMulticurve_torus_two_meridians :
    IsMulticurve {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} := by
  have hne : (-1 : Circle) ≠ 1 := Circle.neg_ne_self 1
  have e : {p : Circle × Circle | p.2 = -1} =
      range (⟨fun z => (z, -1), by fun_prop⟩ : C(Circle, Circle × Circle)) := by
    ext ⟨z, w⟩
    simp [eq_comm]
  have h2 : IsMulticurve {p : Circle × Circle | p.2 = -1} := by
    refine IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve ?_ ?_
    · rw [e]
      exact ⟨_, isEmbedding_prodMkLeft (-1), rfl⟩
    · rw [e]
      exact not_isContractibleCurve_of_retraction _ (isEmbedding_prodMkLeft (-1))
        ⟨Prod.fst, continuous_fst⟩ fun _ => rfl
  have h := IsMulticurve.union isMulticurve_torus_meridian h2 (by
    rw [disjoint_left]
    rintro ⟨z, w⟩ h1 h2
    exact hne (h2.symm.trans h1))
  exact h

/-- A small coordinate circle on the torus is not a multicurve. -/
theorem not_isMulticurve_torus_small_circle :
    ¬ IsMulticurve
      ((fun z : ℂ => (Circle.exp z.re, Circle.exp z.im)) '' Metric.sphere (0 : ℂ) 1) :=
  BoundsDisk.not_isMulticurve boundsDisk_torus_small_circle

/-- The union of the meridian and the longitude of the torus, which cross in one point, is not
a multicurve. -/
theorem not_isMulticurve_torus_figure_eight :
    ¬ IsMulticurve {p : Circle × Circle | p.1 = 1 ∨ p.2 = 1} := by
  intro h
  have hconn : IsConnected {p : Circle × Circle | p.1 = 1 ∨ p.2 = 1} := by
    have := IsConnected.union (s := {p : Circle × Circle | p.1 = 1})
      (t := {p : Circle × Circle | p.2 = 1}) ⟨((1 : Circle), (1 : Circle)), rfl, rfl⟩
      (IsSimpleClosedCurve.isConnected isSimpleClosedCurve_torus_longitude)
      (IsSimpleClosedCurve.isConnected isSimpleClosedCurve_torus_meridian)
    exact this
  exact not_isSimpleClosedCurve_torus_figure_eight
    (IsMulticurve.isSimpleClosedCurve_of_isConnected h hconn).1

/-- A homeomorphism maps multicurves to multicurves. -/
theorem IsMulticurve.image_homeomorph (e : X ≃ₜ Y) {C : Set X} (h : IsMulticurve C) :
    IsMulticurve (e '' C) := by
  obtain ⟨n, c, hc, hcd, rfl⟩ := h
  refine ⟨n, fun i => e '' c i, fun i => ⟨(isSimpleClosedCurve_image_homeomorph e _).2 (hc i).1,
    fun h => (hc i).2 ((boundsDisk_image_homeomorph e _).1 h)⟩, ?_, image_iUnion⟩
  intro i j hij
  exact (disjoint_image_iff e.injective).2 (hcd hij)

/-! ## Isotopy of curves -/

variable {C D E : Set X}

/-- Isotopy of subsets in terms of homotopies through embeddings: the inclusion of `C` is
homotopic through embeddings to a map with image `D`. -/
theorem isotopic_iff_homotopicWith :
    IsotopicB C D ↔ ∃ j : C(C, X), range j = D ∧
      ContinuousMap.HomotopicWith ((ContinuousMap.id X).restrict C) j fun f => IsEmbedding f := by
  constructor
  · rintro ⟨F, hF, hemb, h0, h1⟩
    refine ⟨⟨fun x => F (1, x), hF.comp (by fun_prop)⟩, h1, ⟨?_⟩⟩
    exact
      { toFun := F
        continuous_toFun := hF
        map_zero_left := h0
        map_one_left := fun x => rfl
        prop' := hemb }
  · rintro ⟨j, hj, ⟨H⟩⟩
    refine ⟨H, H.continuous, fun t => H.prop' t, fun x => H.map_zero_left x, ?_⟩
    rw [← hj]
    congr 1
    ext x
    exact H.map_one_left x

/-- A homotopy through embeddings stays one after composition on the right with an embedding. -/
theorem _root_.ContinuousMap.HomotopicWith.comp_isEmbedding {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f g : C(B, X)} (h : f.HomotopicWith g fun φ => IsEmbedding φ)
    (e : C(A, B)) (he : IsEmbedding e) :
    (f.comp e).HomotopicWith (g.comp e) fun φ => IsEmbedding φ := by
  obtain ⟨H⟩ := h
  exact ⟨{ toHomotopy := H.toHomotopy.compContinuousMap e
           prop' := fun t => (H.prop' t).comp he }⟩

/-- The last stage of a homotopy through embeddings is an embedding. -/
theorem _root_.ContinuousMap.HomotopicWith.isEmbedding_right {B : Type*} [TopologicalSpace B]
    {f g : C(B, X)} (h : f.HomotopicWith g fun φ => IsEmbedding φ) : IsEmbedding g := by
  obtain ⟨H⟩ := h
  have h1 := H.prop' 1
  have e : (fun x => H.toFun (1, x)) = g := funext fun x => H.map_one_left x
  rw [← e]
  exact h1

namespace IsotopicB

/-- Every subset is isotopic to itself, by the constant isotopy. -/
theorem refl (C : Set X) : IsotopicB C C :=
  ⟨fun p => p.2, by fun_prop, fun _ => IsEmbedding.subtypeVal, fun _ => rfl, Subtype.range_coe⟩

/-- Isotopy is symmetric: run the isotopy backwards. -/
theorem symm (h : IsotopicB C D) : IsotopicB D C := by
  obtain ⟨j, rfl, H⟩ := isotopic_iff_homotopicWith.1 h
  have hj : IsEmbedding j := H.isEmbedding_right
  let e : C ≃ₜ range j := hj.toHomeomorph
  have H' := H.symm.comp_isEmbedding ⟨e.symm, e.symm.continuous⟩ e.symm.isEmbedding
  have e1 : j.comp ⟨e.symm, e.symm.continuous⟩ = (ContinuousMap.id X).restrict (range j) := by
    ext y
    show j (e.symm y) = y
    have : (e (e.symm y) : X) = j (e.symm y) := rfl
    rw [← this, e.apply_symm_apply]
  rw [e1] at H'
  refine isotopic_iff_homotopicWith.2 ⟨_, ?_, H'⟩
  exact (e.symm.surjective.range_comp _).trans Subtype.range_coe

/-- Isotopy is transitive: perform one isotopy after the other. -/
theorem trans (h : IsotopicB C D) (h' : IsotopicB D E) : IsotopicB C E := by
  obtain ⟨j, rfl, H⟩ := isotopic_iff_homotopicWith.1 h
  obtain ⟨k, rfl, K⟩ := isotopic_iff_homotopicWith.1 h'
  have hj : IsEmbedding j := H.isEmbedding_right
  let e : C(C, range j) := ⟨fun x => ⟨j x, mem_range_self x⟩, by fun_prop⟩
  have he : IsEmbedding e := IsEmbedding.of_comp e.continuous continuous_subtype_val hj
  have hs : Function.Surjective e := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have K' := K.comp_isEmbedding e he
  have e1 : ((ContinuousMap.id X).restrict (range j)).comp e = j := ContinuousMap.ext fun _ => rfl
  rw [e1] at K'
  refine isotopic_iff_homotopicWith.2 ⟨k.comp e, ?_, H.trans K'⟩
  rw [ContinuousMap.coe_comp, hs.range_comp]

/-- Isotopy of subsets is an equivalence relation. -/
theorem equivalence : Equivalence (IsotopicB (X := X)) :=
  ⟨refl, symm, trans⟩

/-- Ambient isotopic subsets are isotopic: restrict the ambient isotopy to the subset. -/
theorem of_ambientIsotopic (h : Knot.AmbientIsotopic C D) : IsotopicB C D := by
  obtain ⟨h, hc, h0, h1⟩ := h
  refine ⟨fun p => h p.1 p.2,
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
    fun t => (h t).isEmbedding.comp IsEmbedding.subtypeVal, fun x => by simp [h0], ?_⟩
  rw [← h1]
  ext x
  simp

/-- Isotopic subsets are homeomorphic. -/
theorem nonempty_homeomorph (h : IsotopicB C D) : Nonempty (C ≃ₜ D) := by
  obtain ⟨F, -, hemb, -, rfl⟩ := h
  exact ⟨(hemb 1).toHomeomorph⟩

/-- The only subset isotopic to the empty set is the empty set. -/
theorem empty_left_iff : IsotopicB ∅ D ↔ D = ∅ := by
  constructor
  · rintro ⟨F, -, -, -, rfl⟩
    exact range_eq_empty _
  · rintro rfl
    exact refl ∅

/-- The only subset to which the empty set is isotopic is the empty set. -/
theorem empty_right_iff : IsotopicB C ∅ ↔ C = ∅ :=
  ⟨fun h => empty_left_iff.1 h.symm, fun h => by
    subst h
    exact refl ∅⟩

/-- A homeomorphism of the ambient spaces carries isotopic subsets to isotopic subsets. -/
theorem image (h : IsotopicB C D) (e : X ≃ₜ Y) : IsotopicB (e '' C) (e '' D) := by
  obtain ⟨F, hF, hemb, h0, rfl⟩ := h
  refine ⟨fun p => e (F (p.1, (e.image C).symm p.2)), by fun_prop, fun t =>
    e.isEmbedding.comp ((hemb t).comp (e.image C).symm.isEmbedding), fun y => ?_, ?_⟩
  · show e (F (0, (e.image C).symm y)) = y
    rw [h0]
    exact congrArg Subtype.val ((e.image C).apply_symm_apply y)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e.image C x, by simp⟩

/-- A map into a subset is homotopic, in the ambient space, to a map into any isotopic subset. -/
theorem exists_homotopic {Z : Type*} [TopologicalSpace Z] (h : IsotopicB C D) (γ : C(Z, X))
    (hγ : ∀ z, γ z ∈ C) : ∃ δ : C(Z, X), (∀ z, δ z ∈ D) ∧ γ.Homotopic δ := by
  obtain ⟨F, hF, -, h0, rfl⟩ := h
  refine ⟨⟨fun z => F (1, ⟨γ z, hγ z⟩), by fun_prop⟩, fun z => mem_range_self _, ⟨?_⟩⟩
  exact
    { toFun := fun p => F (p.1, ⟨γ p.2, hγ p.2⟩)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => h0 _
      map_one_left := fun z => rfl }

/-- A subset isotopic to a connected subset is connected. -/
theorem isConnected (h : IsotopicB C D) (hC : IsConnected C) : IsConnected D := by
  obtain ⟨F, hF, -, -, rfl⟩ := h
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hC
  exact isConnected_range (hF.comp (by fun_prop))

/-- A subset isotopic to a compact subset is compact. -/
theorem isCompact (h : IsotopicB C D) (hC : IsCompact C) : IsCompact D := by
  obtain ⟨F, hF, -, -, rfl⟩ := h
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  exact isCompact_range (hF.comp (by fun_prop))

/-- A subset isotopic to a simple closed curve is a simple closed curve. -/
theorem isSimpleClosedCurve (h : IsotopicB C D) (hC : IsSimpleClosedCurve C) :
    IsSimpleClosedCurve D := by
  obtain ⟨F, -, hemb, -, rfl⟩ := h
  obtain ⟨γ, hγ, rfl⟩ := hC
  refine ⟨fun z => F (1, ⟨γ z, mem_range_self z⟩), (hemb 1).comp ?_, ?_⟩
  · exact IsEmbedding.of_comp (hγ.continuous.subtype_mk _) continuous_subtype_val hγ
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨⟨_, z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩

end IsotopicB

/-! ### Examples on the torus -/

/-- Two parallel meridians of the torus are isotopic: slide the second coordinate. -/
theorem isotopic_torus_meridian_neg :
    IsotopicB {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.2 = -1} := by
  refine ⟨fun q => (q.2.1.1, Circle.exp (Real.pi * (q.1 : ℝ))), by fun_prop, fun t => ?_, ?_, ?_⟩
  · have : CompactSpace ↥{p : Circle × Circle | p.2 = 1} :=
      isCompact_iff_compactSpace.1 (isClosed_eq continuous_snd continuous_const).isCompact
    refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
    rintro ⟨⟨z, w⟩, hw⟩ ⟨⟨z', w'⟩, hw'⟩ h
    have hw1 : w = 1 := hw
    have hw1' : w' = 1 := hw'
    have hz : z = z' := congrArg Prod.fst h
    subst hw1 hw1' hz
    rfl
  · rintro ⟨⟨z, w⟩, hw⟩
    have hw1 : w = 1 := hw
    subst hw1
    simp
  · have hpi : Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) = -1 := by
      apply Circle.ext
      simp [Circle.coe_exp]
    ext ⟨z, w⟩
    constructor
    · rintro ⟨x, hx⟩
      have : Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) = w := congrArg Prod.snd hx
      exact this.symm.trans hpi
    · intro hw
      have hw1 : w = -1 := hw
      subst hw1
      exact ⟨⟨(z, 1), rfl⟩, Prod.ext rfl hpi⟩

/-- The meridian and the longitude of the torus are not isotopic: the first projection restricts
to a map of degree one on the meridian and to a constant map on the longitude. -/
theorem not_isotopic_torus_meridian_longitude :
    ¬ IsotopicB {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.1 = 1} := by
  intro h
  obtain ⟨δ, hδ, hhom⟩ := h.exists_homotopic
    (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Circle × Circle)) fun z => rfl
  have h1 := ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle))) hhom
  refine Circle.not_nullhomotopic_id ⟨1, ?_⟩
  have e2 : (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp δ =
      ContinuousMap.const Circle 1 := ContinuousMap.ext fun z => hδ z
  rw [e2] at h1
  exact h1

/-- A meridian of the torus is not isotopic to the union of two parallel meridians. -/
theorem not_isotopic_torus_meridian_two_meridians :
    ¬ IsotopicB {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} := by
  intro h
  have hc := (h.isConnected isSimpleClosedCurve_torus_meridian.isConnected).isPreconnected
  have hne : (-1 : Circle) ≠ 1 := Circle.neg_ne_self 1
  have hU : IsOpen {p : Circle × Circle | p.2 ≠ -1} :=
    (isClosed_eq continuous_snd continuous_const).isOpen_compl
  have hV : IsOpen {p : Circle × Circle | p.2 ≠ 1} :=
    (isClosed_eq continuous_snd continuous_const).isOpen_compl
  obtain ⟨p, hp, hp1, hp2⟩ := hc _ _ hU hV
    (by
      rintro ⟨z, w⟩ (hw | hw)
      · left
        show w ≠ -1
        rw [show w = 1 from hw]
        exact hne.symm
      · right
        show w ≠ 1
        rw [show w = -1 from hw]
        exact hne)
    ⟨((1 : Circle), (1 : Circle)), Or.inl rfl, hne.symm⟩
    ⟨((1 : Circle), (-1 : Circle)), Or.inr rfl, hne⟩
  rcases hp with hp | hp
  · exact hp2 hp
  · exact hp1 hp

/-! ### The half-open annulus: isotopy is weaker than ambient isotopy -/

/-- In the annulus `Circle × [0, ∞)` the boundary circle at height `0` is isotopic to the circle
at height `1`: push it into the interior. -/
theorem isotopic_annulus_boundary_level :
    IsotopicB {p : Circle × NNReal | p.2 = 0} {p : Circle × NNReal | p.2 = 1} := by
  refine ⟨fun q => (q.2.1.1, ⟨(q.1 : ℝ), q.1.2.1⟩), ?_, fun t => ?_, ?_, ?_⟩
  · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (Continuous.subtype_mk (by fun_prop) _)
  · have : CompactSpace ↥{p : Circle × NNReal | p.2 = 0} := by
      refine isCompact_iff_compactSpace.1 ?_
      have e : {p : Circle × NNReal | p.2 = 0} = range fun z : Circle => (z, (0 : NNReal)) := by
        ext ⟨z, w⟩
        simp [eq_comm]
      rw [e]
      exact isCompact_range (by fun_prop)
    refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
    rintro ⟨⟨z, w⟩, hw⟩ ⟨⟨z', w'⟩, hw'⟩ h
    have hw0 : w = 0 := hw
    have hw0' : w' = 0 := hw'
    have hz : z = z' := congrArg Prod.fst h
    subst hw0 hw0' hz
    rfl
  · rintro ⟨⟨z, w⟩, hw⟩
    have hw0 : w = 0 := hw
    subst hw0
    rfl
  · ext ⟨z, w⟩
    constructor
    · rintro ⟨x, hx⟩
      have : (⟨((1 : unitInterval) : ℝ), (1 : unitInterval).2.1⟩ : NNReal) = w :=
        congrArg Prod.snd hx
      show w = 1
      rw [← this]
      rfl
    · intro hw
      have hw' : w = 1 := hw
      subst hw'
      exact ⟨⟨(z, 0), rfl⟩, rfl⟩

/-- In the annulus `Circle × [0, ∞)` the boundary circle is not ambient isotopic to the circle at
height `1`: the complement of the boundary circle is connected, that of the other circle is
not. -/
theorem not_ambientIsotopic_annulus_boundary_level :
    ¬ Knot.AmbientIsotopic {p : Circle × NNReal | p.2 = 0} {p : Circle × NNReal | p.2 = 1} := by
  rintro ⟨h, -, -, h1⟩
  have himg : h 1 '' {p : Circle × NNReal | p.2 = 0}ᶜ = {p : Circle × NNReal | p.2 = 1}ᶜ := by
    rw [image_compl_eq (h 1).bijective, h1]
  have hconn := Circle.isPreconnected_compl_annulus_boundary.image (h 1)
    (h 1).continuous.continuousOn
  rw [himg] at hconn
  exact Circle.not_isPreconnected_compl_annulus_level hconn

/-! ### Examples in the plane -/

/-- Concentric circles of the plane are isotopic: rescale. -/
theorem isotopic_sphere_one_two :
    IsotopicB (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 2) := by
  have hpos : ∀ t : unitInterval, (1 + (t : ℝ) : ℂ) ≠ 0 := fun t => by
    have := t.2.1
    exact_mod_cast (by positivity : (1 + (t : ℝ)) ≠ 0)
  refine ⟨fun q => (1 + (q.1 : ℝ) : ℂ) * (q.2 : ℂ), by fun_prop, fun t =>
    (Homeomorph.mulLeft₀ _ (hpos t)).isEmbedding.comp IsEmbedding.subtypeVal, fun x => by simp, ?_⟩
  ext w
  simp only [mem_range, mem_sphere_iff_norm, sub_zero, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [norm_mul, hz]
    norm_num
  · intro hw
    refine ⟨w / 2, ?_, ?_⟩
    · rw [norm_div, hw]
      norm_num
    · norm_num
      ring

/-- A circle is not isotopic to a point. -/
theorem not_isotopic_unit_circle_singleton :
    ¬ IsotopicB (Metric.sphere (0 : ℂ) 1) {0} := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph
  have h1 : e ⟨1, by simp⟩ = e ⟨-1, by simp⟩ :=
    Subtype.ext (((e ⟨1, by simp⟩).2 : _ = (0 : ℂ)).trans ((e ⟨-1, by simp⟩).2 : _ = (0 : ℂ)).symm)
  have h2 := congrArg Subtype.val (e.injective h1)
  norm_num at h2

/-! ## Isotopy classes of multicurves -/

namespace MulticurveClass

/-- Two multicurves have the same class exactly when they are isotopic. -/
theorem mk_eq_mk_iff {C D : Set X} (hC : IsMulticurve C) (hD : IsMulticurve D) :
    mk C hC = mk D hD ↔ IsotopicB C D := by
  have he : Equivalence fun C D : {C : Set X // IsMulticurve C} => IsotopicB (C : Set X) D :=
    ⟨fun C => IsotopicB.refl C.1, IsotopicB.symm, IsotopicB.trans⟩
  exact Quot.eq.trans he.eqvGen_iff

/-- Every class is the class of a multicurve. -/
theorem exists_mk_eq (c : MulticurveClass X) :
    ∃ (C : Set X) (hC : IsMulticurve C), mk C hC = c := by
  induction c using Quot.inductionOn with
  | _ C => exact ⟨C.1, C.2, rfl⟩

/-- The class of the empty multicurve contains the empty multicurve alone. -/
theorem mk_empty_eq_mk_iff {C : Set X} (h : IsMulticurve (∅ : Set X)) (hC : IsMulticurve C) :
    mk ∅ h = mk C hC ↔ C = ∅ :=
  (mk_eq_mk_iff h hC).trans IsotopicB.empty_left_iff

end MulticurveClass

end Surface
