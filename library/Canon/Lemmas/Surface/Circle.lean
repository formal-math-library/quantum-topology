/-
Topological lemmas about maps of the circle, used by the tests on curves on surfaces.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Maps of the circle

Elementary homotopy facts about the circle `Circle`, proved with the covering map
`Circle.exp : ℝ → Circle`.

* `Circle.not_exists_continuous_section_exp`: `Circle.exp` has no continuous section.
* `Circle.not_nullhomotopic_id`: the identity of the circle is not null-homotopic.
* `Circle.not_nullhomotopic_of_comp_eq_id`: a loop that some map to the circle sends to the
  identity is not null-homotopic.
-/

open Topology

namespace Circle

/-- The covering map `Circle.exp : ℝ → Circle` has no continuous section. -/
theorem not_exists_continuous_section_exp :
    ¬ ∃ s : Circle → ℝ, Continuous s ∧ ∀ z, Circle.exp (s z) = z := by
  rintro ⟨s, hs, hsec⟩
  -- both `s ∘ exp` and `t ↦ t + s 1` lift `exp` and agree at `0`
  have key : ∀ t : ℝ, s (Circle.exp t) = t + s 1 := by
    intro t
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun t : ℝ => s (Circle.exp t)) (g₂ := fun t : ℝ => t + s 1)
      (hs.comp Circle.exp.continuous) (by fun_prop)
      (by
        funext t
        simp only [Function.comp_apply, hsec, Circle.exp_add, mul_one]) 0
      (by simp)
    exact congr_fun h t
  have h1 := key (2 * Real.pi)
  rw [Circle.exp_two_pi] at h1
  have : (2 : ℝ) * Real.pi = 0 := by linarith
  have hpi := Real.pi_pos
  linarith

/-- The identity map of the circle is not null-homotopic. -/
theorem not_nullhomotopic_id : ¬ (ContinuousMap.id Circle).Nullhomotopic := by
  rintro ⟨c, ⟨H⟩⟩
  -- reverse the homotopy so that it starts at the constant map, and lift it
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective c
  let G : ContinuousMap.Homotopy (ContinuousMap.const Circle c) (ContinuousMap.id Circle) := H.symm
  let K : C(unitInterval × Circle, Circle) := G.toContinuousMap
  have K0 : ∀ a, K (0, a) = Circle.exp ((ContinuousMap.const Circle t₀) a) := by
    intro a
    simp [K, ht₀]
  let L := Circle.isCoveringMap_exp.liftHomotopy K (ContinuousMap.const Circle t₀) K0
  refine not_exists_continuous_section_exp ⟨fun z => L (1, z), by fun_prop, fun z => ?_⟩
  have h := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts K
    (ContinuousMap.const Circle t₀) K0) (1, z)
  have h1 : K (1, z) = z := by simp [K]
  exact h.trans h1

/-- If a continuous map `r : X → Circle` composed with a loop `γ` is the identity of the
circle, then `γ` is not null-homotopic. -/
theorem not_nullhomotopic_of_comp_eq_id {X : Type*} [TopologicalSpace X] (γ : C(Circle, X))
    (r : C(X, Circle)) (h : ∀ z, r (γ z) = z) : ¬ γ.Nullhomotopic := by
  intro hγ
  have := hγ.comp_right r
  have e : r.comp γ = ContinuousMap.id Circle := by
    ext z
    simp [h]
  rw [e] at this
  exact not_nullhomotopic_id this

/-- Two embeddings of the circle with the same image differ by a self-homeomorphism of the
circle. -/
theorem exists_homeomorph_of_range_eq {X : Type*} [TopologicalSpace X] {γ γ' : Circle → X}
    (hγ : IsEmbedding γ) (hγ' : IsEmbedding γ') (h : Set.range γ = Set.range γ') :
    ∃ φ : Circle ≃ₜ Circle, ∀ z, γ' z = γ (φ z) := by
  refine ⟨(hγ'.toHomeomorph.trans (Homeomorph.setCongr h.symm)).trans hγ.toHomeomorph.symm,
    fun z => ?_⟩
  have h1 : ((hγ.toHomeomorph (((hγ'.toHomeomorph.trans (Homeomorph.setCongr h.symm)).trans
      hγ.toHomeomorph.symm) z) : Set.range γ) : X) = γ' z := by
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rfl
  rw [← h1]
  rfl

/-- Being null-homotopic does not depend on the parametrisation of an embedded circle. -/
theorem nullhomotopic_of_range_eq {X : Type*} [TopologicalSpace X] {γ γ' : C(Circle, X)}
    (hγ : IsEmbedding γ) (hγ' : IsEmbedding γ') (h : Set.range γ = Set.range γ')
    (hn : γ.Nullhomotopic) : γ'.Nullhomotopic := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_range_eq hγ hγ' h
  have e : γ' = γ.comp (φ : C(Circle, Circle)) := by
    ext z
    simp [hφ]
  rw [e]
  exact hn.comp_left _

/-- Every loop in a contractible space is null-homotopic. -/
theorem nullhomotopic_of_contractibleSpace {X : Type*} [TopologicalSpace X] [ContractibleSpace X]
    (γ : C(Circle, X)) : γ.Nullhomotopic := by
  have h := (id_nullhomotopic X).comp_left γ
  simpa using h

/-- A continuous real function on the circle is not injective: it takes the same value at some
pair of antipodal points. -/
theorem not_injective_of_continuous_real {f : Circle → ℝ} (hf : Continuous f) :
    ¬ Function.Injective f := by
  intro hinj
  -- `g z = f z - f (-z)` is odd, so it vanishes somewhere on the connected circle
  have hg : Continuous fun z : Circle => f z - f (-z) := hf.sub (hf.comp continuous_neg)
  have h0 : (0 : ℝ) ∈ Set.range fun z : Circle => f z - f (-z) := by
    rcases le_total (f 1 - f (-1)) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨1, h⟩ ⟨-1, by simpa using h⟩
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨-1, by simpa using h⟩ ⟨1, h⟩
  obtain ⟨z, hz⟩ := h0
  have : f z = f (-z) := by
    have hz' : f z - f (-z) = 0 := hz
    linarith
  exact Circle.neg_ne_self z (hinj this).symm

/-- The inclusion of the circle into the complex plane is an embedding. -/
theorem isEmbedding_coe : IsEmbedding ((↑) : Circle → ℂ) := IsEmbedding.subtypeVal

/-- The image of the circle in the complex plane is the unit sphere. -/
theorem range_coe : Set.range ((↑) : Circle → ℂ) = Metric.sphere 0 1 := Subtype.range_coe

/-- The circle, included into the closed unit disc as its boundary. -/
def toClosedBall : C(Circle, Metric.closedBall (0 : ℂ) 1) where
  toFun z := ⟨z, by simp [Circle.norm_coe]⟩
  continuous_toFun := by fun_prop

/-- The boundary inclusion of the circle into the closed unit disc is an embedding. -/
theorem isEmbedding_toClosedBall : IsEmbedding toClosedBall := by
  refine IsEmbedding.of_comp toClosedBall.continuous continuous_subtype_val ?_
  exact isEmbedding_coe

/-- The image of the boundary inclusion is the set of points of norm one. -/
theorem range_toClosedBall :
    Set.range toClosedBall = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    simp [toClosedBall, Circle.norm_coe]
  · intro hz
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext rfl⟩

/-- The closed unit disc is contractible. -/
theorem contractibleSpace_closedBall : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩

/-- A loop that extends over the closed unit disc is null-homotopic. -/
theorem nullhomotopic_of_extends_closedBall {X : Type*} [TopologicalSpace X]
    (f : C(Metric.closedBall (0 : ℂ) 1, X)) : (f.comp toClosedBall).Nullhomotopic := by
  have := contractibleSpace_closedBall
  exact (nullhomotopic_of_contractibleSpace toClosedBall).comp_right f

/-- The radial retraction `z ↦ z / ‖z‖` of the punctured plane onto the circle. -/
noncomputable def ofNonzero : C({z : ℂ // z ≠ 0}, Circle) where
  toFun z := ⟨(z : ℂ) / ‖(z : ℂ)‖, by
    have hz : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 z.2
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, Complex.norm_real, norm_norm, div_self hz]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div (by fun_prop) (by fun_prop) ?_
    intro z
    exact_mod_cast norm_ne_zero_iff.2 z.2

/-- The inclusion of the circle into the punctured plane. -/
def toNonzero : C(Circle, {z : ℂ // z ≠ 0}) where
  toFun z := ⟨z, z.coe_ne_zero⟩
  continuous_toFun := by fun_prop

/-- The radial retraction restricts to the identity on the circle. -/
theorem ofNonzero_toNonzero (z : Circle) : ofNonzero (toNonzero z) = z := by
  apply Circle.ext
  show (z : ℂ) / ‖(z : ℂ)‖ = z
  rw [Circle.norm_coe]
  simp

/-- The inclusion of the circle into the punctured plane is an embedding. -/
theorem isEmbedding_toNonzero : IsEmbedding toNonzero := by
  refine IsEmbedding.of_comp toNonzero.continuous continuous_subtype_val ?_
  exact isEmbedding_coe

/-- The image of the circle in the punctured plane is the set of points of norm one. -/
theorem range_toNonzero : Set.range toNonzero = {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    simp [toNonzero, Circle.norm_coe]
  · intro hz
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext rfl⟩

/-- The map `z ↦ (exp (re z), exp (im z))` from the closed unit disc to the torus, a small
coordinate disc around the point `(1, 1)`. -/
noncomputable def discToTorus : C(Metric.closedBall (0 : ℂ) 1, Circle × Circle) where
  toFun z := (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)
  continuous_toFun := by fun_prop

/-- The coordinate disc of the torus is embedded. -/
theorem isEmbedding_discToTorus : IsEmbedding discToTorus := by
  refine (discToTorus.continuous.isClosedEmbedding ?_).isEmbedding
  intro z w h
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have hmem : ∀ u : ℂ, ‖u‖ ≤ 1 → u.re ∈ Set.Icc (-1 : ℝ) 1 ∧ u.im ∈ Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    have h1 := Complex.abs_re_le_norm u
    have h2 := Complex.abs_im_le_norm u
    exact ⟨abs_le.1 (h1.trans hu), abs_le.1 (h2.trans hu)⟩
  have hinj := Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith [Real.two_le_pi])
  have h1 : (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im) =
      (Circle.exp (w : ℂ).re, Circle.exp (w : ℂ).im) := h
  rw [Prod.mk.injEq] at h1
  apply Subtype.ext
  apply Complex.ext
  · exact hinj (hmem _ hz).1 (hmem _ hw).1 h1.1
  · exact hinj (hmem _ hz).2 (hmem _ hw).2 h1.2

/-- A space homeomorphic to the circle is not contractible. -/
theorem not_contractibleSpace_of_homeomorph {Y : Type*} [TopologicalSpace Y] (e : Circle ≃ₜ Y) :
    ¬ ContractibleSpace Y := by
  intro hY
  have h1 : ((e : C(Circle, Y))).Nullhomotopic := nullhomotopic_of_contractibleSpace _
  have h2 := h1.comp_right (e.symm : C(Y, Circle))
  have e2 : (e.symm : C(Y, Circle)).comp (e : C(Circle, Y)) = ContinuousMap.id Circle := by
    ext z
    simp
  rw [e2] at h2
  exact not_nullhomotopic_id h2

/-- The closed unit disc is not homeomorphic to the circle. -/
theorem not_nonempty_homeomorph_closedBall :
    ¬ Nonempty (Circle ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  rintro ⟨e⟩
  exact not_contractibleSpace_of_homeomorph e contractibleSpace_closedBall

/-- An embedded circle that some map to the circle sends identically onto the circle is not the
boundary circle of an embedded closed disc. -/
theorem not_exists_disc_of_retraction {X : Type*} [TopologicalSpace X] (γ : C(Circle, X))
    (hγ : IsEmbedding γ) (r : C(X, Circle)) (h : ∀ z, r (γ z) = z) :
    ¬ ∃ f : Metric.closedBall (0 : ℂ) 1 → X,
      IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = Set.range γ := by
  rintro ⟨f, hf, hfγ⟩
  have hn : ((⟨f, hf.continuous⟩ : C(_, X)).comp toClosedBall).Nullhomotopic :=
    nullhomotopic_of_extends_closedBall _
  have hr : Set.range ((⟨f, hf.continuous⟩ : C(_, X)).comp toClosedBall) = Set.range γ := by
    rw [ContinuousMap.coe_comp, Set.range_comp, range_toClosedBall]
    exact hfγ
  exact not_nullhomotopic_of_comp_eq_id γ r h
    (nullhomotopic_of_range_eq (hf.comp isEmbedding_toClosedBall) hγ hr hn)

/-- The loop `z ↦ exp (π * re z)`: it runs once around the circle and then back. -/
noncomputable def foldLoop : C(Circle, Circle) where
  toFun z := Circle.exp (Real.pi * (z : ℂ).re)
  continuous_toFun := by fun_prop

/-- The folded loop covers the circle. -/
theorem foldLoop_surjective : Function.Surjective foldLoop := by
  intro w
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi, Circle.exp θ = w :=
    ⟨Complex.arg (w : ℂ), Complex.arg_mem_Ioc _, Circle.exp_arg w⟩
  have hpi := Real.pi_pos
  have h1 : -1 ≤ θ / Real.pi := by
    rw [le_div_iff₀ hpi]
    linarith [hθ.1]
  have h2 : θ / Real.pi ≤ 1 := by
    rw [div_le_one hpi]
    exact hθ.2
  refine ⟨Circle.exp (Real.arccos (θ / Real.pi)), ?_⟩
  show Circle.exp (Real.pi * ((Circle.exp (Real.arccos (θ / Real.pi)) : Circle) : ℂ).re) = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos h1 h2,
    mul_div_cancel₀ _ hpi.ne']

/-- The folded loop is null-homotopic: it factors through the real line. -/
theorem foldLoop_nullhomotopic : foldLoop.Nullhomotopic := by
  have h : ((⟨fun z : Circle => (z : ℂ).re, by fun_prop⟩ : C(Circle, ℝ))).Nullhomotopic :=
    nullhomotopic_of_contractibleSpace _
  exact h.comp_right (⟨fun t : ℝ => Circle.exp (Real.pi * t), by fun_prop⟩ : C(ℝ, Circle))

/-- In the annulus `Circle × [0, ∞)` the complement of the boundary circle is connected. -/
theorem isPreconnected_compl_annulus_boundary :
    IsPreconnected {p : Circle × NNReal | p.2 = 0}ᶜ := by
  have : PreconnectedSpace (Set.Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
  have e : {p : Circle × NNReal | p.2 = 0}ᶜ = Set.range fun q : Circle × Set.Ioi (0 : ℝ) =>
      ((q.1, ⟨q.2, q.2.2.le⟩) : Circle × NNReal) := by
    ext ⟨z, w⟩
    constructor
    · intro hw
      have hw0 : w ≠ 0 := hw
      exact ⟨(z, ⟨w, pos_iff_ne_zero.2 hw0⟩), rfl⟩
    · rintro ⟨⟨z', r⟩, hr⟩ hw
      have hw0 : w = 0 := hw
      have : (r : ℝ) = (w : ℝ) := congrArg (fun p : Circle × NNReal => (p.2 : ℝ)) hr
      rw [hw0] at this
      exact (ne_of_gt r.2) this
  rw [e]
  exact isPreconnected_range (continuous_fst.prodMk
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _))

/-- In the annulus `Circle × [0, ∞)` the complement of the circle at height `1` is not
connected. -/
theorem not_isPreconnected_compl_annulus_level :
    ¬ IsPreconnected {p : Circle × NNReal | p.2 = 1}ᶜ := by
  intro h
  obtain ⟨p, -, hpu, hpv⟩ := h {p | p.2 < 1} {p | 1 < p.2}
    (isOpen_lt continuous_snd continuous_const) (isOpen_lt continuous_const continuous_snd)
    (fun p hp => lt_or_gt_of_ne hp)
    ⟨((1 : Circle), (0 : NNReal)), by simp, by simp⟩
    ⟨((1 : Circle), (2 : NNReal)), by simp, by simp⟩
  exact lt_asymm (show p.2 < 1 from hpu) (show 1 < p.2 from hpv)

/-- A level circle `Circle × {y}` of a product `Circle × Y` is not the boundary circle of an
embedded closed disc. -/
theorem not_exists_disc_prod_level {Y : Type*} [TopologicalSpace Y] (y : Y) :
    ¬ ∃ f : Metric.closedBall (0 : ℂ) 1 → Circle × Y,
      IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = {p : Circle × Y | p.2 = y} := by
  have e : {p : Circle × Y | p.2 = y} =
      Set.range (⟨fun z => (z, y), by fun_prop⟩ : C(Circle, Circle × Y)) := by
    ext ⟨z, w⟩
    simp [eq_comm]
  rw [e]
  exact not_exists_disc_of_retraction _ (isEmbedding_prodMkLeft y) ⟨Prod.fst, continuous_fst⟩
    fun _ => rfl

end Circle
