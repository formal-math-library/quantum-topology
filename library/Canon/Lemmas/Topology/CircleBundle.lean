import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# Local trivialisations and maps to the circle

General facts, stated in Mathlib's terms only, that the tests of `Topology.FibersOverCircle`
rest on.

* Local trivialisations (`Bundle.Trivialization`): a trivialisation can be rewritten with the
  actual fibre as its fibre; a homeomorphism onto a product is a global trivialisation; a group
  homomorphism with a locally continuous section is locally trivial; a trivialisation of `g`
  gives one of `(z, x) ↦ g z`; the projection of a product is locally trivial; over a connected
  base all fibres of a locally trivial map are homeomorphic.
* Maps to the circle: on a compact space a map that is trivial on the fundamental group is not
  a bundle projection; the circle is locally path-connected; its power maps and the nontrivial
  characters of the three-torus are locally trivial.
-/

open Bundle Topology Filter Real

namespace Bundle.Trivialization

variable {Z B F : Type*} [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace F]
  {proj : Z → B}

/-- A local trivialisation with fibre `F` whose base set contains `b` can be rewritten as one
whose fibre is the actual fibre of the projection over `b`. -/
theorem exists_preimage_singleton (e : Trivialization F proj) {b : B} (hb : b ∈ e.baseSet) :
    ∃ e' : Trivialization (proj ⁻¹' {b}) proj, e'.baseSet = e.baseSet :=
  ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph hb).symm, rfl⟩

/-- A homeomorphism onto the product `B × F` that turns the projection into the first
coordinate is a trivialisation over the whole base. -/
theorem exists_of_homeomorph (h : Z ≃ₜ B × F) (hproj : ∀ x, (h x).1 = proj x) :
    ∃ e : Trivialization F proj, e.baseSet = Set.univ :=
  ⟨{ toOpenPartialHomeomorph := h.toOpenPartialHomeomorph
     baseSet := Set.univ
     open_baseSet := isOpen_univ
     source_eq := by simp
     target_eq := by simp
     proj_toFun := fun x _ => hproj x }, rfl⟩

/-- A group homomorphism `f` onto a commutative topological group `B` that has a section `s`
continuous on a neighbourhood `U` of `1` is locally trivial: over the translate `b • U` it is
trivialised by `x ↦ (f x, x * (s (f x * b⁻¹))⁻¹)`, with values in the fibre over `b`. -/
theorem exists_of_section {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    (f : G →* B) (hf : Continuous f) (s : B → G) (hfs : ∀ u, f (s u) = u) {U : Set B}
    (hU : IsOpen U) (h1 : (1 : B) ∈ U) (hs : ContinuousOn s U) (b : B) :
    ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := by
  have hV : IsOpen {u : B | u * b⁻¹ ∈ U} := hU.preimage (by fun_prop)
  have hfib : ∀ x : G, x * (s (f x * b⁻¹))⁻¹ ∈ f ⁻¹' {b} := fun x => by
    simp [hfs]
  have hcont : ContinuousOn (fun x : G => x * (s (f x * b⁻¹))⁻¹) (f ⁻¹' {u : B | u * b⁻¹ ∈ U}) := by
    refine continuousOn_id.mul (ContinuousOn.inv ?_)
    exact hs.comp (by fun_prop : Continuous fun x : G => f x * b⁻¹).continuousOn (fun x hx => hx)
  refine ⟨
    { toFun := fun x => (f x, ⟨x * (s (f x * b⁻¹))⁻¹, hfib x⟩)
      invFun := fun p => p.2.1 * s (p.1 * b⁻¹)
      source := f ⁻¹' {u : B | u * b⁻¹ ∈ U}
      target := {u : B | u * b⁻¹ ∈ U} ×ˢ Set.univ
      map_source' := fun x hx => ⟨hx, Set.mem_univ _⟩
      map_target' := fun p hp => by
        have h2 : f p.2.1 = b := p.2.2
        show f (p.2.1 * s (p.1 * b⁻¹)) * b⁻¹ ∈ U
        rw [map_mul, hfs, h2, mul_comm b, inv_mul_cancel_right]
        exact hp.1
      left_inv' := fun x _ => by simp
      right_inv' := fun p _ => by
        have h2 : f p.2.1 = b := p.2.2
        have h3 : f (p.2.1 * s (p.1 * b⁻¹)) = p.1 := by
          rw [map_mul, hfs, h2, mul_comm b, inv_mul_cancel_right]
        refine Prod.ext h3 (Subtype.ext ?_)
        show p.2.1 * s (p.1 * b⁻¹) * (s (f (p.2.1 * s (p.1 * b⁻¹)) * b⁻¹))⁻¹ = p.2.1
        rw [h3, mul_inv_cancel_right]
      open_source := hV.preimage hf
      open_target := hV.prod isOpen_univ
      continuousOn_toFun := hf.continuousOn.prodMk
        (Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hcont)
      continuousOn_invFun := by
        refine ContinuousOn.mul (by fun_prop) ?_
        exact hs.comp (by fun_prop : Continuous fun p : B × (f ⁻¹' {b}) => p.1 * b⁻¹).continuousOn
          (fun p hp => hp.1)
      baseSet := {u : B | u * b⁻¹ ∈ U}
      open_baseSet := hV
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun x _ => rfl }, ?_⟩
  show b * b⁻¹ ∈ U
  rw [mul_inv_cancel]
  exact h1

/-- The projection of a product onto its first factor is locally trivial. -/
theorem exists_fst (b : B) :
    ∃ e : Trivialization ((Prod.fst : B × F → B) ⁻¹' {b}) (Prod.fst : B × F → B),
      b ∈ e.baseSet := by
  obtain ⟨e, he⟩ := exists_of_homeomorph (proj := (Prod.fst : B × F → B))
    (Homeomorph.refl (B × F)) (fun _ => rfl)
  have hb : b ∈ e.baseSet := he ▸ Set.mem_univ b
  obtain ⟨e', he'⟩ := e.exists_preimage_singleton hb
  exact ⟨e', he' ▸ hb⟩

/-- A trivialisation of `g : Z → B` gives one of `(z, x) ↦ g z` on `Z × X`, over the same base
set and with fibre `F × X`. -/
theorem exists_comp_fst {X : Type*} [TopologicalSpace X] (e : Trivialization F proj) :
    ∃ e' : Trivialization (F × X) (fun p : Z × X => proj p.1), e'.baseSet = e.baseSet := by
  refine ⟨
    { toOpenPartialHomeomorph :=
        (e.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl X)).transHomeomorph
          (Homeomorph.prodAssoc B F X)
      baseSet := e.baseSet
      open_baseSet := e.open_baseSet
      source_eq := by
        ext p
        simp [e.source_eq]
      target_eq := by
        ext ⟨b, y, x⟩
        simp [e.target_eq]
        rfl
      proj_toFun := fun p hp => by
        have hp1 : p.1 ∈ e.source := by simpa using hp
        show (e p.1).1 = proj p.1
        exact e.coe_fst hp1 }, rfl⟩

/-- Over a preconnected base, all fibres of a locally trivial map are homeomorphic. -/
theorem nonempty_homeomorph_fiber [PreconnectedSpace B]
    (h : ∀ b : B, ∃ e : Trivialization (proj ⁻¹' {b}) proj, b ∈ e.baseSet) (b b' : B) :
    Nonempty (proj ⁻¹' {b} ≃ₜ proj ⁻¹' {b'}) := by
  have key : ∀ c : B, ∃ V : Set B, IsOpen V ∧ c ∈ V ∧
      ∀ c' ∈ V, Nonempty (proj ⁻¹' {c} ≃ₜ proj ⁻¹' {c'}) := fun c => by
    obtain ⟨e, he⟩ := h c
    exact ⟨e.baseSet, e.open_baseSet, he, fun c' hc' =>
      ⟨(e.preimageSingletonHomeomorph hc').symm⟩⟩
  have hclopen : IsClopen {c : B | Nonempty (proj ⁻¹' {b} ≃ₜ proj ⁻¹' {c})} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro c hc
      obtain ⟨V, hV, hcV, hVc⟩ := key c
      refine ⟨V, fun c' hc' hmem => hc ?_, hV, hcV⟩
      obtain ⟨g⟩ := hmem
      obtain ⟨g'⟩ := hVc c' hc'
      exact ⟨g.trans g'.symm⟩
    · rw [isOpen_iff_forall_mem_open]
      intro c hc
      obtain ⟨V, hV, hcV, hVc⟩ := key c
      refine ⟨V, fun c' hc' => ?_, hV, hcV⟩
      obtain ⟨g⟩ := hc
      obtain ⟨g'⟩ := hVc c' hc'
      exact ⟨g.trans g'⟩
  have huniv := hclopen.eq_univ ⟨b, ⟨Homeomorph.refl _⟩⟩
  have : b' ∈ {c : B | Nonempty (proj ⁻¹' {b} ≃ₜ proj ⁻¹' {c})} := by
    rw [huniv]
    exact Set.mem_univ _
  exact this

end Bundle.Trivialization

namespace Circle

variable {N : Type*} [TopologicalSpace N]

/-- If `F` lifts `f` through `Circle.exp` and `f` maps the neighbourhoods of `x₁` onto
neighbourhoods of `f x₁` (as a bundle projection does), then `F` has no local maximum at
`x₁`: points slightly ahead of `f x₁` on the circle are attained near `x₁`. -/
theorem not_isLocalMax_of_map_nhds {f : N → Circle} {F : N → ℝ}
    (hF : ∀ x, Circle.exp (F x) = f x) {x₁ : N} (hFc : ContinuousAt F x₁)
    (hopen : map f (𝓝 x₁) = 𝓝 (f x₁)) : ¬ IsLocalMax F x₁ := by
  intro hmax
  have hU : {x | F x ≤ F x₁ ∧ |F x - F x₁| < 1} ∈ 𝓝 x₁ := by
    refine inter_mem hmax ?_
    have : Metric.ball (F x₁) 1 ∈ 𝓝 (F x₁) := Metric.ball_mem_nhds _ one_pos
    have h2 := hFc this
    filter_upwards [h2] with x hx
    have hx' : dist (F x) (F x₁) < 1 := hx
    rwa [Real.dist_eq] at hx'
  have himg : f '' {x | F x ≤ F x₁ ∧ |F x - F x₁| < 1} ∈ 𝓝 (f x₁) := by
    rw [← hopen]
    exact image_mem_map hU
  have hcurve : Tendsto (fun ε : ℝ => Circle.exp (F x₁ + ε)) (𝓝[>] 0) (𝓝 (f x₁)) := by
    have h1 : Continuous fun ε : ℝ => Circle.exp (F x₁ + ε) :=
      Circle.exp.continuous.comp (by fun_prop)
    have h2 := h1.tendsto 0
    simp only [add_zero, hF] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Circle.exp (F x₁ + ε) ∈ f '' {x | F x ≤ F x₁ ∧ |F x - F x₁| < 1} := hcurve himg
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨x, ⟨hle, habs⟩, hx⟩, hε1, hε0⟩ := (hev.and (hsmall.and hpos)).exists
  rw [← hF x] at hx
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hx
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  rw [abs_lt] at habs
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos'
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hpos'
      nlinarith
  subst hm0
  simp at hm
  linarith

/-- On a nonempty compact, path-connected and locally path-connected space, a continuous map to
the circle that kills the fundamental group cannot map the neighbourhoods of every point onto
neighbourhoods of its image.  In particular it is not the projection of a fibre bundle. -/
theorem exists_map_nhds_ne_of_map_eq_one [CompactSpace N] [Nonempty N] [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] (f : C(N, Circle)) (x₀ : N)
    (h : ∀ γ : FundamentalGroup N x₀, FundamentalGroup.map f x₀ γ = 1) :
    ∃ x₁ : N, map f (𝓝 x₁) ≠ 𝓝 (f x₁) := by
  obtain ⟨F, hF⟩ := exists_lift_of_forall_map_eq_one f x₀ h
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty F.continuous.continuousOn
  refine ⟨x₁, fun hopen => ?_⟩
  exact not_isLocalMax_of_map_nhds hF F.continuous.continuousAt hopen
    (hx₁.isLocalMax Filter.univ_mem)

end Circle

namespace Circle

/-- The circle is locally path-connected, being a quotient of the real line. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace Circle :=
  (Circle.isCoveringMap_exp.isQuotientMap
    Circle.isAddQuotientCoveringMap_exp.surjective).locallyPathConnectedSpace

/-- The `n`-th power map of the circle, `n ≠ 0`, is locally trivial: near `1` it has the
continuous section `u ↦ exp (arg u / n)`. -/
theorem exists_trivialization_zpow {n : ℤ} (hn : n ≠ 0) (b : Circle) :
    ∃ e : Trivialization ((fun z : Circle => z ^ n) ⁻¹' {b}) (fun z : Circle => z ^ n),
      b ∈ e.baseSet := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  refine Trivialization.exists_of_section (zpowGroupHom n : Circle →* Circle)
    (continuous_zpow n) (fun u => Circle.exp (Complex.arg u / n)) (fun u => ?_)
    (U := {u : Circle | (u : ℂ) ∈ Complex.slitPlane})
    (Complex.isOpen_slitPlane.preimage continuous_subtype_val) ?_ ?_ b
  · show Circle.exp (Complex.arg u / n) ^ n = u
    rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hn', Circle.exp_arg]
  · show ((1 : Circle) : ℂ) ∈ Complex.slitPlane
    simp
  · refine Circle.exp.continuous.comp_continuousOn (ContinuousOn.div_const ?_ _)
    intro u hu
    exact ((Complex.continuousAt_arg hu).comp continuous_subtype_val.continuousAt).continuousWithinAt

/-- A nontrivial character `(z₁, z₂, z₃) ↦ z₁ ^ a * (z₂ ^ b * z₃ ^ c)` of the three-torus is
locally trivial: near `1` it has the continuous section
`u ↦ (exp (a * t), exp (b * t), exp (c * t))` with `t = arg u / (a² + b² + c²)`. -/
theorem exists_trivialization_torusCharacter {a b c : ℤ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (u : Circle) :
    ∃ e : Trivialization
      ((fun p : Circle × Circle × Circle => p.1 ^ a * (p.2.1 ^ b * p.2.2 ^ c)) ⁻¹' {u})
      (fun p : Circle × Circle × Circle => p.1 ^ a * (p.2.1 ^ b * p.2.2 ^ c)),
      u ∈ e.baseSet := by
  have hd : (a : ℝ) * a + b * b + c * c ≠ 0 := by
    have ha : (a : ℝ) ≠ 0 ∨ (b : ℝ) ≠ 0 ∨ (c : ℝ) ≠ 0 := by
      rcases h with h | h | h
      · exact Or.inl (Int.cast_ne_zero.mpr h)
      · exact Or.inr (Or.inl (Int.cast_ne_zero.mpr h))
      · exact Or.inr (Or.inr (Int.cast_ne_zero.mpr h))
    rcases ha with ha | ha | ha
    · have := mul_self_pos.mpr ha
      nlinarith [mul_self_nonneg (b : ℝ), mul_self_nonneg (c : ℝ)]
    · have := mul_self_pos.mpr ha
      nlinarith [mul_self_nonneg (a : ℝ), mul_self_nonneg (c : ℝ)]
    · have := mul_self_pos.mpr ha
      nlinarith [mul_self_nonneg (a : ℝ), mul_self_nonneg (b : ℝ)]
  have hcont : ContinuousOn (fun u : Circle => Complex.arg u / ((a : ℝ) * a + b * b + c * c))
      {u : Circle | (u : ℂ) ∈ Complex.slitPlane} := fun u hu =>
    (((Complex.continuousAt_arg hu).comp continuous_subtype_val.continuousAt).div_const
      _).continuousWithinAt
  have hU : IsOpen {u : Circle | (u : ℂ) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage continuous_subtype_val
  refine Trivialization.exists_of_section (G := Circle × Circle × Circle) (B := Circle)
    (((zpowGroupHom a).comp (MonoidHom.fst Circle (Circle × Circle))) *
      (((zpowGroupHom b).comp ((MonoidHom.fst Circle Circle).comp
          (MonoidHom.snd Circle (Circle × Circle)))) *
        ((zpowGroupHom c).comp ((MonoidHom.snd Circle Circle).comp
          (MonoidHom.snd Circle (Circle × Circle))))))
    (by
      show Continuous fun p : Circle × Circle × Circle => p.1 ^ a * (p.2.1 ^ b * p.2.2 ^ c)
      fun_prop)
    (fun u => (Circle.exp (a * (Complex.arg u / ((a : ℝ) * a + b * b + c * c))),
      Circle.exp (b * (Complex.arg u / ((a : ℝ) * a + b * b + c * c))),
      Circle.exp (c * (Complex.arg u / ((a : ℝ) * a + b * b + c * c)))))
    (fun u => ?_) hU ?_ ?_ u
  · show Circle.exp (a * (Complex.arg u / ((a : ℝ) * a + b * b + c * c))) ^ a *
      (Circle.exp (b * (Complex.arg u / ((a : ℝ) * a + b * b + c * c))) ^ b *
        Circle.exp (c * (Complex.arg u / ((a : ℝ) * a + b * b + c * c))) ^ c) = u
    rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add,
      ← Circle.exp_add]
    have h1 : a • ((a : ℝ) * (Complex.arg u / ((a : ℝ) * a + b * b + c * c))) +
        (b • ((b : ℝ) * (Complex.arg u / ((a : ℝ) * a + b * b + c * c))) +
          c • ((c : ℝ) * (Complex.arg u / ((a : ℝ) * a + b * b + c * c)))) = Complex.arg u := by
      simp only [zsmul_eq_mul]
      have h2 : (a : ℝ) * (a * (Complex.arg u / ((a : ℝ) * a + b * b + c * c))) +
          (b * (b * (Complex.arg u / ((a : ℝ) * a + b * b + c * c))) +
            c * (c * (Complex.arg u / ((a : ℝ) * a + b * b + c * c)))) =
          ((a : ℝ) * a + b * b + c * c) * (Complex.arg u / ((a : ℝ) * a + b * b + c * c)) := by
        ring
      rw [h2, mul_div_cancel₀ _ hd]
    rw [h1, Circle.exp_arg]
  · show ((1 : Circle) : ℂ) ∈ Complex.slitPlane
    simp
  · refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
    · exact Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul hcont)
    · exact Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul hcont)
    · exact Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul hcont)

end Circle
