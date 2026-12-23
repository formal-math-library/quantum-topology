import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.SigmaManifold
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GenericTimes
import Canon.Topology.Surface.Curve.GoldmanBracket
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# General position of the projection of a link

`Canon.SurfaceFamily.IsGenericOn` says that the projection to a surface of a link is in general
position at the parameters in a set `S`.  The official notion for a map of a one-dimensional
manifold into a surface is `IsGenericImmersion`.

## Main results

* `isGenericOn_iff`: they agree when `S` is open and its parameters are those of a one-dimensional
  manifold.
* `exists_isGenericOn_univ_iff`: for all parameters the manifold is a disjoint union of circles.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Published3.Links.GenericProjection

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {e e' : EuclideanSpace ℝ (Fin 1)}

/-- The image of a line is spanned by the image of any nonzero vector. -/
theorem range_eq_span (he : e ≠ 0) (L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] V) :
    LinearMap.range L = Submodule.span ℝ {L e} := by
  have h : Submodule.span ℝ {e} = ⊤ := (finrank_eq_one_iff_of_nonzero e he).1 (by simp)
  rw [← Submodule.map_top, ← h, Submodule.map_span, image_singleton]

/-- A linear map on a line is injective if it does not kill a nonzero vector. -/
theorem injective_iff (he : e ≠ 0) (L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] V) :
    Injective L ↔ L e ≠ 0 := by
  refine ⟨fun h h0 => he (h (h0.trans L.map_zero.symm)), fun h => ?_⟩
  refine (injective_iff_map_eq_zero L).2 fun x hx => ?_
  obtain ⟨r, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) e he).1 (by simp) x
  rw [map_smul, smul_eq_zero] at hx
  rw [hx.resolve_right h, zero_smul]

/-- Two lines span the plane if vectors on them are linearly independent. -/
theorem sup_range_eq_top_iff (he : e ≠ 0) (he' : e' ≠ 0)
    (L L' : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.range L ⊔ LinearMap.range L' = ⊤ ↔ LinearIndependent ℝ ![L e, L' e'] := by
  rw [range_eq_span he, range_eq_span he', ← Submodule.span_union, singleton_union,
    ← Matrix.range_cons_cons_empty]
  exact ⟨fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by simp),
    fun h => h.span_eq_top_of_card_eq_finrank' (by simp)⟩

end LinearAlgebra

section Parameter

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A map on a one-dimensional manifold that is smooth in a local parameter is smooth, and the
velocity in the parameter is the image of a nonzero tangent vector. -/
theorem contMDiffAt_and_exists {γ : ℝ → N} {c : ℝ → F} {f : N → F} {t : ℝ}
    (hγ : IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡 1) ∞ γ t) (hc : ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ c t)
    (h : f ∘ γ =ᶠ[𝓝 t] c) : ContMDiffAt (𝓡 1) (𝓡 2) ∞ f (γ t) ∧ ∃ e : EuclideanSpace ℝ (Fin 1),
      e ≠ 0 ∧ (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) f (γ t)) e = Canon.curveVelocity (𝓡 2) c t := by
  have ht : hγ.localInverse (γ t) = t := hγ.localInverse_left_inv hγ.localInverse_mem_target
  have hf : ContMDiffAt (𝓡 1) (𝓡 2) ∞ f (γ t) := by
    have h1 : ContMDiffAt (𝓡 1) (𝓡 2) ∞ (c ∘ hγ.localInverse) (γ t) :=
      ContMDiffAt.comp _ (by rwa [ht]) hγ.localInverse_contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    have h2 : Tendsto hγ.localInverse (𝓝 (γ t)) (𝓝 t) := by
      simpa only [ht] using hγ.localInverse_contMDiffAt.continuousAt.tendsto
    filter_upwards [h2.eventually h, hγ.localInverse_eventuallyEq_right] with y hy hy'
    exact (congrArg f hy').symm.trans hy
  refine ⟨hf, hγ.mfderivToContinuousLinearEquiv (by simp) (1 : ℝ), ?_, ?_⟩
  · exact (map_ne_zero_iff _ (hγ.mfderivToContinuousLinearEquiv (by simp)).injective).2
      (one_ne_zero (α := ℝ))
  · have h3 := mfderiv_comp t (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    rw [h.mfderiv_eq] at h3
    exact (congrArg (fun L => L (1 : ℝ)) h3).symm

end Parameter

/-- A set has at most two elements if of three elements two are equal. -/
theorem encard_le_two_iff {α : Type*} {s : Set α} :
    s.encard ≤ 2 ↔ ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y = z := by
  constructor
  · intro h x hx y hy z hz hxy hxz
    by_contra hyz
    have h3 : ({x, y, z} : Set α).encard = 3 := encard_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have := (h3.ge.trans (encard_le_encard (by
      rintro _ (rfl | rfl | rfl) <;> assumption : ({x, y, z} : Set α) ⊆ s))).trans h
    exact absurd this (by norm_num)
  · intro h
    by_cases hs : s.Subsingleton
    · exact (encard_le_one_iff_subsingleton.2 hs).trans (by norm_num)
    obtain ⟨x, hx, y, hy, hxy⟩ := not_subsingleton_iff.1 hs
    have hs' : s ⊆ {x, y} := fun z hz => by
      by_cases hxz : x = z
      · exact Or.inl hxz.symm
      · exact Or.inr (h x hx y hy z hz hxy hxz).symm
    exact (encard_le_encard hs').trans (encard_pair hxy).le

/-- The disjoint union of `n` circles is a manifold, and the angles are local parameters of it. -/
theorem exists_circles (n : ℕ) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Σ _ : Fin n, Circle))
      (_ : IsManifold (𝓡 1) ∞ (Σ _ : Fin n, Circle)), ∀ i, IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞
        fun t : ℝ => (⟨i, Circle.exp (2 * Real.pi * t)⟩ : Σ _ : Fin n, Circle) := by
  obtain ⟨cs, hm, h⟩ := Manifold.exists_sigma (fun _ : Fin n => Circle)
    (fun _ => EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) fun _ _ => .refl ℝ _
  have hi : ∀ i z, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞
      (Sigma.mk (β := fun _ : Fin n => Circle) i) z := fun i z => by
    let ι := Sigma.mk (β := fun _ : Fin n => Circle) i
    obtain ⟨g, -, hg⟩ := (h i).2 z
    refine ⟨⟨⟨ι, g, univ, range ι, fun x _ => mem_range_self x,
      fun _ _ => mem_univ _, fun x _ => hg x, ?_⟩, isOpen_univ, isOpen_range_sigmaMk,
      (h i).1.contMDiffOn, ?_⟩, mem_univ z, fun _ _ => rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact congrArg ι (hg x)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨g', hg', hx⟩ := (h i).2 x
      refine (hg'.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [isOpen_range_sigmaMk.mem_nhds (mem_range_self x)]
      rintro _ ⟨y, rfl⟩
      exact (hg y).trans (hx y).symm
  exact ⟨cs, hm, fun i t => IsLocalDiffeomorphAt.comp (𝓡 1) (Σ _ : Fin n, Circle)
    (Manifold.isLocalDiffeomorph_circleExp_mul (by simp [Real.pi_ne_zero]) t) (hi i _)⟩

section Projection

open Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : Canon.ManifoldOrientation J M} {p : M → F}
  {A : FibreAtlas (𝓡 2) J hM o p} {G : SurfaceFamily A} {τ : ℝ}

/-- **General position.**  Let the parameters in the open set `S` be local parameters of the
one-dimensional manifold `N`, two of them giving one point exactly if they are the same modulo a
period.  Then the projection is in general position on `S` at time `τ` exactly if it is a generic
immersion of `N`. -/
theorem isGenericOn_iff {S : Set (Fin G.numComponents × ℝ)} (hS : IsOpen S)
    {q : Fin G.numComponents × ℝ → N} (hq : ∀ x, ∃ a ∈ S, q a = x)
    (hqq : ∀ a ∈ S, ∀ b ∈ S, q a = q b ↔ SameParam a b)
    (hloc : ∀ a ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡 1) ∞ (fun t => q (a.1, t)) a.2)
    {f : N → F} (hf : ∀ a ∈ S, f (q a) = G.shadow a.1 (τ, a.2)) :
    G.IsGenericOn τ S ↔ IsGenericImmersion f := by
  have key : ∀ a ∈ S, ContMDiffAt (𝓡 1) (𝓡 2) ∞ f (q a) ∧ ∃ e : EuclideanSpace ℝ (Fin 1),
      e ≠ 0 ∧ (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) f (q a)) e = G.velocity τ a := fun a ha => by
    refine contMDiffAt_and_exists (hloc a ha) (((G.contMDiff_shadow a.1).comp
      (f := fun t => (τ, t)) (contDiff_const.prodMk contDiff_id).contMDiff).contMDiffAt) ?_
    filter_upwards [(hS.preimage (Continuous.prodMk_right a.1)).mem_nhds ha] with t ht
    exact hf _ ht
  have hmeet : ∀ a ∈ S, ∀ b ∈ S, G.IsMeeting τ a b ↔ q a ≠ q b ∧ f (q a) = f (q b) :=
    fun a ha b hb => by
      rw [hf a ha, hf b hb, SurfaceFamily.IsMeeting, ← hqq a ha b hb, and_comm]
  constructor
  · intro h
    refine ⟨fun x => ?_, fun x => ?_, fun y => encard_le_two_iff.2 ?_, fun x y hne hxy => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := hq x
      exact (key a ha).1
    · obtain ⟨a, ha, rfl⟩ := hq x
      obtain ⟨e, he, he'⟩ := (key a ha).2
      exact (injective_iff he _).2 (he'.trans_ne (h.immersed a ha))
    · intro x hx x' hx' x'' hx'' h1 h2
      obtain ⟨a, ha, rfl⟩ := hq x
      obtain ⟨b, hb, rfl⟩ := hq x'
      obtain ⟨c, hc, rfl⟩ := hq x''
      exact (hqq b hb c hc).2 (h.noTriple a ha b hb c hc
        ((hmeet a ha b hb).2 ⟨h1, hx.trans hx'.symm⟩)
        ((hmeet a ha c hc).2 ⟨h2, hx.trans hx''.symm⟩))
    · obtain ⟨a, ha, rfl⟩ := hq x
      obtain ⟨b, hb, rfl⟩ := hq y
      obtain ⟨e, he, hae⟩ := (key a ha).2
      obtain ⟨e', he', hbe⟩ := (key b hb).2
      refine (sup_range_eq_top_iff he he' _ _).2 ?_
      have := h.transverse a ha b hb ((hmeet a ha b hb).2 ⟨hne, hxy⟩)
      rwa [← hae, ← hbe] at this
  · intro h
    refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_, fun a ha b hb c hc hab hac => ?_⟩
    · obtain ⟨e, he, he'⟩ := (key a ha).2
      rw [← he']
      exact (injective_iff he _).1 (h.injective_mfderiv (q a))
    · obtain ⟨e, he, hae⟩ := (key a ha).2
      obtain ⟨e', he', hbe⟩ := (key b hb).2
      have hab' := (hmeet a ha b hb).1 hab
      rw [← hae, ← hbe]
      exact (sup_range_eq_top_iff he he' _ _).1 (h.transverse _ _ hab'.1 hab'.2)
    · have hab' := (hmeet a ha b hb).1 hab
      have hac' := (hmeet a ha c hc).1 hac
      exact (hqq b hb c hc).1 (encard_le_two_iff.1 (h.encard_fiber_le (f (q a))) _ rfl _
        hab'.2.symm _ hac'.2.symm hab'.1 hac'.1)

/-- At time `τ` the projection of the link is in general position exactly if it is a generic
immersion of the disjoint union of its circles. -/
theorem exists_isGenericOn_univ_iff (G : SurfaceFamily A) (τ : ℝ) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Σ _ : Fin G.numComponents, Circle))
      (_ : IsManifold (𝓡 1) ∞ (Σ _ : Fin G.numComponents, Circle))
      (f : (Σ _ : Fin G.numComponents, Circle) → F),
      (∀ i t, f ⟨i, Circle.exp (2 * Real.pi * t)⟩ = G.shadow i (τ, t)) ∧
        (G.IsGenericOn τ univ ↔ IsGenericImmersion f) := by
  obtain ⟨cs, hm, h⟩ := exists_circles G.numComponents
  have hexp : ∀ s t : ℝ, Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) ↔
      ∃ k : ℤ, t = s + k := fun s t => by
    rw [eq_comm, Circle.exp_eq_exp]
    refine exists_congr fun k => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (h.trans (by ring))
  have hsurj : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z := fun z =>
    ⟨Complex.arg z / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  choose t ht using hsurj
  have hf : ∀ (i : Fin G.numComponents) (s : ℝ),
      G.shadow i (τ, t (Circle.exp (2 * Real.pi * s))) = G.shadow i (τ, s) := fun i s => by
    obtain ⟨k, hk⟩ := (hexp _ _).1 (ht (Circle.exp (2 * Real.pi * s)))
    exact (G.shadow_add_int i τ _ k).symm.trans (congrArg (fun u => G.shadow i (τ, u)) hk.symm)
  refine ⟨cs, hm, fun x => G.shadow x.1 (τ, t x.2), hf, isGenericOn_iff isOpen_univ
    (q := fun a => ⟨a.1, Circle.exp (2 * Real.pi * a.2)⟩)
    (fun x => ⟨(x.1, t x.2), trivial, by simp [ht]⟩) (fun a _ b _ => ?_)
    (fun a _ => h a.1 a.2) fun a _ => hf a.1 a.2⟩
  simp only [Sigma.mk.injEq, heq_eq_eq, SameParam, hexp]

end Projection

end Published3.Links.GenericProjection
