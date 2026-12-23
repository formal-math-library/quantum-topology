/-
Discs in surfaces whose rims are boundary circles.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InnermostDisc
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.TopManifold.FlatModels
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Discs with a boundary circle as rim

An embedded disc in a surface whose rim is a circle with a connected punctured neighbourhood is
open there.  A continuous injective image of the rim is carried by the disc to null-homotopic
circles only.

## Main results

* `NormalSurfaces.Haken.Hierarchy.isOpen_range_of_rim`
* `NormalSurfaces.Haken.Hierarchy.connectedComponentIn_range_prod`
* `NormalSurfaces.Haken.Hierarchy.exists_eq_component_of_rim`

Apart from the auxiliary inclusion `discRim` of the rim, this file contains lemmas only.
-/

open Set Function Topology Metric

namespace NormalSurfaces.Haken.Hierarchy

/-- The interior of the disc is preconnected, with everything in its closure. -/
theorem isPreconnected_dense_inner :
    IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} ∧
      Dense {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} := by
  have himg : Subtype.val '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} = ball 0 1 := by
    ext z
    simp only [mem_image, mem_ball_zero_iff]
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hz => ⟨⟨z, mem_closedBall_zero_iff.2 hz.le⟩, hz, rfl⟩⟩
  refine ⟨IsInducing.subtypeVal.isPreconnected_image.1 (himg ▸ (convex_ball _ _).isPreconnected),
    fun z => ?_⟩
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg,
    closure_ball _ one_ne_zero]
  exact z.2

/-- A map of the disc that sends the interior into a closed set sends all into it. -/
theorem mapsTo_of_inner {Z : Type*} [TopologicalSpace Z] {f : closedBall (0 : ℂ) 1 → Z}
    (hf : Continuous f) {A : Set Z} (hA : IsClosed A)
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → f z ∈ A) (z : closedBall (0 : ℂ) 1) :
    f z ∈ A :=
  (hA.preimage hf).closure_subset_iff.2 (fun w hw => h w hw)
    (isPreconnected_dense_inner.2 z)

/-- The interior of an embedded disc of a surface is open in it. -/
theorem isOpen_image_inner {X : Type*} [TopologicalSpace X]
    (hX : Canon.IsTopologicalManifoldWithBoundary 2 X) {f : closedBall (0 : ℂ) 1 → X}
    (hf : Continuous f) (hi : Injective f) :
    IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) ∧
      f '' {z | ‖(z : ℂ)‖ < 1} ⊆ Canon.manifoldInterior 2 X := by
  let e := Complex.closedBallHomeomorphEuclidean
  have he : ∀ z, ‖(e z : EuclideanSpace ℝ (Fin 2))‖ = ‖(z : ℂ)‖ :=
    Complex.norm_closedBallHomeomorphEuclidean
  have h := Canon.isOpen_image_openDisc hX (f := f ∘ e.symm) (hf.comp e.symm.continuous)
    (hi.comp e.symm.injective)
  have heq : f '' {z | ‖(z : ℂ)‖ < 1} =
      (f ∘ e.symm) '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ < 1} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, (he z).trans_lt hz, by simp⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨e.symm p, ?_, rfl⟩
      show ‖(e.symm p : ℂ)‖ < 1
      rwa [← he, e.apply_symm_apply]
  rw [heq]
  exact h

/-- A disc with open interior is open when its rim has a neighbourhood that the rim leaves
connected. -/
theorem isOpen_range_of_rim {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : closedBall (0 : ℂ) 1 → Y} (hf : IsEmbedding f)
    (hop : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1})) {N : Set Y} (hN : IsOpen N)
    (hL : f '' {z | ‖(z : ℂ)‖ = 1} ⊆ N)
    (hc : IsPreconnected (N \ f '' {z | ‖(z : ℂ)‖ = 1})) : IsOpen (range f) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hcov : N \ f '' {z | ‖(z : ℂ)‖ = 1} ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∪ (range f)ᶜ := by
    rintro y ⟨-, hy⟩
    by_cases h : y ∈ range f
    · obtain ⟨z, rfl⟩ := h
      exact .inl ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun e => hy ⟨z, e, rfl⟩, rfl⟩
    · exact .inr h
  rcases hc.subset_or_subset hop hcl.isOpen_compl
    (disjoint_compl_right.mono_left (image_subset_range _ _)) hcov with hin | hout
  · convert hop.union hN using 1
    refine Subset.antisymm ?_ (union_subset (image_subset_range _ _) fun y hy => ?_)
    · rintro _ ⟨z, rfl⟩
      exact (mem_closedBall_zero_iff.1 z.2).lt_or_eq.imp (fun h => ⟨z, h, rfl⟩)
        fun h => hL ⟨z, h, rfl⟩
    · by_cases h : y ∈ f '' {z | ‖(z : ℂ)‖ = 1}
      exacts [image_subset_range _ _ h, image_subset_range _ _ (hin ⟨hy, h⟩)]
  · exfalso
    let z₁ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
    obtain ⟨w, hwN, hw⟩ := mem_closure_iff_nhds.1 (isPreconnected_dense_inner.2 z₁)
      (f ⁻¹' N) (hf.continuous.continuousAt.preimage_mem_nhds
        (hN.mem_nhds (hL ⟨z₁, by simp [z₁], rfl⟩)))
    refine hout ⟨hwN, ?_⟩ (mem_range_self w)
    rintro ⟨v, hv, e⟩
    exact (ne_of_lt (hw : ‖(w : ℂ)‖ < 1)) (hf.injective e ▸ hv)

/-- The rim of the disc. -/
def discRim : C(Circle, closedBall (0 : ℂ) 1) :=
  ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The rim is the set of points of norm one. -/
theorem range_discRim : range discRim = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
  Subset.antisymm (range_subset_iff.2 fun u => u.norm_coe) fun z hz =>
    ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

theorem injective_discRim : Injective discRim := fun _ _ h =>
  Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h)

/-- A loop that factors through the disc is null-homotopic. -/
theorem nullhomotopic_of_factor {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    (g : C(closedBall (0 : ℂ) 1, Z)) (r : C(A, closedBall (0 : ℂ) 1)) :
    (g.comp r).Nullhomotopic := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  exact ((id_nullhomotopic _).comp_left r).comp_right g

/-- An injective loop of a circle is not null-homotopic. -/
theorem not_nullhomotopic_of_injective {A : Type*} [TopologicalSpace A] (ψ : A ≃ₜ Circle)
    {j : C(Circle, A)} (hj : Injective j) : ¬ j.Nullhomotopic := by
  intro h
  have hψ : Continuous (ψ ∘ j) := ψ.continuous.comp j.continuous
  let k : Circle ≃ₜ Circle := hψ.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨ψ.injective.comp hj,
      Canon.surjective_of_injective_circle hψ (ψ.injective.comp hj)⟩)
  refine Circle.not_nullhomotopic_id ?_
  have := (h.comp_right (ψ : C(A, Circle))).comp_left (k.symm : C(Circle, Circle))
  rwa [show ((ψ : C(A, Circle)).comp j).comp (k.symm : C(Circle, Circle)) = ContinuousMap.id Circle
    from ContinuousMap.ext fun u => k.apply_symm_apply u] at this

variable {B Z : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace Z] [T2Space Z]
  {e : B × Bool → Z}

/-- The components of two disjoint copies of a space with open components. -/
theorem connectedComponentIn_range_prod (hB : ∀ b : B, IsClopen (connectedComponent b))
    (he : Continuous e) (hi : Injective e) (b : B) (σ : Bool) :
    connectedComponentIn (range e) (e (b, σ)) =
      (fun x => e (x, σ)) '' connectedComponent b := by
  refine Subset.antisymm ?_ ((isPreconnected_connectedComponent.image _
    (he.comp (Continuous.prodMk_left σ)).continuousOn).subset_connectedComponentIn
      ⟨b, mem_connectedComponent, rfl⟩ (image_subset_iff.2 fun x _ => ⟨(x, σ), rfl⟩))
  let φ : B × Bool ≃ₜ range e := (he.isClosedEmbedding hi).isEmbedding.toHomeomorph
  have hA : IsClopen (φ '' (connectedComponent b ×ˢ {σ})) :=
    ⟨φ.isClosed_image.2 ((hB b).1.prod isClosed_singleton),
      φ.isOpen_image.2 ((hB b).2.prod (isOpen_discrete _))⟩
  rw [connectedComponentIn_eq_image (mem_range_self (b, σ))]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨⟨x, τ⟩, ⟨hx, rfl⟩, rfl⟩ := hA.connectedComponent_subset
    ⟨(b, σ), ⟨mem_connectedComponent, rfl⟩, rfl⟩ hy
  exact ⟨x, hx, rfl⟩

/-- Two disjoint copies of finitely many circles have finitely many components, all circles. -/
theorem circles_range_prod [Finite (ConnectedComponents B)]
    (hB : ∀ b : B, IsClopen (connectedComponent b) ∧ Nonempty (connectedComponent b ≃ₜ Circle))
    (he : Continuous e) (hi : Injective e) :
    (∀ x ∈ range e, Nonempty (connectedComponentIn (range e) x ≃ₜ Circle)) ∧
      ((fun x => connectedComponentIn (range e) x) '' range e).Finite := by
  have hA := connectedComponentIn_range_prod (fun b => (hB b).1) he hi
  refine ⟨?_, (finite_range fun q : ConnectedComponents B × Bool =>
    (fun x => e (x, q.2)) '' (ConnectedComponents.mk ⁻¹' {q.1})).subset ?_⟩
  · rintro _ ⟨⟨b, σ⟩, rfl⟩
    obtain ⟨ψ⟩ := (hB b).2
    rw [hA]
    exact ⟨((he.comp (Continuous.prodMk_left σ)).isClosedEmbedding fun x y h =>
      (Prod.ext_iff.1 (hi h)).1).isEmbedding.homeomorphImage _ |>.symm.trans ψ⟩
  · rintro _ ⟨_, ⟨⟨b, σ⟩, rfl⟩, rfl⟩
    refine ⟨(ConnectedComponents.mk b, σ), ?_⟩
    beta_reduce
    rw [hA, ← connectedComponents_preimage_singleton]

/-- A rim in two copies of circles is one of the circles. -/
theorem exists_eq_component_of_rim
    (hB : ∀ b : B, IsClopen (connectedComponent b) ∧ Nonempty (connectedComponent b ≃ₜ Circle))
    (he : Continuous e) (hi : Injective e) {f : closedBall (0 : ℂ) 1 → Z} (hf : IsEmbedding f)
    (hsub : f '' {z | ‖(z : ℂ)‖ = 1} ⊆ range e) :
    ∃ b σ, f '' {z | ‖(z : ℂ)‖ = 1} = (fun x => e (x, σ)) '' connectedComponent b := by
  let j : C(Circle, Z) := ⟨f ∘ discRim, hf.continuous.comp discRim.continuous⟩
  have hj : range j = f '' {z | ‖(z : ℂ)‖ = 1} := by
    rw [← range_discRim, ← range_comp]; rfl
  rw [← hj] at hsub ⊢
  obtain ⟨⟨b, σ⟩, hbσ⟩ := hsub ⟨1, rfl⟩
  refine ⟨b, σ, ?_⟩
  have hA := connectedComponentIn_range_prod (fun b => (hB b).1) he hi b σ
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hsub' : range j ⊆ (fun x => e (x, σ)) '' connectedComponent b := by
    rw [← hA, hbσ]
    exact (isPreconnected_range j.continuous).subset_connectedComponentIn ⟨1, rfl⟩ hsub
  refine hsub'.antisymm ?_
  obtain ⟨ψ⟩ := (hB b).2
  have hlev : Continuous fun x : connectedComponent b => e (x, σ) := by fun_prop
  have hinj : Injective fun x : connectedComponent b => e (x, σ) := fun x y h =>
    Subtype.ext (congrArg Prod.fst (hi h))
  choose r hr using fun u => hsub' ⟨u, rfl⟩
  let r' : Circle → connectedComponent b := fun u => ⟨r u, (hr u).1⟩
  have : CompactSpace (connectedComponent b) :=
    isCompact_iff_compactSpace.1 (hB b).1.1.isCompact
  have hr' : Continuous r' := (hlev.isClosedEmbedding hinj).isInducing.continuous_iff.2 <| by
    rw [show (fun x : connectedComponent b => e (x, σ)) ∘ r' = j from funext fun u => (hr u).2]
    exact j.continuous
  have hinjr : Injective (ψ ∘ r') := fun u v h => injective_discRim (hf.injective
    ((hr u).2.symm.trans ((congrArg (fun x : connectedComponent b => e (x, σ))
      (ψ.injective h)).trans (hr v).2)))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu⟩ := Canon.surjective_of_injective_circle (ψ.continuous.comp hr') hinjr (ψ ⟨x, hx⟩)
  exact ⟨u, (hr u).2.symm.trans (congrArg (fun x : connectedComponent b => e (x, σ))
    (ψ.injective hu))⟩

end NormalSurfaces.Haken.Hierarchy
