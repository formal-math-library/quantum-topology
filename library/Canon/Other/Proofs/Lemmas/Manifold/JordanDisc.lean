import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Curves that bound discs

By the Jordan–Schoenflies theorem every embedded circle in the plane or in the 2-sphere bounds an
embedded disc, and so does every embedded circle in the torus that is null-homotopic there.
-/

noncomputable section

open Complex Set Filter Metric Topology Bornology Function
open WithLp
open scoped Real

namespace Canon

/-- The circle as the boundary of the closed disc. -/
def circleToDisc (u : Circle) : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨Complex.orthonormalBasisOneI.repr u, by
    simp [Circle.norm_coe]⟩

lemma continuous_circleToDisc : Continuous circleToDisc := by
  unfold circleToDisc; fun_prop

lemma injective_circleToDisc : Injective circleToDisc := fun _ _ h ↦
  Subtype.ext (Complex.orthonormalBasisOneI.repr.injective (congrArg Subtype.val h))

lemma range_circleToDisc : range circleToDisc = {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
    ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
  ext p
  refine ⟨?_, fun hp ↦ ⟨⟨Complex.orthonormalBasisOneI.repr.symm p, ?_⟩,
    Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply _)⟩⟩
  · rintro ⟨u, rfl⟩; simp [circleToDisc, Circle.norm_coe]
  · exact mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans hp)

/-- A continuous injection of the closed complex disc into a set gives a disc bounded in that
set. -/
lemma boundsDiscIn_image_sphere_of_mapsTo {X : Type*} [TopologicalSpace X] [T2Space X] {G : ℂ → X}
    {A : Set X} (hG : ContinuousOn G (closedBall 0 1)) (hi : InjOn G (closedBall 0 1))
    (hA : MapsTo G (closedBall 0 1) A) : BoundsDiscIn A (G '' sphere 0 1) := by
  set e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) with he
  have hmem : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      e.symm (p : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : ℂ) 1 := fun p ↦ by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 p.2
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨fun p ↦ G (e.symm (p : EuclideanSpace ℝ (Fin 2))),
    ((hG.comp_continuous (by fun_prop) hmem).isClosedEmbedding
      fun p q h ↦ Subtype.ext (e.symm.injective (hi (hmem p) (hmem q) h))).isEmbedding,
    range_subset_iff.2 fun p ↦ hA (hmem p), subset_antisymm ?_ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans hp), rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨e z, ?_⟩, ?_, ?_⟩ <;> simp [mem_sphere_zero_iff_norm.1 hz]

/-- A continuous injection of the closed complex disc gives a bounded disc. -/
lemma boundsDiscIn_image_sphere {X : Type*} [TopologicalSpace X] [T2Space X] {G : ℂ → X}
    (hG : ContinuousOn G (closedBall 0 1)) (hi : InjOn G (closedBall 0 1)) :
    BoundsDiscIn univ (G '' sphere 0 1) :=
  boundsDiscIn_image_sphere_of_mapsTo hG hi (mapsTo_univ _ _)

/-- Every embedded circle in the complex plane bounds an embedded disc. -/
theorem boundsDiscIn_univ_complex {γ : Circle → ℂ} (hγ : Continuous γ) (hi : Injective γ) :
    BoundsDiscIn univ (range γ) := by
  obtain ⟨F, hFc, hFi, hFS, -⟩ := exists_jordan_disc hγ hi
  exact hFS ▸ boundsDiscIn_image_sphere hFc hFi

/-- Every embedded circle in the Euclidean plane bounds an embedded disc. -/
theorem boundsDiscIn_univ_plane {γ : Circle → EuclideanSpace ℝ (Fin 2)} (hγ : Continuous γ)
    (hi : Injective γ) : BoundsDiscIn univ (range γ) := by
  set e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have := (boundsDiscIn_univ_complex (γ := e.symm ∘ γ) (e.symm.continuous.comp hγ)
    (e.symm.injective.comp hi)).image e.toHomeomorph
  rwa [image_univ, e.toHomeomorph.surjective.range_eq, ← range_comp,
    show e.toHomeomorph ∘ e.symm ∘ γ = γ from funext fun u ↦ e.apply_symm_apply _] at this

/-- Every embedded circle in the closed disc bounds an embedded disc there. -/
theorem boundsDiscIn_univ_closedBall {γ : Circle → (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hγ : Continuous γ) (hi : Injective γ) : BoundsDiscIn univ (range γ) := by
  set e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) with he
  let δ : Circle → ℂ := fun u ↦ e.symm (γ u : EuclideanSpace ℝ (Fin 2))
  have hδ : range δ ⊆ closedBall 0 1 := by
    rintro _ ⟨u, rfl⟩
    simpa [δ] using mem_closedBall_zero_iff.1 (γ u).2
  obtain ⟨F, hFc, hFi, hFS, hFo, hFb, -, hfr⟩ := exists_jordan_disc (γ := δ)
    (e.symm.continuous.comp (continuous_subtype_val.comp hγ))
    (e.symm.injective.comp (Subtype.val_injective.comp hi))
  have hcl : F '' ball 0 1 ⊆ closedBall 0 1 :=
    subset_closure.trans (closure_subset_of_frontier_subset isBounded_closedBall
      (isPreconnected_compl_closedBall 0 1) hFo hFb (hfr ▸ hδ))
  have hmem : ∀ p : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      e.symm (p : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : ℂ) 1 := fun p ↦ by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 p.2
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1, e (F z) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
    rw [← ball_union_sphere] at hz
    exact hz.elim (fun h ↦ hcl (mem_image_of_mem F h))
      fun h ↦ hδ (hFS ▸ mem_image_of_mem F h)
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨fun p ↦ ⟨e (F (e.symm (p : EuclideanSpace ℝ (Fin 2)))), hin _ (hmem p)⟩,
    ((e.continuous.comp (hFc.comp_continuous (by fun_prop) hmem)).subtype_mk _
      |>.isClosedEmbedding fun p q h ↦ Subtype.ext (e.symm.injective
        (hFi (hmem p) (hmem q) (e.injective (congrArg Subtype.val h))))).isEmbedding,
    subset_univ _, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨u, hu⟩ : F (e.symm (p : EuclideanSpace ℝ (Fin 2))) ∈ range δ :=
      hFS ▸ mem_image_of_mem F
        (mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans hp))
    exact ⟨u, Subtype.ext (by simp [← hu, δ])⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨z, hz, hzu⟩ : δ u ∈ F '' sphere 0 1 := hFS ▸ mem_range_self u
    refine ⟨⟨e z, ?_⟩, ?_, Subtype.ext ?_⟩
    · simp [mem_sphere_zero_iff_norm.1 hz]
    · simpa using mem_sphere_zero_iff_norm.1 hz
    · simp [hzu, δ]

/-- Every embedded circle in the 2-sphere bounds an embedded disc. -/
theorem boundsDiscIn_univ_sphere {γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hγ : Continuous γ) (hi : Injective γ) : BoundsDiscIn univ (range γ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∉ range γ := by
    by_contra! hs
    let h := hγ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective γ ⟨hi, hs⟩)
    let j : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun u ↦
      ⟨toLp 2 ![(u : ℂ).re, (u : ℂ).im, 0], by
        have := u.normSq_coe
        rw [Complex.normSq_apply] at this
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, ← sq] at this ⊢
        linarith⟩
    have hji : Injective j := fun a b hab ↦ by
      have h0 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 0) hab
      have h1 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 1) hab
      simp [j] at h0 h1
      exact Circle.ext (Complex.ext h0 h1)
    have hj : Continuous j := by unfold j; fun_prop
    obtain ⟨u, hu⟩ := surjective_of_injective_circle (h.symm.continuous.comp hj)
      (h.symm.injective.comp hji) (h.symm ⟨EuclideanSpace.single 2 1, by simp⟩)
    simpa [j] using congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 2)
      (h.symm.injective hu)
  let σ := stereographic' 2 v
  have hmem : ∀ u, γ u ∈ σ.source := fun u ↦ by
    simp only [σ, stereographic'_source]
    exact fun h ↦ hv ⟨u, h⟩
  obtain ⟨f, hf, -, hfS⟩ := boundsDiscIn_univ_plane (γ := σ ∘ γ)
    (σ.continuousOn.comp_continuous hγ hmem) fun a b hab ↦ hi (σ.injOn (hmem a) (hmem b) hab)
  have hsymm : Continuous σ.symm := continuousOn_univ.1 (by
    simpa [σ] using σ.continuousOn_symm)
  refine ⟨σ.symm ∘ f, ((hsymm.comp hf.continuous).isClosedEmbedding fun a b hab ↦ hf.injective ?_)
    |>.isEmbedding, subset_univ _, ?_⟩
  · simpa [σ] using congrArg σ hab
  · rw [image_comp, hfS, ← range_comp]
    exact congrArg range (funext fun u ↦ σ.left_inv (hmem u))

/-- The covering of the torus by the plane. -/
def torusCover (z : ℂ) : Circle × Circle := (Circle.exp z.re, Circle.exp z.im)

lemma exists_continuous_lift_circle
    (f : C((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), Circle)) :
    ∃ L : C((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), ℝ), ∀ p, Circle.exp (L p) = f p := by
  have hc : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := convex_closedBall _ _
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hc.contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hc.locallyPathConnectedSpace
  let p₀ : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f p₀
    (e₀ := arg (f p₀ : ℂ)) (Circle.exp_arg _)
  exact ⟨L, congr_fun hL⟩

/-- A circle in the torus that bounds a singular disc there bounds an embedded one: a map of the
disc that is injective on the boundary circle has boundary bounding an embedded disc. -/
theorem boundsDiscIn_univ_torus
    (f : C((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), Circle × Circle))
    (hf : InjOn f {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1}) :
    BoundsDiscIn univ (f '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1}) := by
  obtain ⟨L₁, h₁⟩ := exists_continuous_lift_circle (ContinuousMap.fst.comp f)
  obtain ⟨L₂, h₂⟩ := exists_continuous_lift_circle (ContinuousMap.snd.comp f)
  set γ : Circle → ℂ := fun u ↦ ⟨L₁ (circleToDisc u), L₂ (circleToDisc u)⟩ with hγdef
  have hπγ : ∀ u, torusCover (γ u) = f (circleToDisc u) := fun u ↦
    Prod.ext (h₁ _) (h₂ _)
  have hγc : Continuous γ := by
    have := continuous_circleToDisc
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((L₁.continuous.comp this).prodMk (L₂.continuous.comp this))
  have hfc : Injective (f ∘ circleToDisc) := fun u v h ↦ injective_circleToDisc
    (hf (range_circleToDisc ▸ mem_range_self u) (range_circleToDisc ▸ mem_range_self v) h)
  have hγi : Injective γ := fun u v h ↦ hfc
    (by simp only [comp_apply, ← hπγ, h])
  obtain ⟨F, hFc, hFi, hFS, hΩo, hΩb, hΩcc, hfr⟩ := exists_jordan_disc hγc hγi
  have hconn : IsConnected (frontier (F '' ball 0 1)) := hfr ▸ isConnected_range hγc
  have hclosure : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ closure (F '' ball 0 1) := fun z hz ↦
    ((hFc z hz).mono ball_subset_closedBall).mem_closure_image
      (by rw [closure_ball _ one_ne_zero]; exact hz)
  have hinj : InjOn (torusCover ∘ F) (closedBall 0 1) := fun x hx y hy hxy ↦ by
    by_contra hne
    set v := F y - F x with hv
    have hv0 : v ≠ 0 := sub_ne_zero.2 fun h ↦ hne (hFi hy hx h).symm
    have hper : ∀ w, torusCover (w + v) = torusCover w := fun w ↦ by
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      simp only [comp_apply, torusCover] at h1 h2
      simp [torusCover, hv, Circle.exp_add, Circle.exp_sub, h1, h2]
    refine disjoint_closure_add hΩo hΩb
      ((convex_ball (0 : ℂ) 1).isPreconnected.image F (hFc.mono ball_subset_closedBall)) hΩcc
      hconn hv0 ?_
      (F x) (hclosure x hx) (by simpa [hv] using hclosure y hy)
    rw [hfr]
    rintro _ ⟨u, rfl⟩ ⟨w, hw⟩
    have : w = u := hfc (by simp only [comp_apply, ← hπγ, hw, hper])
    exact hv0 (by simpa [this] using hw.symm)
  have hG := boundsDiscIn_image_sphere
    ((show Continuous torusCover by unfold torusCover; fun_prop).comp_continuousOn hFc) hinj
  rw [image_comp, hFS, ← range_comp, show torusCover ∘ γ = f ∘ circleToDisc from funext hπγ,
    range_comp, range_circleToDisc] at hG
  exact hG

end Canon

end
