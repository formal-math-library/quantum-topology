import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall.SphereBand
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Components

/-!
# Rigidity of sides that are balls

A homeomorphism of subsets of two manifolds of one dimension carries interior points to interior
points, so a homeomorphism of a compact side onto the ball carries the edge onto the sphere. A
connected side with a sphere in its edge is therefore peripherally rigid: every side with the same
structure is a ball too, and a homeomorphism of the spheres extends to the balls by coning. In a
ball any two classes of paths with the same ends are equal, so the cone induces every
correspondence.

## Main results

* `Canon.mem_interior_of_homeomorph`
* `Canon.Chartwise.IsCompactSide.isPeripherallyRigid_of_sphere_mem_edge`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon

/-- A homeomorphism of subsets of two manifolds of one dimension carries interior points to
interior points. -/
theorem mem_interior_of_homeomorph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace E N] {A : Set M} {B : Set N} (e : A ≃ₜ B) {x : A}
    (hx : x.1 ∈ interior A) : (e x).1 ∈ interior B := by
  have : Nonempty N := ⟨(e x).1⟩
  let f : M → N := extend Subtype.val (fun y => (e y).1) (fun _ => Classical.arbitrary N)
  have hf : ∀ y : A, f y.1 = (e y).1 := fun y => Subtype.val_injective.extend_apply _ _ y
  have hc : ContinuousOn f A := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp e.continuous).congr fun y => (hf y).symm)
  have hi : InjOn f A := fun y hy z hz h => congrArg Subtype.val
    (e.injective (Subtype.ext ((hf ⟨y, hy⟩).symm.trans (h.trans (hf ⟨z, hz⟩)))))
  let c := chartAt E x.1
  let c' := chartAt E (e x).1
  let U := (interior A ∩ c.source) ∩ f ⁻¹' c'.source
  have hU : IsOpen U := (hc.mono (inter_subset_left.trans interior_subset)).isOpen_inter_preimage
    (isOpen_interior.inter c.open_source) c'.open_source
  have hUs : U ⊆ c.source := fun y hy => hy.1.2
  have hUA : U ⊆ A := fun y hy => interior_subset hy.1.1
  have hinv : MapsTo c.symm (c '' U) U := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [c.left_inv (hUs hy)]
  have hV : IsOpen ((c' ∘ f ∘ c.symm) '' (c '' U)) := by
    refine isOpen_image_of_continuousOn_injOn (c.isOpen_image_of_subset_source hU hUs)
      (c'.continuousOn.comp ((hc.mono hUA).comp (c.continuousOn_symm.mono
        (by rintro _ ⟨y, hy, rfl⟩; exact c.map_source (hUs hy))) hinv)
        fun y hy => (hinv hy).2) ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
    simp only [comp_apply, c.left_inv (hUs hy), c.left_inv (hUs hz)] at h
    rw [hi (hUA hy) (hUA hz) (c'.injOn hy.2 hz.2 h)]
  refine mem_interior.2 ⟨f '' U, ?_, ?_, x.1, ⟨⟨hx, mem_chart_source E _⟩, ?_⟩, hf x⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hf ⟨y, hUA hy⟩ ▸ (e ⟨y, hUA hy⟩).2
  · have hh : (c' ∘ f ∘ c.symm) '' (c '' U) = c' '' (f '' U) := by
      rw [image_image, image_image]
      exact image_congr fun y hy => by simp [c.left_inv (hUs hy)]
    rw [hh] at hV
    exact (c'.isOpen_image_iff_of_subset_source (image_subset_iff.2 fun y hy => hy.2)).1 hV
  · show f x.1 ∈ c'.source
    rw [hf]
    exact mem_chart_source E _

namespace Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A homeomorphism of a compact side onto the ball carries the edge, and it alone, onto the
sphere. -/
theorem IsCompactSide.norm_apply_eq_one_iff_zero (hh : IsCompactSide h)
    (e : {x // 0 ≤ h x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : {x // 0 ≤ h x}) :
    ‖(e x).1‖ = 1 ↔ h x.1 = 0 := by
  have hin : 0 < h x.1 ↔ ‖(e x).1‖ < 1 := by
    rw [← mem_ball_zero_iff, ← interior_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
    constructor
    · intro hx
      exact mem_interior_of_homeomorph (EuclideanSpace ℝ (Fin 3)) (A := {x | 0 ≤ h x}) e
        (hh.interior_eq.ge hx)
    · intro hx
      refine hh.interior_eq.le ?_
      simpa using mem_interior_of_homeomorph (EuclideanSpace ℝ (Fin 3)) (B := {x | 0 ≤ h x})
        e.symm hx
  refine ⟨fun hx => (x.2.eq_or_lt.resolve_right fun hl => (hin.1 hl).ne hx).symm, fun hx => ?_⟩
  exact le_antisymm (mem_closedBall_zero_iff.1 (e x).2)
    (not_lt.1 fun hl => (hin.2 hl).ne' hx)

variable [T2Space N] [SigmaCompactSpace N]

/-- A connected compact side with a sphere in its edge, in which spheres bound balls, is
peripherally rigid for every connected manifold. -/
theorem IsCompactSide.isPeripherallyRigid_of_sphere_mem_edge {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] (hh' : IsCompactSide h)
    (hb' : SpheresBoundBalls {x | 0 < h x}) (hc : IsConnected {x | 0 ≤ h x})
    {x₀ : N} (hx₀ : h x₀ = 0)
    (hsph : Nonempty (connectedComponentIn {x | h x = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : IsPeripherallyRigid M h := by
  intro k hk hb hne b Θ
  -- a connected side with a sphere in the edge is a ball, and its edge is the sphere
  have ball_of : ∀ {L : Type} [TopologicalSpace L] [T2Space L] [SigmaCompactSpace L]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L] {f : L → ℝ},
      IsCompactSide f →
      SpheresBoundBalls {x | 0 < f x} → IsPreconnected {x | 0 ≤ f x} → ∀ {y}, f y = 0 →
      Nonempty (connectedComponentIn {x | f x = 0} y ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ∃ e : {x // 0 ≤ f x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ x, ‖(e x).1‖ = 1 ↔ f x.1 = 0 := by
    intro L _ _ _ _ _ f hf hfb hfc y hy hs
    obtain ⟨e⟩ := hf.nonempty_homeomorph_closedBall hfb hy hs
    have hwhole : {x | 0 ≤ f x} = connectedComponentIn {x | 0 ≤ f x} y :=
      (hfc.subset_connectedComponentIn hy.ge subset_rfl).antisymm
        (connectedComponentIn_subset _ _)
    exact ⟨(Homeomorph.setCongr hwhole).trans e,
      hf.norm_apply_eq_one_iff_zero ((Homeomorph.setCongr hwhole).trans e)⟩
  obtain ⟨e', he'⟩ := ball_of hh' hb' hc.isPreconnected hx₀ hsph
  let σ : {x // h x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun x => ⟨(e' ⟨x.1, x.2.ge⟩).1, mem_sphere_zero_iff_norm.2 ((he' _).2 x.2)⟩
      invFun := fun v => ⟨(e'.symm ⟨v.1, sphere_subset_closedBall v.2⟩).1,
        (he' _).1 (by rw [e'.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 v.2)⟩
      left_inv := fun x => Subtype.ext
        (congrArg Subtype.val (e'.symm_apply_apply ⟨x.1, x.2.ge⟩) :)
      right_inv := fun v => Subtype.ext
        (congrArg Subtype.val (e'.apply_symm_apply ⟨v.1, sphere_subset_closedBall v.2⟩) :)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  -- so the other side has one sphere as edge and is connected
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank]; simp [finrank_euclideanSpace]) 0 1)
  have : PreconnectedSpace {x // k x = 0} :=
    ⟨by simpa using (isPreconnected_univ.image _ (b.trans σ).symm.continuous.continuousOn)⟩
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
    (nonempty_closedBall.2 zero_le_one)
  have hpc : PathConnectedSpace {x // 0 ≤ h x} := e'.symm.surjective.pathConnectedSpace
    e'.symm.continuous
  let y₀ : {x // k x = 0} := b.symm ⟨x₀, hx₀⟩
  have hkc : IsPreconnected {x | 0 ≤ k x} := hk.isPreconnected_of_boundaryPathIso hne Θ
  have hks : connectedComponentIn {x | k x = 0} y₀.1 = {x | k x = 0} :=
    (connectedComponentIn_subset _ _).antisymm ((isPreconnected_iff_preconnectedSpace.2
      (inferInstanceAs (PreconnectedSpace {x // k x = 0}))).subset_connectedComponentIn y₀.2
        subset_rfl)
  obtain ⟨e, he⟩ := ball_of hk hb hkc y₀.2 ⟨(Homeomorph.setCongr hks).trans (b.trans σ)⟩
  -- cone the homeomorphism of the spheres
  let back : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → {x // k x = 0} := fun v =>
    ⟨(e.symm ⟨v.1, sphere_subset_closedBall v.2⟩).1,
      (he _).1 (by rw [e.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 v.2)⟩
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    extend Subtype.val (fun v => (σ (b (back v))).1) id
  have hf : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f v.1 = (σ (b (back v))).1 :=
    fun v => Subtype.val_injective.extend_apply _ _ v
  have hfc : Continuous fun v => (σ (b (back v))).1 := by fun_prop
  obtain ⟨E, hEn, hE⟩ := DiscInBall.exists_homeomorph_of_injOn_sphere (f := f)
    (continuousOn_iff_continuous_domRestrict.2 (hfc.congr fun v => (hf v).symm))
    (fun v hv w hw hvw => by
      have := b.injective (σ.injective (Subtype.ext
        ((hf ⟨v, hv⟩).symm.trans (hvw.trans (hf ⟨w, hw⟩)))))
      have h1 : (e.symm ⟨v, sphere_subset_closedBall hv⟩).1 =
          (e.symm ⟨w, sphere_subset_closedBall hw⟩).1 := (congrArg Subtype.val this :)
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext h1)))
    (fun v hv => hf ⟨v, mem_sphere_zero_iff_norm.2 hv⟩ ▸ mem_sphere_zero_iff_norm.1 (σ _).2)
  have : ContractibleSpace {x // 0 ≤ h x} := e'.toHomotopyEquiv.contractibleSpace
  refine ⟨e.trans ((E.subtype fun v => ?_).trans e'.symm), fun x => ?_,
    fun _ _ _ => Subsingleton.elim _ _⟩
  · rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, hEn]
  refine e'.injective ((e'.apply_symm_apply _).trans (Subtype.ext ?_))
  have hx : ‖(e (edgeIncl k x)).1‖ = 1 := (he _).2 x.2
  have hback : back ⟨(e (edgeIncl k x)).1, mem_sphere_zero_iff_norm.2 hx⟩ = x :=
    Subtype.ext (congrArg Subtype.val (e.symm_apply_apply (edgeIncl k x)) :)
  refine ((hE _ hx).trans (hf ⟨_, mem_sphere_zero_iff_norm.2 hx⟩)).trans ?_
  rw [hback]
  rfl

end Chartwise

end Canon

end
