/-
The spin structure of the circle that bounds a surface.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.Manifold.CircleSpinCount
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Surface.FrameParity.Parity
import Canon.Lemmas.Surface.SpinFrameBundle
import Canon.Manifold.SpinBoundary

/-!
# The spin structure of the circle that bounds a surface

A compact connected surface with a spin structure whose boundary is one circle induces on the
circle the spin structure that the disc induces: the one that is not trivial on the loop of tangent
vectors.

The spin structure of the surface is evaluated on the outward vectors along the boundary.  They are
homotopic to the velocity of the boundary circle, as an outward vector is never a velocity.

## Main results

* `Manifold.PuncturedTangentBundle.homotopic_of_segment`: two fields of vectors along one map.
* `Manifold.SpinStructureB.IsBoundaryOf.apply_circleTangentLoop_of_surface`: the spin structure.
-/

open Set Function Metric Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

/-- An element that represents a free loop represents it, or has an inverse that does, after an
injective change of the parameter. -/
theorem FundamentalGroup.RepresentsLoop.comp_injective {X : Type*} [TopologicalSpace X] {x : X}
    {g : FundamentalGroup X x} {γ : C(Circle, X)} (h : RepresentsLoop g γ) {s : C(Circle, Circle)}
    (hs : Injective s) : RepresentsLoop g (γ.comp s) ∨ RepresentsLoop g⁻¹ (γ.comp s) := by
  refine (Circle.homotopic_id_or_inv_of_injective s hs).imp (fun h1 => ?_) fun h1 => ?_
  · exact h.of_homotopic ((ContinuousMap.Homotopic.refl γ).comp h1).symm
  · exact (h.inv fun z => rfl).of_homotopic ((ContinuousMap.Homotopic.refl γ).comp h1).symm

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Two maps into the nonzero tangent vectors over the same map of the manifold are homotopic if no
two of their vectors are opposite. -/
theorem PuncturedTangentBundle.homotopic_of_segment {X : Type*} [TopologicalSpace X]
    {L L' : C(X, PuncturedTangentBundle I M)} (hb : ∀ x, (L x).1.1 = (L' x).1.1)
    (h : ∀ x, ∀ r < (0 : ℝ), (L x).1 ≠ ⟨(L' x).1.1, r • (L' x).1.2⟩) : L.Homotopic L' := by
  have hw : ∀ x, ∃ w : TangentSpace I (L' x).1.1, (⟨(L' x).1.1, w⟩ : TangentBundle I M) = (L x).1 :=
    fun x => hb x ▸ ⟨(L x).1.2, rfl⟩
  choose w hw using hw
  have hne : ∀ (t : unitInterval) x, (1 - (t : ℝ)) • w x + (t : ℝ) • (L' x).1.2 ≠ 0 := by
    intro t x h0
    rcases t.2.2.eq_or_lt with h1 | h1
    · rw [h1, sub_self, zero_smul, one_smul, zero_add] at h0
      exact (L' x).2 h0
    have ht : 0 < 1 - (t : ℝ) := sub_pos.2 h1
    have hwx : w x = (-((1 - (t : ℝ))⁻¹ * t)) • (L' x).1.2 := by
      rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h0, smul_smul,
        inv_mul_cancel₀ ht.ne', one_smul]
    rcases t.2.1.eq_or_lt with h2 | h2
    · rw [← h2, mul_zero, neg_zero, zero_smul] at hwx
      refine (L x).2 ?_
      rw [← hw x]
      exact hwx
    · exact h x _ (neg_neg_of_pos (mul_pos (inv_pos.2 ht) h2)) (by rw [← hw, hwx])
  have hc : Continuous fun q : unitInterval × X => (⟨(L' q.2).1.1, (1 - (q.1 : ℝ)) • w q.2 +
      (q.1 : ℝ) • (L' q.2).1.2⟩ : TangentBundle I M) :=
    Bundle.continuous_totalSpace_smul_add_smul (F := E) (E := (TangentSpace I : M → Type _))
      (PuncturedTangentBundle.proj.continuous.comp (L'.continuous.comp continuous_snd))
      (by fun_prop) (by fun_prop)
      ((continuous_subtype_val.comp (L.continuous.comp continuous_snd)).congr fun q =>
        (hw q.2).symm)
      (continuous_subtype_val.comp (L'.continuous.comp continuous_snd))
  let G : C(unitInterval × X, PuncturedTangentBundle I M) :=
    ⟨fun q => ⟨_, hne q.1 q.2⟩, hc.subtype_mk fun q => hne q.1 q.2⟩
  exact ⟨⟨G, fun x => Subtype.ext (Eq.trans (by simp [G]) (hw x)), fun x => Subtype.ext (by
    simp [G])⟩⟩

attribute [local instance] connectedSpace_sphere

/-- If the circle with the spin structure `σ` is the spin boundary of a compact connected surface,
then `σ` takes the value `-1` on the loop of tangent vectors. -/
theorem SpinStructureB.IsBoundaryOf.apply_circleTangentLoop_of_surface {W : Type}
    [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
    [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W] {oW : Orientation (𝓡∂ 2) W}
    {p₀ : OrientedFrameBundle (sphereOrientation 1)} {σ : SpinStructureB (sphereOrientation 1) p₀}
    {j : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → W}
    {F : C(OrientedFrameBundle (sphereOrientation 1), OrientedFrameBundle oW)}
    {τ : SpinStructureB oW (F p₀)} (h : σ.IsBoundaryOf j F τ)
    {g : FundamentalGroup (OrientedFrameBundle (sphereOrientation 1)) p₀}
    (hg : RepresentsLoop g circleTangentLoop) : σ.1 g = -1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  obtain ⟨-, hj, hr, ⟨hd, hF, -⟩, hσ⟩ := h
  -- the outward vectors along the boundary
  obtain ⟨ξ, hξ, -⟩ := Surface.SpinStructureB.existsUnique_comp_frameVector (Fin.cast hd 0) (F p₀) τ
  let N := (Surface.frameVector oW (Fin.cast hd 0)).comp (F.comp circleTangentLoop)
  have hN : ∀ z, (N z).1.1 = j (circlePoint z) := fun z => (hF (circleTangentLoop z)).1
  have hout : ∀ z, IsOutwardPointing (𝓡∂ 2) (N z).1.1 (N z).1.2 := fun z =>
    (hF (circleTangentLoop z)).2.1
  have hG := (hg.map F).map (Surface.frameVector oW (Fin.cast hd 0))
  rw [hσ, ← hξ]
  -- the boundary is one circle
  obtain ⟨m, γ, hγ, hreg, hγi, hγd, hγb, hprod⟩ := Surface.exists_boundaryCircles ⟨oW⟩
  let c : C(Circle, W) := ⟨fun z => j (circlePoint z), hj.continuous.comp continuous_circlePoint⟩
  have hc : Injective c := hj.injective.comp (LeftInverse.injective circleOfPoint_circlePoint)
  have hcb : range c = (𝓡∂ 2).boundary W :=
    ((RightInverse.surjective circlePoint_circleOfPoint).range_comp j).trans hr
  obtain ⟨e, he⟩ := Surface.exists_equiv_comp_homeomorph (c := fun _ : Unit => c) (fun _ => hc) hγi
    (fun i j hij => (hij rfl).elim) hγd (by rw [iUnion_const, hcb, hγb])
  obtain ⟨s, hs⟩ := he ()
  -- the outward vectors are homotopic to the velocity
  have hh : (N.comp (s.symm : C(Circle, Circle))).Homotopic
      (PuncturedTangentBundle.tangentLift (γ (e ())) (hγ _) (hreg _)) := by
    refine PuncturedTangentBundle.homotopic_of_segment (fun w => ?_) fun w r hr0 h => ?_
    · exact (hN _).trans ((DFunLike.congr_fun hs (s.symm w)).trans (congrArg (γ (e ()))
        (s.apply_symm_apply w)))
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      have hv : ∀ v : TangentBundle (𝓡∂ 2) W, v = (N (s.symm (Circle.exp t))).1 →
          IsOutwardPointing (𝓡∂ 2) v.1 v.2 := fun v hv => hv ▸ hout _
      have h1 : (PuncturedTangentBundle.tangentLift (γ (e ())) (hγ _) (hreg _) (Circle.exp t)).1 =
          tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => γ (e ()) (Circle.exp t)) ⟨t, (1 : ℝ)⟩ :=
        circleVelocity_exp_eq_tangentMap (γ (e ())) ((hγ _).of_le (by simp)) t
      rw [h1] at h
      exact (hv _ h.symm).notMem_range_mfderiv BoundarylessManifold.isInteriorPoint
        ((hγ (e ())).mdifferentiableAt (by simp)) ⟨r • (1 : ℝ), map_smul _ _ _⟩
  have key : ∀ g', RepresentsLoop g' (PuncturedTangentBundle.tangentLift (γ (e ())) (hγ _)
      (hreg _)) → ξ.toMonoidHom g' = -1 := fun g' hg' => by
    have h1 := hprod _ ξ (fun _ => g') fun k => by
      obtain rfl : e () = k := e.eq_symm_apply.1 rfl
      exact hg'
    rw [← e.prod_comp, Fintype.prod_unique] at h1
    exact neg_eq_iff_eq_neg.1 h1
  rcases hG.comp_injective (s := (s.symm : C(Circle, Circle))) s.symm.injective with h1 | h1
  · exact key _ (h1.of_homotopic hh)
  · have h2 := key _ (h1.of_homotopic hh)
    rwa [map_inv, Int.units_inv_eq_self] at h2

end Manifold
