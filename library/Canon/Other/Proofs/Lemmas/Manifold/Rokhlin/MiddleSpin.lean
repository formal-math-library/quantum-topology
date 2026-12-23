import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.OrbitSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkParity

/-!
# The sublink of the upper level of the middle handles

A framed knot off an extension by the attaching circles is carried to the upper level by the
climb, with its curves of frames, so the restriction of a spin structure of the filling to the
upper level has on it the parity of the same sublink as that to the lower one.

## Main results

* `Canon.Bordism.MiddleHandles.hasSublinkParity_extension`
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology Real

namespace Canon.Bordism.MiddleHandles

variable {M N N' : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier} {ι' : N'.carrier → W.carrier}
  (H : W.MiddleHandles f a b ι ι')

/-- A curve of frames off the attaching circles climbs to a curve of frames of the upper level. -/
theorem exists_climbFrames (γ : C(Circle, PositiveFrames N.orientation 3))
    (hoff : ∀ z, PositiveFrames.foot N.orientation 3 (γ z) ∉ ⋃ j, coreCircle (H.tube j)) :
    ∃ γ' : C(Circle, PositiveFrames N'.orientation 3),
      ∀ z i, (γ' z).1 i = tangentMap (𝓡 3) (𝓡 3) H.climb ((γ z).1 i) := by
  have hU := H.isOpen_exterior
  have htan : ContinuousOn (tangentMap (𝓡 3) (𝓡 3) H.climb)
      (TotalSpace.proj ⁻¹' (⋃ j, coreCircle (H.tube j))ᶜ) := by
    refine (H.gluing.contMDiffOn.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).congr
      fun v hv => ?_
    exact (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn v.proj hv)
      ((H.gluing.contMDiffOn.contMDiffAt (hU.mem_nhds hv)).mdifferentiableAt (by simp))).symm
  have hpos : ∀ z, IsPositiveTangentFrame N'.orientation
      fun i => tangentMap (𝓡 3) (𝓡 3) H.climb ((γ z).1 i) := fun z => by
    obtain ⟨x, h3, hx, hp⟩ := (γ z).2
    have hxoff : x ∉ ⋃ j, coreCircle (H.tube j) := by
      rw [← hx 0]; exact hoff z
    obtain ⟨h, hA⟩ := H.gluing.orientation x fun j hj => hxoff (mem_iUnion.2 ⟨j, hj⟩)
    refine ⟨H.climb x, h3, fun i => congrArg H.climb (hx i), ?_⟩
    have heq : (fun k => ((tangentMap (𝓡 3) (𝓡 3) H.climb ((γ z).1 (Fin.cast h3 k))).2 :
        EuclideanSpace ℝ (Fin 3))) =
        frameMap (differential (𝓡 3) (𝓡 3) H.climb x).toLinearMap h
          fun k => (((γ z).1 (Fin.cast h3 k)).2 : EuclideanSpace ℝ (Fin 3)) := by
      funext k
      show mfderiv (𝓡 3) (𝓡 3) H.climb ((γ z).1 _).proj ((γ z).1 _).2 = _
      rw [hx]
      rfl
    exact heq ▸ (hA _).1 hp
  refine ⟨⟨fun z => ⟨_, hpos z⟩, Continuous.subtype_mk (continuous_pi fun i => ?_) _⟩,
    fun _ _ => rfl⟩
  refine htan.comp_continuous ((continuous_apply i).comp
    (continuous_subtype_val.comp γ.continuous)) fun z => ?_
  obtain ⟨x, -, hx, -⟩ := (γ z).2
  show ((γ z).1 i).proj ∉ ⋃ j, coreCircle (H.tube j)
  rw [hx i, ← hx 0]
  exact hoff z

/-- On an extension by the attaching circles the upper level has the parity of the sublink of the
lower one. -/
theorem hasSublinkParity_extension (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    (hl : W.IsRegularLevel f a ι) (hl' : W.IsRegularLevel f b ι') (hab : a ≤ b)
    {τ : ManifoldSpinStructure W.orientation 4} {s : ManifoldSpinStructure N.orientation 3}
    {s' : ManifoldSpinStructure N'.orientation 3} (hs : W.RestrictsTo τ f ι s)
    (hs' : W.RestrictsTo τ f ι' s') {F G : SpatialFramedLink}
    {e : Fin F.numComponents ↪ Fin G.numComponents} (hext : F.IsExtension G e)
    {T : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → N.carrier}
    {σ : Fin F.numComponents → ℝ × ℂ → N.carrier}
    (g : F.toLink.IsSurgeryGluing N.orientation T ψ σ) {C : Finset (Fin F.numComponents)}
    (hpar : F.HasSublinkParity C s ψ)
    (hcore : ∀ x ∉ G.toLink.image, ψ (toSphereThree x) ∉ ⋃ j, coreCircle (H.tube j)) :
    G.HasSublinkParity (C.map e) s' (H.climb ∘ ψ) := by
  intro K i hK γ hγ lk hlk
  have hKF : ∀ t, K.curve i t ∉ F.toLink.image := fun t h => hK t <| by
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨e j, u, (congrFun (hext j).1 u).trans hu⟩
  obtain ⟨γ₀, hγ₀⟩ := SpatialFramedLink.exists_isFrameCurve g K i hKF
  have hfoot : ∀ t : ℝ,
      ((γ₀ (Circle.exp (2 * π * t))).1 0).proj = ψ (toSphereThree (K.curve i t)) :=
    fun t => congrArg TotalSpace.proj (hγ₀ t).1
  have hoff : ∀ z, PositiveFrames.foot N.orientation 3 (γ₀ z) ∉ ⋃ j, coreCircle (H.tube j) :=
    fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
      show ((γ₀ _).1 0).proj ∉ _
      rw [hfoot t]
      exact hcore _ (hK t)
  obtain ⟨γ₁, hγ₁⟩ := H.exists_climbFrames γ₀ hoff
  have hψ : ∀ t, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree)
      (K.curve i t) := fun t =>
    ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree _).comp _ _
      (g.exterior_localDiffeomorph _ fun h =>
        hKF t (toSphereThree_injective.mem_set_image.1 h))).mdifferentiableAt (by simp)
  have hγ₁F : K.IsFrameCurve ((H.climb ∘ ψ) ∘ toSphereThree) i γ₁ := fun t => by
    have key : ∀ v, tangentMap (𝓡 3) (𝓡 3) H.climb
        (tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) ⟨K.curve i t, v⟩) =
        tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ((H.climb ∘ ψ) ∘ toSphereThree)
          ⟨K.curve i t, v⟩ := fun v =>
      (tangentMap_comp_at (g := H.climb) _
        ((H.gluing.contMDiffOn.contMDiffAt
          (H.isOpen_exterior.mem_nhds (hcore _ (hK t)))).mdifferentiableAt (by simp)) (hψ t)).symm
    rw [hγ₁, hγ₁, (hγ₀ t).1, (hγ₀ t).2]
    exact ⟨key _, key _⟩
  have hclass : closedCurveClass γ = closedCurveClass γ₁ := by
    have h01 : ∀ z j, j ≠ (2 : Fin 3) → (γ z).1 j = (γ₁ z).1 j := fun z j hj => by
      obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
      fin_cases j
      · exact (hγ t).1.trans (hγ₁F t).1.symm
      · exact (hγ t).2.trans (hγ₁F t).2.symm
      · exact absurd rfl hj
    refine closedCurveClass_eq_of_forall_ne γ γ₁ 2 h01 fun z => ?_
    obtain ⟨x, -, hx, -⟩ := (γ z).2
    obtain ⟨y, -, hy, -⟩ := (γ₁ z).2
    rw [hx, hy, ← hx 0, ← hy 0, h01 z 0 (by decide)]
  rw [hclass, H.monodromy_climb hf hl hl' hab hs hs' γ₀ hoff γ₁ hγ₁, Finset.sum_map]
  exact hpar K i hKF γ₀ hγ₀ (fun j => lk (e j)) fun j => by rw [hlk, (hext j).1]

end Canon.Bordism.MiddleHandles

end
