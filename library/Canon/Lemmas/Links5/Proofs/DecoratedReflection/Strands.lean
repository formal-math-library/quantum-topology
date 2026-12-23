import Canon.Bridge.Proofs.CGP.State.Followed
import Canon.Bridge.Proofs.CGP.State.Reflect.Graph
import Canon.Lemmas.Links5.Proofs.DecoratedReflection.Opposite
import Canon.Lemmas.Manifold3.SolidTorusGluing

/-!
# Strands run backwards

A ribbon graph of the other part of the library that follows the ribbons of a figure follows, after it is turned
around, the ribbons of the figure with its edges run backwards in the bordism with the opposite
orientation.

## Main results

* `Links5.isStrandFollowedBy_turnAround`.
-/

open scoped Manifold ContDiff
open QuantumGroup.UnrolledSl2 Set Function
open CGP

noncomputable section

namespace Links5

/-- Turning all vectors over reverses the side of a band together with the orientation. -/
theorem bandAt_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
    {o : Manifold.Orientation I W} {x : W} {T v ν : E} (h : BandAt o x T v ν) :
    BandAt (-o) x (-T) (-v) (-ν) := by
  obtain ⟨φ, q, T₀, v₀, ν₀, rfl, hφ, ho, rfl, rfl, rfl, hc⟩ := h
  have hn : HasFDerivAt (Neg.neg : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
      (-ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) (-q) := (hasFDerivAt_id _).neg
  have hn' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (Neg.neg : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (-q) := hn.hasMFDerivAt.mdifferentiableAt
  have hφ' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I φ (- -q) := by rwa [neg_neg]
  have hd : ∀ u : ℝ × ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (φ ∘ Neg.neg) (-q) u : E) =
      -(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I φ q u : E) := fun u => by
    rw [mfderiv_comp (-q) hφ' hn', hn.hasMFDerivAt.mfderiv]
    have key : ∀ p, p = q → (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I φ p (-u) : E) =
        -(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I φ q u : E) := by
      rintro p rfl
      exact map_neg _ u
    exact key _ (neg_neg q)
  refine ⟨φ ∘ Neg.neg, -q, T₀, v₀, ν₀, congrArg φ (neg_neg q), hφ'.comp _ hn', ?_, hd T₀, hd v₀,
    hd ν₀, hc⟩
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation)
      (Neg.neg : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (-q) := by
    refine Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_
    rw [hn.fderiv]
    show LinearMap.det (-LinearMap.id : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) < 0
    rw [← neg_one_smul ℝ, LinearMap.det_smul, LinearMap.det_id]
    norm_num
  have h2 : (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      RibbonGraphB.spaceOrientation).PreservesAt (-o) φ (- -q) := by
    rw [neg_neg]
    exact Manifold.Orientation.preservesAt_neg_neg_iff.2 ho
  exact h2.comp h1 hφ' hn'

section Turned

variable {r : ℕ} [r.AtLeastTwo]

/-- A strand of the turned graph runs backwards through the strand with the opposite vectors. -/
theorem exists_band_turnAround {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) I Y) (e : G.Strand) :
    ∃ c : ℝ, (∀ i, e = Sum.inr i → c = 1) ∧ MapsTo (fun t => c - t) (G.domain e) (G.domain e) ∧
      (∀ t, G.turnAround.band e t = Canon.negVector I (G.band e (c - t))) ∧
      ∀ t ∈ G.domain e, G.turnAround.velocity e t = -G.velocity e (c - t) := by
  rcases e with i | i
  · refine ⟨0, by simp, fun _ _ => trivial, fun t => ?_, fun t _ => ?_⟩
    · exact congrArg (fun u => Canon.negVector I (G.loop i u)) (zero_sub t).symm
    · show (mfderivWithin 𝓘(ℝ) I (fun u ↦ (G.loop i (-u)).proj) univ t (1 : ℝ) : E) =
        -(mfderivWithin 𝓘(ℝ) I (fun u ↦ (G.loop i u).proj) univ (0 - t) (1 : ℝ) : E)
      rw [mfderivWithin_univ, mfderivWithin_univ, zero_sub]
      exact G.curveVelocity_loop_neg i t
  · exact ⟨1, by simp, Canon.EmbeddedRibbonGraph.mapsTo_one_sub, fun t => rfl,
      fun t ht => G.mfderivWithin_edge_one_sub i ht⟩

attribute [local instance] CGP.Bridge.weightRibbon

variable [NeZero r] {S S' R R' : CGP.DecoratedSurface r}
  {W : BordismB S.surface S'.surface} {W' : BordismB R.surface R'.surface}
  {T : CGP.CobordismGraph (S := S) (S' := S') W} {T' : CGP.CobordismGraph (S := R) (S' := R') W'}
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y]
  [IsManifold (Canon.collarModel 2) ∞ Y]
  {Y' : Type} [TopologicalSpace Y']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y']
  [IsManifold (Canon.collarModel 2) ∞ Y']
  {G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y}
  {J : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ Y}
  {J' : W'.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ Y'}
  {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier}

/-- **The turned graph follows the ribbons of the reversed figure** in a bordism with the opposite
orientation. -/
theorem isStrandFollowedBy_turnAround (hG : T.IsStrandFollowedBy G J)
    (ho : (-W.orientation).Preserves W'.orientation ψ)
    {g : (RibbonGraphB.unitSquare → W.carrier) → CategoryTheory.Arrow (WeightModuleB r)}
    (hf : ((turnedFigure T.figure g).map ψ).1 = T'.figure.1)
    (φ : Y ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ Y') (hφ : ∀ x, φ (J x) = J' (ψ x))
    (himm : ∀ p, Injective (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) φ p)) :
    T'.IsStrandFollowedBy (G.turnAround.map φ.contMDiff φ.injective himm) J' where
  strand e t ht := by
    have ht' : t ∈ G.domain e := by rcases e with i | i <;> exact ht
    obtain ⟨c, hc, hdom, hband, hvel⟩ := exists_band_turnAround G e
    have hcurve : G.turnAround.curve e t = G.curve e (c - t) :=
      (congrArg Bundle.TotalSpace.proj (hband t)).trans rfl
    rcases hG.strand e (c - t) (hdom ht') with ⟨i, b, k, rfl, hb, hk⟩ |
      ⟨⟨x, T₀, ν, κ⟩, hz, w, a, ha, h1, h2, h3, h4, h5⟩
    · obtain rfl := hc i rfl
      refine Or.inl ⟨i, b.rev, k, rfl, ?_, ?_⟩
      · have hb' : (1 : ℝ) - ((b : ℕ) : ℝ) = ((b.rev : ℕ) : ℝ) := by fin_cases b <;> norm_num
        rw [← hb', ← hb, sub_sub_cancel]
      · show ((Equiv.sigmaCongrRight fun c ↦ Canon.turnedPlace (G.label c)).sumCongr
          (Equiv.refl _)) (G.endpoint (i, b.rev.rev)) = Sum.inr k
        rw [Fin.rev_rev, hk]
        rfl
    · let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
        mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J x
      let D' : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
        mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J' (ψ x)
      let F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
        mfderiv (Canon.collarModel 2) (Canon.collarModel 2) φ (J x)
      let P : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ x
      have hd : ∀ v, F (D v) = D' (P v) := fun v => by
        have e : mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) (φ ∘ J) x =
            mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) (J' ∘ ψ) x := by
          rw [show φ ∘ J = J' ∘ ψ from funext hφ]
        rw [mfderiv_comp x (φ.mdifferentiable (by simp) _) (J.mdifferentiable (by simp) x),
          mfderiv_comp x (J'.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) x)] at e
        exact DFunLike.congr_fun e v
      refine Or.inr ⟨_, hf.subset ⟨_, ⟨_, hz, rfl⟩, rfl⟩, P (-w), a, ha, ?_, ?_, ?_, ?_, ?_⟩
      · exact ((G.turnAround.curve_map φ.contMDiff φ.injective himm e t).trans
          (congrArg φ (hcurve.trans h1))).trans (hφ x)
      · rcases e with i | i <;> exact h2
      · refine (G.turnAround.velocity_map φ.contMDiff φ.injective himm e ht').trans ?_
        rw [hvel t ht', hcurve, h1, h3]
        have key : ∀ v, F (-(a • D v)) = a • D' (P (-v)) := fun v => by
          rw [map_neg, map_smul, hd, map_neg, map_neg, smul_neg]
        exact key T₀
      · refine (congrArg (fun v : TangentBundle (Canon.collarModel 2) Y' =>
            (v.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
          (G.turnAround.band_map φ.contMDiff φ.injective himm e t)).trans ?_
        rw [hband]
        show mfderiv (Canon.collarModel 2) (Canon.collarModel 2) φ (G.curve e (c - t))
          (-(G.band e (c - t)).2) = D' (P (-w))
        rw [h1, h4]
        have key : ∀ v, F (-D v) = D' (P (-v)) := fun v => by
          rw [map_neg, hd, map_neg, map_neg]
        exact key w
      · exact (bandAt_neg h5).image (ψ.mdifferentiable (by simp) x) (ho x)
  strand_surj z' hz' := by
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hf.superset hz'
    obtain ⟨e, t, ht, hc⟩ := hG.strand_surj z hz
    obtain ⟨c, -, hdom, hband, -⟩ := exists_band_turnAround G e
    refine ⟨e, c - t, ?_, ?_⟩
    · have := hdom ht
      rcases e with i | i <;> exact this
    · refine (G.turnAround.curve_map φ.contMDiff φ.injective himm e (c - t)).trans ?_
      refine (congrArg (fun v : TangentBundle (Canon.collarModel 2) Y => φ v.proj)
        (hband (c - t))).trans ?_
      rw [sub_sub_cancel]
      exact (congrArg φ hc).trans (hφ _)

end Turned

end Links5

end
