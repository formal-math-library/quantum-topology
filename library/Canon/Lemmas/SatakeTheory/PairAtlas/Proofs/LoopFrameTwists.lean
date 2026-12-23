import Canon.Lemmas.SatakeTheory.ArcOrbits.ImmersedOrbits
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopBundles
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.MovedPoints

/-!
# Bundles changed by arcs in another frame

A bundle with a frame on the disc at a point is changed there by the translates of `t^l` by arcs in
the unipotent radical.  If the frame is changed by an arc in the torus, then the same bundles belong
to the conjugate arcs.

## Main result

* `SatakeTheory.HeckeSlices.DiscFrame.exists_act`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement HopfAlgebra
open PositiveGradedBialgebra

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}

section Frames

variable {R A : CommAlgCat.{u} k} {x : specOver R ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)} {σ σ' : DiscFrame hV hs hx P}
  {u : ArcGroup k H R} (h : σ'.hom = lift σ.hom (arcMap u) ≫ P.act)
  {M : Modification A (oneTuple x) P}

include h

/-- The frame of the source of a modification in another frame on the disc. -/
theorem sourceFrame_of_act : sourceFrame σ' M =
    lift (sourceFrame σ M) (puncturedDiscInclusion k A ≫
      arcMap (pointsMap k H (PowerSeries.mapAlgHom M.map) u)) ≫ M.source.act := by
  have h₁ : offFrame σ' M = lift (offFrame σ M) (puncturedDiscInclusion k A ≫
      arcMap (pointsMap k H (PowerSeries.mapAlgHom M.map) u)) ≫
        (P.pullback (offToBase (oneTuple x) M.map)).act := by
    refine (P.isPullback_pullbackFst (offToBase (oneTuple x) M.map)).hom_ext ?_ ?_
    · refine (offFrame_fst σ' M).trans (Eq.trans ?_
        (act_lift_mapOver (MapOver.ofPullback P _) _ _).symm)
      refine Eq.trans ?_ (congrArg (fun t ↦ lift t _ ≫ P.act) (offFrame_fst σ M).symm)
      rw [h, comp_lift_assoc, comp_lift_assoc, discOverMap_arcMap]
      rfl
    · rw [offFrame_proj, act_lift_proj, offFrame_proj]
  rw [sourceFrame, h₁, act_lift_mapOver]
  rfl

/-- Modifications by loops in another frame on the disc. -/
theorem IsLoopFrame.of_act {g : LoopGroup k H A} {τ : discOver k A ⟶ M.source.tot}
    (hτ : IsLoopFrame σ M g τ) : IsLoopFrame σ' M (ArcGroup.toLoopGroup k H A
      (pointsMap k H (PowerSeries.mapAlgHom M.map) u)⁻¹ * g) τ where
  comp_proj := hτ.comp_proj
  comp_eq := by
    have h₁ : puncturedDiscInclusion k A ≫ arcMap (pointsMap k H (PowerSeries.mapAlgHom M.map) u) =
        loopSection k H A (ArcGroup.toLoopGroup k H A
          (pointsMap k H (PowerSeries.mapAlgHom M.map) u)) := (loopSection_toLoopGroup k H A _).symm
    rw [hτ.comp_eq, sourceFrame_of_act h, h₁, ← GrpObj.RightAction.act_mul, ← loopSection_mul,
      ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

end Frames

variable [Algebra.FinitePresentation k H] {x : specOver (.of k k) ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {E₁ : SchemeTorsor (hopfGroup k H) (X ⊗ specOver (.of k k))} {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) [P.radical.IsHopfIdeal k]

/-- **Another frame on the disc**, changed by an arc in the torus, in which the same bundles belong
to the conjugate arcs. -/
theorem DiscFrame.exists_act (σ : DiscFrame hV hs hx E₁) (θ : Multiplicative Λ →* PowerSeries k) :
    ∃ σ' : DiscFrame hV hs hx E₁, ∀ (b : BunPoint X (hopfGroup k H)) (l : Λ →+ ℤ)
      (u : Points k (H ⧸ P.radical) (PowerSeries b.algebra)), IsLoopBundle σ b (P.arcLoop l u) →
        IsLoopBundle σ' b (P.arcLoop l ((CharacterAction.conjugation P.isNormalised_radical).act
          ((PowerSeries.map (algebraMap k b.algebra)).toMonoidHom.comp θ) u)) := by
  let a : ArcGroup k H k := torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) θ
  let σ' : DiscFrame hV hs hx E₁ :=
    ⟨lift σ.hom (arcMap (A := .of k k) a⁻¹) ≫ E₁.act, by rw [act_lift_proj, σ.hom_proj]⟩
  refine ⟨σ', ?_⟩
  rintro b l u ⟨M, hM, h⟩
  refine ⟨M, hM, (exists_isLoopFrame_iff _ M).1 ?_⟩
  obtain ⟨τ, hτ⟩ := (exists_isLoopFrame_iff σ M).2 h
  have h₁ := (hτ.of_act (σ' := σ') rfl).act (pointsMap k H (PowerSeries.mapAlgHom M.map) a⁻¹)
  have h₂ : ArcGroup.toLoopGroup k H b.algebra (pointsMap k H (PowerSeries.mapAlgHom M.map) a) =
      torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
        ((HahnSeries.ofPowerSeries ℤ b.algebra).toMonoidHom.comp
          ((PowerSeries.map (algebraMap k b.algebra)).toMonoidHom.comp θ)) := by
    refine (congrArg _ (pointsMap_torusPoint _ _ θ)).trans
      ((pointsMap_torusPoint (LaurentSeries.ofPowerSeriesAlgHom k b.algebra) _ _).trans
        (congrArg _ (MonoidHom.ext fun z ↦ congrArg (HahnSeries.ofPowerSeries ℤ b.algebra) ?_)))
    exact PowerSeries.ext fun n ↦ M.map.commutes _
  simp only [map_inv, inv_inv, h₂, ← BorelTorus.arcLoop_act] at h₁
  exact ⟨_, h₁⟩

end SatakeTheory.HeckeSlices

end
