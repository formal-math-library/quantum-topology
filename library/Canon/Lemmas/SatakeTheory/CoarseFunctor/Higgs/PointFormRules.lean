import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointCoverMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointForm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ResidueFormMaps

/-!
# Rules for residue forms at the points of a curve

The residue form of a covector at a point of the curve vanishes on power series, it is conjugate in
another frame, and it is compatible with maps of the parameters.

## Main results

* `SatakeTheory.CoarseFunctor.pointForm_integral`
* `SatakeTheory.CoarseFunctor.pointForm_translate`
* `SatakeTheory.CoarseFunctor.pointForm_map`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped PowerSeries LaurentSeries TensorProduct

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The frame on the punctured disc of a translate. -/
theorem DiscCover.puncturedFrame_act {Y : Over (Spec (CommRingCat.of k))} (C : DiscCover Y)
    (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y) {σ : C.disc ⟶ E.tot}
    (hσ : σ ≫ E.proj = C.discι) (c : C.disc ⟶ (Spec (.of H)).asOver (Spec (.of k)))
    (hσ' : (lift σ c ≫ E.act) ≫ E.proj = C.discι) : C.puncturedFrame E hσ' =
      lift (C.puncturedFrame E hσ) (C.toDisc ≫ c) ≫ (E.pullback C.offι).act := by
  refine (E.isPullback_pullbackFst C.offι).hom_ext ?_ ?_
  · refine (IsPullback.lift_fst _ _ _ _).trans (Eq.trans ?_
      (act_lift_mapOver (MapOver.ofPullback E C.offι) _ _).symm)
    rw [comp_lift_assoc]
    exact congrArg (fun a ↦ lift a _ ≫ E.act) (IsPullback.lift_fst _ _ _ _).symm
  · rw [act_lift_proj, puncturedFrame_proj, puncturedFrame_proj]

/-- In another frame of a torsor the residue form is conjugate. -/
theorem DiscCover.residueForm_ofFrame_act [Algebra.FinitePresentation k H]
    {X : Over (Spec (CommRingCat.of k))} [QuasiCompact X.hom] {R : CommAlgCat.{u} k}
    {C : DiscCover (X ⊗ testScheme R)} {Q Q₀ : CommAlgCat.{u} k} (r : R ⟶ Q)
    (u : C.punctured ⟶ testScheme Q) (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R))
    (u₀ : C.disc ⟶ testScheme Q₀) (q : Q₀ ⟶ Q) (hq : u ≫ testHom q = C.toDisc ≫ u₀)
    (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R))
    {σ σ' : C.disc ⟶ E.tot} (hσ : σ ≫ E.proj = C.discι) (hσ' : σ' ≫ E.proj = C.discι)
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E))
    (c : Points k H Q₀) {g : C.disc ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (hg : u₀ ≫ groupPoint c = g) (h : σ' = lift σ g ≫ E.act) (v : tangentSpace k H Q) :
    residueForm r u hu (.ofFrame C E hσ') (C.puncturedFrame_proj E hσ') ξ v =
      residueForm r u hu (.ofFrame C E hσ) (C.puncturedFrame_proj E hσ) ξ
        (tangentAdjoint (pointsMap k H q.hom c) v) := by
  subst hg h
  refine Eq.trans ?_ (residueForm_translate r u hu q hq (.ofFrame C E hσ)
    (C.puncturedFrame_proj E hσ) ξ c v)
  have key {τ τ' : C.punctured ⟶ (E.pullback C.offι).tot} (hτ : τ' = τ) (h₁ h₂ h₁' h₂') :
      residueForm r u hu (τ := τ') ⟨E, .ofPullback E _, _, hσ', h₁'⟩ h₂' ξ v =
        residueForm r u hu (τ := τ) ⟨E, .ofPullback E _, _, hσ', h₁⟩ h₂ ξ v := by
    subst hτ
    rfl
  exact key (C.puncturedFrame_act E hσ _ hσ') _ _ _ _

variable [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s) {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  {σ : discOver k R ⟶ E.tot} (hσ : σ ≫ E.proj = (pointCover hx hV hs).discι)
  (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E))

/-- The residue form vanishes on tangent vectors with values in power series. -/
theorem pointForm_integral (v : tangentSpace k H (R : Type u)⟦X⟧) :
    pointForm hV hs hx hσ ξ (tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k R) v) = 0 :=
  DiscCover.residueForm_disc (C := pointCover hx hV hs) (laurentConst R) (𝟙 _)
    (pointCover_puncι_snd hV hs hx)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (R : Type u)⟦X⟧)) (u₀ := 𝟙 _)
    ((Category.id_comp _).trans (pointCover_discι_snd hx hV hs).symm)
    (CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k R)) rfl
    ((Category.id_comp _).trans (Category.comp_id _).symm) (.ofFrame _ E hσ)
    (DiscCover.puncturedFrame_proj _ E hσ) ξ v

/-- In another frame the residue form is conjugate. -/
theorem pointForm_translate (c : Points k H (R : Type u)⟦X⟧)
    {σ' : discOver k R ⟶ E.tot} (hσ' : σ' ≫ E.proj = (pointCover hx hV hs).discι)
    (h : σ' = lift σ (groupPoint (A := CommAlgCat.of k (R : Type u)⟦X⟧) c) ≫ E.act)
    (v : tangentSpace k H (R : Type u)⸨X⸩) :
    pointForm hV hs hx hσ' ξ v = pointForm hV hs hx hσ ξ
      (tangentAdjoint (pointsMap k H (LaurentSeries.ofPowerSeriesAlgHom k R) c) v) :=
  DiscCover.residueForm_ofFrame_act (C := pointCover hx hV hs) (laurentConst R) (𝟙 _)
    (pointCover_puncι_snd hV hs hx) (𝟙 _) (CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k R))
    ((Category.id_comp _).trans (Category.comp_id _).symm) E hσ hσ' ξ c (Category.id_comp _) h v

/-- **The residue form is compatible with maps of the parameters**, also if the point moves by
nilpotent functions. -/
theorem pointForm_map {R' : CommAlgCat.{u} k} {x' : testScheme R' ⟶ X} (hx' : ⊤ ≤ x'.left ⁻¹ᵁ V)
    (φ : R ⟶ R') {J : Ideal R'} (hJ : IsNilpotent J)
    (h : ∀ a, curveValue x' hx' a - φ.hom (curveValue x hx a) ∈ J)
    (ψ : (R : Type u)⟦X⟧ →ₐ[k] (R' : Type u)⟦X⟧) (ψ' : (R : Type u)⸨X⸩ →ₐ[k] (R' : Type u)⸨X⸩)
    (hψ : ψ'.comp (LaurentSeries.ofPowerSeriesAlgHom k R) =
      (LaurentSeries.ofPowerSeriesAlgHom k R').comp ψ)
    (hC : ∀ c, ψ (PowerSeries.C c) = PowerSeries.C (φ.hom c))
    (hX : PowerSeries.C (φ.hom (curveValue x hx s)) + ψ PowerSeries.X =
      PowerSeries.C (curveValue x' hx' s) + PowerSeries.X)
    {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R')}
    (e : MapOver (X ◁ testHom φ) E' E) {σ' : discOver k R' ⟶ E'.tot}
    (hσ' : σ' ≫ E'.proj = (pointCover hx' hV hs).discι) (he : σ' ≫ e.hom = algHomEquivSpec ψ ≫ σ)
    {ξ' : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R' E')}
    (hξ : ξ.IsExtension (bunHom φ e) ξ') (v : tangentSpace k H (R : Type u)⸨X⸩) :
    pointForm hV hs hx' hσ' ξ' (tangentBaseChange ψ' v) = φ.hom (pointForm hV hs hx hσ ξ v) := by
  obtain ⟨f, hf, hf'⟩ := exists_pointCover_hom hV hs hx hx' φ hJ h ψ ψ' hψ hC hX
  exact DiscCover.residueForm_map f (.ofFrame _ E hσ) (DiscCover.puncturedFrame_proj _ E hσ)
    (.ofFrame _ E' hσ') (DiscCover.puncturedFrame_proj _ E' hσ') e
    (he.trans (congrArg (· ≫ σ) hf.symm)) (fun _ n ↦ hξ (bunHom (dualπ R) n))
    (pointCover_puncι_snd hV hs hx) (pointCover_puncι_snd hV hs hx') (CommAlgCat.ofHom ψ')
    (CommAlgCat.hom_ext (AlgHom.ext fun c ↦ (AlgHom.congr_fun hψ (PowerSeries.C c)).trans
      (congrArg (LaurentSeries.ofPowerSeriesAlgHom k R') (hC c))))
    ((Category.id_comp _).trans (hf'.symm.trans (Category.comp_id _).symm)) v

end SatakeTheory.CoarseFunctor

end
