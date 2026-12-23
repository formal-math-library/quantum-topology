import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ColourPoints

/-!
# The half twist on the curve when scalars are colours

Sheaves over operators with a further label of the module that are half-twisted on the curve stay so
when scalars become colours, because the map of points keeps the loops that change the signs of the
roots.

## Main results

* `SatakeTheory.isHalfTwistedOnCurve_family`
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsStatement.HeckeActionOperad
open LanglandsSpectral (operationPoints)

noncomputable section

namespace SatakeTheory

section Points

variable {O J : Type w} [Category.{0} O] [Category.{0} J] {π : O ⥤ FinPtd.{w}} {W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {K F : J ⥤ Operation π} {κ : J}

/-- An edge over one member of a family of operations is one of the points over it. -/
theorem exists_familyPointsAt {e : (pullback (nerveMap K) ω) _⦋1⦌}
    (h : (pullback.fst (nerveMap K) ω).app _ e = (nerve J).σ 0 (nerveEquiv.symm κ)) :
    ∃ e₀ : (operationPoints ω (K.obj κ)) _⦋1⦌, (familyPointsAt ω K κ).app _ e₀ = e ∧
      (pullback.snd (nerveMap K) ω).app _ e =
        (pullback.snd _ _ : operationPoints ω (K.obj κ) ⟶ W).app _ e₀ := by
  have hρ : ω.app _ ((pullback.snd (nerveMap K) ω).app _ e) =
      (nerve (Operation π)).σ 0 (nerveEquiv.symm (K.obj κ)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap K) (g := ω)) _) e).symm.trans ((congrArg ((nerveMap K).app _) h).trans
        ((σ_naturality_apply (nerveMap K) 0 _).trans (congrArg ((nerve _).σ 0) ?_)))
    exact ComposableArrows.ext₀ rfl
  obtain ⟨e₀, -, h₀⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (SSet.const (nerveEquiv.symm (K.obj κ)) : Δ[0] ⟶ nerve (Operation π)) ω)
    ((Δ[0] : SSet.{w}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) ((pullback.snd (nerveMap K) ω).app _ e)
    ((const_app_one_eq_σ _ _).trans hρ.symm)
  refine ⟨e₀, app_ext_of_isPullback (IsPullback.of_hasPullback (nerveMap K) ω) ?_ ?_, h₀.symm⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (familyPointsAt_fst κ) _) e₀).trans ?_
    exact (const_app_one_eq_σ _ _).trans h.symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (familyPointsAt_snd κ) _) e₀).trans h₀

/-- The image of an edge over a degenerate one lies over a degenerate one. -/
theorem eq_σ_of_app {A B C D : SSet.{w}} {m : A ⟶ B} {p : A ⟶ C} {q : B ⟶ D} {f : C ⟶ D}
    (h : m ≫ q = p ≫ f) {l : A _⦋1⦌} (hl : p.app _ l = C.σ 0 (C.δ 1 (p.app _ l))) :
    q.app _ (m.app _ l) = D.σ 0 (D.δ 1 (q.app _ (m.app _ l))) := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) l
  change q.app _ (m.app _ l) = f.app _ (p.app _ l) at e
  rw [e]
  refine (congrArg (f.app _) hl).trans ?_
  rw [σ_naturality_apply, δ_naturality_apply]

/-- The value of the change of spaces at an edge. -/
theorem changeAt_snd_app (α : pullback (nerveMap K) ω ⟶ W)
    (hα : α ≫ ω = pullback.fst _ _ ≫ nerveMap F) (κ : J)
    (e : (operationPoints ω (K.obj κ)) _⦋1⦌) :
    (pullback.snd _ _ : operationPoints ω (F.obj κ) ⟶ W).app _ ((changeAt α hα κ).app _ e) =
      α.app _ ((familyPointsAt ω K κ).app _ e) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
    changeAt α hα κ ≫ pullback.snd _ _ = _) (op ⦋1⦌)) e

end Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (c : ColourPoints χ hχ)
  (hc : ∀ κ : ColourScalarOperation.{u},
    KeepsNegationLoops χ hχ (changeAt c.map c.map_operation κ))

include hc

/-- A loop changing signs over one operation goes to such a loop. -/
theorem isGlobalNegationLoop_map
    {e : (pullback (nerveMap (KeptOperation.toKept labelPositions)) (globalOperations χ hχ)) _⦋1⦌}
    (h : (pullback.fst _ (globalOperations χ hχ)).app _ e = (nerve ColourScalarOperation.{u}).σ 0
      ((nerve _).δ 1 ((pullback.fst _ (globalOperations χ hχ)).app _ e)))
    (he : IsGlobalNegationLoop χ hχ ((pullback.snd _ (globalOperations χ hχ)).app _ e)) :
    IsGlobalNegationLoop χ hχ (c.map.app _ e) := by
  obtain ⟨e₀, h₁, h₀⟩ := exists_familyPointsAt (h.trans
    (congrArg ((nerve _).σ 0) (nerveEquiv.symm_apply_apply _).symm))
  exact h₁ ▸ (congrArg (IsGlobalNegationLoop χ hχ)
    (changeAt_snd_app c.map c.map_operation _ e₀)).mp (hc _ e₀ (h₀ ▸ he))

/-- **The half twist on the curve is kept** when scalars become colours. -/
theorem isHalfTwistedOnCurve_family
    {x : (pullback (nerveMap furtherLabel) (correspondenceFamily.proj (globalOperations χ hχ)
      (globalAlgebras χ hχ) (moduleFamilyProj k))) _⦋0⦌}
    (hx : IsHalfTwistedOnCurve χ hχ ((pullback.snd _ (correspondenceFamily.proj
      (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k))).app _ x)) :
    IsHalfTwistedOnCurve χ hχ (c.family.app _ x) := by
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 0 := (pullback.fst (nerveMap furtherLabel)
    (correspondenceFamily.proj (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k))).app _ x
  have key : ∀ (y : (globalHeckeSheaves χ hχ) _⦋0⦌) (τ : ComposableArrows HeckeActionOperad _)
      (_ : y.1 = τ), ∃ s, y = ⟨τ, s⟩ := by
    rintro ⟨_, s⟩ _ rfl
    exact ⟨s, rfl⟩
  obtain ⟨s, hs⟩ := key ((pullback.snd _ (correspondenceFamily.proj (globalOperations χ hχ)
    (globalAlgebras χ hχ) (moduleFamilyProj k))).app _ x) (σ ⋙ furtherLabel)
      (CorrespondenceSimplex.fst_comp (moduleFamilyProj k) x).symm
  have e := correspondenceFamily.span_app labelPositions (moduleFamilyProj k) c.map c.map_operation
    c.map_base x σ rfl s hs
  rw [ColourPoints.family, e]
  rw [hs] at hx
  intro l hl hl'
  let m := partPoints.span labelPositions c.map c.map_operation σ
  have h₁ := partPoints.span_fst labelPositions c.map c.map_operation σ
  have h₂ := partPoints.span_snd labelPositions c.map c.map_operation σ
  have h₃ : (m ≫ pullback.snd _ _) ≫ globalAlgebras χ hχ =
      pullback.snd _ _ ≫ globalAlgebras χ hχ := by
    have h := partPoints.span_base labelPositions c.map c.map_operation c.map_base σ =≫ fst _ _
    rw [Category.assoc, partPoints.base, partPoints.base, lift_fst, lift_fst] at h
    exact (Category.assoc _ _ _).trans h
  have h₄ : partPoints.toKept labelPositions σ ≫ pullback.snd _ _ =
      pullback.snd _ (globalOperations χ hχ) := pullback.lift_snd _ _ _
  have hm := hx (m.app _ l) ?_ ?_
  · have hδ := δ_naturality_apply m 1 l
    have hb := ConcreteCategory.congr_hom (NatTrans.congr_app h₃ _) ((partPoints _ _).δ 1 l)
    rw [← hδ] at hm
    exact hb ▸ hm
  · exact eq_σ_of_app h₁ hl
  · refine (congrArg (IsGlobalNegationLoop χ hχ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) l)).mpr ?_
    refine isGlobalNegationLoop_map c hc (eq_σ_of_app (pullback.lift_fst _ _ _) hl) ?_
    exact (congrArg (IsGlobalNegationLoop χ hχ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₄ _) l)).mpr hl'

end SatakeTheory

end
