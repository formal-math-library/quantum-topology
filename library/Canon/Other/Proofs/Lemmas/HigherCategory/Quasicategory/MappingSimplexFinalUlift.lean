import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexTransport

/-!
# Finality of small mapping simplices in a larger universe

Right fibrations and quasicategories of small simplicial sets stay such in a larger universe. So
a mapping simplex of small right fibrations which models the small fibres is final for colimits in
quasicategories of any universe.

## Main results

* `SSet.IsRightFibration_o.uliftFunctor_map`
* `SSet.IsColimitCylinder.precomp_iff_mappingSimplex_ulift`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- Lifting properties between small maps hold in a larger universe. -/
theorem hasLiftingProperty_uliftFunctor_map {A B X Y : SSet.{0}} (i : A ⟶ B) (p : X ⟶ Y)
    [HasLiftingProperty i p] :
    HasLiftingProperty (uliftFunctor.{u, 0}.map i) (uliftFunctor.{u, 0}.map p) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let f₀ : A ⟶ X :=
    { app := fun m ↦ ↾fun a ↦ (f.app m ⟨a⟩).down
      naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
        congrArg ULift.down (NatTrans.naturality_apply f φ ⟨a⟩) }
  let g₀ : B ⟶ Y :=
    { app := fun m ↦ ↾fun b ↦ (g.app m ⟨b⟩).down
      naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun b ↦
        congrArg ULift.down (NatTrans.naturality_apply g φ ⟨b⟩) }
  have sq₀ : CommSq f₀ i p g₀ := ⟨SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦
    congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) ⟨a⟩)⟩
  refine ⟨⟨⟨uliftFunctor.{u, 0}.map sq₀.lift, ?_, ?_⟩⟩⟩
  · rw [← Functor.map_comp, sq₀.fac_left]
    rfl
  · rw [← Functor.map_comp, sq₀.fac_right]
    rfl

/-- Right fibrations stay right fibrations in a larger universe. -/
theorem IsRightFibration_o.uliftFunctor_map {K S : SSet.{0}} {p : K ⟶ S} (hp : IsRightFibration_o p) :
    IsRightFibration_o (uliftFunctor.{u, 0}.map p) := fun n i hi ↦ by
  have := hp n i hi
  have := hasLiftingProperty_uliftFunctor_map.{u} (Λ[n + 1, i].ι) p
  exact HasLiftingProperty.of_arrow_iso_left
    (Arrow.isoMk (f := Arrow.mk (uliftFunctor.{u, 0}.map
        (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι))
      (g := Arrow.mk (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι)
      (hornUliftIso i) (stdSimplexUliftIso (n + 1)) rfl) _

/-- Quasicategories stay quasicategories in a larger universe. -/
instance quasicategory_uliftFunctor (S : SSet.{0}) [Quasicategory S] :
    Quasicategory (uliftFunctor.{u, 0}.obj S) where
  hornFilling' n i σ h₀ hn := by
    let σ₀ : (Λ[n + 2, i] : SSet.{0}) ⟶ S :=
      { app := fun m ↦ ↾fun a ↦ (σ.app m ((hornUliftIso i).hom.app m ⟨a⟩)).down
        naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
          congrArg ULift.down (NatTrans.naturality_apply σ φ ((hornUliftIso i).hom.app _ ⟨a⟩)) }
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ hn σ₀
    refine ⟨(stdSimplexUliftIso (n + 2)).inv ≫ uliftFunctor.{u, 0}.map τ, ?_⟩
    calc σ = (hornUliftIso i).inv ≫ uliftFunctor.{u, 0}.map σ₀ :=
          (Iso.inv_hom_id_assoc (hornUliftIso i) σ).symm
      _ = _ := by
        rw [hτ, Functor.map_comp]
        rfl

variable {S K T : SSet.{0}}

/-- The fibre of a small map over a vertex in a larger universe. -/
noncomputable def vertexFibreUliftIso (p : K ⟶ S)
    (s : (Δ[0] : SSet.{u}) ⟶ uliftFunctor.{u, 0}.obj S) :
    (vertexFibre (uliftFunctor.{u, 0}.map p) s : SSet.{u}) ≅
      uliftFunctor.{u, 0}.obj (vertexFibre p (yonedaEquiv.symm (yonedaEquiv s).down) : SSet.{0}) :=
  (uliftSubcomplexIso (Iso.refl _) _ _ fun m x ↦ by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv y), ?_⟩
      rw [← yonedaEquiv.symm_apply_apply s]
      exact congrArg ULift.up hy
    · rintro ⟨y, hy⟩
      refine ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv y), ?_⟩
      rw [← yonedaEquiv.symm_apply_apply s] at hy
      exact congrArg ULift.down hy).symm

/-- **Finality of small mapping simplices.** The projection of a mapping simplex of small right
fibrations modelling the fibres preserves and reflects colimits in a larger universe. -/
theorem IsColimitCylinder.precomp_iff_mappingSimplex_ulift [Quasicategory S] {p : K ⟶ S}
    (hp : IsRightFibration_o p) (F : T _⦋0⦌ → K.Subcomplex)
    (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e))
    (hFp : ∀ t, IsRightFibration_o ((F t).ι ≫ p))
    (hfib : ∀ s : (Δ[0] : SSet.{0}) ⟶ S, Canon.IsWeakEquivalence
      ((mappingSimplex fun t ↦ (F t).preimage (vertexFibre p s).ι).ι ≫ snd T _))
    {X : SSet.{u}} [Quasicategory X] {k : uliftFunctor.{u, 0}.obj K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : ι₁ ≫ k = const z) :
    IsColimitCylinder (((mappingSimplex fun t : (uliftFunctor.{u, 0}.obj T) _⦋0⦌ ↦
      (F t.down).uliftPart).ι ≫ snd _ _) ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z := by
  refine IsColimitCylinder.precomp_iff_mappingSimplex hp.uliftFunctor_map _
    (fun e m x hx ↦ hF (e : (uliftFunctor.{u, 0}.obj T) _⦋1⦌).down m hx) (fun t ↦
        ?_) (fun s ↦ ?_) hk
  · let e := uliftSubcomplexIso.{u} (Iso.refl _) (F t.down) (F t.down).uliftPart fun _ _ ↦ Iff.rfl
    have : IsIso e.inv := e.isIso_inv
    have he : IsRightFibration_o e.inv := fun _ _ _ ↦ inferInstance
    exact he.comp (hFp t.down).uliftFunctor_map
  · let s₀ : (Δ[0] : SSet.{0}) ⟶ S := yonedaEquiv.symm (yonedaEquiv s).down
    let G := fun t : (uliftFunctor.{u, 0}.obj T) _⦋0⦌ ↦
      ((F t.down).preimage (vertexFibre p s₀).ι).uliftPart
    have h₁ := mappingSimplex.isWeakEquivalence_snd_ulift.{u}
      (fun t ↦ (F t).preimage (vertexFibre p s₀).ι) (hfib s₀)
    have h₂ := (mappingSimplex.isWeakEquivalence_snd_preimage_iff G (vertexFibreUliftIso p s)).2 h₁
    have e : (fun t ↦ (G t).preimage (vertexFibreUliftIso p s).hom) = fun t ↦
        (F t.down).uliftPart.preimage (vertexFibre (uliftFunctor.{u, 0}.map p) s).ι :=
      funext fun t ↦ rfl
    rwa [e] at h₂

end SSet
