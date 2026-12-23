import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.LineForm
import Canon.Lemmas.MainEquivalence.Chart.ExponentialFamily
import Canon.MainEquivalence.DivisorTwist

/-!
# Twists by central points are equivalences

A central point of a group over the overlap of two charts of a curve changes the gluing of every
bundle on the curve. This is an equivalence of the stack of bundles with itself.

## Main results

* `MainEquivalence.exists_centralTwist`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct LanglandsSpectral
open ClassicalLanglands ClassicalLanglands.BunG SatakeTheory.CoarseFunctor.Presentation
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace MainEquivalence

variable {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]

section Families

variable {R : Type u} [CommRing R] [Algebra k R] {z z' : Points k L R} (hz : IsCentralPoint z)
  (hz' : IsCentralPoint z') {C : TwoChartCurve k} (ρ : R →ₐ[k] C.A)

/-- Maps of torsors commute with central points. -/
theorem map_torsorHom {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {f : A →ₐ[k] B} {V : AffineTorsor k L A} {W : AffineTorsor k L B} (q : AffineTorsor.Hom f V W)
    (φ : R →ₐ[k] A) (a : V) : q.toAlgHom ((hz.torsorHom V φ).toAlgHom a) =
      (hz.torsorHom W (f.comp φ)).toAlgHom (q.toAlgHom a) := by
  have e : q.toAlgHom.comp ((IsScalarTower.toAlgHom k A V).comp φ) =
      (IsScalarTower.toAlgHom k B W).comp (f.comp φ) := AlgHom.ext fun a ↦ q.map_algebraMap (φ a)
  have h : q.toAlgHom.comp (hz.torsorHom V φ).toAlgHom =
      (hz.torsorHom W (f.comp φ)).toAlgHom.comp q.toAlgHom := by
    dsimp only [IsCentralPoint.torsorHom]
    rw [V.comp_act, pointsMap_pointsMap_apply, e]
    exact (V.isAlgebraCoaction.act_comp_of_isEquivariant W.isAlgebraCoaction q.isEquivariant
      (AlgHom.id k W) _).symm
  exact DFunLike.congr_fun h a

/-- Inverse central points give inverse automorphisms. -/
theorem torsorHom_torsorHom (h : z' * z = 1) {A : Type u} [CommRing A] [Algebra k A]
    (V : AffineTorsor k L A) (φ : R →ₐ[k] A) (a : V) :
    (hz'.torsorHom V φ).toAlgHom ((hz.torsorHom V φ).toAlgHom a) = a := by
  set p := (IsScalarTower.toAlgHom k A V).comp φ
  have e : (V.act (AlgHom.id k V) (pointsMap k L p z')).comp p = p :=
    AlgHom.ext fun a ↦ V.act_algebraMap _ _ (φ a)
  have h' : (V.act (AlgHom.id k V) (pointsMap k L p z')).comp
      (V.act (AlgHom.id k V) (pointsMap k L p z)) = AlgHom.id k V := by
    rw [V.comp_act, pointsMap_pointsMap_apply, e, AlgHom.comp_id, ← V.act_mul, ← map_mul, h,
      map_one, V.act_one]
  exact DFunLike.congr_fun h' a

/-- The twist of families by a central point over the overlap. -/
def familyTwist : ChartFamily L C ⥤ ChartFamily L C where
  obj T := ⟨T.base, T.family.twist (hz.torsorHom _ (Algebra.TensorProduct.includeRight.comp ρ))⟩
  map f := ⟨f.base, f.map.twist fun a ↦ by
    refine (map_torsorHom hz f.map.homOverlap _ a).trans ?_
    rw [← AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]
    rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Twists by inverse points are inverse. -/
def familyTwistIso (h : z' * z = 1) :
    familyTwist hz ρ ⋙ familyTwist hz' ρ ≅ 𝟭 (ChartFamily L C) :=
  NatIso.ofComponents (fun T ↦
    let q : (familyTwist hz ρ ⋙ familyTwist hz' ρ).obj T ⟶ T :=
      ⟨𝟙 T.base, { TwoChartTorsor.Hom.id T.family with
        comm₁ := AlgHom.ext fun a ↦ torsorHom_torsorHom hz hz' h _ _ (T.family.ι₁.toAlgHom a) }⟩
    @asIso _ _ _ _ q (@ChartFamily.isIso_of_isIso_base _ _ _ _ _ _ _ _ _ (IsIso.id T.base)))
    fun _ ↦ ChartFamily.hom_ext_of_agrees ⟨rfl, rfl, rfl, rfl⟩

end Families

variable [IsAlgClosed k] [Algebra.FinitePresentation k L] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

variable (C) in
/-- The restrictions of bundles to two charts. -/
def restrictions :
    BunPoint X ((Spec (.of L)).asOver (Spec (.of k))) ⥤ ChartFamily L C.toTwoChartCurve where
  obj a := (restriction C a).obj
  map m := (restriction C _).arrow (restriction C _) m
  map_id a := ChartFamily.hom_ext_of_agrees <|
    (congrArg (TwoChartTorsor.Hom.Agrees · _) (restriction C a).hom_id).mpr
      (TwoChartTorsor.Hom.agrees_rfl _)
  map_comp f g := Restriction.arrow_comp _ (restriction C _) _ f g

instance : (restrictions (L := L) C).IsEquivalence where
  faithful := ⟨fun h ↦ (Restriction.arrow_bijective _ _).injective h⟩
  full := ⟨fun g ↦ (Restriction.arrow_bijective _ _).surjective g⟩
  essSurj := ⟨fun T ↦ by
    obtain ⟨b, B, rfl⟩ := Restriction.exists_obj_eq T
    exact ⟨b, ⟨@asIso _ _ _ _ ((restriction C b).arrow B (𝟙 b))
      (@ChartFamily.isIso_of_isIso_base _ _ _ _ _ _ _ _ _ (IsIso.id b.algebra))⟩⟩⟩

/-- **Twists by central points are equivalences** of the stack of bundles with itself. -/
theorem exists_centralTwist {R : Type u} [CommRing R] [Algebra k R] {z : Points k L R}
    (hz : IsCentralPoint z) (ρ : R →ₐ[k] C.toTwoChartCurve.A) :
    ∃ (Θ : BunPoint X ((Spec (.of L)).asOver (Spec (.of k))) ≌
        BunPoint X ((Spec (.of L)).asOver (Spec (.of k))))
      (e : Θ.functor ⋙ (bunStack X _).p ≅ (bunStack X _).p),
      ∀ a, Nonempty (TwoChartTorsor.Hom (e.inv.app a).hom ((restriction C a).family.twist
        (hz.torsorHom _ (Algebra.TensorProduct.includeRight.comp ρ)))
        (restriction C (Θ.functor.obj a)).family) := by
  have hz' : IsCentralPoint z⁻¹ := fun B _ _ φ t ↦ by
    rw [map_inv]
    exact (hz B φ t).inv_right
  let E := (restrictions (L := L) C).asEquivalence
  let τ : ChartFamily L C.toTwoChartCurve ≌ ChartFamily L C.toTwoChartCurve :=
    .mk (familyTwist hz ρ) (familyTwist hz' ρ) (familyTwistIso hz hz' ρ (inv_mul_cancel z)).symm
      (familyTwistIso hz' hz ρ (mul_inv_cancel z))
  exact ⟨(E.trans τ).trans E.symm, Functor.isoWhiskerLeft (E.functor ⋙ τ.functor)
    (Functor.isoWhiskerRight E.counitIso (ChartFamily.algebra L _)),
    fun a ↦ ⟨(E.counitIso.inv.app (τ.functor.obj (E.functor.obj a))).map⟩⟩

end MainEquivalence

end
