import Canon.Lemmas.LanglandsSpectral.SL.Proofs.CouniversalBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.TensorHomology
import Canon.Lemmas.SatakeTheory.Tori.Localisation.CouniversalExtends
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SpreadAlong

/-!
# Evaluations over the Ran space extend along enlargements

Let `p^* E` be the pullback of a sheaf on `Maps(X_dR, W)` to its product with the Ran space and let
`ev^* g ⟶ p^* E` be an arrow through which all arrows out of evaluations factor uniquely.  Then
`ev^* g` extends along enlargements of finite subsets, as restriction to the smaller finite subset
is a map of the spread prestacks.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.isExtendableSheaf_evaluation`: the statement.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack InfinityCat.Operators LanglandsStatement LanglandsSpectral
open scoped Cardinal

noncomputable section

namespace SatakeTheory

/-- The components of the isomorphism of equal functors are identifications. -/
theorem exists_eqToIso_app {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (h : F = G)
    (A : C) : ∃ h', (eqToIso h).hom.app A = eqToHom h' :=
  ⟨_, eqToHom_app h A⟩

variable {k : Type u} [Field k] [CharZero k]

/-- Pullbacks along maps that compose to the identity do so. -/
theorem sheafPullback_comp_eq_id {Y Z : Prestack k} {s : Y ⟶ Z} {r : Z ⟶ Y} (h : s ≫ r = 𝟙 Y) :
    sheafPullback r ⋙ sheafPullback s = 𝟭 _ := by
  rw [← sheafPullback_comp, h, sheafPullback_id]

variable (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- Evaluations over the Ran space extend along enlargements when they are the sources of
couniversal arrows to pullbacks from the local systems. -/
theorem isExtendable_sheafPullback_evaluation [SSet.Quasicategory (DGAlgebra k)]
    (hev : ∀ (A : Prestack k) (a : A ⟶ ranSpread X W),
      (∃ y : (dgPoints A : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        InfinityCat.IsCompactlyGenerated.{u}
            (QCoh (fibreProduct a (ranEvaluation X W)) : SSet.{u + 1}) ∧
          ∀ x : (QCoh (fibreProduct a (ranEvaluation X W)) : SSet.{u + 1}) _⦋0⦌,
            SSet.IsCardinalCompact.{u} ℵ₀ x ↔
              InfinityCat.IsDualisable (qcohProj (fibreProduct a (ranEvaluation X W))) x)
    {g : qcohHo.obj (op (ranSpread X W))} {E : qcohHo.obj (op (localSystems X W))}
    (θ : (sheafPullback (ranEvaluation X W)).obj g ⟶
      (sheafPullback (Prestack.prod.fst (localSystems X W) (ranSpace X))).obj E)
    (hθ : (sheafPullback (ranEvaluation X W)).op.IsUniversalArrowTo (N := op g) θ.op)
    {a : sheafPullback (ranEnlargements (localSystems X W) X).src ⋙
      sheafPullback (ranEnlargements (localSystems X W) X).trivial ≅ 𝟭 _}
    (ha : ∀ A, ∃ h, a.hom.app A = eqToHom h)
    {b : sheafPullback (ranEnlargements (localSystems X W) X).tgt ⋙
      sheafPullback (ranEnlargements (localSystems X W) X).trivial ≅ 𝟭 _}
    (hb : ∀ A, ∃ h, b.hom.app A = eqToHom h) :
    IsExtendable a b ((sheafPullback (ranEvaluation X W)).obj g) := by
  let ρ := spreadAlong.restrict X W (subsetSrc (algebraPoints X)) (subsetTgt (algebraPoints X))
    fun _ n => n.2
  let τ := spreadAlong.base X W (subsetTgt (algebraPoints X))
  let σ := spreadAlong.ofIndex X W (e := subsetTrivial (algebraPoints X))
    (β := subsetTgt (algebraPoints X)) rfl
  have hS : (ranEnlargements (localSystems X W) X).src ≫ ranEvaluation X W =
      evaluationAlong X W (subsetTgt (algebraPoints X)) ≫ ρ :=
    (evaluationAlong_restrict X W _ _ _).symm
  have hT : (ranEnlargements (localSystems X W) X).tgt ≫ ranEvaluation X W =
      evaluationAlong X W (subsetTgt (algebraPoints X)) ≫ τ :=
    (spreadAlong.lift_base _ _ _).symm
  have hτ : (ranEnlargements (localSystems X W) X).trivial ≫
      evaluationAlong X W (subsetTgt (algebraPoints X)) = ranEvaluation X W ≫ σ :=
    spreadAlong.evaluation_ofIndex X W rfl
  have hρ : σ ≫ ρ = 𝟙 _ := spreadAlong.ofIndex_restrict X W _ rfl rfl
  have hσ : σ ≫ τ = 𝟙 _ := spreadAlong.ofIndex_base X W rfl
  have hθ' := (isUniversalArrowTo_op_iff_bijective θ).1 hθ
  have hbc := (isUniversalArrowTo_op_iff_bijective _).1
    (isUniversalArrowTo_op_of_isPullback (ranEvaluation X W) hev τ
      (spreadAlong.leftFibrations_base X W (subsetTgt (algebraPoints X))) _
      (ranEnlargements (localSystems X W) X).tgt
      (isPullback_evaluationAlong X W (subsetTgt (algebraPoints X))) hT.symm θ hθ
      (sheafPullback_square hT))
  refine isExtendable_of_couniversal (eqToIso (sheafPullback_square hS))
    (eqToIso (sheafPullback_square hT)) (eqToIso (sheafPullback_square hτ))
    (eqToIso (sheafPullback_comp_eq_id hρ)) (eqToIso (sheafPullback_comp_eq_id hσ)) ha hb
    (exists_eqToIso_app _) (exists_eqToIso_app _) (exists_eqToIso_app _) (exists_eqToIso_app _)
    (exists_eqToIso_app _) ?_ (hθ' g).1 fun m => ?_
  · obtain ⟨h₁, ha'⟩ := ha ((sheafPullback (prod.fst (localSystems X W) (ranSpace X))).obj E)
    obtain ⟨h₂, hb'⟩ := hb ((sheafPullback (prod.fst (localSystems X W) (ranSpace X))).obj E)
    rw [IsExtendable, inv_app_eq_eqToHom ha', hb']
    exact exists_extension_of_eq h₁ h₂
      (Functor.congr_obj (sheafPullback_square (DiagonalEnlargements.src_comp _)) E)
  · obtain ⟨ψ, hψ⟩ := (hbc _).2 m
    refine ⟨ψ, Eq.trans ?_ hψ⟩
    rw [inv_app_eq_eqToHom (exists_eqToIso_app _ g).choose_spec]

/-- Sheaves as objects of the monoidal homotopy category pull back strictly. -/
theorem exists_toSheafColours_pullback {Y Z : Prestack k} (φ : Y ⟶ Z) :
    ∃ e : toSheafColours Z ⋙ colourPullback φ ≅ sheafPullback φ ⋙ toSheafColours Y,
      ∀ A, ∃ h, e.hom.app A = eqToHom h :=
  ⟨underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ), fun _ => ⟨rfl, rfl⟩⟩

/-- Sheaves that extend along enlargements do so in the monoidal homotopy categories. -/
theorem isExtendableSheaf_toSheafColours {P S : Prestack k} {p : P ⟶ S}
    (E : DiagonalEnlargements p) {F : qcohHo.obj (op P)}
    {a : sheafPullback E.src ⋙ sheafPullback E.trivial ≅ 𝟭 _}
    (ha : ∀ A, ∃ h, a.hom.app A = eqToHom h)
    {b : sheafPullback E.tgt ⋙ sheafPullback E.trivial ≅ 𝟭 _}
    (hb : ∀ A, ∃ h, b.hom.app A = eqToHom h) (hF : IsExtendable a b F) :
    IsExtendableSheaf E ((toSheafColours P).obj F) := by
  obtain ⟨a', _, ha'⟩ := exists_colourPullback_id E.trivial_src
  obtain ⟨b', _, hb'⟩ := exists_colourPullback_id E.trivial_tgt
  obtain ⟨c, hc⟩ := exists_toSheafColours_pullback E.src
  obtain ⟨c', hc'⟩ := exists_toSheafColours_pullback E.tgt
  obtain ⟨d, hd⟩ := exists_toSheafColours_pullback E.trivial
  exact (isExtendable_iff E ha' hb' _).1 (IsExtendable.map_of_eqToHom c c' d ha hb
    (fun A => ⟨_, ha' A⟩) (fun A => ⟨_, hb' A⟩) hc hc' hd hF)

/-- **Evaluations over the Ran space extend along enlargements** when they are the sources of
couniversal arrows to pullbacks from the local systems. -/
theorem isExtendableSheaf_evaluation [SSet.Quasicategory (DGAlgebra k)]
    (hev : ∀ (A : Prestack k) (a : A ⟶ ranSpread X W),
      (∃ y : (dgPoints A : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        InfinityCat.IsCompactlyGenerated.{u}
            (QCoh (fibreProduct a (ranEvaluation X W)) : SSet.{u + 1}) ∧
          ∀ x : (QCoh (fibreProduct a (ranEvaluation X W)) : SSet.{u + 1}) _⦋0⦌,
            SSet.IsCardinalCompact.{u} ℵ₀ x ↔
              InfinityCat.IsDualisable (qcohProj (fibreProduct a (ranEvaluation X W))) x)
    {g : qcohHo.obj (op (ranSpread X W))} {E : qcohHo.obj (op (localSystems X W))}
    (θ : (sheafPullback (ranEvaluation X W)).obj g ⟶
      (sheafPullback (Prestack.prod.fst (localSystems X W) (ranSpace X))).obj E)
    (hθ : (sheafPullback (ranEvaluation X W)).op.IsUniversalArrowTo (N := op g) θ.op) :
    IsExtendableSheaf (ranEnlargements (localSystems X W) X)
      ((toSheafColours _).obj ((sheafPullback (ranEvaluation X W)).obj g)) :=
  isExtendableSheaf_toSheafColours (ranEnlargements (localSystems X W) X)
    (exists_eqToIso_app (sheafPullback_comp_eq_id (DiagonalEnlargements.trivial_src _)))
    (exists_eqToIso_app (sheafPullback_comp_eq_id (DiagonalEnlargements.trivial_tgt _)))
    (isExtendable_sheafPullback_evaluation X W hev θ hθ (exists_eqToIso_app _)
      (exists_eqToIso_app _))

end SatakeTheory

end
