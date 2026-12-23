import Canon.Lemmas.LanglandsStatement.RankOne.ConstantSystem
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.HeckeEigen

/-!
# Character sheaves on the stack of bundles of a torus

Line bundles `A i` on the de Rham prestack of the curve, one for each coordinate of a torus, give a
line bundle on the de Rham prestack of its stack of bundles. It is trivial at the trivial bundle,
and along modifications at a point of the curve that are twists by a cocharacter `l` its values
differ by the product of the `A i` at the point, to the powers of `l`.

## Main results

* `SatakeTheory.Tori.exists_twistClass`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet AlgebraicGeometry
  AlgebraicGeometry.TrivialisedTorsor DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  HopfAlgebra LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [IsCommMonObj (hopfGroup k H)]
  {Z : Prestack k} {r : ℕ} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
  {D : OffDiagonal X (multiplicativeGroup k)}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- **Character sheaves on the stack of bundles of a torus.** The pullbacks of `L` along the `a i`
give a line bundle on the stack of bundles, trivial at the trivial bundle. Its values at the two
ends of a twist by `l` at a point of the curve differ by `σ` at that point, the product of these
pullbacks to the powers of `l`. -/
theorem exists_twistClass
    (hP : HasPoincareLaws L (D.pointFunctor.comp (bunLineMap X)) m P) (hm : HasTensorValues m)
    (hm' : IsGroupTensorMap m) (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H))
    (a : Fin r → (schemeDeRham X ⟶ Z)) :
    ∃ E : (QCoh (bunStack X (hopfGroup k H)).deRham : SSet.{u + 1}) _⦋0⦌, IsLineBundle _ E ∧
      (∀ s : point k ⟶ (ClassicalPrestack.base k).deRham, pullbackClass
        (s ≫ ClassicalPrestack.deRhamMap (trivialBundle X (hopfGroup k H))) (sheafClass E) = 1) ∧
      ∀ (Y : ClassicalPrestack k) (l : multiplicativeGroup k ⟶ hopfGroup k H) [IsMonHom l]
        (d : Fin r → ℤ)
        (_ : ∀ i, l ≫ algHomEquivSpec (χ i : AddMonoidAlgebra k ℤ →ₐ[k] H) = power k (d i))
        (g : Y.toBasedCategory ⥤ᵇ (heckeStack X (hopfGroup k H) PUnit.{u + 1}).toBasedCategory)
        (_ : ∀ a, _root_.IsReduced (Y.p.obj a) → IsTwist D (lift_id_one_translation l) (g.obj a))
        (n n' : Fin r → ℕ) (_ : ∀ i, d i + n' i = n i) (σ : SheafClasses (schemeDeRham X))
        (_ : σ * ∏ i, pullbackClass (a i) (sheafClass L) ^ n' i =
          ∏ i, pullbackClass (a i) (sheafClass L) ^ n i),
        pullbackClass (ClassicalPrestack.deRhamMap
            (g.comp (heckeModified X (hopfGroup k H) PUnit.{u + 1}))) (sheafClass E) =
          pullbackClass (ClassicalPrestack.deRhamMap
              (g.comp (heckeSource X (hopfGroup k H) PUnit.{u + 1}))) (sheafClass E) *
            pullbackClass (ClassicalPrestack.deRhamMap
              (g.comp (heckePoint X (hopfGroup k H)))) σ := by
  obtain ⟨K, hK⟩ := exists_sheafClass_eq (torusClass X a χ (sheafClass P))
  let τ : point k ⟶ localSystems X (schemeDeRham X) := pointOfSystem (𝟙 (schemeDeRham X))
  let q : (bunStack X (hopfGroup k H)).deRham ⟶
      prod (localSystems X (schemeDeRham X)) (bunStack X (hopfGroup k H)).deRham :=
    prod.lift (toPoint _ ≫ τ) (𝟙 _)
  have hE : sheafClass ((underlyingPullback q).app _ K) =
      pullbackClass q (torusClass X a χ (sheafClass P)) := by
    rw [← pullbackClass_sheafClass, hK]
  have hpt : ∀ {S : Prestack k} (f g : S ⟶ point k), f = g := fun f g => by
    ext1
    ext1
    exact (Category.comp_id _).symm.trans <| (Prestack.Hom.points_proj f).trans <|
      (Prestack.Hom.points_proj g).symm.trans (Category.comp_id _)
  have hq : ∀ {S : Prestack k} (F : S ⟶ (bunStack X (hopfGroup k H)).deRham),
      F ≫ q = prod.lift (toPoint _ ≫ τ) F := fun F => by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← Category.assoc, hpt (F ≫ _)]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, Category.comp_id]
  refine ⟨(underlyingPullback q).app _ K, (isLineBundle_of_pairClass _ _ hP.1 hK).pullback q,
    fun s => ?_, ?_⟩
  · have h := congrArg (pullbackClass τ) (pullbackClass_torusClass_trivialBundle X hm hP a χ s)
    rw [map_one, pullbackClass_pullbackClass] at h
    rw [hE, pullbackClass_pullbackClass, hq, ← h]
    refine congrArg (fun t => pullbackClass t _) (prod.hom_ext ?_ ?_)
    · rw [prod.lift_fst, Category.assoc, prod.lift_fst, Category.comp_id, hpt (toPoint _) (𝟙 _),
        Category.id_comp]
    · rw [prod.lift_snd, Category.assoc, prod.lift_snd, ← Category.assoc, hpt (τ ≫ _) (𝟙 _),
        Category.id_comp]
  · intro Y l _ d hl g hg n n' hn σ hσ
    let v : Y.deRham ⟶ prod (localSystems X (schemeDeRham X)) Y.deRham :=
      prod.lift (toPoint _ ≫ τ) (𝟙 _)
    have h := congrArg (pullbackClass v) (pullbackClass_torusClass_hecke hP hm' a χ hl hg hn hσ)
    have h₁ : ∀ F : Y.deRham ⟶ (bunStack X (hopfGroup k H)).deRham,
        v ≫ prod.map (𝟙 _) F = F ≫ q := fun F => by
      rw [hq]
      refine prod.hom_ext ?_ ?_
      · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst, prod.lift_fst]
      · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, Category.id_comp,
          prod.lift_snd]
    have h₂ : ∀ x : Y.deRham ⟶ schemeDeRham X,
        v ≫ prod.map (𝟙 _) x ≫ universalMap X (schemeDeRham X) = x := fun x => by
      have e : v ≫ prod.map (𝟙 _) x = x ≫ prod.lift (toPoint _ ≫ τ) (𝟙 _) := by
        refine prod.hom_ext ?_ ?_
        · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst, Category.assoc,
            prod.lift_fst, ← Category.assoc, hpt (x ≫ _)]
        · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, Category.assoc,
            prod.lift_snd, Category.id_comp, Category.comp_id]
      rw [← Category.assoc, e, Category.assoc]
      exact (congrArg (x ≫ ·) (lift_pointOfSystem_eval _)).trans (Category.comp_id x)
    rw [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
      pullbackClass_pullbackClass, h₁, h₁] at h
    rw [hE, pullbackClass_pullbackClass, pullbackClass_pullbackClass]
    exact h.trans (congrArg (fun x => _ * pullbackClass x σ) (h₂ _))

end SatakeTheory.Tori

end
