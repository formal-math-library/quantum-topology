import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterClass
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.TwistMaps

/-!
# Characters of the values of colours of a torus

Twists of the trivial bundle of a torus at a tuple of points of the curve are a map from the tuples
to the stack of bundles.  Along this map the class of the kernel of the torus is the inverse of the
family of characters given by the twist, read off at the tuple.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.exists_pullbackClass_torusClass_eq_inv`: the class of the kernel at a twist.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat LanglandsStatement
  DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry ClassicalLanglands HopfAlgebra
  AlgebraicGeometry.TrivialisedTorsor LanglandsTheory LanglandsTheory.BunPicard
  InfinityCat.SymmetricMonoidalInfinityCategory
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open Limits (pullback.snd)

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CommRing H]
  [HopfAlgebra k H] {Z BG : Prestack k} {r : ℕ} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
  {D : OffDiagonal X (multiplicativeGroup k)}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory} {Λ : Type*}
  [AddCommGroup Λ]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- **Products over the entries of a tuple** of the inverses of the characters of the labels are the
inverse of the family of characters, read off at the tuple. -/
theorem pullbackClass_inv_stackTuples {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ} {J : Type u}
    [Fintype J] [IsIso (stackTuples X J)] {l : J → Λ} {Y : Prestack k}
    {c : SheafClasses (prod (localSystems X BG) Y)} {a : (pointsStack X J).deRham ⟶ Y}
    (h : pullbackClass (prod.map (𝟙 (localSystems X BG)) a) c =
      ∏ j, pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap (tupleEntry X j)) ≫
        universalMap X BG) (ψ (.ofAdd (l j)))⁻¹.val) :
    pullbackClass (prod.map (𝟙 (localSystems X BG)) (inv (stackTuples X J) ≫ a)) c =
      (Units.map (pullbackClass (restrictToTuple X BG J))
        (characterClass X ψ J (.ofAdd l)))⁻¹.val := by
  have hp {S S' S'' : Prestack k} (a : S ⟶ S') (b : S' ⟶ S'') :
      prod.map (𝟙 (localSystems X BG)) a ≫ prod.map (𝟙 _) b = prod.map (𝟙 _) (a ≫ b) :=
    prod.hom_ext (by simp only [Category.assoc, prod.map_fst, Category.comp_id])
      (by rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.map_snd, prod.map_snd,
        Category.assoc])
  have he (j : J) : prod.map (𝟙 (localSystems X BG)) (inv (stackTuples X J)) ≫
      prod.map (𝟙 _) (ClassicalPrestack.deRhamMap (tupleEntry X j)) ≫ universalMap X BG =
        restrictToTuple X BG J ≫ entryValue X BG j :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ universalMap X BG) ((hp _ _).trans
      (congrArg (prod.map _) ((IsIso.inv_comp_eq _).2 (stackTuples_entryPoint X j).symm)))).trans
        (restrictToTuple_entryValue X BG j).symm)
  rw [← hp, ← pullbackClass_pullbackClass, h, map_prod, characterClass_apply, map_prod,
    ← Finset.prod_inv_distrib, Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pullbackClass_pullbackClass, he]
  exact (pullbackClass_pullbackClass _ _ _).symm

/-- **Inverse characters are classes of the kernel** of the torus at twists of the trivial
bundle. -/
theorem exists_pullbackClass_torusClass_eq_inv (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    (hm : HasTensorValues m) (hm' : IsGroupTensorMap m)
    (hP : HasPoincareLaws L (D.pointFunctor.comp (bunLineMap X)) m P) (f : Fin r → (BG ⟶ Z))
    {g : (SheafClasses Z)ˣ} (hg : g.val = sheafClass L)
    {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ} {b : Λ → Fin r → ℤ}
    (hψ : ∀ l, (ψ (.ofAdd l)).val = ∏ i, pullbackClass (f i) (g ^ b l i).val) (J : Type u)
    [Fintype J] (l : J → Λ) :
    ∃ a : tuplesDeRham X J ⟶ (bunStack X (hopfGroup k H)).deRham,
      pullbackClass (prod.map (𝟙 (localSystems X BG)) a)
          (torusClass X f (coordinate e) (sheafClass P)) =
        (Units.map (pullbackClass (restrictToTuple X BG J))
          (characterClass X ψ J (.ofAdd l)))⁻¹.val := by
  have := isIso_stackTuples X J
  obtain ⟨a, ha⟩ := exists_twistMap (Y := pointsStack X J) e hm hm' hP (fun j i => -b (l j) i)
    (tupleEntry X)
  let u : Fin r → (SheafClasses BG)ˣ := fun i => Units.map (pullbackClass (f i)) g
  have hu (j : J) : (ψ (.ofAdd (l j)))⁻¹ * ∏ i, u i ^ (b (l j) i).toNat =
      ∏ i, u i ^ (-b (l j) i).toNat := by
    have : ψ (.ofAdd (l j)) = ∏ i, u i ^ b (l j) i := Units.ext (by
      rw [hψ, Units.coe_prod]
      simp only [u, ← map_zpow]
      rfl)
    rw [this, inv_mul_eq_iff_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 1
    omega
  exact ⟨_, pullbackClass_inv_stackTuples (ha BG f (fun j i => (-b (l j) i).toNat)
    (fun j i => (b (l j) i).toNat) (fun j i => by omega) (fun j => (ψ (.ofAdd (l j)))⁻¹.val)
    (fun j => by
      have := congrArg Units.val (hu j)
      simp only [Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val] at this
      rw [← hg]
      exact this))⟩

end SatakeTheory.Tori

end
