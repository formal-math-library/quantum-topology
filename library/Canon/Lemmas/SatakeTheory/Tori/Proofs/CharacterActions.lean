import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ExteriorColours
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterClass
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ConstantTensors
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SatakeGeneration
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ShiftedValues

/-!
# Actions of families of characters

Let the colour of a character act on the transforms of sheaves on local systems with points of the
curve as the product with the character at one of the points.  Then the colour of a family of
characters acts on the transform of the structure sheaf as its restriction to the tuple.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main definitions and results

* `SatakeTheory.Tori.valueAtPoint`: the value of a local system at a point of the tuple.
* `SatakeTheory.Tori.isAction_character`: the action of the colour of a family of characters.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel)

noncomputable section

namespace SatakeTheory.Tori

section Values

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {ι κ : Type u}

/-- The value of a local system with a tuple at a point of the tuple. -/
def valueAtPoint (i : ι) : localSystemsWithTuples X W ι ⟶ W :=
  restrictToTuple X W ι ≫ entryValue X W i

/-- At other labels the value at a point is that at its image. -/
theorem tupleChange_valueAtPoint (φ : ι → κ) (i : ι) :
    tupleChange X W φ ≫ valueAtPoint X W i = valueAtPoint X W (φ i) := by
  rw [valueAtPoint, ← Category.assoc, ← restrictToTuple_spreadDiagonal, Category.assoc,
    spreadDiagonal_entryValue, valueAtPoint]

/-- The maps of local systems with tuples are those of the tuples. -/
theorem tupleChange_eq_map (φ : ι → κ) :
    tupleChange X W φ = prod.map (𝟙 (localSystems X W)) (tuplesDiagonal X φ) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · exact (pullback.lift_fst _ _ _).trans
      ((Category.comp_id _).symm.trans (pullback.lift_fst _ _ _).symm)
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

variable [CharZero k] {Λ : Type*} [AddCommGroup Λ] (ψ : Multiplicative Λ →* (SheafClasses W)ˣ)

/-- The pullback of the class of a family of characters is the product of those of its entries. -/
theorem pullbackClass_characterClass [Fintype ι] {P : Prestack k} (f : P ⟶ spreadPrestack X W ι)
    (l : ι → Λ) : pullbackClass f (characterClass X ψ ι (.ofAdd l)) =
      ∏ i, pullbackClass (f ≫ entryValue X W i) (ψ (.ofAdd (l i))) := by
  rw [characterClass_apply, Units.coe_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => pullbackClass_pullbackClass _ _ _

end Values

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Λ : Type u} [AddCommGroup Λ] (ψ : Multiplicative Λ →* (SheafClasses BG)ˣ)
  (D : ∀ s, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶
    (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}))

/-- The colours of characters act on the transforms of sheaves on local systems with points of the
curve as the products with the characters at one of the points. -/
def ActsAtPoints : Prop :=
  ∀ {s : ℕ} (j : Fin s) (l : Λ)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
    sheafClass O = characterClass X ψ (Labels.{u} 0) (.ofAdd fun _ => l) →
    ∀ {M M' : (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌},
      sheafClass M' = sheafClass M * pullbackClass (valueAtPoint X BG (ULift.up j)) (ψ (.ofAdd l)) →
        IsAction χ hχ (fun _ => j)
          (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _ : Δ[0] ⟶ _)
          (SSet.const M ≫ D s ≫ crystalsToFibre hG s) (SSet.const M' ≫ D s ≫ crystalsToFibre hG s)

variable {ψ D} {hS} {hG} [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L}
  {κ : SheafClasses (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham)}
  (hW : IsPerfectArtinStack (localSystems X BG))
  (hD : ∀ s, IsTupleTransform (ULift.{u} (Fin s)) hq t κ (D s))

include hA hW hD in
/-- **Transport of the transforms along maps of labels** is pullback of sheaves. -/
theorem carries_transform {s r : ℕ}
    (f : HeckeActionOperad.moduleObject.{u + 1} s ⟶ HeckeActionOperad.moduleObject r) :
    Carries (globalAutomorphicFamily.proj χ hχ) f (D s ≫ crystalsToFibre hG s)
      (underlyingPullback (tupleChange X BG fun i : ULift.{u} (Fin s) =>
        (ULift.up (f.label i.down) : ULift.{u} (Fin r))) ≫ D r ≫ crystalsToFibre hG r) := by
  have h := (IsTupleTransform.relabel (n := s) (m := r) f.label hW (hD s) (hD r)).comp_right
    (crystalsToFibre (χ := χ) (hχ := hχ) hG r)
  rw [← tupleChange_eq_map] at h
  have := hA.1
  exact (carries_comp_labelPullback hG hA f (D s)).of_target
    ((congrArg (AreNaturallyEquivalent _) (Category.assoc _ _ _)).mp h)

include hL hA hW hD in
/-- **The colour of a family of characters acts as its restriction to the tuple** on the transform
of the structure sheaf. -/
theorem isAction_character (h₁ : ActsAtPoints (hχ := hχ) hS hG ψ D) {n : ℕ} {l : Labels.{u} n → Λ}
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = characterClass X ψ (Labels.{u} n) (.ofAdd l))
    {M₀ : (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin 0))) : SSet.{u + 1}) _⦋0⦌}
    (hM₀ : sheafClass M₀ = 1)
    {m : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject (n + 1))) : SSet.{u + 1})}
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0)
      (SSet.const M₀ ≫ D 0 ≫ crystalsToFibre hG 0) m) :
    IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) m
      (SSet.const O ≫ underlyingPullback (restrictToTuple X BG (Labels.{u} n)) ≫ D (n + 1) ≫
        crystalsToFibre hG (n + 1)) := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have := hA.1
  have (s : ℕ) : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ) (moduleTuple.{u} s) :
      SSet.{u + 1}) := quasicategory_fibre _ _
  have hSe (e) (he : IsCoCartesianEdge (representationFamily.proj X BG) e) :
      IsCoCartesianEdge (automorphicFamily.proj k H X) (S.app _ e) :=
    (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR _).2 (hS.choose_spec.1 e
      ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
        (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG) _).1 he))
  choose P hP using fun n (l : Fin (n + 1) → Λ) => exists_sheafClass_eq
    (characterClass X ψ (Labels.{u} n) (.ofAdd fun i => l i.down) :
      SheafClasses (spreadPrestack X BG (Labels.{u} n)))
  let c (n : ℕ) (l : Fin (n + 1) → Λ) : Δ[0] ⟶ (fibre (automorphicFamily.proj k H X)
      (nerveEquiv.symm (HeckeActionOperad.heckeObject n).points) : SSet.{u + 1}) :=
    SSet.const (P n l) ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _
  obtain ⟨a, ha⟩ := exists_isAction hG hL hA id (c n fun i => l (ULift.up i)) m
  have h := ha.of_exterior hG hL hA (Λ := Λ) (c := c) ?_
    (Q := fun s => SheafClasses (localSystemsWithTuples X BG (ULift.{u} (Fin s))))
    (fun s j l => pullbackClass (valueAtPoint X BG (ULift.up j)) (ψ (.ofAdd l)))
    (fun f => pullbackClass (tupleChange X BG fun i => ULift.up (f i.down))) ?_ ?_
    (fun s q a => ∃ M, sheafClass M = q ∧
      AreNaturallyEquivalent (SSet.const M ≫ D s ≫ crystalsToFibre hG s) a) ?_ ?_ ?_
    ⟨M₀, hM₀, areNaturallyEquivalent_refl _⟩ n _ hm
  · obtain ⟨M, hM, e⟩ := h
    refine ha.of_areNaturallyEquivalent hA hR.1 ((areNaturallyEquivalent_const_of_class
      ((hP n _).trans hO.symm)).comp_right _) (areNaturallyEquivalent_refl _) (e.symm.trans ?_)
    rw [← Category.assoc (SSet.const O), SSet.const_comp O]
    refine (areNaturallyEquivalent_const_of_class ?_).comp_right _
    rw [hM, map_one, one_mul, ← pullbackClass_sheafClass, hO, pullbackClass_characterClass]
    exact Equiv.ulift.symm.prod_comp fun i : Labels.{u} n =>
      pullbackClass (valueAtPoint X BG i) (ψ (.ofAdd (l i)))
  · intro n l
    have h := exists_exteriorColours (X := X) (W := BG) (K := Δ[0]) (n := n) (r := 0)
      (V := SSet.const (P n (l ∘ leftLabel n 0))) (V' := SSet.const (P 0 (l ∘ rightLabel n 0)))
      (N := SSet.const (P (n + 0 + 1) l)) ?_
    · obtain ⟨d, h₁, h₂, h₃⟩ := h
      exact ⟨d ≫ fibreMap S hS.choose _, h₁.map hS.choose hSe, h₂.map hS.choose hSe,
        h₃.map hS.choose hSe⟩
    · rw [SSet.const_comp, SSet.const_comp]
      refine isTensorOfSheaves_const ?_
      rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass, hP, hP, hP,
        pullbackClass_characterClass, pullbackClass_characterClass, characterClass_apply,
        Units.coe_prod]
      simp only [spreadDiagonal_entryValue]
      have h {r : ℕ} (f : Labels.{u} r → SheafClasses (spreadPrestack X BG (Labels.{u} (n + 1)))) :
          ∏ i, f i = ∏ j, f (ULift.up j) := (Equiv.ulift.symm.prod_comp f).symm
      rw [h, h, h, Fin.prod_univ_castSucc, Fin.prod_univ_one]
      rfl
  · intro s r f j l
    rw [pullbackClass_pullbackClass, tupleChange_valueAtPoint]
  · intro s f q
    rw [pullbackClass_pullbackClass, ← tupleChange_comp]
    exact congrArg (fun φ => pullbackClass (tupleChange X BG φ) q)
      (funext fun i => Fin.elim0 i.down)
  · rintro s q a b ⟨M, hM, h⟩ h'
    exact ⟨M, hM, h.trans h'⟩
  · rintro s r f q a b ⟨M, rfl, h⟩ h'
    refine ⟨_, (pullbackClass_sheafClass _ M).symm, ?_⟩
    have h₂ := (((carries_transform (hG := hG) hA hW hD (relabelModule _ f)).precomp
      (SSet.const M : Δ[0] ⟶ _)).of_source h.symm).unique hA h'
    rwa [← Category.assoc (SSet.const M), SSet.const_comp] at h₂
  · rintro s j l q a b ⟨M, rfl, h⟩ h'
    obtain ⟨M', hM'⟩ := exists_sheafClass_eq
      (sheafClass M * pullbackClass (valueAtPoint X BG (ULift.up j)) (ψ (.ofAdd l)))
    exact ⟨M', hM', ((h₁ j l (hP 0 fun _ => l) hM').of_areNaturallyEquivalent hA hR.1
      (areNaturallyEquivalent_refl _) h (areNaturallyEquivalent_refl _)).unique hG hL hA h'⟩

end SatakeTheory.Tori

end
