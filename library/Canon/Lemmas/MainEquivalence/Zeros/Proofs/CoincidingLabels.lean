import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.CoincidingPoints
import Canon.Lemmas.MainEquivalence.DegreeParts.TrivialActions
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.FunctionsNearTuples

/-!
# Permutations of coinciding points

Let the functions of an affine family near finite subsets of a curve have degrees.  The functions of
degree `m + 1` are a symmetric sheaf near tuples of `m + 1` points.  Where some points of the tuple
coincide, the permutations that exchange only these act trivially on it.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.FunctionDegrees.map_move_stratum`
* `MainEquivalence.FunctionDegrees.map_nearPoint_move`
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {W' V T : Prestack k} {G H : Type u}
  [CommRing G] [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) {f : W' ⟶ prod V T} {c : (SheafClasses T)ˣ}
  {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}
  (d : FunctionDegrees c β) (hT : IsDerivedStack T.obj) (hT' : IsPerfectArtinStack T)
  (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f))
  (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T)) (m : ℕ)
  {κ : Type u} {q : ULift.{u} (Fin (m + 1)) → κ}

include hη hG hW hη' hH hV hT hT' hf ha hc

/-- Permutations of coinciding points act trivially on the functions of a degree near tuples. -/
theorem FunctionDegrees.map_move_stratum [Finite κ] (hq : Function.Surjective q)
    {σ : Equiv.Perm (ULift.{u} (Fin (m + 1)))} (hσ : ∀ i, q (σ i) = q i) :
    ∃ h, (sheafPullback (distinctSpreadInclusion X (prod V T) κ ≫
      spreadDiagonal X (prod V T) q)).map ((d.sheaf m).move σ).hom = eqToHom h := by
  have := Fintype.ofFinite κ
  obtain ⟨_, _, _⟩ := isLeftAdjoint_full_faithful_of_hasWeightsAlong
    (hasWeightsAlong_distinctSpreadMap X hη'.2.1 hT hc κ) (l₀ := fun _ => 0) (by simp [spreadClass])
  obtain ⟨ℓ, hℓ⟩ := exists_units_spreadClass X fun _ : ULift.{u} (Fin (m + 1)) =>
    Units.map (pullbackClass (prod.snd V T)) c
  simp only [Units.coe_map] at hℓ
  have hd := d.isDegreePart m
  rw [← hℓ] at hd
  have e (B : Prestack k) : (distinctSpreadInclusion X B κ ≫ spreadDiagonal X B q) ≫
      spreadDiagonal X B σ = distinctSpreadInclusion X B κ ≫ spreadDiagonal X B q := by
    rw [Category.assoc, ← spreadDiagonal_comp, show q ∘ σ = q from funext hσ]
  have h := IsDegreePart.eq_id (ℓ := Units.map (pullbackClass _) ℓ)
    (hd.stratum hη hG hW hη' hH hV (isAffineMorphism_spreadMap X hf ha _) hT hT' hq
      (unit_mem_dualisableClasses ℓ))
    (map_comp_pullFunctions_of_fixed (stratum_spreadMap X f q) (spreadDiagonal_spreadMap X f σ)
      (d.move_function m σ) (e _) (e _))
  exact ⟨_, ((comp_eqToHom_iff _ _ _).1 h).trans (Category.id_comp _)⟩

/-- **Permutations of coinciding points act trivially** on the functions of a degree near tuples, at
a point of `T`. -/
theorem FunctionDegrees.map_nearPoint_move (π : point k ⟶ T)
    {σ : Equiv.Perm (ULift.{u} (Fin (m + 1)))} (hσ : ∀ i, q (σ i) = q i) :
    ∃ h, (colourPullback (distinctSpreadInclusion X V κ ≫ spreadDiagonal X V q)).map
      ((d.nearPoint π m).move σ).hom = eqToHom h := by
  let i := prod.lift (𝟙 V) (toPoint V ≫ π)
  let q' := Set.rangeFactorization q
  let g := distinctSpreadForget X V (Subtype.val_injective (p := (· ∈ Set.range q)))
  have e₁ : distinctSpreadInclusion X V κ ≫ spreadDiagonal X V q =
      g ≫ distinctSpreadInclusion X V _ ≫ spreadDiagonal X V q' := by
    rw [← Category.assoc, distinctSpreadForget_inclusion, Category.assoc, ← spreadDiagonal_comp]
    rfl
  have e : (distinctSpreadInclusion X V κ ≫ spreadDiagonal X V q) ≫ spreadMap X i _ =
      (g ≫ distinctSpreadMap X i _) ≫ distinctSpreadInclusion X (prod V T) _ ≫
        spreadDiagonal X (prod V T) q' := by
    rw [e₁, Category.assoc, stratum_spreadMap, Category.assoc]
  refine (d.sheaf m).exists_map_move_eq
    (fun σ => sheafPullback_comp_colourPullback (spreadDiagonal_spreadMap X i σ)) rfl
    (exists_map_eq_eqToHom_of_comp (G := toSheafColours _ ⋙ colourPullback
      (g ≫ distinctSpreadMap X i _)) ?_ (d.map_move_stratum hη hG hW hη' hH hV hT hT' hf ha hc m
        Set.rangeFactorization_surjective fun i => Subtype.ext (hσ i)))
  refine Eq.symm ?_
  rw [Functor.assoc, colourPullback_of_comp e, colourPullback_comp rfl, ← Functor.assoc,
    ← sheafPullback_comp_toSheafColours]
  rfl

end MainEquivalence

end
