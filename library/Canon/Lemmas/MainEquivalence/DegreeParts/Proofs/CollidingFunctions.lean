import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.CoincidingPoints
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.PartProducts

/-!
# The functions of a degree where points coincide

Let `W' ⟶ V × T` be an affine family over a product with a stack `T` with weights, the powers of an
invertible class `c`.  The functions of degree `m` near tuples of `m` points restrict, where some of
the points coincide, to the products of the functions on `W'` at the different points, of the
weights `c ^ n` for the multiplicities `n`.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.FunctionDegrees.familyClass_stratum`: the functions of a degree where points
  coincide.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry InfinityCat

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W' V T : Prestack k} {f : W' ⟶ prod V T} {κ : Type u}
  [Fintype κ] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {G H : Type u} [CommRing G]
  [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) (hW' : IsDerivedStack W'.obj)
  (hT : IsDerivedStack T.obj) (hT' : IsPerfectArtinStack T)
  (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f))
  {c : (SheafClasses T)ˣ}
  (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T))
  {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}

include hη hG hW hη' hH hV hW' hT hT' hf ha hc in
/-- **The functions of a degree where points coincide** are the products of the functions at the
points of the weights that are the multiplicities. -/
theorem FunctionDegrees.familyClass_stratum (d : FunctionDegrees c β) (m : ℕ)
    {q : ULift.{u} (Fin (m + 1)) → κ} (hq : Function.Surjective q)
    {A : κ → qcohHo.obj (op (prod V T))}
    (hA : ∀ j, toSkeleton ((toSheafColours _).obj (A j)) ∈ dualisableClasses (prod V T))
    {w : ∀ j, (sheafPullback f).obj (A j) ⟶ Tori.unitSheaf W'}
    (hw : ∀ j, IsDegreePart f (prod.fst V T) (pullbackClass (prod.snd V T)
      ((c ^ Nat.card {i // q i = j} : (SheafClasses T)ˣ) : SheafClasses T)) (w j)) :
    familyClass (pullFunctions (stratum_spreadMap X f q) (d.function m)) =
      ∏ j, pullFamilyClass (distinctSpreadMap_value X f j) (familyClass (w j)) := by
  classical
  obtain ⟨a, u, hu, hu'⟩ := exists_isDegreePart_prod X ha hW' hη'.2.1 hT hT' hc (l₀ := 0) (by simp)
    (fun j => c ^ Nat.card {i // q i = j}) hA hw
  obtain ⟨ℓ, hℓ⟩ := exists_units_spreadClass X fun _ : ULift.{u} (Fin (m + 1)) =>
    Units.map (pullbackClass (prod.snd V T)) c
  simp only [Units.coe_map] at hℓ
  have h := d.isDegreePart m
  rw [← hℓ] at h
  have h' := h.stratum hη hG hW hη' hH hV (isAffineMorphism_spreadMap X hf ha _) hT hT' hq
    (unit_mem_dualisableClasses ℓ)
  obtain ⟨_, _, _⟩ := isLeftAdjoint_full_faithful_of_hasWeightsAlong
    (hasWeightsAlong_distinctSpreadMap X hη'.2.1 hT hc κ) (l₀ := fun _ => 0)
      (by simp [spreadClass])
  rw [← hu', familyClass_eq_iff]
  have e : pullbackClass (distinctSpreadInclusion X (prod V T) κ)
      (spreadClass X fun j => pullbackClass (prod.snd V T)
        ((c ^ Nat.card {i // q i = j} : (SheafClasses T)ˣ) : SheafClasses T)) =
      pullbackClass (distinctSpreadInclusion X (prod V T) κ ≫ spreadDiagonal X (prod V T) q)
        (ℓ : SheafClasses (spreadPrestack X (prod V T) _)) := by
    rw [← pullbackClass_pullbackClass, hℓ, pullbackClass_spreadDiagonal_spreadClass]
    refine congrArg _ (congrArg (spreadClass X) (funext fun j => ?_))
    rw [Finset.prod_const, Nat.card_eq_fintype_card, Fintype.card_subtype, Units.val_pow_eq_pow_val,
      map_pow]
  rw [e] at hu
  exact h'.exists_iso (ℓ := Units.map (pullbackClass _) ℓ) hu

end MainEquivalence

end
