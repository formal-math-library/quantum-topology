import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.CollidingFunctions
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SplitFamilyClasses
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection

/-!
# Products of functions of weight one and functions of a degree

Let `W' ⟶ V × T` be an affine family over a product with a stack `T` with weights, the powers of an
invertible class `c`.  The products of `m` functions of weight one near tuples of `m` points are
functions of degree `m`.  If the powers of the functions of weight one split onto the functions of
all weights, then they split onto the functions of degree `m` at distinct points where points of the
tuple coincide.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.essImage_of_toSkeleton`: sheaves of a degree are known from their classes.
* `MainEquivalence.FunctionDegrees.exists_hom_isSplitEpi`: the map from the products of functions.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry InfinityCat
open SSet (hoObj)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k]

section Classes

variable [CharZero k] {Y' Y D : Prestack k} {p : Y ⟶ D} {ℓ : SheafClasses Y} {M : qcohHo.obj (op D)}
  {E : qcohHo.obj (op Y)}

/-- The pullback of a sheaf tensored with a class, by its own class. -/
theorem nonempty_comp_tensorClass_obj_iso (h : toSkeleton ((toSheafColours Y).obj E) =
    pullbackClass p (toSkeleton ((toSheafColours D).obj M)) * ℓ) :
    Nonempty ((sheafPullback p ⋙ tensorClass ℓ).obj M ≅ E) :=
  Tori.nonempty_tensorClass_obj_iso (a := (underlyingPullback p).app _ M.as.as) (x := E.as.as)
    (h.trans (congrArg (· * ℓ) (pullbackClass_sheafClass p M.as.as)))

/-- Sheaves of a degree are known from their classes. -/
theorem essImage_of_toSkeleton {m : SheafClasses D}
    (h : toSkeleton ((toSheafColours Y).obj E) = pullbackClass p m * ℓ) :
    (sheafPullback p ⋙ tensorClass ℓ).essImage E := by
  obtain ⟨N, rfl⟩ := exists_sheafClass_eq m
  exact ⟨hoObj N, nonempty_comp_tensorClass_obj_iso h⟩

/-- The class of a sheaf of a degree. -/
theorem toSkeleton_of_iso (i : (sheafPullback p ⋙ tensorClass ℓ).obj M ≅ E) :
    toSkeleton ((toSheafColours Y).obj E) =
      pullbackClass p (toSkeleton ((toSheafColours D).obj M)) * ℓ := by
  obtain ⟨Z, hZ⟩ := exists_sheafClass_eq
    (pullbackClass p (toSkeleton ((toSheafColours D).obj M)) * ℓ)
  obtain ⟨j⟩ := nonempty_comp_tensorClass_obj_iso (E := hoObj Z) hZ
  rw [← hZ]
  exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(toSheafColours Y).mapIso (i.symm ≪≫ j)⟩

/-- Pullbacks of functions that split onto others do so. -/
theorem FunctionClass.SplitsOnto.pull {Y₀' Y₀ : Prestack k} {f : Y' ⟶ Y} {t' : Y₀' ⟶ Y'}
    {f₀ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y} (sq : t' ≫ f = f₀ ≫ t) {a b : FunctionClass (colourPullback f)}
    (h : a.SplitsOnto b) : (pullFamilyClass sq a).SplitsOnto (pullFamilyClass sq b) :=
  have := (exists_colourPullback_square sq).choose_spec.1
  h.map

end Classes

/-- The class of a family with the same entries that are products. -/
theorem spreadClass_pullback_mul [CharZero k] (X : Over (Spec (CommRingCat.of k)))
    {Y D : Prestack k} (p : Y ⟶ D) (m : SheafClasses D) (ℓ : SheafClasses Y) {ι : Type u}
    [Fintype ι] :
    (spreadClass X fun _ : ι => pullbackClass p m * ℓ) =
      pullbackClass (spreadMap X p ι) (spreadClass X fun _ => m) * spreadClass X fun _ => ℓ := by
  simp only [spreadClass, map_mul, map_prod, Finset.prod_mul_distrib, pullbackClass_pullbackClass,
    spreadMap_entryValue]

variable [CharZero k] {W' V T : Prestack k} {f : W' ⟶ prod V T} [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {G H : Type u} [CommRing G] [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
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
/-- **The product of the functions of weight one** maps to the functions of a degree, and the map
splits at distinct points where points coincide. -/
theorem FunctionDegrees.exists_hom_isSplitEpi (d : FunctionDegrees c β) (m : ℕ)
    {A : ℕ → qcohHo.obj (op (prod V T))}
    (hA : ∀ n, toSkeleton ((toSheafColours _).obj (A n)) ∈ dualisableClasses (prod V T))
    {w : ∀ n, (sheafPullback f).obj (A n) ⟶ Tori.unitSheaf W'}
    (hw : ∀ n, IsDegreePart f (prod.fst V T) (pullbackClass (prod.snd V T)
      ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T)) (w n))
    (hs : ∀ n, (familyClass (w 1) ^ n).SplitsOnto (familyClass (w n))) :
    ∃ (E : qcohHo.obj (op (spreadPrestack X (prod V T) (ULift.{u} (Fin (m + 1))))))
      (μ : E ⟶ (d.sheaf m).obj),
      toSkeleton ((toSheafColours _).obj E) =
        spreadClass X (fun _ => toSkeleton ((toSheafColours _).obj (A 1))) ∧
      ∀ {κ : Type u} [Finite κ] {q : ULift.{u} (Fin (m + 1)) → κ}, Function.Surjective q →
        IsSplitEpi ((sheafPullback (distinctSpreadInclusion X (prod V T) κ ≫
          spreadDiagonal X (prod V T) q)).map μ) := by
  classical
  obtain ⟨E, e, he⟩ := exists_familyClass_eq (∏ i : ULift.{u} (Fin (m + 1)),
    pullFamilyClass (spreadMap_entryValue X f i).symm (familyClass (w 1)))
  have hE : toSkeleton ((toSheafColours _).obj E) = spreadClass X
      fun _ : ULift.{u} (Fin (m + 1)) => toSkeleton ((toSheafColours _).obj (A 1)) := by
    have h := congrArg (FunctionClass.object _) he
    rw [map_prod] at h
    simp only [object_pullFamilyClass] at h
    exact h
  obtain ⟨ℓ, hℓ⟩ := exists_units_spreadClass X fun _ : ULift.{u} (Fin (m + 1)) =>
    Units.map (pullbackClass (prod.snd V T)) c
  simp only [Units.coe_map] at hℓ
  have hE' : (sheafPullback (spreadMap X (prod.fst V T) (ULift.{u} (Fin (m + 1)))) ⋙
      tensorClass (ℓ : SheafClasses _)).essImage E := by
    obtain ⟨M, i, -⟩ := id (hw 1)
    refine essImage_of_toSkeleton
      (m := spreadClass X fun _ => toSkeleton ((toSheafColours V).obj M)) (hE.trans ?_)
    rw [toSkeleton_of_iso i, pow_one, spreadClass_pullback_mul, hℓ]
  have hd := d.isDegreePart m
  rw [← hℓ] at hd
  obtain ⟨_, _⟩ := full_and_faithful_spreadMap (ι := ULift.{u} (Fin (m + 1))) hη hG hW hη' hH hV hT
    hc (l₀ := 0) (by simp)
  obtain ⟨μ, hμ⟩ := (hd.bijective hE').2 e
  refine ⟨E, μ, hE, fun {κ} _ q hq => ?_⟩
  have := Fintype.ofFinite κ
  let s := stratum_spreadMap X f q
  have hs' : (familyClass (pullFunctions s e)).SplitsOnto
      (familyClass (pullFunctions s (d.function m))) := by
    have h := FunctionClass.SplitsOnto.prod (s := Finset.univ) fun (j : κ) _ =>
      (hs (Nat.card {i // q i = j})).pull (distinctSpreadMap_value X f j)
    rw [d.familyClass_stratum hη hG hW hη' hH hV hW' hT hT' hf ha hc m hq (fun j => hA _)
      fun j => hw (Nat.card {i // q i = j})]
    refine Eq.mp (congrArg (fun a => FunctionClass.SplitsOnto a _) ?_) h
    rw [← pullFamilyClass_familyClass, he, map_prod, ← Finset.prod_fiberwise _ q]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hi (i) (hi : i ∈ ({i | q i = j} : Finset _)) :
        pullFamilyClass s (pullFamilyClass (spreadMap_entryValue X f i).symm (familyClass (w 1))) =
          pullFamilyClass (distinctSpreadMap_value X f j) (familyClass (w 1)) := by
      obtain rfl := (Finset.mem_filter.1 hi).2
      exact pullFamilyClass_pullFamilyClass _ s
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (spreadDiagonal_entryValue X _ q i)))
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (spreadDiagonal_entryValue X _ q i))) _ _
    rw [map_pow, Finset.prod_congr rfl hi, Finset.prod_const, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  obtain ⟨x, hx, hx'⟩ := splitsOnto_familyClass_iff.1 hs'
  obtain ⟨_, _, _⟩ := isLeftAdjoint_full_faithful_of_hasWeightsAlong
    (hasWeightsAlong_distinctSpreadMap X hη'.2.1 hT hc κ) (l₀ := fun _ => 0) (by simp [spreadClass])
  have hx₁ : x = (sheafPullback (distinctSpreadInclusion X (prod V T) κ ≫
      spreadDiagonal X (prod V T) q)).map μ := by
    refine ((hd.stratum hη hG hW hη' hH hV (isAffineMorphism_spreadMap X hf ha _) hT hT' hq
      (unit_mem_dualisableClasses ℓ)).bijective (ℓ := Units.map (pullbackClass _) ℓ)
        (essImage_sheafPullback (stratum_spreadMap X (prod.fst V T) q) _ hE')).1 (hx'.trans ?_)
    rw [← hμ]
    exact pullFunctions_comp s μ (d.function m)
  exact hx₁ ▸ hx

end MainEquivalence

end
