import Canon.Lemmas.MainEquivalence.DegreeParts.LabelFibres
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DistinctParts
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DistinctVanishing
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.FaithfulSpreads
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.MarkedFunctions
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.PartSums
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.PartsTimes

/-!
# The degrees of the functions near finite subsets

Let `W' ⟶ V × T` be an affine family over a product with a stack `T` with weights, the powers of an
invertible class `c`, for example `T = B 𝔾ₘ`.  The functions of degree `m` near tuples of `m` points
form a symmetric sheaf.  It has an invariant arrow to the functions near finite subsets `S` with
marks in `S`.  Near distinct points this arrow is the part of the functions whose weights are the
numbers of marks at the points.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main definitions

* `MainEquivalence.distinctPower`: powers of a class at distinct points.
* `MainEquivalence.IsDegreeArrow`: arrows to the functions near finite subsets of a degree.
* `MainEquivalence.evaluatedSheaf`, `MainEquivalence.evaluatedArrow`: values at local systems.

## Main results

* `MainEquivalence.exists_symmetricSpreadSheaf`: the functions of a degree near tuples of points.
* `MainEquivalence.exists_isDegreeArrow`: their arrow to the functions near finite subsets.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry FurtherNotions

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

/-- The class of a family of invertible classes is invertible. -/
theorem exists_units_spreadClass {B : Prestack k} {ι : Type u} [Fintype ι]
    (v : ι → (SheafClasses B)ˣ) : ∃ l : (SheafClasses (spreadPrestack X B ι))ˣ,
      l = spreadClass X fun i => (v i : SheafClasses B) :=
  ⟨∏ i, Units.map (pullbackClass (entryValue X B i)) (v i), by rw [Units.coe_prod]; rfl⟩

section Classes

variable (V : Prestack k) {T : Prestack k} (c : (SheafClasses T)ˣ)

/-- The class near distinct points with given powers of a class at the points. -/
def distinctPower {κ : Type u} [Fintype κ] (l : κ → ℤ) :
    SheafClasses (distinctSpread X (prod V T) κ) :=
  pullbackClass (distinctSpreadInclusion X (prod V T) κ) (spreadClass X fun i =>
    pullbackClass (prod.snd V T) ((c ^ l i : (SheafClasses T)ˣ) : SheafClasses T))

/-- The powers of the class at the points are the numbers of labels there. -/
theorem pullbackClass_const {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq κ] (v : ι → κ) :
    pullbackClass (distinctSpreadInclusion X (prod V T) κ ≫ spreadDiagonal X (prod V T) v)
      (spreadClass X fun _ => pullbackClass (prod.snd V T) (c : SheafClasses T)) =
        distinctPower X V c fun j => (Finset.card {i | v i = j} : ℤ) := by
  rw [← pullbackClass_pullbackClass, pullbackClass_spreadDiagonal_spreadClass, distinctPower]
  simp

end Classes

variable {X} {W' V T : Prestack k} {f : W' ⟶ prod V T} (c : (SheafClasses T)ˣ)
  {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  (β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')) {ι : Type u}

/-- An arrow from a symmetric sheaf to the functions near finite subsets is **of degree `ι`** when
it restricts near distinct points to the parts of the functions of the degrees that maps from `ι`
have. -/
structure IsDegreeArrow [Fintype ι] (s : SymmetricSheaf (localSystems X (prod V T)) X ι)
    (x : s.marked.obj ⟶ (sheafPullback (prod.map (𝟙 _) (markedRan.subset X ι))).obj
      ((sheafPullback (ranEvaluation X (prod V T))).obj b)) : Prop where
  isInvariant : s.onMarkedArrows.IsInvariant x
  exists_isDegreePart {κ : Type u} [Fintype κ] [Nonempty κ] [DecidableEq κ] (v : ι → κ)
    {e : prod (localSystems X (prod V T)) (distinctTuples X κ) ⟶ distinctSpread X (prod V T) κ}
    (he : e ≫ distinctChosen X (prod V T) v = prod.map (𝟙 _) (distinctMarked X κ v) ≫
      familyEvaluation X (prod V T) (.markedSubsets X ι)) :
    ∃ (z : _) (y : z ⟶ (sheafPullback (distinctSpreadInclusion X (prod V T) κ ≫
        spreadRange X (prod V T) κ)).obj b) (h : _) (h' : _),
      pullArrow (prod.map (𝟙 _) (distinctMarked X κ v))
        (prodMap_of_comp _ (distinctMarked_subset v)) x =
          eqToHom h ≫ (sheafPullback e).map y ≫ eqToHom h' ∧
      IsDegreePart (distinctSpreadMap X f κ) (distinctSpreadMap X (prod.fst V T) κ)
        (distinctPower X V c fun j => (Finset.card {i | v i = j} : ℤ))
          ((sheafPullback (distinctSpreadMap X f κ)).map y ≫
            pullFunctions (distinctSpread_ranSpreadMap X κ f) β)

section Evaluated

variable {W : Prestack k} [Finite ι] [Nonempty ι]

/-- The values at local systems of a symmetric sheaf near tuples of points. -/
def evaluatedSheaf (M : SymmetricSpreadSheaf X W ι) : SymmetricSheaf (localSystems X W) X ι :=
  symmetricValues X (spreadDiagonal_mul X W) M (map_tuplesDiagonal_restrictToTuple X W ·)

/-- The values at local systems of an arrow near finite subsets with marks. -/
def evaluatedArrow {b : qcohHo.obj (op (ranSpread X W))} {M : SymmetricSpreadSheaf X W ι}
    (ω : (sheafPullback (restrictToMarks X W ι)).obj M.obj ⟶
      (sheafPullback (spreadOver.toRan X W
        (familyMap X (SubsetFamily.markedSubsets X ι).subset))).obj b) :
    (evaluatedSheaf M).marked.obj ⟶ (sheafPullback (prod.map (𝟙 _) (markedRan.subset X ι))).obj
      ((sheafPullback (ranEvaluation X W)).obj b) :=
  changePull (familyEvaluation_restrictToMarks X W ι) (familyEvaluation_marked_toRan X W) ω

end Evaluated

section Existence

variable [IsAlgClosed k] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {G H : Type u}
  [CommRing G] [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) (ha : IsAffineMorphism (Hom.points f))
  (hW' : IsDerivedStack W'.obj) (hT : IsDerivedStack T.obj) (hT' : IsPerfectArtinStack T)
  (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T))
  (hF : ∀ Z : Prestack k, Nonempty
    (sheafPullback (prod.map (𝟙 Z) (f ≫ prod.fst V T))).FullyFaithful)
  (hι : IsAffineMorphism (Hom.points (spreadMap X f ι)))
  (hp : HasPerfectFibres (ranSpreadMap X f))
  (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback (ranSpreadMap X f)).map x ≫ β)

include hη hG hW hη' hH hV hT hc hι in
variable (ι) in
/-- **The parts of the functions near tuples of points** are symmetric. -/
theorem exists_symmetricSpreadSheaf [Fintype ι] [Nonempty ι] :
    ∃ (M : SymmetricSpreadSheaf X (prod V T) ι) (w : (sheafPullback (spreadMap X f ι)).obj M.obj ⟶
        Tori.unitSheaf (spreadPrestack X W' ι)),
      (∀ σ : Equiv.Perm ι, (sheafPullback (spreadMap X f ι)).map (M.move σ).hom ≫
        pullFunctions (spreadDiagonal_spreadMap X f σ) w = w) ∧
      IsDegreePart (spreadMap X f ι) (spreadMap X (prod.fst V T) ι)
        (spreadClass X fun _ => pullbackClass (prod.snd V T) (c : SheafClasses T)) w := by
  obtain ⟨_, _⟩ := full_and_faithful_spreadMap (ι := ι) hη hG hW hη' hH hV hT hc (l₀ := 0) (by simp)
  obtain ⟨ℓ, hℓ⟩ :=
    exists_units_spreadClass X fun _ : ι => Units.map (pullbackClass (prod.snd V T)) c
  simp only [Units.coe_map] at hℓ
  obtain ⟨d, w, hw⟩ :=
    exists_isDegreePart_spreadMap hη hG hW hη' hH hV hι (unit_mem_dualisableClasses ℓ)
  have hσ (σ : Equiv.Perm ι) : pullbackClass (spreadDiagonal X (prod V T) σ)
      (ℓ : SheafClasses (spreadPrestack X (prod V T) ι)) = ℓ := by
    rw [hℓ]
    exact pullbackClass_spreadDiagonal_const X _ σ
  exact ⟨symmetricPart X hσ hw, w, map_symmetricPart_move X hσ hw, by rwa [← hℓ]⟩

include hη hG hW hη' hH hV ha hW' hT hT' hF hι hp hβ in
/-- **The arrows of positive degrees** to the functions near finite subsets. -/
theorem exists_isDegreeArrow [Fintype ι] [Nonempty ι] (M : SymmetricSpreadSheaf X (prod V T) ι)
    {w : (sheafPullback (spreadMap X f ι)).obj M.obj ⟶ Tori.unitSheaf (spreadPrestack X W' ι)}
    (hM : ∀ σ : Equiv.Perm ι, (sheafPullback (spreadMap X f ι)).map (M.move σ).hom ≫
      pullFunctions (spreadDiagonal_spreadMap X f σ) w = w)
    (hw : IsDegreePart (spreadMap X f ι) (spreadMap X (prod.fst V T) ι)
      (spreadClass X fun _ => pullbackClass (prod.snd V T) (c : SheafClasses T)) w) :
    ∃ ω : (sheafPullback (restrictToMarks X (prod V T) ι)).obj M.obj ⟶
        (sheafPullback (spreadOver.toRan X (prod V T) _)).obj b,
      (sheafPullback (spreadOverMap X f (.markedSubsets X ι))).map ω ≫
        pullFunctions (spreadOverMap_toRan X f (.markedSubsets X ι)).symm β =
          pullFunctions (restrictToMarks_spreadMap X f) w ∧
      IsDegreeArrow c β (evaluatedSheaf M) (evaluatedArrow ω) := by
  obtain ⟨ℓ, hℓ⟩ :=
    exists_units_spreadClass X fun _ : ι => Units.map (pullbackClass (prod.snd V T)) c
  simp only [Units.coe_map] at hℓ
  obtain ⟨ω, hω, hi⟩ := exists_isInvariant_changePull X (restrictToMarks_spreadMap X f)
    (spreadDiagonal_mul X _) (map_relabelMarked_restrictToMarks X _ ·)
    (map_relabelMarked_restrictToMarks X _ ·) (spreadDiagonal_spreadMap X f ·) M hM
    (map_tuplesDiagonal_restrictToTuple X _ ·) (familyEvaluation_restrictToMarks X _ ι) hp hβ
  refine ⟨ω, hω, hi, fun v e he => ?_⟩
  obtain ⟨y, h, h', H, H'⟩ := exists_pullArrow_distinctMarked X (restrictToMarks_spreadMap X f)
    (spreadDiagonal_mul X _) M (familyEvaluation_restrictToMarks X _ ι) hω v he
    (distinctChosen_restrictToMarks X _ v) (distinctChosen_restrictToMarks X _ v)
    (stratum_spreadMap X f v)
  refine ⟨_, y, h, h', H, ?_⟩
  rw [← hℓ] at hw
  rw [H', ← pullbackClass_const, ← hℓ]
  exact hw.distinct hη hG hW hη' hH hV ha hι hW' hT hT' hF v

end Existence

end MainEquivalence
