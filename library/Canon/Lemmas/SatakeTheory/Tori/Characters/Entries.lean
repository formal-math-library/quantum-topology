import Canon.Lemmas.DerivedGeometry.IndProper.SubprestackAdjointable
import Canon.Lemmas.LanglandsSpectral.SL.IncidenceCuts
import Canon.Lemmas.StatementNotions.SpectralLocalisation.PushEvaluation

/-!
# Values at the entries of a tuple, and tuples of distinct points

A point of `W_{X^ι}` has a value in `W` at each entry of its tuple.  The tuples whose points are
distinct after every map to a field form an open part of `(X^ι)_dR`.

## Main definitions and results

* `SatakeTheory.Tori.entryValue X W i`: the value at the `i`-th entry, with
  `SatakeTheory.Tori.spreadDiagonal_entryValue` for the diagonals.
* `SatakeTheory.Tori.IsDistinctTuple`, `SatakeTheory.Tori.distinctPoints`,
  `SatakeTheory.Tori.distinctTuples`: the tuples of distinct points.
* `SatakeTheory.Tori.distinctSpread X W ι`: the part of `W_{X^ι}` over them.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {ι κ : Type u}

/-- Following a map by the section of an entry keeps the tuple. -/
theorem comp_entrySection_hom {A : SSet.{u + 1}} (a : A ⟶ (tuplesDeRham X ι).points) (i : ι) :
    (a ≫ entrySection X i) ≫ (incidenceDeRham X ι).hom = a :=
  (Category.assoc _ _ _).trans
    ((congrArg (a ≫ ·) (entrySection_hom X i)).trans (Category.comp_id a))

/-- A point of `W_{X^ι}` with the incidence at an entry of its tuple. -/
abbrev entryPair (i : ι) :
    (spreadPrestack X W ι).points ⟶
      pullback (mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι)).hom
        (incidenceDeRham X ι).hom :=
  pullback.lift (𝟙 _)
    ((mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι)).hom ≫ entrySection X i)
    ((Category.id_comp _).trans (comp_entrySection_hom X _ i).symm)

/-- The value of a point of `W_{X^ι}` at an entry of its tuple. -/
def entryValue (i : ι) : spreadPrestack X W ι ⟶ W :=
  ObjectProperty.homMk (Over.homMk
    (entryPair X W i ≫ (mappingFibration.eval (incidenceDeRham X ι) (targetOverTuples X W ι)).left ≫
      pullback.fst W.proj (tuplesDeRham X ι).proj)
    (((Category.assoc _ _ _).trans (congrArg (entryPair X W i ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) pullback.condition).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (tuplesDeRham X ι).proj) (Over.w (mappingFibration.eval
          (incidenceDeRham X ι) (targetOverTuples X W ι))))))))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (tuplesDeRham X ι).proj)
        ((pullback.lift_snd_assoc _ _ _ _).trans (comp_entrySection_hom X _ i))))))

/-- An entry of `x ∘ φ` with the tuple `x`. -/
def entryOfComposite (φ : ι → κ) (i : ι) :
    tupleFunctor X κ ⟶ elementPairs (incidenceTuple X ι) (tupleDiagonal X φ) where
  app R := ↾fun x => ⟨((entryIncidence X i).app R ((tupleDiagonal X φ).app R x), x), rfl⟩
  naturality R R' f := by
    ext x
    rfl

/-- The incidence at an entry of `x ∘ φ` restricts to that at its image. -/
theorem entrySection_incidenceRestrict (φ : ι → κ) (i : ι)
    (h : (Prestack.Hom.points (tuplesDiagonal X φ) ≫ entrySection X i) ≫
        (incidenceDeRham X ι).hom = 𝟙 _ ≫ Prestack.Hom.points (tuplesDiagonal X φ)) :
    pullback.lift (Prestack.Hom.points (tuplesDiagonal X φ) ≫ entrySection X i) (𝟙 _) h ≫
      (incidenceRestrict X φ).left = entrySection X (φ i) := by
  let r := animatedAlgebras.reducedPiZero k
  have e : pullback.lift (Prestack.Hom.points (tuplesDiagonal X φ) ≫ entrySection X i) (𝟙 _) h =
      (elementsOverMap r (entryOfComposite X φ i)).left ≫
        elementPairsComparison r (incidenceTuple X ι) (tupleDiagonal X φ) := by
    refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans ?_)
      ((pullback.lift_snd _ _ _).trans ?_)
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (elementPairsComparison_fst r _ _))).symm
      exact ((congrArg CommaMorphism.left
        (elementsOverMap_comp r (tupleDiagonal X φ) (entryIncidence X i))).symm.trans
          (congrArg (fun α => (elementsOverMap r α).left) (show tupleDiagonal X φ ≫
            entryIncidence X i = entryOfComposite X φ i ≫
              elementPairs.fst (incidenceTuple X ι) (tupleDiagonal X φ) from rfl))).trans
        (congrArg CommaMorphism.left (elementsOverMap_comp r _ _))
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (elementPairsComparison_snd r _ _))).symm
      refine Eq.trans ?_ (congrArg CommaMorphism.left (elementsOverMap_comp r _ _))
      exact (congrArg CommaMorphism.left (elementsOverMap_id r _)).symm
  rw [e]
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (comparison_incidenceRestrict X φ)).trans ?_)
  exact (congrArg CommaMorphism.left (elementsOverMap_comp r _ _)).symm

/-- **Along a diagonal the value at an entry is the value at its image.** -/
theorem spreadDiagonal_entryValue (φ : ι → κ) (i : ι) :
    spreadDiagonal X W φ ≫ entryValue X W i = entryValue X W (φ i) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  let M := mappingFibration (incidenceDeRham X κ) (targetOverTuples X W κ)
  let Δ' := Prestack.Hom.points (tuplesDiagonal X φ)
  let P := mappingFibration.pushBase (isDiscreteLeftFibration_tuplesDiagonal X φ)
    (incidenceRestrict X φ) (targetRestrict X W φ)
  have hP : P.left ≫ (mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι)).hom =
      M.hom ≫ Δ' := Over.w P
  have h₀ : (Δ' ≫ entrySection X i) ≫ (incidenceDeRham X ι).hom = 𝟙 _ ≫ Δ' :=
    (comp_entrySection_hom X Δ' i).trans (Category.id_comp _).symm
  let b := M.hom ≫ pullback.lift (Δ' ≫ entrySection X i) (𝟙 _) h₀
  have hb : b ≫ (incidenceRestrict X φ).left = M.hom ≫ entrySection X (φ i) :=
    (Category.assoc _ _ _).trans
      (congrArg (M.hom ≫ ·) (entrySection_incidenceRestrict X φ i h₀))
  have hb₁ : b ≫ pullback.fst _ _ = (P.left ≫ (mappingFibration (incidenceDeRham X ι)
      (targetOverTuples X W ι)).hom) ≫ entrySection X i :=
    (Category.assoc _ _ _).trans ((congrArg (M.hom ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ entrySection X i) hP.symm)))
  have key := mappingFibration.pushBase_evalMap (isDiscreteLeftFibration_tuplesDiagonal X φ)
    (incidenceRestrict X φ) (targetRestrict X W φ) (A := M.left) (𝟙 _) b
    ((Category.id_comp _).trans (((Category.assoc _ _ _).trans
      ((congrArg (M.hom ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.comp_id _)))).symm)
    ((congrArg (· ≫ _) (Category.id_comp _)).trans ((comp_entrySection_hom X _ i).symm.trans
      (congrArg (· ≫ _) hb₁.symm)))
    ((Category.id_comp _).trans ((comp_entrySection_hom X M.hom (φ i)).symm.trans
      (congrArg (· ≫ _) hb.symm)))
  refine Eq.trans ?_ (Eq.trans (congrArg (· ≫ pullback.fst W.proj (tuplesDeRham X ι).proj) key) ?_)
  · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · exact (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Category.comp_id _)))).trans ((pullback.lift_fst _ _ _).trans (Category.id_comp _)).symm
    · exact (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (Category.assoc _ _ _).symm))).trans
          ((pullback.lift_snd _ _ _).trans hb₁).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))).trans ?_)
    refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact ((pullback.lift_snd _ _ _).trans hb).trans (pullback.lift_snd _ _ _).symm

/-! ### Tuples of distinct points -/

/-- The element of the vertex given by an element. -/
theorem nerveEquiv_snd_elementsOverVertex {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}}
    (r : S ⟶ nerve B) (F : B ⥤ Type (u + 1)) (s : S _⦋0⦌) (a : F.obj (baseObject r s)) :
    nerveEquiv ((pullback.snd r (nerveMap (CategoryOfElements.π F))).app (op ⦋0⦌)
      (elementsOverVertex r F s a)) = ⟨baseObject r s, a⟩ :=
  (congrArg (fun c : ComposableArrows F.Elements 0 => c.obj 0)
    (snd_elementsOverMk (n := ⦋0⦌) r s a)).trans (liftElements_obj_zero F (r.app _ s) a)

variable {X}

/-- The points of a tuple are distinct after every map to a field. -/
def IsDistinctTuple {R : CommAlgCat.{u} k} (x : (tupleFunctor X ι).obj R) : Prop :=
  ∀ (K : CommAlgCat.{u} k) (φ : R ⟶ K), IsField K →
    Function.Injective ((tupleFunctor X ι).map φ x).down

/-- Distinct points stay distinct along maps of algebras. -/
theorem IsDistinctTuple.map {R R' : CommAlgCat.{u} k} {x : (tupleFunctor X ι).obj R}
    (h : IsDistinctTuple x) (f : R ⟶ R') : IsDistinctTuple ((tupleFunctor X ι).map f x) :=
  fun K φ hK => by
    rw [← Functor.map_comp_apply]
    exact h K (f ≫ φ) hK

variable (X ι) in
/-- The points of `(X^ι)_dR` that are tuples of distinct points. -/
def distinctPoints : Set ((tuplesDeRham X ι).points _⦋0⦌) :=
  {t | IsDistinctTuple (nerveEquiv ((pullback.snd (animatedAlgebras.reducedPiZero k)
    (nerveMap (CategoryOfElements.π (tupleFunctor X ι)))).app (op ⦋0⦌) t)).2}

/-- The vertex of a tuple is a tuple of distinct points exactly when the tuple is. -/
theorem elementsOverVertex_mem_distinctPoints {s : (animatedAlgebras k) _⦋0⦌}
    {x : (tupleFunctor X ι).obj (baseObject (animatedAlgebras.reducedPiZero k) s)} :
    (elementsOverVertex (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι) s x :
        (tuplesDeRham X ι).points _⦋0⦌) ∈ distinctPoints X ι ↔ IsDistinctTuple x := by
  exact Iff.of_eq (congrArg (fun e : (tupleFunctor X ι).Elements => IsDistinctTuple e.2)
    (nerveEquiv_snd_elementsOverVertex (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι) s x))

/-- Tuples of distinct points are closed under targets of edges. -/
theorem distinctPoints_closed (a b : (tuplesDeRham X ι).points _⦋0⦌) (g : SSet.Edge a b)
    (ha : a ∈ distinctPoints X ι) : b ∈ distinctPoints X ι := by
  let m := nerve.homEquiv (g.map (pullback.snd (animatedAlgebras.reducedPiZero k)
    (nerveMap (CategoryOfElements.π (tupleFunctor X ι)))))
  exact (congrArg IsDistinctTuple m.2).mp (IsDistinctTuple.map ha m.1)

variable (X ι) in
/-- The prestack of tuples of distinct points, over reductions. -/
abbrev distinctTuples : Prestack k :=
  Prestack.subprestack (tuplesDeRham X ι) distinctPoints_closed

variable (X ι) in
/-- The inclusion of the tuples of distinct points. -/
abbrev distinctInclusion : distinctTuples X ι ⟶ tuplesDeRham X ι :=
  Prestack.subprestackMap (tuplesDeRham X ι) distinctPoints_closed

variable (X ι)

/-- The part of `W_{X^ι}` over the tuples of distinct points. -/
abbrev distinctSpread : Prestack k :=
  Prestack.subprestack (spreadPrestack X W ι)
    (Prestack.subprestack.preimage_closed distinctPoints_closed (spreadProj X W ι))

/-- The inclusion of the part over the tuples of distinct points. -/
abbrev distinctSpreadInclusion : distinctSpread X W ι ⟶ spreadPrestack X W ι :=
  Prestack.subprestackMap (spreadPrestack X W ι)
    (Prestack.subprestack.preimage_closed distinctPoints_closed (spreadProj X W ι))

/-- The tuple of distinct points of a point of that part. -/
abbrev distinctSpreadProj : distinctSpread X W ι ⟶ distinctTuples X ι :=
  Prestack.subprestack.map distinctPoints_closed (spreadProj X W ι)
    (Prestack.subprestack.preimage_closed distinctPoints_closed (spreadProj X W ι)) fun _ h => h

end SatakeTheory.Tori

end
