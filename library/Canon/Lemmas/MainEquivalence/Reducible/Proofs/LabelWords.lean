import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.ExchangedFactors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Colours

/-!
# Words of labels

Let `x` be a point of a proper curve.  Labels at `x` are the objects of a monoidal category, and
some of them may move over the curve.  A *word* is the integral over the tuples `y` of points of the
curve of the product of the value of the universal local system at `x` in one label, its values at
the points of `y` in moving labels, and a crystal in `y`.

Two neighbouring labels may change places, a label at `x` may move, and two labels may come
together.  Two functors agree on words if they do so with these maps.

## Main definitions

* `SatakeTheory.MainEquivalence.integrate`: integrals over tuples of points.
* `SatakeTheory.MainEquivalence.labelWords`: words of labels.
* `SatakeTheory.MainEquivalence.exchangeValues`: two neighbouring labels change places.
* `SatakeTheory.MainEquivalence.moveValues`: a label moves.
* `SatakeTheory.MainEquivalence.joinValues`: two labels come together.
* `SatakeTheory.MainEquivalence.AgreeOnWords`: functors that agree on words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  Functor.OplaxMonoidal

open SatakeTheory.Tori (entryPoint universalMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section Integrals

variable [IsProper X.hom] {T : Prestack k} {ι κ : Type u} [Fintype ι] [Fintype κ]

instance isRightAdjoint_prodFst_tuplesDeRham :
    (colourPullback (prod.fst T (tuplesDeRham X ι))).IsRightAdjoint :=
  have := quasicategory_dgAlgebra k
  isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
    (Tori.isUniversallyLeftAdjointable_prodFst_tuplesDeRham X ι)

variable (X T ι) in
/-- **Integrals** over the tuples of points. -/
def integrate : sheafColours (prod T (tuplesDeRham X ι)) ⥤ sheafColours T :=
  (colourPullback (prod.fst T (tuplesDeRham X ι))).leftAdjoint

variable (X T ι) in
/-- Integrals are left adjoint to pullback. -/
def integrateAdjunction : integrate X T ι ⊣ colourPullback (prod.fst T (tuplesDeRham X ι)) :=
  .ofIsRightAdjoint _

/-- Integrals with a map between the tuples of points. -/
def integralMap (f : tuplesDeRham X κ ⟶ tuplesDeRham X ι)
    {A : sheafColours (prod T (tuplesDeRham X κ))} {A' : sheafColours (prod T (tuplesDeRham X ι))}
    (φ : A ⟶ (colourPullback (prod.map (𝟙 T) f)).obj A') :
    (integrate X T κ).obj A ⟶ (integrate X T ι).obj A' :=
  ((integrateAdjunction X T κ).homEquiv _ _).symm (φ ≫
    (colourPullback (prod.map (𝟙 T) f)).map ((integrateAdjunction X T ι).unit.app A') ≫
      eqToHom (colourPullback_obj_of_comp ((prod.map_fst _ _).trans (Category.comp_id _)) _).symm)

end Integrals

variable (X) in
/-- The tuples of `n` points. -/
abbrev pointTuples (n : ℕ) : Prestack k := tuplesDeRham X (ULift.{u} (Fin n))

variable (x : point k ⟶ schemeDeRham X) {B : Prestack k} {𝒱 𝒲 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] [Category* 𝒲] (V : 𝒱 ⥤ sheafColours B) (E : 𝒲 ⥤ 𝒱)

variable (X B) in
/-- The value of the universal local system at a point of a tuple. -/
abbrev universalValue {n : ℕ} (j : Fin n) : prod (localSystems X B) (pointTuples X n) ⟶ B :=
  prod.map (𝟙 _) (entryPoint X ⟨j⟩) ≫ universalMap X B

/-- **Values in labels**: the value at `x` in a label, and the values at the points of a tuple in
moving labels. -/
abbrev wordValues (n : ℕ) :
    𝒱 × (Fin n → 𝒲) ⥤ sheafColours (prod (localSystems X B) (pointTuples X n)) :=
  (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).prod
    (Functor.pi (fun j => E ⋙ V ⋙ colourPullback (universalValue X B j)) ⋙ tensorTuples _ n) ⋙
      MonoidalCategory.tensor _

section Maps

variable {x V} {m n : ℕ} {f : pointTuples X m ⟶ pointTuples X n} {j : Fin n}

omit [CharZero k] in
theorem prodMap_universalValue {i : Fin m} (h : f ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨i⟩) :
    prod.map (𝟙 _) f ≫ universalValue X B j = universalValue X B i := by
  rw [← Category.assoc, prod.map_map, Category.id_comp, h]

omit [CharZero k] in
theorem prodMap_universalValue_of_point (h : f ≫ entryPoint X ⟨j⟩ = toPoint _ ≫ x) :
    prod.map (𝟙 _) f ≫ universalValue X B j = prod.fst _ _ ≫ evaluationAt x B := by
  have h' : prod.map (𝟙 (localSystems X B)) (f ≫ entryPoint X ⟨j⟩) =
      prod.fst _ _ ≫ constantPoint _ x := by
    refine prod.hom_ext ?_ ?_
    · rw [prod.map_fst, Category.assoc, prod.lift_fst]
    · rw [prod.map_snd, Category.assoc, prod.lift_snd, h, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ x) (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((Hom.points_proj _).trans (Hom.points_proj _).symm)))
  rw [← Category.assoc, prod.map_map, Category.id_comp, h', Category.assoc]
  congr 1

variable (x V) in
/-- The value at `x` does not depend on the points of a tuple. -/
def fixedValue (f : pointTuples X m ⟶ pointTuples X n) (U : 𝒱) :
    (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).obj U ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj
        ((V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).obj U) :=
  eqToHom (colourPullback_obj_of_comp (by
    rw [← Category.assoc, prod.map_fst, Category.comp_id]) (V.obj U))

variable (x V) in
/-- **Two neighbouring labels change places.** -/
def exchangeValues (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
    (W : Fin (n + 1) → 𝒲) : (wordValues x V E (n + 1)).obj (U, W) ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) s)).obj
        ((wordValues x V E (n + 1)).obj (U, W ∘ exchangeIndex i)) :=
  (fixedValue x V s U ⊗ₘ exchangeFactors i _ ≫ tupleMap (colourPullback _) fun j => eqToHom
    (colourPullback_obj_of_comp (prodMap_universalValue (hs j)) _)) ≫ μ (colourPullback _) _ _

variable (V) in
/-- **A label at `x` moves.** -/
def moveValues [V.Monoidal] {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
    (W : Fin n → 𝒲) : (wordValues x V E n).obj (U ⊗ E.obj W₀, W) ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj
        ((wordValues x V E (n + 1)).obj (U, Fin.cons W₀ W)) :=
  δ (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)) U (E.obj W₀) ▷ _ ≫ (α_ _ _ _).hom ≫
    (fixedValue x V f U ⊗ₘ (eqToHom
      (colourPullback_obj_of_comp (prodMap_universalValue_of_point h₀) _) ⊗ₘ
        tupleMap (colourPullback _) fun j => eqToHom
          (colourPullback_obj_of_comp (prodMap_universalValue (hf j)) _)) ≫
            μ (colourPullback _) _ _) ≫ μ (colourPullback _) _ _

variable (x V) in
/-- **Two labels come together**: a value in a product splits over the diagonal. -/
def joinValues [V.Monoidal] [MonoidalCategory 𝒲] [E.Monoidal]
    {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
    (W : Fin (n + 1) → 𝒲) :
    (wordValues x V E (n + 1)).obj (U, Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj
        ((wordValues x V E (n + 2)).obj (U, Fin.cons W₀ W)) :=
  (fixedValue x V f U ⊗ₘ δ (E ⋙ V ⋙ colourPullback (universalValue X B 0)) W₀ (W 0) ▷ _ ≫
    (α_ _ _ _).hom ≫ (eqToHom (colourPullback_obj_of_comp (prodMap_universalValue h₀) _) ⊗ₘ
      tupleMap (colourPullback _) fun j => eqToHom
        (colourPullback_obj_of_comp (prodMap_universalValue (hf j)) (V.obj (E.obj (W j))))) ≫
          μ (colourPullback _) _ _) ≫ μ (colourPullback _) _ _

end Maps

variable [IsProper X.hom]

/-- **Words**: integrals over the tuples of points of values in labels and crystals. -/
abbrev labelWords (n : ℕ) :
    (𝒱 × (Fin n → 𝒲)) × sheafColours (pointTuples X n) ⥤ sheafColours (localSystems X B) :=
  (wordValues x V E n).prod (colourPullback (prod.snd _ _)) ⋙ MonoidalCategory.tensor _ ⋙
    integrate X (localSystems X B) (ULift.{u} (Fin n))

variable {x V E} in
/-- Words with a map between the tuples of points and a map of the values. -/
def wordMap {m n : ℕ} {f : pointTuples X m ⟶ pointTuples X n} {L : 𝒱 × (Fin m → 𝒲)}
    {L' : 𝒱 × (Fin n → 𝒲)} (φ : (wordValues x V E m).obj L ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V E n).obj L'))
    (P : sheafColours (pointTuples X n)) :
    (labelWords x V E m).obj (L, (colourPullback f).obj P) ⟶ (labelWords x V E n).obj (L', P) :=
  integralMap f ((φ ⊗ₘ eqToHom (colourPullback_obj_eq (prod.map_snd _ _).symm P)) ≫
    μ (colourPullback _) _ _)

/-- Two functors **agree on words**, with neighbouring labels that change places, labels that move
and labels that come together. -/
def AgreeOnWords [V.Monoidal] [MonoidalCategory 𝒲] [E.Monoidal] {𝒰 : Type*} [Category* 𝒰]
    (F F' : sheafColours (localSystems X B) ⥤ 𝒰) : Prop :=
  ∃ Φ : ∀ n, labelWords x V E n ⋙ F ≅ labelWords x V E n ⋙ F',
    (∀ (n : ℕ) (i : Fin n) (s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1))
      (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
      (W : Fin (n + 1) → 𝒲) (P : sheafColours (pointTuples X (n + 1))),
      F.map (wordMap (exchangeValues x V E i hs U W) P) ≫ (Φ (n + 1)).hom.app (_, P) =
        (Φ (n + 1)).hom.app (_, (colourPullback s).obj P) ≫
          F'.map (wordMap (exchangeValues x V E i hs U W) P)) ∧
    (∀ (n : ℕ) (f : pointTuples X n ⟶ pointTuples X (n + 1))
      (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
      (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
      (W : Fin n → 𝒲) (P : sheafColours (pointTuples X (n + 1))),
      F.map (wordMap (moveValues V E h₀ hf U W₀ W) P) ≫ (Φ (n + 1)).hom.app (_, P) =
        (Φ n).hom.app (_, (colourPullback f).obj P) ≫
          F'.map (wordMap (moveValues V E h₀ hf U W₀ W) P)) ∧
    ∀ (n : ℕ) (f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2))
      (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
      (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
      (W : Fin (n + 1) → 𝒲) (P : sheafColours (pointTuples X (n + 2))),
      F.map (wordMap (joinValues x V E h₀ hf U W₀ W) P) ≫ (Φ (n + 2)).hom.app (_, P) =
        (Φ (n + 1)).hom.app (_, (colourPullback f).obj P) ≫
          F'.map (wordMap (joinValues x V E h₀ hf U W₀ W) P)

end SatakeTheory.MainEquivalence

end
