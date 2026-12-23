import Canon.Lemmas.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.LoopTransport
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.PairEquivalence
import Canon.TensorCat.TC.ScalarValue
import Canon.TensorCat.TC.StrictUnit

/-!
# Readings of the scalars as loops at the unit

The 3-morphism that a presentation assigns to a scalar is read as a loop at each point of the unit
part, along paths. A reading is a move from the unit to the object under the 3-morphism followed
by two moves that do not involve the point, so the choices do not matter and the value of a field
theory at a closed 3-morphism may be read at any one point.

## Main results

* `TensorCat.TCPresentation.isScalarValue_iff_forall_isCellValue`: every reading gives the value.
* `TensorCat.TCPresentation.isScalarValue_iff_isLoopValue_of_heq`: over the unit cells themselves
  the value is read along the equalities.
-/

namespace TensorCat

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra

universe w

namespace TCPresentation

open IsScalarValue (scalar)

/-- For cells `x`, `f`, `g` that are the unit and its identities at `e`, the arrows from `g`
to itself form the 3-fold looping of `A⟨1⟩` at the image of `e`. -/
theorem IsStrictAtUnit.IsUnitCells.homSpace_eq_iteratedLooping
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} {e : (A.obj (0 : ℕ)).Obj}
    {x : (A.obj (1 : ℕ)).Obj} {f : (oneHom (A.obj (1 : ℕ)) x x).Obj}
    {g : (twoHom (A.obj (1 : ℕ)) f f).Obj} (hp : IsStrictAtUnit.IsUnitCells A e x f g) :
    (twoHom (A.obj (1 : ℕ)) f f).homSpace g g =
      iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) := by
  obtain ⟨hx, hf, hg⟩ := hp
  subst hx hf hg
  rfl

/-! ### Readings as loops at the unit -/

section Reading

open IsScalarValue (IsUnitLoop)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} {e e' : (A.obj (0 : ℕ)).Obj}
  {x : (A.obj (1 : ℕ)).Obj} {f : (oneHom (A.obj (1 : ℕ)) x x).Obj}
  {g : (twoHom (A.obj (1 : ℕ)) f f).Obj}
  (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))

include kA

/-- The unit is a simple object. -/
theorem IsScalarValue.isSimpleAt_unit (hA : IsSymmetricMonoidal A) :
    IsSimpleAt 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) :=
  hA.isSimpleAt_gammaBase (k := 3) kA e rfl

variable (hx : SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk x)
  (hf : SSet.π₀.mk ((A.obj (1 : ℕ)).idHom x) = SSet.π₀.mk f)

include hx hf

omit hf in
/-- The arrows of an object in the component of the unit are simple at the identity. -/
theorem IsScalarValue.isSimpleAt_oneHom (hA : IsSymmetricMonoidal A) :
    IsSimpleAt 2 (oneHom (A.obj (1 : ℕ)) x x) ((A.obj (1 : ℕ)).idHom x) :=
  IsSymmetricMonoidal.isSimpleAt_idHom (k := 2) hA kA e hx

/-- The 2-morphisms of an arrow in the component of the identity of such an object are simple at
its identity. -/
theorem IsScalarValue.isSimpleAt_twoHom (hA : IsSymmetricMonoidal A) :
    IsSimpleAt 1 (twoHom (A.obj (1 : ℕ)) f f) ((oneHom (A.obj (1 : ℕ)) x x).idHom f) := by
  have h := IsSymmetricMonoidal.isSimpleAt_idHom_idHom (k := 1) hA kA e hx
  exact IsSimpleAt.idHom_of_π₀_mk_eq (k := 1) (X := oneHom (A.obj (1 : ℕ)) x x)
    (kanComplex_homSpace_obj (n := 2) (kA (1 : ℕ)) x x) hf h

end Reading

section Moves

open IsScalarValue (IsUnitLoop)

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) (x : (A.obj (1 : ℕ)).Obj)
  (f : (oneHom (A.obj (1 : ℕ)) x x).Obj) (g : (twoHom (A.obj (1 : ℕ)) f f).Obj)

set_option maxHeartbeats 800000 in
-- The loopings of a looping agree with the loopings only after unfolding, which is slow; the facts
-- on moves are proved at once so that this comparison is made once.
/-- A reading at `e` is a move from the image of `e` to `x` followed by a relation `Q` between
loops at `x` and 3-morphisms at `g` which does not depend on `e`. On identities `Q` holds of equal
cells; in the components of the identities every 3-morphism has a loop, which is one up to paths
in the components of the unit of a symmetric monoidal functor. -/
theorem IsScalarValue.exists_moves :
    ∃ Q : (iteratedLooping 3 (A.obj (1 : ℕ)) x).Obj →
        ((twoHom (A.obj (1 : ℕ)) f f).homSpace g g).Obj → Prop,
      (∀ e ℓ y, IsUnitLoop A e y ℓ ↔ ∃ c, IsTransport (n := 0) 3 ℓ c ∧ Q c y) ∧
      (f = (A.obj (1 : ℕ)).idHom x → g = (oneHom (A.obj (1 : ℕ)) x x).idHom f →
        ∀ c y, HEq c y → Q c y) ∧
      ∀ (_ : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
        (_ : SSet.π₀.mk ((A.obj (1 : ℕ)).idHom x) = SSet.π₀.mk f),
        (SSet.π₀.mk ((oneHom (A.obj (1 : ℕ)) x x).idHom f) = SSet.π₀.mk g → ∀ y, ∃ c, Q c y) ∧
        (∀ e, IsSymmetricMonoidal A →
          SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk x →
          ∀ c c' y y', Q c y → Q c' y' → SSet.π₀.mk y = SSet.π₀.mk y' →
            SSet.π₀.mk c = SSet.π₀.mk c') := by
  refine ⟨fun c y => ∃ d : (iteratedLooping 2 (oneHom (A.obj (1 : ℕ)) x x) f).Obj,
    IsTransport (n := 0) 2 (X := oneHom (A.obj (1 : ℕ)) x x) (x := (A.obj (1 : ℕ)).idHom x) c d ∧
      IsTransport (n := 0) 1 (X := twoHom (A.obj (1 : ℕ)) f f)
        (x := (oneHom (A.obj (1 : ℕ)) x x).idHom f) (x' := g) d y, fun e ℓ y => ?_, ?_, ?_⟩
  · exact exists_congr fun c => exists_and_left
  · intro hf hg c y h
    have hl : iteratedLooping 3 (A.obj (1 : ℕ)) x =
        iteratedLooping 2 (oneHom (A.obj (1 : ℕ)) x x) ((A.obj (1 : ℕ)).idHom x) := rfl
    have e₁ : (iteratedLooping 3 (A.obj (1 : ℕ)) x).Obj =
        (iteratedLooping 2 (oneHom (A.obj (1 : ℕ)) x x) f).Obj := by rw [hl, hf]
    have h' : HEq (cast e₁ c) y := (cast_heq e₁ c).trans h
    have t' := isTransport_of_heq (k := 2) (X := oneHom (A.obj (1 : ℕ)) x x) hf.symm
      (ℓ := c) (cast_heq e₁ c).symm
    exact ⟨cast e₁ c, t', isTransport_of_heq (k := 1) (X := twoHom (A.obj (1 : ℕ)) f f) hg.symm h'⟩
  intro kA hf
  have k₁ := kanComplex_homSpace_obj (n := 2) (kA (1 : ℕ)) x x
  have k₂ := kanComplex_homSpace_obj (n := 1) k₁ f f
  refine ⟨fun hg y => ?_, ?_⟩
  · obtain ⟨d, t''⟩ := exists_isTransport_left (k := 1) (X := twoHom (A.obj (1 : ℕ)) f f) k₂ hg y
    obtain ⟨c, t'⟩ := exists_isTransport_left (k := 2) (X := oneHom (A.obj (1 : ℕ)) x x) k₁ hf d
    exact ⟨c, d, t', t''⟩
  · rintro e hA hx c c' y y' ⟨d, t', t''⟩ ⟨d', u', u''⟩ hy
    exact IsSimpleAt.isTransport_left_unique (k := 2) (X := oneHom (A.obj (1 : ℕ)) x x) k₁
      (IsScalarValue.isSimpleAt_oneHom kA hx hA) t' u'
      (IsSimpleAt.isTransport_left_unique (k := 1) (X := twoHom (A.obj (1 : ℕ)) f f) k₂
        (IsScalarValue.isSimpleAt_twoHom kA hx hf hA) t'' u'' hy)

variable {A x f g}
variable {e e' : (A.obj (0 : ℕ)).Obj} {y y' : ((twoHom (A.obj (1 : ℕ)) f f).homSpace g g).Obj}

/-- Over the unit at `e` and its identities an arrow is read as itself. -/
theorem IsScalarValue.isUnitLoop_of_heq (hp : IsStrictAtUnit.IsUnitCells A e x f g)
    {ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj} (h : HEq ℓ y) :
    IsUnitLoop A e y ℓ := by
  obtain ⟨Q, hQ, hrefl, -⟩ := IsScalarValue.exists_moves A x f g
  obtain ⟨hx, hf, hg⟩ := hp
  subst hx
  exact (hQ e ℓ y).2 ⟨ℓ, isTransport_refl (k := 3) ℓ, hrefl hf hg ℓ y h⟩

variable (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))

include kA

/-- Loops carried to each other are readings of the same 3-morphisms. -/
theorem IsScalarValue.IsUnitLoop.of_isTransport
    {ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {ℓ' : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e' (1 : ℕ))).Obj}
    (h : IsUnitLoop A e y ℓ) (t : IsTransport 3 ℓ' ℓ) : IsUnitLoop A e' y ℓ' := by
  obtain ⟨Q, hQ, -⟩ := IsScalarValue.exists_moves A x f g
  obtain ⟨c, u, hc⟩ := (hQ e ℓ y).1 h
  exact (hQ e' ℓ' y).2 ⟨c, IsTransport.trans (k := 3) (kA (1 : ℕ)) t u, hc⟩

/-- A 3-morphism is read as one loop only, up to paths. -/
theorem IsScalarValue.IsUnitLoop.π₀_mk_eq
    (hx : SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk x)
    (hf : SSet.π₀.mk ((A.obj (1 : ℕ)).idHom x) = SSet.π₀.mk f) (hA : IsSymmetricMonoidal A)
    {ℓ ℓ' : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsUnitLoop A e y ℓ) (h' : IsUnitLoop A e y' ℓ') (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' := by
  obtain ⟨Q, hQ, -, hQ'⟩ := IsScalarValue.exists_moves A x f g
  obtain ⟨c, t, hc⟩ := (hQ e ℓ y).1 h
  obtain ⟨c', t', hc'⟩ := (hQ e ℓ' y').1 h'
  exact IsSimpleAt.isTransport_left_unique (k := 3) (kA (1 : ℕ))
    (IsScalarValue.isSimpleAt_unit kA hA) t t' ((hQ' kA hf).2 e hA hx c c' y y' hc hc' hy)

/-- Over cells in the components of the unit and its identities every 3-morphism is read as some
loop. -/
theorem IsScalarValue.exists_isUnitLoop
    (hx : SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk x)
    (hf : SSet.π₀.mk ((A.obj (1 : ℕ)).idHom x) = SSet.π₀.mk f)
    (hg : SSet.π₀.mk ((oneHom (A.obj (1 : ℕ)) x x).idHom f) = SSet.π₀.mk g)
    (y : ((twoHom (A.obj (1 : ℕ)) f f).homSpace g g).Obj) :
    ∃ ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      IsUnitLoop A e y ℓ := by
  obtain ⟨Q, hQ, -, hQ'⟩ := IsScalarValue.exists_moves A x f g
  obtain ⟨c, hc⟩ := (hQ' kA hf).1 hg y
  obtain ⟨ℓ, t⟩ := exists_isTransport_left (k := 3) (kA (1 : ℕ)) hx c
  exact ⟨ℓ, (hQ e ℓ y).2 ⟨c, t, hc⟩⟩

end Moves

/-! ### The readings of the scalars -/

section Loop

open IsScalarValue (IsUnitLoop)

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A)

include P in
/-- The levels of a functor with a presentation are Kan complexes. -/
theorem kanComplex_obj_obj (m : SegalGamma) (M : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((A.obj m).obj M) :=
  (P.monoidal.1.1 m).1.kanComplex_obj 0 M.unop

include P in
/-- The levels of the unit part of a functor with a presentation are weakly contractible. -/
theorem isWeakEquivalence_toUnit_obj_zero_obj (M : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)) :=
  P.monoidal.1.isWeakEquivalence_toUnit_obj_zero M

/-- In a presentation the object of `Vect` lies in the component of the unit at every point. -/
theorem π₀_mk_gammaBase_eq_obj_vect (e : (A.obj (0 : ℕ)).Obj) :
    SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk (P.obj (FinTensorCat.vect k)) := by
  obtain ⟨hA, e₀, h⟩ := P.obj_vect
  have he := congrArg (SSet.mapπ₀ ((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3))))
    (hA.π₀_mk_obj_zero_eq e e₀)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at he
  exact he.trans (HigherFusion.PairEquivalence.π₀_mk_eq_of_isEquivalentObj (P.monoidal.2 _) h)

/-- In a presentation the 1-morphism of the regular bimodule category of `Vect` lies in the
component of the identity. -/
theorem π₀_mk_idHom_eq_one_regular :
    SSet.π₀.mk ((A.obj (1 : ℕ)).idHom (P.obj (FinTensorCat.vect k))) =
      SSet.π₀.mk (P.one (FinBimodCat.regular (FinTensorCat.vect k))) :=
  (HigherFusion.PairEquivalence.π₀_mk_eq_of_isEquivalentObj
    (HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace (P.monoidal.2 _) _ _)
    (P.one_regular (FinTensorCat.vect k))).symm

/-- In a presentation the 2-morphism of the identity functor of `Vect` lies in the component of
the identity. -/
theorem π₀_mk_idHom_eq_two_id :
    SSet.π₀.mk ((oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
        (P.obj (FinTensorCat.vect k))).idHom (P.one (FinBimodCat.regular (FinTensorCat.vect k)))) =
      SSet.π₀.mk (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))) :=
  (HigherFusion.PairEquivalence.π₀_mk_eq_of_isEquivalentObj
    (HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace
      (HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace (P.monoidal.2 _) _ _) _ _)
    (P.two_id (FinBimodCat.regular (FinTensorCat.vect k)))).symm

/-- In a presentation every scalar is read as a loop at every point of the unit part. -/
theorem exists_isUnitLoop_three_scalar (e : (A.obj (0 : ℕ)).Obj) (z : k) :
    ∃ ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ :=
  IsScalarValue.exists_isUnitLoop P.kanComplex_obj_obj (P.π₀_mk_gammaBase_eq_obj_vect e)
    P.π₀_mk_idHom_eq_one_regular P.π₀_mk_idHom_eq_two_id _

/-- In a presentation a scalar is read as one loop at each point only, up to paths. -/
theorem π₀_mk_eq_of_isUnitLoop_three_scalar {e : (A.obj (0 : ℕ)).Obj} {z : k}
    {ℓ ℓ' : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ)
    (h' : IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ') :
    SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' :=
  IsScalarValue.IsUnitLoop.π₀_mk_eq P.kanComplex_obj_obj (P.π₀_mk_gammaBase_eq_obj_vect e)
    P.π₀_mk_idHom_eq_one_regular P.monoidal.1 h h' rfl

end Loop

/-! ### The value as a cell -/

section CellValue

/-- The 3-morphism `p`, carried to the multi-index of three entries `⦋1⦌` put in front of
the empty multi-index. -/
noncomputable abbrev IsScalarValue.cellOf (F : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)
    (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) :
    ((F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌ :=
  ((F.obj (1 : ℕ)).map (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) p

end CellValue

/-! ### Values -/

section Value

open IsScalarValue (IsUnitLoop IsCellValue)

variable {k : Type w} [Field k] [PerfectField k] {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) (Z : (symmMonoidalFun F A).Obj)
  (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)

include P in
/-- Loops at two points of the unit part that are carried to each other are the value at the same
cells. -/
theorem isCellValue_of_isTransport {e e' : (A.obj (0 : ℕ)).Obj}
    {ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {ℓ' : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e' (1 : ℕ))).Obj}
    (t : IsTransport 3 ℓ ℓ') (hv : IsCellValue Z p e ℓ) : IsCellValue Z p e' ℓ' := by
  obtain ⟨ℓ₀, ⟨h, hc⟩, he⟩ := hv
  exact ⟨ℓ', ⟨h, (symmMonoidalFun.isClosedValue_congr (k := 3) Z rfl
    (closedCells.π₀_mk_ofLoop_eq_of_isTransport (k := 3) P.monoidal.1 P.kanComplex_obj_obj
      (IsTransport.congr_left (k := 3) t he.symm))).1 hc⟩, rfl⟩

/-- Neither the point nor the paths are a choice: the value of `Z` at `p` is `z` exactly when,
at every point of the unit part, every loop that is a reading of `z` is the value of `Z` at
`p`. -/
theorem isScalarValue_iff_forall_isCellValue (z : k) :
    P.IsScalarValue Z p z ↔
      ∀ (e : (A.obj (0 : ℕ)).Obj)
        (ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj),
        IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ →
          IsCellValue Z p e ℓ := by
  constructor
  · rintro ⟨e₀, ℓ₀, h₀, hv⟩ e ℓ h
    obtain ⟨ℓ₁, t⟩ := exists_isTransport_left (k := 3) (P.kanComplex_obj_obj (1 : ℕ))
      ((P.π₀_mk_gammaBase_eq_obj_vect e₀).trans (P.π₀_mk_gammaBase_eq_obj_vect e).symm) ℓ
    refine P.isCellValue_of_isTransport Z p (IsTransport.congr_left (k := 3) t ?_) hv
    exact P.π₀_mk_eq_of_isUnitLoop_three_scalar
      (IsScalarValue.IsUnitLoop.of_isTransport P.kanComplex_obj_obj h t) h₀
  · intro H
    obtain ⟨-, e, -⟩ := P.obj_vect
    obtain ⟨ℓ, h⟩ := P.exists_isUnitLoop_three_scalar e z
    exact ⟨e, ℓ, h, H e ℓ h⟩

/-- The strict reading is given back: when the object of `Vect` and its identities are the unit at
`e` and its identities on the nose, the value of `Z` at `p` is `z` exactly when the loop that is
the 3-morphism of `z`, read along these equalities, is the value of `Z` at `p`. -/
theorem isScalarValue_iff_isLoopValue_of_heq {e : (A.obj (0 : ℕ)).Obj}
    (hP : IsStrictAtUnit.IsUnitCells A e (P.obj (FinTensorCat.vect k))
      (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
      (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))) {z : k}
    {ℓ : (iteratedLooping 3 (n := 0) (Functor.obj (D := NUpleSimplicialSpace.{w} (0 + 3)) A (1 : ℕ))
      (gammaBase (n := 0 + 3) A e (1 : ℕ))).Obj}
    (hℓ : HEq ℓ (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z))) :
    P.IsScalarValue Z p z ↔ symmMonoidalFun.IsLoopValue 3 Z (IsScalarValue.cellOf F p) e ℓ := by
  have hu := IsScalarValue.isUnitLoop_of_heq hP hℓ
  refine ⟨fun h => ?_, fun h => ⟨e, ℓ, hu, ℓ, h, rfl⟩⟩
  exact ((P.isScalarValue_iff_forall_isCellValue Z p z).1 h e ℓ hu).elim fun _ hv =>
    (symmMonoidalFun.isLoopValue_congr (k := 3) Z _ hv.2).1 hv.1

end Value

end TCPresentation

end TensorCat
