import Canon.Lemmas.TensorCat.ScalarValue.Basic

/-!
# Further properties of the readings of the scalars

A reading of a 3-morphism as a loop depends only on the path component of the 3-morphism, every
loop is one, and the value of a field theory as a scalar is read at any one point through
`HigherCat.symmMonoidalFun.IsLoopValue`.

## Main results

* `TensorCat.TCPresentation.IsScalarValue.IsUnitLoop.π₀_mk_eq_iff`: loops and 3-morphisms read as
  each other correspond on path components.
* `TensorCat.TCPresentation.isScalarValue_iff_forall_isUnitLoop`: every reading gives the value.
* `TensorCat.TCPresentation.isScalarValue_iff_exists`: some reading at a given point gives it.
-/

namespace TensorCat

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra

universe w

namespace TCPresentation

open IsScalarValue (scalar)

section Reading

open IsScalarValue (IsUnitLoop)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} {e : (A.obj (0 : ℕ)).Obj}
  {x : (A.obj (1 : ℕ)).Obj} {f : (oneHom (A.obj (1 : ℕ)) x x).Obj}
  {g : (twoHom (A.obj (1 : ℕ)) f f).Obj}

/-- A reading depends only on the path component of the 3-morphism. -/
theorem IsScalarValue.IsUnitLoop.congr_right
    {y y' : ((twoHom (A.obj (1 : ℕ)) f f).homSpace g g).Obj}
    {ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsUnitLoop A e y ℓ) (hy : SSet.π₀.mk y = SSet.π₀.mk y') : IsUnitLoop A e y' ℓ :=
  h.elim fun c h => h.elim fun d h => ⟨c, d, h.1, h.2.1,
    IsTransport.congr_right (k := 1) (X := twoHom (A.obj (1 : ℕ)) f f) h.2.2 hy⟩

variable (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
  (hx : SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk x)
  (hf : SSet.π₀.mk ((A.obj (1 : ℕ)).idHom x) = SSet.π₀.mk f)

include kA hx hf

/-- A 3-morphism is read as one loop only and a loop is the reading of one 3-morphism only, up to
paths. -/
theorem IsScalarValue.IsUnitLoop.π₀_mk_eq_iff (hA : IsSymmetricMonoidal A)
    {y y' : ((twoHom (A.obj (1 : ℕ)) f f).homSpace g g).Obj}
    {ℓ ℓ' : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsUnitLoop A e y ℓ) (h' : IsUnitLoop A e y' ℓ') :
    SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' ↔ SSet.π₀.mk y = SSet.π₀.mk y' := by
  refine ⟨?_, IsScalarValue.IsUnitLoop.π₀_mk_eq kA hx hf hA h h'⟩
  obtain ⟨c, d, t, t', t''⟩ := h
  obtain ⟨c', d', u, u', u''⟩ := h'
  intro hℓ
  exact IsSimpleAt.isTransport_right_unique (k := 1) (X := twoHom (A.obj (1 : ℕ)) f f)
    (kanComplex_homSpace_obj (n := 1) (kanComplex_homSpace_obj (n := 2) (kA (1 : ℕ)) x x) f f)
    (IsScalarValue.isSimpleAt_twoHom kA hx hf hA) t'' u''
    (IsSimpleAt.isTransport_right_unique (k := 2) (X := oneHom (A.obj (1 : ℕ)) x x)
      (kanComplex_homSpace_obj (n := 2) (kA (1 : ℕ)) x x)
      (IsScalarValue.isSimpleAt_oneHom kA hx hA) t' u'
      (IsSimpleAt.isTransport_right_unique (k := 3) (kA (1 : ℕ))
        (IsScalarValue.isSimpleAt_unit kA hA) t u hℓ))

variable (hg : SSet.π₀.mk ((oneHom (A.obj (1 : ℕ)) x x).idHom f) = SSet.π₀.mk g)

include hg

/-- Over cells in the components of the unit and its identities every loop is the reading of some
3-morphism. -/
theorem IsScalarValue.exists_of_loop
    (ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    ∃ y : ((twoHom (A.obj (1 : ℕ)) f f).homSpace g g).Obj, IsUnitLoop A e y ℓ :=
by
  have k₁ := kanComplex_homSpace_obj (n := 2) (kA (1 : ℕ)) x x
  have k₂ := kanComplex_homSpace_obj (n := 1) k₁ f f
  obtain ⟨c, t⟩ := exists_isTransport_right (k := 3) (kA (1 : ℕ)) hx ℓ
  obtain ⟨d, t'⟩ := exists_isTransport_right (k := 2) (X := oneHom (A.obj (1 : ℕ)) x x) k₁ hf c
  obtain ⟨y, t''⟩ := exists_isTransport_right (k := 1) (X := twoHom (A.obj (1 : ℕ)) f f) k₂ hg d
  exact ⟨y, c, d, t, t', t''⟩

/-- The identity 3-morphism is read as the iterated identity of the unit. -/
theorem IsScalarValue.isUnitLoop_idHom_base :
    IsUnitLoop A e ((twoHom (A.obj (1 : ℕ)) f f).idHom g)
      (iteratedLooping.base 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) :=
by
  have k₁ := kanComplex_homSpace_obj (n := 2) (kA (1 : ℕ)) x x
  have k₂ := kanComplex_homSpace_obj (n := 1) k₁ f f
  exact ⟨iteratedLooping.base 3 (A.obj (1 : ℕ)) x,
    iteratedLooping.base 2 (oneHom (A.obj (1 : ℕ)) x x) f,
    isTransport_base (k := 3) (kA (1 : ℕ)) hx,
    isTransport_base (k := 2) (X := oneHom (A.obj (1 : ℕ)) x x) k₁ hf,
    isTransport_base (k := 1) (X := twoHom (A.obj (1 : ℕ)) f f) k₂ hg⟩

end Reading

section CellValue

variable {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (Z : (symmMonoidalFun F A).Obj)
  (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
  (e : (A.obj (0 : ℕ)).Obj)

/-- A 3-fold loop at the image of `e` is the value of `Z` at `p` as a cell exactly when it is
the value of `Z` at `p` as a loop. -/
theorem IsScalarValue.isCellValue_iff_isLoopValue
    (ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    IsScalarValue.IsCellValue Z p e ℓ ↔
      symmMonoidalFun.IsLoopValue 3 Z (IsScalarValue.cellOf F p) e ℓ := by
  constructor
  · rintro ⟨ℓ₀, h, he⟩
    exact (symmMonoidalFun.isLoopValue_congr (k := 3) Z (IsScalarValue.cellOf F p)
      he).1 h
  · exact fun h => ⟨ℓ, h, Eq.refl (SSet.π₀.mk ℓ)⟩

end CellValue

section Value

open IsScalarValue (IsUnitLoop)

variable {k : Type w} [Field k] [PerfectField k] {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) (Z : (symmMonoidalFun F A).Obj)
  (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)

/-- Neither the point nor the paths are a choice: the value of `Z` at `p` is `z` exactly when,
at every point of the unit part, every loop that is a reading of `z` is the value of `Z` at
`p`. -/
theorem isScalarValue_iff_forall_isUnitLoop (z : k) :
    P.IsScalarValue Z p z ↔
      ∀ (e : (A.obj (0 : ℕ)).Obj)
        (ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj),
        IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ →
          symmMonoidalFun.IsLoopValue 3 Z (IsScalarValue.cellOf F p) e ℓ := by
  simp only [← IsScalarValue.isCellValue_iff_isLoopValue]
  exact P.isScalarValue_iff_forall_isCellValue Z p z

/-- The value can be read at any one point: the value of `Z` at `p` is `z` exactly when some
loop at the given point is both a reading of `z` and the value of `Z` at `p`. -/
theorem isScalarValue_iff_exists (e : (A.obj (0 : ℕ)).Obj) (z : k) :
    P.IsScalarValue Z p z ↔
      ∃ ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
        IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ ∧
          symmMonoidalFun.IsLoopValue 3 Z (IsScalarValue.cellOf F p) e ℓ := by
  refine ⟨fun h => ?_, fun ⟨ℓ, h, hv⟩ =>
    ⟨e, ℓ, h, (IsScalarValue.isCellValue_iff_isLoopValue Z p e ℓ).2 hv⟩⟩
  obtain ⟨ℓ, hℓ⟩ := P.exists_isUnitLoop_three_scalar e z
  exact ⟨ℓ, hℓ, (P.isScalarValue_iff_forall_isUnitLoop Z p z).1 h e ℓ hℓ⟩

end Value

end TCPresentation

end TensorCat
