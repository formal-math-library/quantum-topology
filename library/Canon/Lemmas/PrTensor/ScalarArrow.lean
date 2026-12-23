/-
The scalar of a field theory at a closed 4-morphism, by endofunctors of vector spaces.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.IdentityTheory
import Canon.Lemmas.HigherCat.ClosedCellArrow
import Canon.PrTensor.FramedFieldTheory.StateSpace
import Canon.PrTensor.Scalar

/-!
# Scalars at closed 4-morphisms and values at closed 3-morphisms

A theory with values in the Morita 4-category of braided tensor categories, or in a sub-4-category,
has an endofunctor of the category of vector spaces as its value at a closed 3-morphism, and a
scalar as its value at a closed 4-morphism.  A closed 4-morphism is an arrow between two closed
3-morphisms of the unit part, whose values are identified with the identity functor.  This file
proves that the theory takes that arrow to multiplication by the scalar.

## Main results

* `PrTensor.BrTensPresentation.exists_iso_forall_isScalarValue_iff`: the comparison.
* `PrTensor.BrTensPresentation.exists_iso_forall_map_evalAtField_of_heq`: the same with vector
  spaces in place of endofunctors.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.ClosedArrow FurtherNotions

noncomputable section

namespace PrTensor.BrTensPresentation

open IsScalarValue

/-- For the inverse of an equivalence, a square into images of the equivalence is one into their
sources. -/
theorem inv_map_comp_eq_iff {C D : Type*} [Category C] [Category D] (L : C ⥤ D) [L.IsEquivalence]
    {c : C} {a b : D} (α : a ≅ L.obj c) (β : b ≅ L.obj c) (f : a ⟶ b) (s : c ⟶ c) :
    L.inv.map f ≫ (L.inv.mapIso β ≪≫ (L.asEquivalence.unitIso.app c).symm).hom =
        (L.inv.mapIso α ≪≫ (L.asEquivalence.unitIso.app c).symm).hom ≫ s ↔
      f ≫ β.hom = α.hom ≫ L.map s := by
  let u : L.inv.obj (L.obj c) ⟶ c := (L.asEquivalence.unitIso.app c).inv
  have h : L.inv.map (L.map s) ≫ u = u ≫ s := L.asEquivalence.unitIso.inv.naturality s
  change L.inv.map f ≫ L.inv.map β.hom ≫ u = (L.inv.map α.hom ≫ u) ≫ s ↔ _
  have : IsIso u := Iso.isIso_inv _
  rw [Category.assoc, ← h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, cancel_mono]
  exact ⟨fun e => L.inv.map_injective e, fun e => congrArg L.inv.map e⟩

/-- An equivalence `L` given by labels, in a space that is equal to `V'`, turns squares of values
into squares of labels. -/
theorem exists_iso_forall_iff_of_labels {U V V' W : NUpleSimplicialSpace.{w} 1} {C : Type*}
    [Category C] (f : U ⟶ W) (L : C ⥤ hoCat W) [L.IsEquivalence] (H : V = V') (ψ : V' ⟶ W)
    {v : V.Obj} {b : V'.Obj}
    (hσ : (⟨V, v⟩ : Σ U : NUpleSimplicialSpace.{w} 1, U.Obj) = ⟨V', b⟩) (c : C)
    (y : (c ⟶ c) → (V.homSpace v v).Obj)
    (hobj : L.obj c = (hoCat.map (eqToHom H ≫ ψ)).obj (hoCat.mk v))
    (hmap : ∀ η : c ⟶ c, L.map η ≍ (hoCat.map (eqToHom H ≫ ψ)).map (hoCat.homMk (y η)))
    {D : Type*} (x : D → hoCat U)
    (j : ∀ d, (hoCat.map f).obj (x d) ≅ (hoCat.map ψ).obj (hoCat.mk b)) :
    ∃ i : ∀ d, (hoCat.map f ⋙ L.inv).obj (x d) ≅ c,
      ∀ {d d' : D} (g : x d ⟶ x d') (η : c ⟶ c), ∃ l : (V'.homSpace b b).Obj, l ≍ y η ∧
        ((hoCat.map f).map g ≫ (j d').hom = (j d).hom ≫ (hoCat.map ψ).map (hoCat.homMk l) ↔
          (hoCat.map f ⋙ L.inv).map g ≫ (i d').hom = (i d).hom ≫ η) := by
  cases hσ
  obtain rfl : H = rfl := rfl
  have hψ : eqToHom (rfl : V = V) ≫ ψ = ψ := Category.id_comp ψ
  rw [hψ] at hobj hmap
  refine ⟨fun d => L.inv.mapIso (j d ≪≫ eqToIso hobj.symm) ≪≫
    (L.asEquivalence.unitIso.app c).symm, fun {d d'} g η => ⟨y η, HEq.rfl, ?_⟩⟩
  refine Iff.trans ?_ (inv_map_comp_eq_iff L _ _ ((hoCat.map f).map g) η).symm
  rw [(conj_eqToHom_iff_heq _ _ hobj hobj).2 (hmap η)]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [← Category.assoc, ← Category.assoc, cancel_mono]

variable {k : Type w} [Field k] {S : SubBrTens k} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4}
  {Q : BrTensPresentation S A} {e : (A.obj (0 : ℕ)).Obj}

/-- The arrow `h` to itself is a four-fold loop. -/
theorem loopOfEq_heq {x : (A.obj (1 : ℕ)).Obj} {f : EndOne A x} {g : EndTwo A f} {h : EndThree A g}
    (hp : IsUnitCellsAt A e x f g h) (y : EndFour A h) : loopOfEq A e x f g h hp y ≍ y :=
  cast_heq _ _

/-- Unit cells at an object are the iterated identity of the unit. -/
theorem sigma_eq_of_isUnitCellsAt {x : (A.obj (1 : ℕ)).Obj} {f : EndOne A x} {g : EndTwo A f}
    {h : EndThree A g} (hp : IsUnitCellsAt A e x f g h) :
    (⟨(((A.obj (1 : ℕ)).homSpace x x).homSpace f f).homSpace g g, h⟩ :
      Σ U : NUpleSimplicialSpace.{w} 1, U.Obj) =
        ⟨iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)),
          iteratedLooping.base 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))⟩ := by
  obtain ⟨hx, hf, hg, hh⟩ := hp
  subst hx hf hg hh
  rfl

/-- The map to the unit part of the source is injective on objects. -/
theorem gammaBase_injective (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4) :
    Function.Injective fun e => gammaBase A e (1 : ℕ) := by
  intro e e' h
  have key : A.map (SegalGamma.unitHom (1 : ℕ)) ≫ A.map (SegalGamma.zeroHom (1 : ℕ)) = 𝟙 _ := by
    rw [← A.map_comp, SegalGamma.unitHom_comp_zeroHom, A.map_id]
  exact (congrArg (fun s => objMap s e) key).symm.trans
    ((congrArg (objMap (A.map (SegalGamma.zeroHom (1 : ℕ)))) h).trans
      (congrArg (fun s => objMap s e') key))

/-- **The value at a closed 4-morphism, by endofunctors of vector spaces.**  Let `g` be an
endofunctor whose cell is the iterated identity of the unit.  A theory takes the closed 3-morphisms
of the unit part to endofunctors identified with `g`.  Its value at a closed 4-morphism, an arrow
between two of these, is the arrow of a transformation of `g` exactly when it takes the arrow to
that transformation. -/
theorem exists_iso_forall_isCellValue_iff (hQ₂ : IsStrictAtUnitTwo Q e) (g : UnitEndofunctor S)
    (hp : IsUnitCellsAt A e (Q.obj (unitObj S)) (Q.one (unitOne S)) (Q.two (unitTwo S))
      (Q.three g)) (Z : (symmMonoidalFun F A).Obj) :
    ∃ i : ∀ x : {x // IsUnitPart (k := 3) F x},
        (valueEndofunctor hQ₂ Z).obj (hoCat.mk x.1) ≅ g,
      ∀ (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
        (h : IsTotal (k := 3) F (loopCell p)) (x y : {x // IsUnitPart (k := 3) F x})
        (hs : edgeSource (ClosedCells.space 3 F) (ClosedCells.cell h.isClosed) =
          (closedCells 3 (n := 1) F).objZero x.1)
        (ht : edgeTarget (ClosedCells.space 3 F) (ClosedCells.cell h.isClosed) =
          (closedCells 3 (n := 1) F).objZero y.1) (η : g ⟶ g),
        IsCellValue Z p (Q.obj (unitObj S)) (Q.one (unitOne S)) (Q.two (unitTwo S)) (Q.three g)
            (Q.four η.hom) ↔
          (valueEndofunctor hQ₂ Z).map (ClosedCells.hom h.isClosed hs ht) ≫ (i y).hom =
            (i x).hom ≫ η := by
  obtain ⟨j, hj⟩ := exists_iso_forall_isLoopValue_iff (k := 3) (l := 4) rfl (F := F) (F' := F)
    HEq.rfl (A := A) (A' := A) HEq.rfl (e := e) (e' := e) HEq.rfl (Z := Z) (Z' := Z) HEq.rfl
    (fun m L => (Q.complete_values m).2.1 L.unop)
    Q.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero Q.complete
  have hσ := sigma_eq_of_isUnitCellsAt hp
  have h₁ := BraidedDualizability.FFT.unitLoops_obj_three hQ₂ g
  have h₂ := fun η => heq_of_eq (BraidedDualizability.FFT.unitLoops_map_three hQ₂ g g η)
  obtain ⟨i, hi⟩ := exists_iso_forall_iff_of_labels (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)
    (unitLoops hQ₂) (unitSpace_eq hQ₂) (symmMonoidalFun.loopComparison 3 (n := 1) A e) hσ g _ h₁ h₂
    _ j
  refine ⟨i, fun p h x y hs ht η => ?_⟩
  obtain ⟨l, hl, hl'⟩ := hi (ClosedCells.hom h.isClosed hs ht) η
  have h₄ : closedCells.HasUnitFaces 4 (n := 0) F (zeroIndex 0) (loopCell p) :=
    fun L φ i _ hφ => h L φ i hφ
  refine Iff.trans ⟨fun ⟨e', hp', hv⟩ => ?_, fun hv => ⟨e, hp, hv⟩⟩
    ((hj (p' := loopCell p) HEq.rfl h₄ h x y hs ht ((loopOfEq_heq hp _).trans hl.symm)).trans hl')
  obtain rfl : e' = e := gammaBase_injective A (hp'.1.symm.trans hp.1)
  exact hv

variable (S) in
/-- The identity endofunctor of the category of vector spaces. -/
abbrev unitEndofunctor : UnitEndofunctor S := unitThree S

variable (S) in
/-- The scalar `z` as a transformation of the identity endofunctor. -/
def scalarHom (z : k) : unitEndofunctor S ⟶ unitEndofunctor S := ⟨unitFour k z⟩

/-- **The scalar at a closed 4-morphism, by endofunctors of vector spaces.**  A theory takes the
closed 3-morphisms of the unit part to endofunctors identified with the identity.  It has the scalar
`z` at a closed 4-morphism, an arrow between two of these, exactly when it takes the arrow to
multiplication by `z`. -/
theorem exists_iso_forall_isScalarValue_iff (hQ : Q.IsStrictAtUnit) (hQ₂ : IsStrictAtUnitTwo Q e)
    (Z : (symmMonoidalFun F A).Obj) :
    ∃ i : ∀ x : {x // IsUnitPart (k := 3) F x},
        (valueEndofunctor hQ₂ Z).obj (hoCat.mk x.1) ≅ unitEndofunctor S,
      ∀ (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
        (h : IsTotal (k := 3) F (loopCell p)) (x y : {x // IsUnitPart (k := 3) F x})
        (hs : edgeSource (ClosedCells.space 3 F) (ClosedCells.cell h.isClosed) =
          (closedCells 3 (n := 1) F).objZero x.1)
        (ht : edgeTarget (ClosedCells.space 3 F) (ClosedCells.cell h.isClosed) =
          (closedCells 3 (n := 1) F).objZero y.1) (z : k),
        Q.IsScalarValue hQ Z p z ↔
          (valueEndofunctor hQ₂ Z).map (ClosedCells.hom h.isClosed hs ht) ≫ (i y).hom =
            (i x).hom ≫ scalarHom S z := by
  obtain ⟨e', hp⟩ := id hQ
  obtain rfl : e' = e := gammaBase_injective A (hp.1.symm.trans hQ₂.1)
  obtain ⟨i, hi⟩ := exists_iso_forall_isCellValue_iff hQ₂ (unitEndofunctor S) hp Z
  exact ⟨i, fun p h x y hs ht z => hi p h x y hs ht (scalarHom S z)⟩

/-- Squares of endofunctors of vector spaces as squares of vector spaces, for a functor `V` on a
space `Y` of closed 3-morphisms that may be given in other words. -/
theorem exists_iso_forall_map_evalAtField_of_heq {Y : NUpleSimplicialSpace.{w} 1}
    (hY : Y = closedCells 3 (n := 1) F) {V : hoCat Y ⥤ UnitEndofunctor S}
    {V' : hoCat (closedCells 3 (n := 1) F) ⥤ UnitEndofunctor S} (hV : V ≍ V')
    (i : ∀ x : {x // IsUnitPart (k := 3) F x}, V'.obj (hoCat.mk x.1) ≅ unitEndofunctor S) :
    ∃ j : ∀ x : Y.Obj, (∃ x' : {x' // IsUnitPart (k := 3) F x'}, x ≍ x'.1) →
        ((V ⋙ evalAtField).obj (hoCat.mk x) ≅ ModuleCat.of k k),
      ∀ (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
        (h : IsTotal (k := 3) F (loopCell p)) (z : k)
        (_ : ∀ (x y : {x // IsUnitPart (k := 3) F x})
          (hs : edgeSource (ClosedCells.space 3 F) (ClosedCells.cell h.isClosed) =
            (closedCells 3 (n := 1) F).objZero x.1)
          (ht : edgeTarget (ClosedCells.space 3 F) (ClosedCells.cell h.isClosed) =
            (closedCells 3 (n := 1) F).objZero y.1),
          V'.map (ClosedCells.hom h.isClosed hs ht) ≫ (i y).hom = (i x).hom ≫ scalarHom S z)
        (x y : Y.Obj) (hx) (hy) (a : (Y.zeroSlice _⦋1⦌) _⦋0⦌) (_ : a ≍ ClosedCells.cell h.isClosed)
        (hs : edgeSource Y.zeroSlice a = Y.objZero x)
        (ht : edgeTarget Y.zeroSlice a = Y.objZero y),
          (V ⋙ evalAtField).map (hoCat.homOfEdge a hs ht) ≫ (j y hy).hom =
            (j x hx).hom ≫ ModuleCat.ofHom (z • LinearMap.id) := by
  subst hY
  obtain rfl := eq_of_heq hV
  have key : ∀ x : (closedCells 3 (n := 1) F).Obj,
      (∃ x' : {x' // IsUnitPart (k := 3) F x'}, x ≍ x'.1) → IsUnitPart (k := 3) F x :=
    fun x ⟨x', hx⟩ => (eq_of_heq hx) ▸ x'.2
  refine ⟨fun x hx => evalAtField.mapIso (i ⟨x, key x hx⟩), fun p h z H x y hx hy a ha hs ht => ?_⟩
  obtain rfl := eq_of_heq ha
  exact congrArg evalAtField.map (H ⟨x, key x hx⟩ ⟨y, key y hy⟩ hs ht)

end PrTensor.BrTensPresentation
