import Canon.Lemmas.MainEquivalence.Kunneth.PairsOfRoots

/-!
# Elements of products of square roots

Square roots of a line on each of two prestacks have a product, a root of a third line.  When the
second root has a generator, every element of the product is that of an element of the first root
with the generator.

## Main definitions

* `SatakeTheory.MainEquivalence.exteriorValue φ a x y`: products of values of the lines.
* `SatakeTheory.MainEquivalence.timesElement φ P s`: products of elements of the roots with `s`.
* `SatakeTheory.MainEquivalence.toExteriorRoots`: maps to the product of two roots.

## Main results

* `SatakeTheory.MainEquivalence.timesElement_surjective`
* `SatakeTheory.MainEquivalence.toExteriorRoots_natural`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
  LanglandsSpectral TensorProduct

namespace SatakeTheory.MainEquivalence

/-- Elements of a tensor product with a module with one generator. -/
theorem exists_tmul_eq {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {y : N} (hy : Submodule.span R {y} = ⊤) (z : M ⊗[R] N) : ∃ x : M, x ⊗ₜ y = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_tmul _ _⟩
  | tmul a b =>
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hy ▸ Submodule.mem_top : b ∈ _)
    exact ⟨r • a, smul_tmul r a y⟩
  | add z w hz hw =>
    obtain ⟨a, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := hw
    exact ⟨a + b, add_tmul _ _ _⟩

variable {k : Type u} [CommRing k] {X Y W : ClassicalPrestack k} {L : StackLine X}
  {M : StackLine Y} {L₀ : StackLine W}

section Generators

variable {P Q : SquareRootPoint M} {s : P.root} (hs : Submodule.span (Y.p.obj P.point) {s} = ⊤)

include hs

/-- The square of a generator of a root generates the line. -/
theorem span_square_eq_top : Submodule.span (Y.p.obj P.point) {P.square s s} = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨z, rfl⟩ := P.square_surjective x
  obtain ⟨y, rfl⟩ := exists_tmul_eq hs z
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hs ▸ Submodule.mem_top : y ∈ _)
  exact Submodule.mem_span_singleton.2 ⟨c, by simp⟩

/-- Generators of roots go to generators. -/
theorem span_map_root_eq_top (v : P ⟶ Q) :
    Submodule.span (Y.p.obj Q.point) {v.root s} = ⊤ := by
  refine top_unique (v.span_range_root.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hs ▸ Submodule.mem_top : x ∈ _)
  exact (v.root_smul r s).symm ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end Generators

section Pairs

open LanglandsStatement.rootPairs (fstRoot sndRoot base_eq)

variable {L M : StackLine Y} (Q : (rootPairs L M).obj) (y : (sndRoot Q).root)

/-- The product of an element of each of the roots of a pair. -/
def mulRoots : (fstRoot Q).root →+ (rootPairs.product Q).root where
  toFun x := x ⊗ₜ[Y.p.obj (fstRoot Q).point]
    (show transportModule (base_eq Q) (sndRoot Q).root from y)
  map_zero' := zero_tmul _ _
  map_add' _ _ := add_tmul _ _ _

variable {y} in
theorem mulRoots_surjective (hy : Submodule.span (Y.p.obj (sndRoot Q).point) {y} = ⊤) :
    Function.Surjective (mulRoots Q y) :=
  exists_tmul_eq (span_transportModule_eq_top (base_eq Q) (sndRoot Q).root hy)

theorem mulRoots_smul (r : Y.p.obj (fstRoot Q).point) (x : (fstRoot Q).root) :
    mulRoots Q y (r • x) =
      (show Y.p.obj (rootPairs.product Q).point from r) • mulRoots Q y x :=
  (smul_tmul' r x _).symm

end Pairs

variable {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))

/-- **The product of a value of each of two lines**, as a value of a third line. -/
def exteriorValue (a : (X.prod Y).obj) (x : L.module a.fst) (y : M.module a.snd) :
    L₀.module (F.obj a) :=
  φ.app a ((show (L.pullback (prodFst X Y)).module a from x) ⊗ₜ[(X.prod Y).p.obj a]
    (show (M.pullback (prodSnd X Y)).module a from y))

theorem map_exteriorValue {a b : (X.prod Y).obj} (m : a ⟶ b) (x : L.module a.fst)
    (y : M.module a.snd) : L₀.map (F.map m) (exteriorValue φ a x y) =
      exteriorValue φ b (L.map m.fst x) (M.map m.snd y) :=
  (φ.naturality m _).symm

variable (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj) (s : (prodRootSnd L M P).root)

/-- **The products of the elements of the first root** of a pair with one of the second. -/
def timesElement : (prodRootFst L M P).root →+ SquareRootPoint.root ((exteriorRoots φ).obj P) :=
  mulRoots ((toRootPairs L M).obj P) s

variable {s} in
theorem timesElement_surjective
    (hs : Submodule.span (Y.p.obj (prodRootSnd L M P).point) {s} = ⊤) :
    Function.Surjective (timesElement φ P s) :=
  mulRoots_surjective ((toRootPairs L M).obj P)
    (span_transportModule_eq_top _ (prodRootSnd L M P).root hs)

theorem timesElement_smul (r : W.p.obj (F.obj (rootPoints L M P))) (x : (prodRootFst L M P).root) :
    timesElement φ P s ((show X.p.obj (prodRootFst L M P).point from
        (eqToHom (F.w_obj (rootPoints L M P))).hom r) • x) =
      (show W.p.obj (SquareRootPoint.point ((exteriorRoots φ).obj P)) from r) •
        timesElement φ P s x :=
  mulRoots_smul ((toRootPairs L M).obj P) s _ x

/-- The pairing of products is the product of the pairings. -/
theorem square_timesElement (t : (prodRootSnd L M P).root) (x y : (prodRootFst L M P).root) :
    SquareRootPoint.square ((exteriorRoots φ).obj P) (timesElement φ P s x) (timesElement φ P t y) =
      exteriorValue φ (rootPoints L M P) ((prodRootFst L M P).square x y)
        ((prodRootSnd L M P).square s t) :=
  congrArg (fun z => exteriorValue φ (rootPoints L M P) ((prodRootFst L M P).square x y) z)
    ((M.pullback (prodSnd X Y)).map_id (rootPoints L M P) _)

variable {s}

/-- **Maps to the product of two roots**, for a generator `s` of the second. -/
def toExteriorRoots (hs : Submodule.span (Y.p.obj (prodRootSnd L M P).point) {s} = ⊤)
    {Q : SquareRootPoint L₀} (i : Q.point ⟶ F.obj (rootPoints L M P))
    (e : Q.root →+ (prodRootFst L M P).root)
    (he : ∀ r x, e (r • x) = (show X.p.obj (prodRootFst L M P).point from
      (eqToHom (F.w_obj (rootPoints L M P))).hom ((W.p.map i).hom r)) • e x)
    (he' : Function.Surjective e)
    (h : ∀ x y, L₀.map i (Q.square x y) = exteriorValue φ (rootPoints L M P)
      ((prodRootFst L M P).square (e x) (e y)) ((prodRootSnd L M P).square s s)) :
    Q ⟶ (exteriorRoots φ).obj P where
  point := i
  root := (timesElement φ P s).comp e
  root_smul r x := (congrArg (timesElement φ P s) (he r x)).trans (timesElement_smul φ P s _ _)
  span_range_root := (congrArg (Submodule.span _)
    ((timesElement_surjective φ P hs).comp he').range_eq).trans Submodule.span_univ
  map_square x y := (h x y).trans (square_timesElement φ P s s (e x) (e y)).symm

variable {P} {P' : ((squareRootGerbe L).prod (squareRootGerbe M)).obj}

/-- They commute with maps of pairs. -/
theorem toExteriorRoots_natural (m : P ⟶ P') {Q Q' : SquareRootPoint L₀} (g : Q ⟶ Q')
    {s' : (prodRootSnd L M P').root} (hm : (prodMapSnd m).root s = s')
    {t : Q ⟶ (exteriorRoots φ).obj P} {t' : Q' ⟶ (exteriorRoots φ).obj P'}
    {e : Q.root → (prodRootFst L M P).root} {e' : Q'.root → (prodRootFst L M P').root}
    (ht : ∀ x, t.root x = timesElement φ P s (e x))
    (ht' : ∀ x, t'.root x = timesElement φ P' s' (e' x))
    (he : ∀ x, e' (g.root x) = SquareRootPoint.Hom.root m.fst (e x))
    (h : g.point ≫ t'.point = t.point ≫ F.map (rootPointsMap m)) :
    g ≫ t' = t ≫ (exteriorRoots φ).map m := by
  subst hm
  refine SquareRootPoint.Hom.ext h (AddMonoidHom.ext fun x => ?_)
  exact (ht' (g.root x)).trans ((congrArg _ (he x)).trans
    (congrArg (SquareRootPoint.Hom.root ((exteriorRoots φ).map m)) (ht x)).symm)

end SatakeTheory.MainEquivalence

end
