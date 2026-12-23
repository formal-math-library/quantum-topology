import Canon.Lemmas.MainEquivalence.Kunneth.RootElements
import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos
import Canon.Lemmas.MainEquivalence.Lines.Transformations

/-!
# Square roots of lines on products

Let the points of a prestack `W` be pairs of points of `X` and `Y`, through projections `p₁` and
`p₂` and a map `F` back, and let a line on `W` be an exterior product.  Then it is the product of
the inverse images of the lines on the factors.  A root of the line on `Y` with a generator makes
roots of the line on `X` into roots of that on `W`, and these are the products of roots.

## Main definitions

* `SatakeTheory.MainEquivalence.factorLine φ α`: the line on `W` as a product.
* `SatakeTheory.MainEquivalence.toPairImage α h`: the map to the image of a pair of points.
* `SatakeTheory.MainEquivalence.toRootProduct`: the map to a product of roots.

## Main results

* `SatakeTheory.MainEquivalence.toRootProduct_natural`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
  LanglandsSpectral TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X Y W : ClassicalPrestack k}

/-- The algebras of the points of a pair. -/
abbrev pairAlgebra (P : (X.prod Y).obj) : X.p.obj P.fst ≅ Y.p.obj P.snd := P.iso

/-- A map of pairs is determined by its first component and a composite of the second. -/
theorem existsUnique_prod_hom {P P' : (X.prod Y).obj} (f : P.fst ⟶ P'.fst) {c : Y.obj}
    (t : c ⟶ P.snd) (v : c ⟶ P'.snd)
    (h : Y.p.map t ≫ (pairAlgebra P).inv ≫ X.p.map f ≫ (pairAlgebra P').hom = Y.p.map v) :
    ∃! m : P ⟶ P', m.fst = f ∧ t ≫ m.snd = v := by
  obtain ⟨g, ⟨hg, hg'⟩, h'⟩ := existsUnique_factor Y t v _ h
  refine ⟨⟨f, g, (Iso.inv_comp_eq (pairAlgebra P)).1 hg.symm⟩, ⟨rfl, hg'⟩, ?_⟩
  rintro ⟨f', g', w⟩ ⟨rfl, hc⟩
  exact FiberProductPoint.Hom.ext rfl (h' _ ⟨((Iso.inv_comp_eq (pairAlgebra P)).2 w).symm, hc⟩)

variable {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}
  {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))
  {p₁ : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {p₂ : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  (α : BasedFunctor.id W.toBasedCategory ⟶ (prodLift p₁ p₂).comp F)

/-- **An exterior product of lines** as the product of their inverse images. -/
def factorLine : StackLine.Iso ((L.pullback p₁).tensor (M.pullback p₂)) L₀ :=
  let p := prodLift p₁ p₂
  let t₁ : StackLine.Iso (L.pullback p₁) ((L.pullback (prodFst X Y)).pullback p) :=
    (L.pullbackCompIso p (prodFst X Y)).symm
  let t₂ : StackLine.Iso (M.pullback p₂) ((M.pullback (prodSnd X Y)).pullback p) :=
    (M.pullbackCompIso p (prodSnd X Y)).symm
  (t₁.tensor t₂).trans ((StackLine.pullbackTensorIso p _ _).trans ((φ.pullback p).trans
    ((L₀.pullbackCompIso p F).trans ((L₀.pullbackTransform α).symm.trans L₀.pullbackIdIso))))

/-- The product of two values of the lines. -/
def factorValue (b : W.obj) (x : L.module (p₁.obj b)) (y : M.module (p₂.obj b)) : L₀.module b :=
  (factorLine φ α).app b ((show (L.pullback p₁).module b from x) ⊗ₜ[W.p.obj b]
    (show (M.pullback p₂).module b from y))

theorem map_factorValue (b : W.obj) (x : L.module (p₁.obj b)) (y : M.module (p₂.obj b)) :
    L₀.map (α.app b) (factorValue φ α b x y) = exteriorValue φ ((prodLift p₁ p₂).obj b) x y :=
  ((L₀.pullbackTransform α).app b).apply_symm_apply _

section Pairs

variable {b b' : W.obj} {a a' : (X.prod Y).obj} {c : Y.obj} {l : p₁.obj b ⟶ a.fst}
  {t : c ⟶ p₂.obj b} {v : c ⟶ a.snd} {l' : p₁.obj b' ⟶ a'.fst} {t' : c ⟶ p₂.obj b'}
  {v' : c ⟶ a'.snd}

variable (l t v) in
/-- Maps of the factors that agree on the algebras. -/
def AgreeOnAlgebras : Prop :=
  Y.p.map t ≫ (pairAlgebra ((prodLift p₁ p₂).obj b)).inv ≫ X.p.map l ≫ (pairAlgebra a).hom =
    Y.p.map v

theorem AgreeOnAlgebras.comp (h : AgreeOnAlgebras l t v) (m : a ⟶ a') :
    AgreeOnAlgebras (l ≫ m.fst) t (v ≫ m.snd) := by
  have w : X.p.map m.fst ≫ (pairAlgebra a').hom = (pairAlgebra a).hom ≫ Y.p.map m.snd := m.w
  have e : X.p.map (l ≫ m.fst) ≫ (pairAlgebra a').hom =
      (X.p.map l ≫ (pairAlgebra a).hom) ≫ Y.p.map m.snd :=
    (congrArg (· ≫ (pairAlgebra a').hom) (X.p.map_comp l m.fst)).trans ((Category.assoc _ _ _).trans
      ((congrArg (X.p.map l ≫ ·) w).trans (Category.assoc _ _ _).symm))
  exact (congrArg (fun z => Y.p.map t ≫ (pairAlgebra ((prodLift p₁ p₂).obj b)).inv ≫ z) e).trans
    ((congrArg (Y.p.map t ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.p.map m.snd) h).trans (Y.p.map_comp v m.snd).symm)))

/-- A map of `W` over a map of one factor and under a point of the other. -/
structure IsFactorMap {x x' : X.obj} (l : p₁.obj b ⟶ x) (t : c ⟶ p₂.obj b) (l' : p₁.obj b' ⟶ x')
    (t' : c ⟶ p₂.obj b') (g : b ⟶ b') (m : x ⟶ x') : Prop where
  left : p₁.map g ≫ l' = l ≫ m
  right : t ≫ p₂.map g = t'

variable (h : AgreeOnAlgebras l t v) (h' : AgreeOnAlgebras l' t' v')

/-- The map to a pair of points. -/
def toPointPair : (prodLift p₁ p₂).obj b ⟶ a :=
  (existsUnique_prod_hom (P := (prodLift p₁ p₂).obj b) l t v h).choose

theorem toPointPair_fst : (toPointPair h).fst = l :=
  (existsUnique_prod_hom (P := (prodLift p₁ p₂).obj b) l t v h).choose_spec.1.1

theorem toPointPair_snd : t ≫ (toPointPair h).snd = v :=
  (existsUnique_prod_hom (P := (prodLift p₁ p₂).obj b) l t v h).choose_spec.1.2

theorem map_toPointPair {g : b ⟶ b'} {m : a ⟶ a'} (hg : IsFactorMap l t l' t' g m.fst)
    (hv : v ≫ m.snd = v') : (prodLift p₁ p₂).map g ≫ toPointPair h' = toPointPair h ≫ m := by
  obtain ⟨hl, rfl⟩ := hg
  subst hv
  refine (existsUnique_prod_hom (P := (prodLift p₁ p₂).obj b) (P' := a') (l ≫ m.fst) t (v ≫ m.snd)
    (h.comp m)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · exact (congrArg (p₁.map g ≫ ·) (toPointPair_fst h')).trans hl
  · exact (Category.assoc _ _ _).symm.trans (toPointPair_snd h')
  · exact congrArg (· ≫ m.fst) (toPointPair_fst h)
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.snd) (toPointPair_snd h))

/-- **The map to the image of a pair of points.** -/
def toPairImage : b ⟶ F.obj a :=
  α.app b ≫ F.map (toPointPair h)

theorem map_toPairImage (x : L.module (p₁.obj b)) (y : M.module c) :
    L₀.map (toPairImage α h) (factorValue φ α b x (M.map t y)) =
      exteriorValue φ a (L.map l x) (M.map v y) := by
  refine (L₀.map_comp _ _ _).trans ((congrArg (L₀.map (F.map (toPointPair h)))
    (map_factorValue φ α b x (M.map t y))).trans
      ((map_exteriorValue φ (toPointPair h) x (M.map t y)).trans ?_))
  exact congrArg₂ (exteriorValue φ a) (congrArg (L.map · x) (toPointPair_fst h))
    ((M.map_comp t _ y).symm.trans (congrArg (M.map · y) (toPointPair_snd h)))

theorem toPairImage_natural {g : b ⟶ b'} {m : a ⟶ a'} (hg : IsFactorMap l t l' t' g m.fst)
    (hv : v ≫ m.snd = v') : g ≫ toPairImage α h' = toPairImage α h ≫ F.map m := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map (toPointPair h'))
    (α.naturality g)).trans ((Category.assoc _ _ _).trans
      ((congrArg (α.app b ≫ ·) ?_).trans (Category.assoc _ _ _).symm)))
  exact (F.map_comp _ _).symm.trans ((congrArg F.map (map_toPointPair h h' hg hv)).trans
    (F.map_comp _ _))

/-- It lies over the map of the first factor. -/
theorem map_p_toPairImage : W.p.map (toPairImage α h) ≫ eqToHom (F.w_obj a) =
    eqToHom (p₁.w_obj b).symm ≫ X.p.map l := by
  have h₁ : W.p.map (α.app b) = eqToHom _ ≫ 𝟙 (W.p.obj b) ≫ eqToHom _ :=
    IsHomLift.fac' W.p (𝟙 (W.p.obj b)) (α.app b)
  have h₂ : W.p.map (F.map (toPointPair h)) =
      eqToHom (F.w_obj _) ≫ X.p.map (toPointPair h).fst ≫ eqToHom (F.w_obj a).symm :=
    Functor.congr_hom F.w (toPointPair h)
  rw [toPointPair_fst h] at h₂
  have key {A B C D E G : CommAlgCat.{u} k} (p : A = B) (q : B = C) (r : C = D) (f : D ⟶ E)
      (s : E = G) (s' : G = E) (t : A = D) : (eqToHom p ≫ 𝟙 B ≫ eqToHom q) ≫
        (eqToHom r ≫ f ≫ eqToHom s) ≫ eqToHom s' = eqToHom t ≫ f := by
    subst p q r s
    simp
  exact (congrArg (· ≫ eqToHom (F.w_obj a))
    ((W.p.map_comp _ _).trans (congrArg₂ (· ≫ ·) h₁ h₂))).trans
      ((Category.assoc _ _ _).trans (key _ _ _ _ _ _ _))

end Pairs

variable {r : SquareRootPoint M} {s : r.root} (hs : Submodule.span (Y.p.obj r.point) {s} = ⊤)
  {P P' : ((squareRootGerbe L).prod (squareRootGerbe M)).obj} (v : r ⟶ prodRootSnd L M P)
  {v' : r ⟶ prodRootSnd L M P'} {Q Q' : SquareRootPoint L₀}
  {l : p₁.obj Q.point ⟶ (prodRootFst L M P).point} {t : r.point ⟶ p₂.obj Q.point}
  {h : AgreeOnAlgebras (a := rootPoints L M P) l t v.point}
  {l' : p₁.obj Q'.point ⟶ (prodRootFst L M P').point} {t' : r.point ⟶ p₂.obj Q'.point}
  {h' : AgreeOnAlgebras (a := rootPoints L M P') l' t' v'.point}
  (e : Q.root →+ (prodRootFst L M P).root) {e' : Q'.root →+ (prodRootFst L M P').root}

variable (h) in
/-- **A root of the third line maps to a product of roots** if it has the elements of the first and
its square is the product with that of a generator of the second. -/
def toRootProduct
    (he : ∀ (c : W.p.obj Q.point) x, e (c • x) = (show X.p.obj (prodRootFst L M P).point from
      (eqToHom (p₁.w_obj Q.point).symm ≫ X.p.map l).hom c) • e x)
    (he' : Function.Surjective e)
    (hsq : ∀ x y, ∃ z : L.module (p₁.obj Q.point),
      L.map l z = (prodRootFst L M P).square (e x) (e y) ∧
        Q.square x y = factorValue φ α Q.point z (M.map t (r.square s s))) :
    Q ⟶ (exteriorRoots φ).obj P :=
  toExteriorRoots φ P (span_map_root_eq_top hs v) (toPairImage α h) e
    (fun c x => (he c x).trans (congrArg
      (fun f : W.p.obj Q.point ⟶ X.p.obj (prodRootFst L M P).point => f.hom c • e x)
        (map_p_toPairImage α h).symm)) he' fun x y => by
      obtain ⟨z, hz, hz'⟩ := hsq x y
      refine (congrArg (L₀.map (toPairImage α h)) hz').trans ((map_toPairImage φ α h z _).trans ?_)
      exact congrArg₂ (exteriorValue φ (rootPoints L M P)) hz (v.map_square s s)

variable {v e} in
/-- These maps commute with maps of roots. -/
theorem toRootProduct_natural {h₁ h₂ h₃ h₁' h₂' h₃'} (g : Q ⟶ Q') (m : P ⟶ P')
    (hm : v ≫ m.snd = v') (he : ∀ x, e' (g.root x) = SquareRootPoint.Hom.root m.fst (e x))
    (hg : IsFactorMap l t l' t' g.point (SquareRootPoint.Hom.point m.fst)) :
    CommSq g (toRootProduct φ α hs v h e h₁ h₂ h₃) (toRootProduct φ α hs v' h' e' h₁' h₂' h₃')
      ((exteriorRoots φ).map m) :=
  ⟨toExteriorRoots_natural φ m g (s := v.root s) (s' := v'.root s)
    (congrArg (fun t => SquareRootPoint.Hom.root t s) hm) (e := e) (e' := e') (fun _ => rfl)
      (fun _ => rfl) he (toPairImage_natural α h h' (m := rootPointsMap m) hg
        (congrArg SquareRootPoint.Hom.point hm))⟩

end SatakeTheory.MainEquivalence

end
