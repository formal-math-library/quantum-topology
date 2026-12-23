import Canon.Lemmas.CobordismProgram.TruncationMonoidal
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.AdjunctionReflection
import Canon.Lemmas.HigherCat.PathIsomorphisms
import Canon.Lemmas.StandardForms.AnySize.OnObjectsMap
import Canon.StandardForms.AnySize.RightAdjointArrow

/-!
# Right adjoints along paths of objects, in any universe

Maps of 2-uple simplicial spaces keep right adjoints, and levelwise weak equivalences reflect them.
Taking the start or the end of a path in a target is such an equivalence, and in a complete target
the isomorphisms of the homotopy category are paths of objects.  So an arrow and its right adjoint
may be moved along isomorphisms of their ends.

## Main results

* `StandardForms.AnySize.IsRightAdjointArrow.map`: maps of targets.
* `StandardForms.AnySize.IsRightAdjointArrow.of_map`: levelwise weak equivalences.
* `StandardForms.AnySize.isRightAdjointHom_homMk_iff`: classes of arrows.
* `StandardForms.AnySize.isRightAdjointHom_conj_iso_of_complete`: isomorphisms of the ends.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.AdmitsAdjoints
open HigherCat.NUpleSimplicialSpace (truncation objMap homSpaceMap pathUple kanComplex_pathUple)

noncomputable section

namespace StandardForms.AnySize

variable {X Y : NUpleSimplicialSpace.{w} 2}

section Arrows

variable {a b : ((truncation 1 1).obj X).Obj} {f : (((truncation 1 1).obj X).homSpace a b).Obj}
  {g : (((truncation 1 1).obj X).homSpace b a).Obj}

/-- Arrows with the same classes in the homotopy category are right adjoints together. -/
theorem isRightAdjointHom_homMk_iff (kX : ∀ M, SSet.KanComplex (X.obj M))
    (sX : IsSegalSpace ((truncation 1 1).obj X).zeroSlice) :
    IsRightAdjointHom X (hoCat.homMk f) (hoCat.homMk g) ↔ IsRightAdjointArrow X f g := by
  refine ⟨fun ⟨f', g', hf, hg, h⟩ => ?_, fun h => ⟨f, g, rfl, rfl, h⟩⟩
  have key : ∀ {K L : SSet.{w}} (φ : K ⟶ L) {u v : K _⦋0⦌}, SSet.π₀.mk u = SSet.π₀.mk v →
      SSet.π₀.mk (φ.app (op ⦋0⦌) u) = SSet.π₀.mk (φ.app (op ⦋0⦌) v) := fun φ u v h => by
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, h]
  exact Bridge.isAdjointPair_of_π₀_eq (kanComplex_onObjects kX _ _)
    (key _ (hoCat.π₀_mk_eq_of_homMk_eq sX hf)) (key _ (hoCat.π₀_mk_eq_of_homMk_eq sX hg)) h

variable (φ : X ⟶ Y)

/-- The images of the two ends of an arrow. -/
theorem objMap_pairFamily (a b : ((truncation 1 1).obj X).Obj) :
    ∀ p : ULift.{w} (Fin 2), objMap ((truncation 1 1).map φ) (pairFamily a b p) =
      pairFamily (objMap ((truncation 1 1).map φ) a) (objMap ((truncation 1 1).map φ) b) p
  | ⟨0⟩ => rfl
  | ⟨1⟩ => rfl

/-- The map that `φ` induces on the 2-categories with two objects in which right adjoints of arrows
from `a` to `b` are read. -/
abbrev endsMap (a b : ((truncation 1 1).obj X).Obj) :
    onObjects X (fun p => ofTruncObj X (pairFamily a b p)) ⟶
      onObjects Y (fun p => ofTruncObj Y (pairFamily (objMap ((truncation 1 1).map φ) a)
        (objMap ((truncation 1 1).map φ) b) p)) :=
  onObjects.map φ id fun p =>
    (objMap_ofTruncObj φ _).trans (congrArg _ (objMap_pairFamily φ a b p))

/-- The images of two arrows are right adjoints when the induced map makes them so. -/
theorem isRightAdjointArrow_map_iff :
    IsRightAdjointArrow Y (objMap (homSpaceMap ((truncation 1 1).map φ) a b) f)
        (objMap (homSpaceMap ((truncation 1 1).map φ) b a) g) ↔
      IsAdjointPair _
        ((((endsMap φ a b).app (op ⦋1⦌)).app _).app (op ⦋0⦌) (labelledArrow X _ ⟨0⟩ ⟨1⟩ f))
        ((((endsMap φ a b).app (op ⦋1⦌)).app _).app (op ⦋0⦌) (labelledArrow X _ ⟨1⟩ ⟨0⟩ g)) :=
  Iff.of_eq (congrArg₂ (IsAdjointPair _)
    (onObjects.map_labelledArrow φ id (objMap_pairFamily φ a b) ⟨0⟩ ⟨1⟩ f)
    (onObjects.map_labelledArrow φ id (objMap_pairFamily φ a b) ⟨1⟩ ⟨0⟩ g)).symm

/-- Maps of targets keep right adjoints. -/
theorem IsRightAdjointArrow.map (h : IsRightAdjointArrow X f g) :
    IsRightAdjointArrow Y (objMap (homSpaceMap ((truncation 1 1).map φ) a b) f)
      (objMap (homSpaceMap ((truncation 1 1).map φ) b a) g) :=
  (isRightAdjointArrow_map_iff φ).2 (CobordismLow.DualLink.isAdjointPair_map _ h)

/-- Maps of targets keep right adjoints of classes of arrows. -/
theorem IsRightAdjointHom.map {a b : hoCat ((truncation 1 1).obj X)} {p : a ⟶ b} {q : b ⟶ a}
    (h : IsRightAdjointHom X p q) :
    IsRightAdjointHom Y ((hoCat.map ((truncation 1 1).map φ)).map p)
      ((hoCat.map ((truncation 1 1).map φ)).map q) := by
  obtain ⟨f, g, rfl, rfl, h⟩ := h
  exact ⟨_, _, (hoCat.map_map_homMk _ f).symm, (hoCat.map_map_homMk _ g).symm, h.map φ⟩

/-- Levelwise weak equivalences of targets reflect right adjoints. -/
theorem IsRightAdjointArrow.of_map (kX : ∀ M, SSet.KanComplex (X.obj M))
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) (hφ : ∀ M, IsWeakEquivalence (φ.app M))
    (h : IsRightAdjointArrow Y (objMap (homSpaceMap ((truncation 1 1).map φ) a b) f)
      (objMap (homSpaceMap ((truncation 1 1).map φ) b a) g)) : IsRightAdjointArrow X f g :=
  Bridge.isAdjointPair_of_map _ (kanComplex_onObjects kX _) (kanComplex_onObjects kY _)
    (onObjects.isWeakEquivalence_map φ id _ kX kY hφ Function.bijective_id)
    ((isRightAdjointArrow_map_iff φ).1 h)

/-- The images of the classes of two arrows are right adjoints when those of the arrows are. -/
theorem isRightAdjointHom_map_homMk_iff (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (sY : IsSegalSpace ((truncation 1 1).obj Y).zeroSlice) :
    IsRightAdjointHom Y ((hoCat.map ((truncation 1 1).map φ)).map (hoCat.homMk f))
        ((hoCat.map ((truncation 1 1).map φ)).map (hoCat.homMk g)) ↔
      IsRightAdjointArrow Y (objMap (homSpaceMap ((truncation 1 1).map φ) a b) f)
        (objMap (homSpaceMap ((truncation 1 1).map φ) b a) g) :=
  (iff_of_eq (congrArg₂ (IsRightAdjointHom Y) (hoCat.map_map_homMk _ f)
    (hoCat.map_map_homMk _ g))).trans (isRightAdjointHom_homMk_iff kY sY)

/-- Levelwise weak equivalences of targets keep and reflect right adjoints of classes of arrows. -/
theorem isRightAdjointHom_map_iff (kX : ∀ M, SSet.KanComplex (X.obj M))
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) (hφ : ∀ M, IsWeakEquivalence (φ.app M))
    (sX : IsSegalSpace ((truncation 1 1).obj X).zeroSlice)
    (sY : IsSegalSpace ((truncation 1 1).obj Y).zeroSlice)
    {a b : hoCat ((truncation 1 1).obj X)} (p : a ⟶ b) (q : b ⟶ a) :
    IsRightAdjointHom Y ((hoCat.map ((truncation 1 1).map φ)).map p)
      ((hoCat.map ((truncation 1 1).map φ)).map q) ↔ IsRightAdjointHom X p q := by
  obtain ⟨f, rfl⟩ := hoCat.exists_homMk_eq sX (x := a.as) (y := b.as) p
  obtain ⟨g, rfl⟩ := hoCat.exists_homMk_eq sX (x := b.as) (y := a.as) q
  exact (isRightAdjointHom_map_homMk_iff φ kY sY).trans
    (Iff.trans ⟨.of_map φ kX kY hφ, .map φ⟩ (isRightAdjointHom_homMk_iff kX sX).symm)

end Arrows

/-- **Isomorphisms of the ends.** In a complete target an arrow and its right adjoint may be moved
along isomorphisms of their ends. -/
theorem isRightAdjointHom_conj_iso_of_complete {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}
    (hC : IsSymmetricMonoidalComplete C)
    {a b a' b' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (i : a' ≅ a) (j : b ≅ b')
    {f : a ⟶ b} {g : b ⟶ a} (h : IsRightAdjointHom (C.obj (1 : ℕ)) f g) :
    IsRightAdjointHom (C.obj (1 : ℕ)) (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv) := by
  let X := C.obj (1 : ℕ)
  let T := (truncation 1 1).obj X
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun _ => (hC.2 _).2.1 _
  have kT : ∀ M, SSet.KanComplex (T.obj M) := fun _ => kX _
  have hT : IsCompleteSegalSpace T.zeroSlice :=
    FurtherTheory.FusionLoops.HigherCat.isCompleteSegalSpace_zeroSlice
      ((CobordismProgram.isSymmetricMonoidalComplete_truncationOne hC).2 (1 : ℕ))
  let E (n : Fin 2) : hoCat (pathUple T) ⥤ hoCat T := hoCat.map (pathUple.ev T n)
  have := isEquivalence_hoCatMap_pathUple_ev kT hT.1 0
  -- the start of a pair of arrows of paths is adjoint exactly when its end is
  have hE {c d : hoCat (pathUple T)} (p : c ⟶ d) (q : d ⟶ c) :
      IsRightAdjointHom X ((E 0).map p) ((E 0).map q) ↔
        IsRightAdjointHom X ((E 1).map p) ((E 1).map q) := by
    have key (n : Fin 2) := isRightAdjointHom_map_iff (pathUple.ev X n) (kanComplex_pathUple kX) kX
      (fun M => have := kX M; isWeakEquivalence_pathSpace_ev (X.obj M) n)
      (isSegalSpace_pathUple kT hT.1) hT.1 p q
    exact (key 0).trans (key 1).symm
  -- paths along the two isomorphisms which end at identities
  obtain ⟨γ', γ, k, rfl, rfl, e, hk, hk'⟩ := exists_iso_pathUple kT hT i
  obtain ⟨δ, δ', l, rfl, rfl, e', hl, hl'⟩ := exists_iso_pathUple kT hT j
  obtain rfl : (E 0).mapIso k = i := by simpa using hk
  obtain rfl : (E 0).mapIso l = j := by simpa using hl
  obtain ⟨p, rfl⟩ := (E 0).map_surjective f
  obtain ⟨q, rfl⟩ := (E 0).map_surjective g
  have key : ∀ {x y x' y' : hoCat T} (e : x' = x) (e' : y = y') {p : x ⟶ y} {q : y ⟶ x},
      IsRightAdjointHom X p q → IsRightAdjointHom X ((eqToIso e).hom ≫ p ≫ (eqToIso e').hom)
        ((eqToIso e').inv ≫ q ≫ (eqToIso e).inv) := by
    rintro x y _ _ rfl rfl p q h
    simpa using h
  have ek : (E 1).mapIso k = eqToIso e := Iso.ext hk'
  have el : (E 1).mapIso l = eqToIso e' := Iso.ext hl'
  have h₁ := key e e' ((hE p q).1 h)
  rw [← ek, ← el] at h₁
  simpa using (hE (k.hom ≫ p ≫ l.hom) (l.inv ≫ q ≫ k.inv)).2 (by simpa using h₁)

end StandardForms.AnySize
