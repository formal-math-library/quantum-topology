import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EdgesBetweenMap
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FullyFaithfulEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgeComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Edges between objects in fibre products

A discrete fibration gives Kan fibrations on the edges between two objects. In a fibre product
along one the edges between two objects are the fibre product of the edges, so a map of such
fibre products is a weak equivalence on edges between two objects as soon as its components are.

## Main results

* `Canon.SimplicialSpace.IsDiscreteFibration.fibration_edgesBetweenMap`
* `Canon.SimplicialSpace.isWeakEquivalence_edgesBetweenMap_of_isPullback`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon.SimplicialSpace

variable {X Y : SimplicialSpace.{u}}

/-- A map on the edges between two objects, to those between given images. -/
def edgesBetweenMapTo (f : X ⟶ Y) {x y : (X _⦋0⦌) _⦋0⦌} {x' y' : (Y _⦋0⦌) _⦋0⦌}
    (hx : (f.app _).app _ x = x') (hy : (f.app _).app _ y = y') :
    (edgesBetween x y : SSet.{u}) ⟶ (edgesBetween x' y' : SSet.{u}) :=
  SSet.Subcomplex.lift ((edgesBetween x y).ι ≫ f.app _) (by
    subst hx hy
    rintro l _ ⟨σ, rfl⟩
    exact ((edgesBetweenMap f x y).app l σ).2)

@[reassoc]
theorem edgesBetweenMapTo_ι (f : X ⟶ Y) {x y : (X _⦋0⦌) _⦋0⦌} {x' y' : (Y _⦋0⦌) _⦋0⦌}
    (hx : (f.app _).app _ x = x') (hy : (f.app _).app _ y = y') :
    edgesBetweenMapTo f hx hy ≫ (edgesBetween x' y').ι = (edgesBetween x y).ι ≫ f.app _ :=
  rfl

/-- The edges between two objects have constant ends. -/
theorem edgesBetween_ι_edgeEnds (x y : (X _⦋0⦌) _⦋0⦌) :
    (edgesBetween x y).ι ≫ edgeEnds X =
      SSet.const (X := (edgesBetween x y : SSet.{u})) (Y := X.obj (op ⦋0⦌) ⊗ X.obj (op ⦋0⦌))
        (y, x) :=
  (isPullback_edgesBetween x y).w.trans (SSet.comp_const _ _)

/-- An isomorphism is one on the edges between two objects. -/
theorem isIso_edgesBetweenMapTo (f : X ⟶ Y) [IsIso f] {x y : (X _⦋0⦌) _⦋0⦌} {x' y' : (Y _⦋0⦌) _⦋0⦌}
    (hx : (f.app _).app _ x = x') (hy : (f.app _).app _ y = y') :
    IsIso (edgesBetweenMapTo f hx hy) := by
  subst hx hy
  have h : ∀ z, ((inv f).app (op ⦋0⦌)).app (op ⦋0⦌) ((f.app _).app _ z) = z := fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (IsIso.hom_inv_id f) _) _) z
  refine ⟨edgesBetweenMapTo (inv f) (h x) (h y), (cancel_mono (edgesBetween x y).ι).1 ?_,
    (cancel_mono (edgesBetween _ _).ι).1 ?_⟩
  · change (edgesBetween x y).ι ≫ f.app _ ≫ (inv f).app _ = _
    rw [← NatTrans.comp_app, IsIso.hom_inv_id]
    rfl
  · change (edgesBetween _ _).ι ≫ (inv f).app _ ≫ f.app _ = _
    rw [← NatTrans.comp_app, IsIso.inv_hom_id]
    rfl

/-- Being a weak equivalence on edges between two objects transports along isomorphisms. -/
theorem isWeakEquivalence_edgesBetweenMapTo_of_iso {X' Y' : SimplicialSpace.{u}} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (eX : X ≅ X') (eY : Y ≅ Y') (w : f ≫ eY.hom = eX.hom ≫ f')
    {x y : (X _⦋0⦌) _⦋0⦌} {a b : (Y _⦋0⦌) _⦋0⦌} {x' y' : (X' _⦋0⦌) _⦋0⦌}
    (hx : (f.app _).app _ x = a) (hy : (f.app _).app _ y = b)
    (hx' : (eX.hom.app _).app _ x = x') (hy' : (eX.hom.app _).app _ y = y')
    (h : IsWeakEquivalence (edgesBetweenMap f' x' y')) :
    IsWeakEquivalence (edgesBetweenMapTo f hx hy) := by
  subst hx hy hx' hy'
  have e : ∀ z, (eY.hom.app (op ⦋0⦌)).app (op ⦋0⦌) ((f.app _).app _ z) =
      (f'.app _).app _ ((eX.hom.app _).app _ z) := fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app w _) _) z
  have := isIso_edgesBetweenMapTo eX.hom (x := x) (y := y) rfl rfl
  have := isIso_edgesBetweenMapTo eY.hom (e x) (e y)
  refine (IsWeakEquivalence.comp_iff_left
    (IsWeakEquivalence.of_isIso (edgesBetweenMapTo eY.hom (e x) (e y)))).1 ?_
  have hc : edgesBetweenMapTo f (rfl : _ = (f.app _).app _ x) (rfl : _ = (f.app _).app _ y) ≫
      edgesBetweenMapTo eY.hom (e x) (e y) =
      edgesBetweenMapTo eX.hom (rfl : _ = (eX.hom.app _).app _ x) rfl ≫ edgesBetweenMap f' _ _ :=
    (cancel_mono (edgesBetween _ _).ι).1
      (congrArg (fun m ↦ (edgesBetween x y).ι ≫ m) (NatTrans.congr_app w (op ⦋1⦌)))
  rw [hc]
  exact (IsWeakEquivalence.of_isIso _).comp h

namespace IsDiscreteFibration

variable {F : X ⟶ Y}

theorem edgeEnds_naturality (F : X ⟶ Y) :
    F.app (op ⦋1⦌) ≫ edgeEnds Y = edgeEnds X ≫ (F.app (op ⦋0⦌) ⊗ₘ F.app (op ⦋0⦌)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp only [edgeEnds, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_fst,
      CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_fst_assoc,
      CartesianMonoidalCategory.lift_snd_assoc] <;>
    exact (F.naturality _).symm

/-- A discrete fibration gives a Kan fibration to the edges of the target with ends in the
source. -/
theorem fibration_edgeEnds_lift (hF : IsDiscreteFibration F) :
    Fibration (pullback.lift (F.app (op ⦋1⦌)) (edgeEnds X) (edgeEnds_naturality F) :
      X.obj (op ⦋1⦌) ⟶ pullback (edgeEnds Y) (F.app (op ⦋0⦌) ⊗ₘ F.app (op ⦋0⦌))) := by
  let c := (∂Δ[1] : SSet.Subcomplex.{u} Δ[1]).ι
  have := hF c inferInstance
  have := isIso_boundaryEval X
  have := isIso_boundaryEval Y
  have e₀ : discretePostcomp F _ ≫ boundaryEval Y =
      boundaryEval X ≫ (F.app (op ⦋0⦌) ⊗ₘ F.app (op ⦋0⦌)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [boundaryEval, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_snd_assoc] <;>
      exact SSet.hom_ext fun _ ↦ rfl
  let i : pullback (mapSpace.precomp (discreteSpaceMap c) Y) (discretePostcomp F _) ⟶
      pullback (edgeEnds Y) (F.app (op ⦋0⦌) ⊗ₘ F.app (op ⦋0⦌)) :=
    pullback.map _ _ _ _ (evalStd ⦋1⦌ Y).hom (boundaryEval X) (boundaryEval Y)
      (precomp_boundary_eval Y) e₀
  have : IsIso i := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have e : (evalStd ⦋1⦌ X).hom ≫ pullback.lift (F.app (op ⦋1⦌)) (edgeEnds X)
      (edgeEnds_naturality F) = relativeRestriction F c ≫ i := by
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [i, pullback.map, relativeRestriction, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    · exact SSet.hom_ext fun _ ↦ rfl
    · exact (precomp_boundary_eval X).symm
  rw [← Iso.inv_hom_id_assoc (evalStd ⦋1⦌ X) (pullback.lift _ _ _), e]
  infer_instance

/-- A discrete fibration gives Kan fibrations of edges between two objects. -/
theorem fibration_edgesBetweenMap (hF : IsDiscreteFibration F) {x y : (X _⦋0⦌) _⦋0⦌}
    {x' y' : (Y _⦋0⦌) _⦋0⦌} (hx : (F.app _).app _ x = x') (hy : (F.app _).app _ y = y') :
    Fibration (edgesBetweenMapTo F hx hy) := by
  subst hx hy
  let x' := (F.app (op ⦋0⦌)).app (op ⦋0⦌) x
  let y' := (F.app (op ⦋0⦌)).app (op ⦋0⦌) y
  have := hF.fibration_edgeEnds_lift
  let q := pullback.lift (F.app (op ⦋1⦌)) (edgeEnds X) (edgeEnds_naturality F)
  let j : (edgesBetween x' y' : SSet.{u}) ⟶
      pullback (edgeEnds Y) (F.app (op ⦋0⦌) ⊗ₘ F.app (op ⦋0⦌)) :=
    pullback.lift (edgesBetween x' y').ι
      (SSet.const (Y := X.obj (op ⦋0⦌) ⊗ X.obj (op ⦋0⦌)) (y, x))
      ((edgesBetween_ι_edgeEnds x' y').trans (Eq.symm ((SSet.const_comp _ _).trans
        (congrArg SSet.const (Prod.ext rfl rfl)))))
  have sq : IsPullback (edgesBetween x y).ι (edgesBetweenMapTo F rfl rfl) q j := by
    refine IsPullback.mk' ?_ (fun _ _ _ h _ ↦ (cancel_mono _).1 h) fun T u v h ↦ ?_
    · refine pullback.hom_ext ?_ ?_ <;>
        simp only [q, j, Category.assoc, pullback.lift_fst, pullback.lift_snd]
      · rfl
      · exact (edgesBetween_ι_edgeEnds x y).trans (SSet.comp_const _ _).symm
    · have h₁ := h =≫ pullback.fst _ _
      have h₂ := h =≫ pullback.snd _ _
      simp only [q, j, Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
      let P := isPullback_edgesBetween x y
      have hu : u ≫ edgeEnds X = SSet.stdSimplex.isTerminalObj₀.from T ≫ _ :=
        h₂.trans ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)
      have e : P.lift u _ hu ≫ (edgesBetween x y).ι = u := P.lift_fst _ _ _
      exact ⟨P.lift u _ hu, e, (cancel_mono (edgesBetween x' y').ι).1 ((Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.app _) e).trans h₁)))⟩
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.of_isPullback sq ((SSet.modelCategoryQuillen.fibration_iff _).1 this))

end IsDiscreteFibration

section FibreProduct

variable {P A B C : SimplicialSpace.{u}} {pA : P ⟶ A} {pB : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}

/-- The edges between two objects of a fibre product are the fibre product of the edges. -/
theorem isPullback_edgesBetweenMapTo (sq : IsPullback pA pB f g) {x y : (P _⦋0⦌) _⦋0⦌}
    {a a' : (A _⦋0⦌) _⦋0⦌} {b b' : (B _⦋0⦌) _⦋0⦌} {c c' : (C _⦋0⦌) _⦋0⦌}
    (hx : (pA.app _).app _ x = a) (hy : (pA.app _).app _ y = a')
    (hx' : (pB.app _).app _ x = b) (hy' : (pB.app _).app _ y = b')
    (ha : (f.app _).app _ a = c) (ha' : (f.app _).app _ a' = c')
    (hb : (g.app _).app _ b = c) (hb' : (g.app _).app _ b' = c') :
    IsPullback (edgesBetweenMapTo pA hx hy) (edgesBetweenMapTo pB hx' hy')
      (edgesBetweenMapTo f ha ha') (edgesBetweenMapTo g hb hb') := by
  have sq₁ : IsPullback (pA.app (op ⦋1⦌)) (pB.app (op ⦋1⦌)) (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌)) :=
    sq.map ((evaluation _ _).obj (op ⦋1⦌))
  have sq₀ : IsPullback (pA.app (op ⦋0⦌)) (pB.app (op ⦋0⦌)) (f.app (op ⦋0⦌)) (g.app (op ⦋0⦌)) :=
    sq.map ((evaluation _ _).obj (op ⦋0⦌))
  refine IsPullback.mk' ?_ (fun T φ φ' h h' ↦ ?_) fun T u v h ↦ ?_
  · refine (cancel_mono (edgesBetween c c').ι).1 ?_
    simp only [Category.assoc, edgesBetweenMapTo_ι, edgesBetweenMapTo_ι_assoc]
    exact congrArg (_ ≫ ·) sq₁.w
  · refine (cancel_mono (edgesBetween x y).ι).1 (sq₁.hom_ext ?_ ?_)
    · simpa only [Category.assoc, edgesBetweenMapTo_ι] using h =≫ (edgesBetween a a').ι
    · simpa only [Category.assoc, edgesBetweenMapTo_ι] using h' =≫ (edgesBetween b b').ι
  · have h₁ := h =≫ (edgesBetween c c').ι
    simp only [Category.assoc, edgesBetweenMapTo_ι] at h₁
    let w : T ⟶ P _⦋1⦌ := sq₁.lift (u ≫ (edgesBetween a a').ι) (v ≫ (edgesBetween b b').ι)
      (by simpa only [Category.assoc] using h₁)
    have wA : w ≫ pA.app (op ⦋1⦌) = u ≫ (edgesBetween a a').ι := sq₁.lift_fst _ _ _
    have wB : w ≫ pB.app (op ⦋1⦌) = v ≫ (edgesBetween b b').ι := sq₁.lift_snd _ _ _
    have hw : w ≫ edgeEnds P =
        SSet.const (X := T) (Y := P.obj (op ⦋0⦌) ⊗ P.obj (op ⦋0⦌)) (y, x) := by
      have key : ∀ {R : SimplicialSpace.{u}} (p : P ⟶ R) {r r' : (R _⦋0⦌) _⦋0⦌}
          (_ : (p.app _).app _ x = r) (_ : (p.app _).app _ y = r')
          (t : T ⟶ (edgesBetween r r' : SSet.{u})),
          w ≫ p.app (op ⦋1⦌) = t ≫ (edgesBetween r r').ι →
          (w ≫ edgeEnds P) ≫ (p.app (op ⦋0⦌) ⊗ₘ p.app (op ⦋0⦌)) =
            SSet.const (Y := P.obj (op ⦋0⦌) ⊗ P.obj (op ⦋0⦌)) (y, x) ≫
              (p.app (op ⦋0⦌) ⊗ₘ p.app (op ⦋0⦌)) := by
        intro R p r r' hr hr' t ht
        subst hr hr'
        rw [Category.assoc, ← IsDiscreteFibration.edgeEnds_naturality, ← Category.assoc, ht,
          Category.assoc, edgesBetween_ι_edgeEnds]
        exact (SSet.comp_const _ _).trans (Eq.symm ((SSet.const_comp _ _).trans
          (congrArg SSet.const (Prod.ext rfl rfl))))
      have kA := key pA hx hy u wA
      have kB := key pB hx' hy' v wB
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> refine sq₀.hom_ext ?_ ?_
      · simpa using kA =≫ fst _ _
      · simpa using kB =≫ fst _ _
      · simpa using kA =≫ snd _ _
      · simpa using kB =≫ snd _ _
    let Q := isPullback_edgesBetween x y
    have hw' : w ≫ edgeEnds P = SSet.stdSimplex.isTerminalObj₀.from T ≫ _ :=
      hw.trans (SSet.comp_const _ _).symm
    have e : Q.lift w _ hw' ≫ (edgesBetween x y).ι = w := Q.lift_fst _ _ _
    exact ⟨Q.lift w _ hw',
      (cancel_mono (edgesBetween a a').ι).1 ((Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pA.app _) e).trans wA))),
      (cancel_mono (edgesBetween b b').ι).1 ((Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pB.app _) e).trans wB)))⟩

variable {P' A' B' C' : SimplicialSpace.{u}} {pA' : P' ⟶ A'} {pB' : P' ⟶ B'} {f' : A' ⟶ C'}
  {g' : B' ⟶ C'}

/-- A map of fibre products along discrete fibrations is a weak equivalence on edges between two
objects when its three components are. -/
theorem isWeakEquivalence_edgesBetweenMap_of_isPullback (sq : IsPullback pA pB f g)
    (sq' : IsPullback pA' pB' f' g') (hf : IsDiscreteFibration f) (hf' : IsDiscreteFibration f')
    (hB : B.IsDiscretelyFibrant) (hB' : B'.IsDiscretelyFibrant) (hC : C.IsDiscretelyFibrant)
    (hC' : C'.IsDiscretelyFibrant) {φP : P ⟶ P'} {φA : A ⟶ A'} {φB : B ⟶ B'} {φC : C ⟶ C'}
    (wA : φP ≫ pA' = pA ≫ φA) (wB : φP ≫ pB' = pB ≫ φB) (wf : f ≫ φC = φA ≫ f')
    (wg : g ≫ φC = φB ≫ g') (x y : (P _⦋0⦌) _⦋0⦌)
    (hA : IsWeakEquivalence (edgesBetweenMap φA ((pA.app _).app _ x) ((pA.app _).app _ y)))
    (hφB : IsWeakEquivalence (edgesBetweenMap φB ((pB.app _).app _ x) ((pB.app _).app _ y)))
    (hφC : IsWeakEquivalence (edgesBetweenMap φC ((f.app _).app _ ((pA.app _).app _ x))
      ((f.app _).app _ ((pA.app _).app _ y)))) :
    IsWeakEquivalence (edgesBetweenMap φP x y) := by
  have hg : ∀ z, (g.app (op ⦋0⦌)).app (op ⦋0⦌) ((pB.app _).app _ z) =
      (f.app _).app _ ((pA.app _).app _ z) := fun z ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq.w _) _) z).symm
  have eA : ∀ z, (pA'.app (op ⦋0⦌)).app (op ⦋0⦌) ((φP.app _).app _ z) =
      (φA.app _).app _ ((pA.app _).app _ z) := fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app wA _) _) z
  have eB : ∀ z, (pB'.app (op ⦋0⦌)).app (op ⦋0⦌) ((φP.app _).app _ z) =
      (φB.app _).app _ ((pB.app _).app _ z) := fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app wB _) _) z
  have ef : ∀ z, (f'.app (op ⦋0⦌)).app (op ⦋0⦌) ((φA.app _).app _ z) =
      (φC.app _).app _ ((f.app _).app _ z) := fun z ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app wf _) _) z).symm
  have eg : ∀ z, (g'.app (op ⦋0⦌)).app (op ⦋0⦌) ((φB.app _).app _ ((pB.app _).app _ z)) =
      (φC.app _).app _ ((f.app _).app _ ((pA.app _).app _ z)) := fun z ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app wg _) _) _).symm.trans
      (congrArg ((φC.app (op ⦋0⦌)).app (op ⦋0⦌)) (hg z))
  have h₁ := isPullback_edgesBetweenMapTo sq (x := x) (y := y) rfl rfl rfl rfl rfl rfl
    (hg x) (hg y)
  have h₂ := isPullback_edgesBetweenMapTo sq' (x := (φP.app _).app _ x) (y := (φP.app _).app _ y)
    (eA x) (eA y) (eB x) (eB y) (ef _) (ef _) (eg x) (eg y)
  have := hf.fibration_edgesBetweenMap (x := (pA.app _).app _ x) (y := (pA.app _).app _ y) rfl rfl
  have := hf'.fibration_edgesBetweenMap (ef ((pA.app _).app _ x)) (ef ((pA.app _).app _ y))
  have := hB.kanComplex_edgesBetween ((pB.app _).app _ x) ((pB.app _).app _ y)
  have := hB'.kanComplex_edgesBetween ((φB.app _).app _ ((pB.app _).app _ x))
    ((φB.app _).app _ ((pB.app _).app _ y))
  have := hC.kanComplex_edgesBetween ((f.app _).app _ ((pA.app _).app _ x))
    ((f.app _).app _ ((pA.app _).app _ y))
  have := hC'.kanComplex_edgesBetween ((φC.app _).app _ ((f.app _).app _ ((pA.app _).app _ x)))
    ((φC.app _).app _ ((f.app _).app _ ((pA.app _).app _ y)))
  have w₁ : edgesBetweenMapTo f (rfl : (f.app _).app _ ((pA.app _).app _ x) = _)
        (rfl : (f.app _).app _ ((pA.app _).app _ y) = _) ≫ edgesBetweenMap φC _ _ =
      edgesBetweenMap φA _ _ ≫ edgesBetweenMapTo f' (ef _) (ef _) :=
    (cancel_mono (edgesBetween _ _).ι).1
      (congrArg (fun m ↦ (edgesBetween _ _).ι ≫ m) (NatTrans.congr_app wf (op ⦋1⦌)))
  have w₂ : edgesBetweenMapTo g (hg x) (hg y) ≫ edgesBetweenMap φC _ _ =
      edgesBetweenMap φB _ _ ≫ edgesBetweenMapTo g' (eg x) (eg y) :=
    (cancel_mono (edgesBetween _ _).ι).1
      (congrArg (fun m ↦ (edgesBetween _ _).ι ≫ m) (NatTrans.congr_app wg (op ⦋1⦌)))
  have h := IsWeakEquivalence.pullback_map w₁ w₂ hA hφB hφC
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso h₂.isoPullback.hom)).1 ?_
  have e : edgesBetweenMap φP x y ≫ h₂.isoPullback.hom =
      h₁.isoPullback.hom ≫ pullback.map _ _ _ _ _ _ _ w₁ w₂ := by
    refine pullback.hom_ext ?_ ?_ <;> simp only [pullback.map, Category.assoc,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
      pullback.lift_fst, pullback.lift_snd]
    · exact (cancel_mono (edgesBetween _ _).ι).1
        (congrArg (fun m ↦ (edgesBetween x y).ι ≫ m) (NatTrans.congr_app wA (op ⦋1⦌)))
    · exact (cancel_mono (edgesBetween _ _).ι).1
        (congrArg (fun m ↦ (edgesBetween x y).ι ≫ m) (NatTrans.congr_app wB (op ⦋1⦌)))
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp h

end FibreProduct

end Canon.SimplicialSpace
