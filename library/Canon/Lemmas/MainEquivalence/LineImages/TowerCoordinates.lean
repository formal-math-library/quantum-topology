import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToFunctor
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.MainEquivalence.LineImages.AffineTower

/-!
# Coordinates on families of affine spaces

A point of a family of affine spaces over a prestack in groupoids is a point of the prestack with
elements of its algebra.  So the family is the product of the prestack with an affine space.

## Main definitions and results

* `SatakeTheory.MainEquivalence.affineTowerCoord`: the elements that belong to a point.
* `SatakeTheory.MainEquivalence.affineTowerSpread`: the map to the product, with
  `SatakeTheory.MainEquivalence.bijective_affineTowerSpread_map` and
  `SatakeTheory.MainEquivalence.exists_affineTowerSpread_hom`: it is an equivalence.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- The elements that belong to a point of a family of affine spaces. -/
def affineTowerCoord : ∀ d (y : (affineTower X d).obj), Fin d → (affineTower X d).p.obj y
  | 0, _ => Fin.elim0
  | d + 1, y => Fin.snoc (α := fun _ => (affineTower X d).p.obj y.1) (affineTowerCoord d y.1) y.2

variable {X} {Y : ClassicalPrestack k} {d : ℕ}

/-- A map of points keeps the point that a point of the family lies over. -/
theorem affineTowerProj_obj_affineTowerMap (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (y : (affineTower X d).obj) : (affineTowerProj Y d).obj ((affineTowerMap f d).obj y) =
      f.obj ((affineTowerProj X d).obj y) := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih y.1

/-- The elements are natural in the points. -/
theorem map_affineTowerCoord {y y' : (affineTower X d).obj} (f : y ⟶ y') (i : Fin d) :
    ((affineTower X d).p.map f).hom (affineTowerCoord X d y i) = affineTowerCoord X d y' i := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have h := f.2
      simp only [affineTowerCoord, Fin.snoc_last]
      exact h
    · have h := ih f.1 i
      simp only [affineTowerCoord, Fin.snoc_castSucc]
      exact h

/-- Maps between points are maps of the points below them that respect the elements. -/
theorem exists_affineTower_hom {y y' : (affineTower X d).obj}
    (φ : (affineTower X d).p.obj y ⟶ (affineTower X d).p.obj y')
    (g : (affineTowerProj X d).obj y ⟶ (affineTowerProj X d).obj y') (hg : X.p.IsHomLift φ g)
    (h : ∀ i, φ.hom (affineTowerCoord X d y i) = affineTowerCoord X d y' i) :
    ∃ f : y ⟶ y', (affineTowerProj X d).map f = g ∧ (affineTower X d).p.map f = φ := by
  induction d with
  | zero => exact ⟨g, rfl, (@IsHomLift.eq_of_isHomLift _ _ _ _ X.p _ _ φ g hg).symm⟩
  | succ d ih =>
    obtain ⟨f, hf, hφ⟩ := ih (y := y.1) (y' := y'.1) φ g hg fun i => by
      have := h i.castSucc
      simp only [affineTowerCoord, Fin.snoc_castSucc] at this
      exact this
    have hl := h (Fin.last d)
    simp only [affineTowerCoord, Fin.snoc_last] at hl
    exact ⟨⟨f, (congrArg (fun ψ => ψ.hom y.2) hφ).trans hl⟩, hf, hφ⟩

/-- The points with given elements. -/
theorem exists_affineTower (x : X.obj) (a : Fin d → X.p.obj x) :
    ∃ (y : (affineTower X d).obj) (h : (affineTower X d).p.obj y = X.p.obj x),
      (affineTowerProj X d).obj y = x ∧ ∀ i, (eqToHom h).hom (affineTowerCoord X d y i) = a i := by
  induction d with
  | zero => exact ⟨x, rfl, rfl, fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨y, h, hy, ha⟩ := ih fun i => a i.castSucc
    refine ⟨⟨y, (eqToHom h.symm).hom (a (Fin.last d))⟩, h, hy, Fin.lastCases ?_ fun i => ?_⟩
    · simp only [affineTowerCoord, Fin.snoc_last]
      exact (congrArg (fun φ => φ.hom (a (Fin.last d))) (eqToHom_trans h.symm h) :)
    · simp only [affineTowerCoord, Fin.snoc_castSucc]
      exact ha i

variable {I : Type u} (e : I ≃ Fin d)

variable (X) in
/-- A family of affine spaces as a product with an affine space. -/
def affineTowerSpread : (affineTower X d).toBasedCategory ⥤ᵇ
    ((ofFunctor (coyoneda.obj (op (CommAlgCat.of k (MvPolynomial I k))))).prod X).toBasedCategory :=
  prodLift (toFunctor (fun y => CommAlgCat.ofHom
    (MvPolynomial.aeval fun i => affineTowerCoord X d y (e i))) fun f => by
      refine CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => ?_)
      simp [map_affineTowerCoord])
    (affineTowerProj X d)

/-- Maps between points are determined by those of the points below them. -/
theorem injective_affineTowerProj_map (y y' : (affineTower X d).obj) :
    Function.Injective ((affineTowerProj X d).map : (y ⟶ y') → _) := by
  induction d with
  | zero => exact fun _ _ h => h
  | succ d ih => exact fun f g h => Subtype.ext (ih y.1 y'.1 h)

/-- Maps between points of a family of affine spaces are those of the product. -/
theorem bijective_affineTowerSpread_map (y y' : (affineTower X d).obj) :
    Function.Bijective ((affineTowerSpread X e).map : (y ⟶ y') → _) := by
  refine ⟨fun f g h => injective_affineTowerProj_map y y' (congrArg FiberProductPoint.Hom.snd h),
    fun m => ?_⟩
  obtain ⟨f, hf, hφ⟩ := exists_affineTower_hom (y := y) (y' := y') m.fst.1 m.snd
    (FiberProductPoint.isHomLift_snd m) fun i => by
      let φ : (affineTower X d).p.obj y ⟶ (affineTower X d).p.obj y' := m.fst.1
      have h : CommAlgCat.ofHom (MvPolynomial.aeval fun i => affineTowerCoord X d y (e i)) ≫ φ =
        CommAlgCat.ofHom (MvPolynomial.aeval fun i => affineTowerCoord X d y' (e i)) := m.fst.2
      simpa using congrArg (fun ψ => ψ.hom (MvPolynomial.X (e.symm i))) h
  exact ⟨f, FiberProductPoint.Hom.ext (CategoryOfElements.ext _ _ _ hφ) hf⟩

/-- Every point of the product comes from the family of affine spaces. -/
theorem exists_affineTowerSpread_hom (Q : ((ofFunctor (coyoneda.obj (op
    (CommAlgCat.of k (MvPolynomial I k))))).prod X).obj) :
    ∃ y, Nonempty ((affineTowerSpread X e).obj y ⟶ Q) := by
  have key {R T T' : CommAlgCat.{u} k} (q : CommAlgCat.of k (MvPolynomial I k) ⟶ R) (h : T = T')
      (h' : T' = R) (c : Fin d → T)
      (hc : ∀ i, (eqToHom h).hom (c i) = (eqToHom h'.symm).hom (q.hom (.X (e.symm i)))) :
      CommAlgCat.ofHom (MvPolynomial.aeval fun i => c (e i)) ≫ eqToHom (h.trans h') = q := by
    subst h h'
    refine CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => ?_)
    simpa using hc (e i)
  obtain ⟨y, h, hy, ha⟩ := exists_affineTower (d := d) Q.snd fun i =>
    (eqToHom Q.base_eq.symm).hom (Q.fst.2.hom (.X (e.symm i)))
  let φ : ((affineTowerSpread X e).obj y).fst ⟶ Q.fst :=
    ⟨eqToHom (h.trans Q.base_eq), key Q.fst.2 h Q.base_eq _ ha⟩
  obtain ⟨m, -⟩ := LanglandsTheory.BunPicard.exists_prod_hom (P := (affineTowerSpread X e).obj y)
    (Q := Q) (R := X.p.obj Q.snd) φ (eqToHom hy) (hφ := IsHomLift.of_fac' _ _ _ h Q.base_eq.symm
      ((eqToHom_trans h Q.base_eq).symm.trans
        (congrArg (eqToHom h ≫ ·) (Category.id_comp _).symm)))
    (hψ := IsHomLift.eqToHom_codomain_lift_id hy rfl)
  exact ⟨y, ⟨m⟩⟩

end SatakeTheory.MainEquivalence
