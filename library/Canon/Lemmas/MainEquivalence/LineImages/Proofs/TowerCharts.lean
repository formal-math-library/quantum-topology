import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.Lemmas.MainEquivalence.LineImages.FreeLines
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.AffineLines
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.ChartImages
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.TowerImage
import Canon.Lemmas.MainEquivalence.LineImages.TowerCoordinates

/-!
# Direct images along families of affine spaces at smooth points

At a smooth point of the base and the universal point of the affine space over it, the direct image
along a family of affine spaces is that of modules over the operators, shifted by twice the
dimension.

## Main results

* `SatakeTheory.MainEquivalence.isDirectImageAt_of_isLineImage`: families of lines.
* `SatakeTheory.MainEquivalence.isDirectImageAt_towerImage`: families of affine spaces.
* `SatakeTheory.MainEquivalence.isDirectImageAt_affineTowerSpread`: products with an affine space.
-/

noncomputable section

universe u

open CategoryTheory Opposite LanglandsSpectral BunUnipotent
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Direct images along a family of lines** at a smooth point and the universal point of the line
over it are those of modules over the operators, shifted by two. -/
theorem isDirectImageAt_of_isLineImage {R : sheafColours (timesFunctor X
      (forget (CommAlgCat.{u} k))).deRham ⥤ sheafColours X.deRham}
    (hR : (unionLine k).IsLineImage R) {x : X.obj}
    {z : (timesFunctor X (forget (CommAlgCat.{u} k))).obj} (f : x ⟶ z.1)
    {φ : X.p.obj x ⟶ X.p.obj z.1} [X.p.IsHomLift φ f]
    (hz : IsFreeExtension φ (fun _ : Fin 1 => (z.2 : X.p.obj z.1)))
    [Algebra.Smooth k (X.p.obj x)]
    [Algebra.Smooth k ((timesFunctor X (forget (CommAlgCat.{u} k))).p.obj z)] :
    IsDirectImageAt R x z φ.hom 2 := by
  let S := X.p.obj x
  let F := pointsTo x
  obtain ⟨R', hR'⟩ := exists_isLineImage (ofFunctor (coyoneda.obj (op S)))
  obtain ⟨e⟩ := nonempty_lineImage_comp F hR hR'
  let x' : (ofFunctor (coyoneda.obj (op S))).obj := ⟨S, 𝟙 S⟩
  let a : (coyoneda.obj (op S)).Elements := (universalLinePoint S).1
  have hx' : Algebra.Smooth k ((ofFunctor (coyoneda.obj (op S))).p.obj x') :=
    inferInstanceAs (Algebra.Smooth k S)
  obtain ⟨τ, hτ, hX⟩ := hz.exists_iso (isFreeExtension_polynomial S)
  have hz' : Algebra.Smooth k (X.p.obj z.1) := ‹Algebra.Smooth k
    ((timesFunctor X (forget (CommAlgCat.{u} k))).p.obj z)›
  have hy' : Algebra.Smooth k ((timesFunctor (ofFunctor (coyoneda.obj (op S)))
      (forget (CommAlgCat.{u} k))).p.obj (universalLinePoint S)) :=
    Algebra.Smooth.of_equiv (CommAlgCat.algEquivOfIso τ)
  have hf : X.p.map f = φ := by
    rw [IsHomLift.fac' X.p φ f]
    simp
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := X.existsUnique_factor f (pointLiftHom x a)
    (τ.hom ≫ eqToHom (obj_pointLift x a).symm) (by
      rw [map_pointLiftHom, hf, reassoc_of% hτ]
      rfl)
  let F' := timesFunctorMap (forget (CommAlgCat.{u} k)) F
  let g' : z ⟶ F'.obj (universalLinePoint S) := ⟨χ, by
    refine (congrArg (fun t => t.hom (z.2 : X.p.obj z.1)) hχ).trans ?_
    refine (congrArg (eqToHom (obj_pointLift x a).symm).hom (hX 0)).trans ?_
    have hF := eqToHom_app F.w.symm a
    exact (congrArg (fun t => t.hom (Polynomial.X : Polynomial S)) hF).symm⟩
  have hg' : (timesFunctor X (forget (CommAlgCat.{u} k))).p.IsHomLift
      (R := X.p.obj z.1) (S := CommAlgCat.of k (Polynomial S)) τ.hom g' :=
    IsHomLift.of_fac' _ _ _ rfl (obj_pointLift x a) (hχ.trans (Category.id_comp _).symm)
  obtain ⟨G, i⟩ : ∃ G : StableHomotopy (isStableCategory_qcoh
        (timesFunctor (ofFunctor (coyoneda.obj (op S))) (forget (CommAlgCat.{u} k))).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (ofFunctor (coyoneda.obj (op S))).deRham),
      Nonempty (toSheafColours _ ⋙ R' ≅ G ⋙ toSheafColours _) := exists_iso_comp_toSheafColours R'
  exact .of_baseChange e (pointLiftHom x x') (σ := 𝟙 S) (x' := x')
    (hg := (X.exists_lift x x'.2).choose_spec.choose_spec)
    Function.bijective_id g' (τ := τ.hom) (hg' := hg') (ConcreteCategory.bijective_of_isIso τ.hom)
    (φ' := IsScalarTower.toAlgHom k S (Polynomial S)) (congrArg CommAlgCat.Hom.hom hτ)
    ⟨G, i, nonempty_lineImage_iso hR' i.some⟩

/-- There is a universal point of the affine space over a smooth point, and the direct image along
the family is one there. -/
theorem exists_isDirectImageAt_towerImage (x : X.obj) [Algebra.Smooth k (X.p.obj x)] (d : ℕ) :
    ∃ (z : (affineTower X d).obj) (f : x ⟶ (affineTowerProj X d).obj z)
      (φ : X.p.obj x ⟶ (affineTower X d).p.obj z)
      (_ : Algebra.Smooth k ((affineTower X d).p.obj z)), X.p.IsHomLift φ f ∧
        IsFreeExtension φ (affineTowerCoord X d z) ∧
        IsDirectImageAt (towerImage X d) x z φ.hom (2 * d) := by
  induction d with
  | zero => exact ⟨x, 𝟙 x, 𝟙 _, ‹_›, X.p.map_id x ▸ IsHomLift.map X.p (𝟙 x),
      isFreeExtension_id _, isDirectImageAt_id x⟩
  | succ d ih =>
    obtain ⟨z, f, φ, hz, hf, h, hT⟩ := ih
    obtain ⟨w, g, hg⟩ := exists_isFreeExtension_line z
    have h' : IsFreeExtension (φ ≫ (affineTower X d).p.map g) (affineTowerCoord X (d + 1) w) := by
      have h := h.trans hg
      rw [Fin.append_right_eq_snoc, funext (map_affineTowerCoord g)] at h
      exact h
    obtain ⟨e, -⟩ := (isFreeExtension_mvPolynomial _ _).exists_iso h'
    have : Algebra.Smooth (X.p.obj x) (MvPolynomial (Fin (d + 1)) (X.p.obj x)) :=
      ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth k (MvPolynomial (Fin (d + 1)) (X.p.obj x)) := .comp k (X.p.obj x) _
    have hw : Algebra.Smooth k
        ((timesFunctor (affineTower X d) (forget (CommAlgCat.{u} k))).p.obj w) :=
      .of_equiv (CommAlgCat.algEquivOfIso e)
    have hp : X.p.IsHomLift ((affineTower X d).p.map g) ((affineTowerProj X d).map g) :=
      ((affineTowerProj X d).isHomLift_iff _ g).2 (IsHomLift.map _ g)
    refine ⟨w, f ≫ (affineTowerProj X d).map g, φ ≫ (affineTower X d).p.map g, hw,
      @IsHomLift.comp _ _ _ _ X.p _ _ _ _ _ _ _ _ _ _ hf hp, h', ?_⟩
    have := (isDirectImageAt_of_isLineImage (isLineImage_lineImage (affineTower X d))
      (z := w) g (φ := (affineTower X d).p.map g) hg).comp hT
    have hd : (2 * (d + 1 : ℕ) : ℤ) = 2 + 2 * d := by
      push_cast
      ring
    exact hd ▸ this

/-- **Direct images along a family of affine spaces** at a smooth point and the universal point of
the affine space over it. -/
theorem isDirectImageAt_towerImage {d : ℕ} {x : X.obj} {y : (affineTower X d).obj}
    (f : x ⟶ (affineTowerProj X d).obj y) {φ : X.p.obj x ⟶ (affineTower X d).p.obj y}
    [hφ : X.p.IsHomLift φ f] (h : IsFreeExtension φ (affineTowerCoord X d y))
    [Algebra.Smooth k (X.p.obj x)] [Algebra.Smooth k ((affineTower X d).p.obj y)] :
    IsDirectImageAt (towerImage X d) x y φ.hom (2 * d) := by
  obtain ⟨z, g, ψ, hz, hg, h', hT⟩ := exists_isDirectImageAt_towerImage x d
  obtain ⟨e, he, hx⟩ := h'.exists_iso h
  have := X.isStronglyCocartesian_of_isHomLift ψ g
  let χ := Functor.IsStronglyCocartesian.map X.p ψ g he.symm f
  have hχ : X.p.IsHomLift e.hom χ := Functor.IsStronglyCocartesian.map_isHomLift X.p ψ g he.symm f
  obtain ⟨m, -, hm⟩ := exists_affineTower_hom e.hom χ hχ hx
  have : IsIso ((affineTower X d).p.map m) := hm ▸ inferInstance
  have := hT.of_hom m
  rw [hm] at this
  exact congrArg CommAlgCat.Hom.hom he ▸ this

section Spread

variable {I : Type u} {d : ℕ} (e : I ≃ Fin d) {Z : ClassicalPrestack k} {z : Z.obj}
  {v : ((ofFunctor (coyoneda.obj (op (CommAlgCat.of k (MvPolynomial I k))))).prod Z).obj}
  (f : z ⟶ v.snd) {φ : Z.p.obj z ⟶ v.fst.1} [hφ : Z.p.IsHomLift φ f]
  (hv : Function.Bijective (MvPolynomial.aevalTower φ.hom fun i => v.fst.2.hom (.X i)))
  [Algebra.Smooth k (Z.p.obj z)]
  [Algebra.Smooth k (((ofFunctor (coyoneda.obj (op (CommAlgCat.of k (MvPolynomial I k))))).prod
    Z).p.obj v)]

include hφ hv in
/-- **Direct images along an affine space** at the universal point over any smooth point. -/
theorem isDirectImageAt_affineTowerSpread :
    IsDirectImageAt (colourPullback (deRhamMap (affineTowerSpread Z e)) ⋙ towerImage Z d) z v
      φ.hom (2 * d) := by
  obtain ⟨y, fy, ψ, hy, hfy, hb, hT⟩ := exists_isDirectImageAt_towerImage z d
  obtain ⟨σ, hσ, hX⟩ := (isFreeExtension_of_bijective hv e).exists_iso hb
  have := Z.isStronglyCocartesian_of_isHomLift φ f
  let χ := Functor.IsStronglyCocartesian.map Z.p φ f hσ.symm fy
  have hχ : Z.p.IsHomLift σ.hom χ :=
    Functor.IsStronglyCocartesian.map_isHomLift Z.p φ f hσ.symm fy
  let a : v.fst ⟶ ((affineTowerSpread Z e).obj y).fst := ⟨σ.hom, by
    refine CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => ?_)
    have h := hX (e i)
    rw [Function.comp_apply, e.symm_apply_apply] at h
    exact h.trans (MvPolynomial.aeval_X (fun i => affineTowerCoord Z d y (e i)) i).symm⟩
  obtain ⟨g, hg, -⟩ := exists_prod_hom_of_isHomLift (P := v) (Q := (affineTowerSpread Z e).obj y)
    σ.hom a χ (IsHomLift.map _ a) hχ
  have hg' : ((ofFunctor (coyoneda.obj (op (CommAlgCat.of k (MvPolynomial I k))))).prod Z).p.map g =
      σ.hom := congrArg Subtype.val hg
  have h := (isDirectImageAt_colourPullback (affineTowerSpread Z e) g (σ := σ.hom)
    (hg := hg' ▸ IsHomLift.map _ g) (φ := σ.inv.hom) (ConcreteCategory.bijective_of_isIso σ.inv)
    (congrArg CommAlgCat.Hom.hom σ.hom_inv_id)).comp hT
  have hφ : σ.inv.hom.comp ψ.hom = φ.hom :=
    congrArg CommAlgCat.Hom.hom ((Iso.comp_inv_eq σ).2 hσ.symm)
  rw [zero_add] at h
  exact hφ ▸ h

end Spread

end SatakeTheory.MainEquivalence

end
