import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroupPoints
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Affine groups acting on affine schemes

A coaction of a commutative Hopf algebra `H` on a commutative algebra `A` by maps of algebras is the
same as an action of the functor of points of `Spec H` on that of `Spec A`.  The multiplicative
group acts in this way on the line, and over a field this action has two orbits.

## Main definitions

* `SatakeTheory.DerivedFoundations.AffineCoaction k H A`: the coactions.
* `SatakeTheory.DerivedFoundations.affineAction c`: the action of a coaction.
* `SatakeTheory.DerivedFoundations.lineCoaction k`: the coaction `x ↦ t ⊗ x`.

## Main results

* `SatakeTheory.DerivedFoundations.existsUnique_affineAction_eq`: every action comes from exactly one
  coaction.
* `SatakeTheory.DerivedFoundations.exists_lineAction_eq_iff`: the orbits of the line.

## See more

* J. C. Jantzen, *Representations of algebraic groups*, I.2.8
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra Opposite TensorProduct
open Algebra.TensorProduct (includeLeft includeRight map productMap)

namespace SatakeTheory.DerivedFoundations

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (A : Type u) [CommRing A] [Algebra k A]

/-- A coaction of a Hopf algebra on an algebra by a map of algebras. -/
@[ext]
structure AffineCoaction where
  /-- The coaction. -/
  coact : A →ₐ[k] H ⊗[k] A
  /-- The counit law. -/
  counit_coact : (productMap ((Algebra.ofId k A).comp (Bialgebra.counitAlgHom k H))
    (AlgHom.id k A)).comp coact = AlgHom.id k A
  /-- The law of associativity. -/
  comul_coact : (map (Bialgebra.comulAlgHom k H) (AlgHom.id k A)).comp coact =
    (Algebra.TensorProduct.assoc k k k H H A).symm.toAlgHom.comp
      ((map (AlgHom.id k H) coact).comp coact)

variable {k H A}

section Translate

variable {R : Type*} [CommRing R] [Algebra k R]

/-- The map of algebras of the translate of a point. -/
def translate (c : A →ₐ[k] H ⊗[k] A) (g : H →ₐ[k] R) (x : A →ₐ[k] R) : A →ₐ[k] R :=
  (productMap g x).comp c

/-- Translates commute with maps of algebras. -/
theorem comp_translate (c : A →ₐ[k] H ⊗[k] A) {S : Type*} [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (g : H →ₐ[k] R) (x : A →ₐ[k] R) :
    f.comp (translate c g x) = translate c (f.comp g) (f.comp x) :=
  congrArg (AlgHom.comp · c) (show f.comp (productMap g x) = _ by ext <;> simp)

/-- The coaction is the translate of the tautological point of `A` by that of `H`. -/
theorem translate_include (c : A →ₐ[k] H ⊗[k] A) :
    translate c includeLeft includeRight = c :=
  (congrArg (AlgHom.comp · c) (show productMap _ _ = AlgHom.id k (H ⊗[k] A) by ext <;> simp)).trans
    (AlgHom.id_comp c)

/-- The translate by the unit. -/
theorem translate_one (c : AffineCoaction k H A) (x : A →ₐ[k] R) :
    translate c.coact ((Algebra.ofId k R).comp (Bialgebra.counitAlgHom k H)) x = x :=
  (congrArg (AlgHom.comp · c.coact) (show _ = x.comp (productMap _ _) by ext <;> simp)).trans
    ((congrArg x.comp c.counit_coact).trans (AlgHom.comp_id x))

/-- Three maps of algebras on the two bracketings of a tensor product. -/
theorem productMap_comp_assoc_symm (g h : H →ₐ[k] R) (x : A →ₐ[k] R) :
    (productMap (productMap g h) x).comp (Algebra.TensorProduct.assoc k k k H H A).symm.toAlgHom =
      productMap g (productMap h x) := by
  ext a
  · change productMap (productMap g h) x ((Algebra.TensorProduct.assoc k k k H H A).symm
      (a ⊗ₜ[k] ((1 : H) ⊗ₜ[k] (1 : A)))) = g a * (h 1 * x 1)
    rw [Algebra.TensorProduct.assoc_symm_tmul]
    exact mul_assoc _ _ _
  · change productMap (productMap g h) x ((Algebra.TensorProduct.assoc k k k H H A).symm
      ((1 : H) ⊗ₜ[k] (a ⊗ₜ[k] (1 : A)))) = g 1 * (h a * x 1)
    rw [Algebra.TensorProduct.assoc_symm_tmul]
    exact mul_assoc _ _ _
  · change productMap (productMap g h) x ((Algebra.TensorProduct.assoc k k k H H A).symm
      ((1 : H) ⊗ₜ[k] ((1 : H) ⊗ₜ[k] a))) = g 1 * (h 1 * x a)
    rw [Algebra.TensorProduct.assoc_symm_tmul]
    exact mul_assoc _ _ _

/-- The translate by a product. -/
theorem translate_mul (c : AffineCoaction k H A) (g h : H →ₐ[k] R) (x : A →ₐ[k] R) :
    translate c.coact ((productMap g h).comp (Bialgebra.comulAlgHom k H)) x =
      translate c.coact g (translate c.coact h x) := by
  have h₁ := congrArg (AlgHom.comp (productMap (productMap g h) x)) c.comul_coact
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, productMap_comp_assoc_symm,
    ← AlgHom.comp_assoc] at h₁
  refine (congrArg (AlgHom.comp · c.coact) ?_).trans
    (h₁.trans (congrArg (AlgHom.comp · c.coact) ?_))
  · ext <;> simp
  · ext <;> simp [translate]

end Translate

/-- The action of `Spec H` on `Spec A` given by a coaction: a point `g` takes a point `x` of `A` to
the map with `a ↦ g (a₁) x (a₂)`. -/
def affineAction (c : AffineCoaction k H A) : ActedFunctor (affineGroupFunctor k H) where
  space := coyoneda.obj (op (CommAlgCat.of k A))
  act _ :=
    { toFun g x := CommAlgCat.ofHom (translate c.coact (algHom g) x.hom)
      map_one' := funext fun x => CommAlgCat.hom_ext (translate_one c x.hom)
      map_mul' g h := funext fun x => CommAlgCat.hom_ext <|
        (congrArg (translate c.coact · x.hom) (algHom_mul g h)).trans (translate_mul c _ _ x.hom) }
  natural f g x := CommAlgCat.hom_ext (comp_translate c.coact f.hom (algHom g) x.hom)

/-- The translate of a point. -/
theorem affineAction_act (c : AffineCoaction k H A) {R : CommAlgCat.{u} k} (g : Points k H R)
    (x : CommAlgCat.of k A ⟶ R) :
    ((affineAction c).act R g x : CommAlgCat.of k A ⟶ R).hom =
      translate c.coact (algHom g) x.hom :=
  rfl

/-- Actions on one functor are equal when their maps are. -/
theorem actedFunctor_mk_congr {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {X : CommAlgCat.{u} k ⥤ Type u}
    {act act' : ∀ R, G.obj R →* Function.End (X.obj R)} (natural natural')
    (h : act = act') : (⟨X, act, natural⟩ : ActedFunctor G) = ⟨X, act', natural'⟩ := by
  subst h
  rfl

/-- Every action of `Spec H` on the functor of points of `Spec A` comes from exactly one
coaction. -/
theorem existsUnique_affineAction_eq (F : ActedFunctor (affineGroupFunctor k H))
    (hF : F.space = coyoneda.obj (op (CommAlgCat.of k A))) :
    ∃! c : AffineCoaction k H A, affineAction c = F := by
  obtain ⟨space, act, natural⟩ := F
  subst hF
  let T : CommAlgCat.{u} k := CommAlgCat.of k (H ⊗[k] A)
  let g₀ : Points k H T := Points.ofAlgHom k H includeLeft
  let x₀ : CommAlgCat.of k A ⟶ T := CommAlgCat.ofHom includeRight
  let a {R : CommAlgCat.{u} k} (g : Points k H R) (x : CommAlgCat.of k A ⟶ R) :
    CommAlgCat.of k A ⟶ R := act R g x
  let c₀ : A →ₐ[k] H ⊗[k] A := (a g₀ x₀).hom
  have key {R : CommAlgCat.{u} k} (g : Points k H R) (x : CommAlgCat.of k A ⟶ R) :
      (a g x).hom = translate c₀ (algHom g) x.hom := by
    let f : T ⟶ R := CommAlgCat.ofHom (productMap (algHom g) x.hom)
    have h₁ : a g₀ x₀ ≫ f = a (pointsMap k H f.hom g₀) (x₀ ≫ f) := natural f g₀ x₀
    have h₂ : pointsMap k H f.hom g₀ = g := algHom_injective
      (Algebra.TensorProduct.productMap_left (algHom g) x.hom)
    have h₃ : x₀ ≫ f = x := CommAlgCat.hom_ext
      (Algebra.TensorProduct.productMap_right (algHom g) x.hom)
    rw [h₂, h₃] at h₁
    exact (congrArg CommAlgCat.Hom.hom h₁).symm
  have one {R : CommAlgCat.{u} k} (x : CommAlgCat.of k A ⟶ R) : a 1 x = x :=
    congrFun (map_one (act R)) x
  have mul {R : CommAlgCat.{u} k} (g h : Points k H R) (x : CommAlgCat.of k A ⟶ R) :
      a (g * h) x = a g (a h x) := congrFun (map_mul (act R) g h) x
  have counit : translate c₀ ((Algebra.ofId k A).comp (Bialgebra.counitAlgHom k H))
      (AlgHom.id k A) = AlgHom.id k A :=
    (key 1 (𝟙 (CommAlgCat.of k A))).symm.trans (congrArg CommAlgCat.Hom.hom (one _))
  have comul : (map (Bialgebra.comulAlgHom k H) (AlgHom.id k A)).comp c₀ =
      (Algebra.TensorProduct.assoc k k k H H A).symm.toAlgHom.comp
        ((map (AlgHom.id k H) c₀).comp c₀) := by
    let g : H →ₐ[k] (H ⊗[k] H) ⊗[k] A := includeLeft.comp includeLeft
    let h : H →ₐ[k] (H ⊗[k] H) ⊗[k] A := includeLeft.comp includeRight
    let x : A →ₐ[k] (H ⊗[k] H) ⊗[k] A := includeRight
    have h₁ : translate c₀ ((productMap g h).comp (Bialgebra.comulAlgHom k H)) x =
        translate c₀ g (translate c₀ h x) := by
      let R : CommAlgCat.{u} k := CommAlgCat.of k ((H ⊗[k] H) ⊗[k] A)
      let y : CommAlgCat.of k A ⟶ R := CommAlgCat.ofHom x
      have h₂ := congrArg CommAlgCat.Hom.hom
        (mul (R := R) (Points.ofAlgHom k H g) (Points.ofAlgHom k H h) y)
      rw [key, key, key, algHom_mul, algHom_ofAlgHom, algHom_ofAlgHom] at h₂
      exact h₂
    have h₂ : productMap (productMap g h) x = AlgHom.id k _ := by ext <;> simp [g, h, x]
    have h₃ : map (Bialgebra.comulAlgHom k H) (AlgHom.id k A) =
        productMap ((productMap g h).comp (Bialgebra.comulAlgHom k H)) x := by
      refine (AlgHom.id_comp _).symm.trans ((congrArg (AlgHom.comp · _) h₂.symm).trans ?_)
      ext <;> simp
    have h₄ : (Algebra.TensorProduct.assoc k k k H H A).symm.toAlgHom.comp
        (map (AlgHom.id k H) c₀) = productMap g ((productMap h x).comp c₀) := by
      have h₅ := productMap_comp_assoc_symm g h x
      rw [h₂, AlgHom.id_comp] at h₅
      rw [h₅]
      ext <;> simp
    exact (congrArg (AlgHom.comp · c₀) h₃).trans
      (h₁.trans (congrArg (AlgHom.comp · c₀) h₄).symm)
  refine ⟨⟨c₀, counit, comul⟩, ?_, fun c hc => AffineCoaction.ext ?_⟩
  · exact actedFunctor_mk_congr _ natural (funext fun R => MonoidHom.ext fun g =>
      funext fun x => CommAlgCat.hom_ext (key g x).symm)
  · have h := congrArg CommAlgCat.Hom.hom (congrFun (DFunLike.congr_fun
      (congrFun (eq_of_heq (ActedFunctor.mk.inj hc).2) T) g₀) x₀)
    exact (translate_include c.coact).symm.trans h

section Line

open Polynomial

variable (k) in
/-- The coaction of the multiplicative group on the line, `x ↦ t ⊗ x`. -/
def lineCoaction : AffineCoaction k (AddMonoidAlgebra k ℤ) k[X] where
  coact := aeval ((AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra k ℤ) ⊗ₜ[k] (X : k[X]))
  counit_coact := Polynomial.algHom_ext (by simp)
  comul_coact := Polynomial.algHom_ext (by simp)

/-- The multiplicative group multiplies the coordinate of a point of the line by a unit. -/
theorem translate_lineCoaction {R : Type*} [CommRing R] [Algebra k R]
    (g : AddMonoidAlgebra k ℤ →ₐ[k] R) (x : k[X] →ₐ[k] R) :
    translate (lineCoaction k).coact g x X = g (AddMonoidAlgebra.single 1 1) * x X := by
  simp [translate, lineCoaction]

/-- Over a field the multiplicative group has two orbits on the line, zero and the rest. -/
theorem exists_lineAction_eq_iff {K : Type u} [Field K] [Algebra k K]
    (x y : CommAlgCat.of k k[X] ⟶ CommAlgCat.of k K) :
    (∃ g, (affineAction (lineCoaction k)).act (CommAlgCat.of k K) g x = y) ↔
      (x.hom X = 0 ↔ y.hom X = 0) := by
  have h (g : Points k (AddMonoidAlgebra k ℤ) K) :
      (affineAction (lineCoaction k)).act (CommAlgCat.of k K) g x = y ↔
        (unitOfPoint g : K) * x.hom X = y.hom X := by
    refine ⟨fun h => ?_, fun h => CommAlgCat.hom_ext (Polynomial.algHom_ext ?_)⟩
    · exact (translate_lineCoaction (algHom g) x.hom).symm.trans
        (congrArg (fun z : CommAlgCat.of k k[X] ⟶ CommAlgCat.of k K => z.hom X) h)
    · exact (translate_lineCoaction (algHom g) x.hom).trans h
  refine ⟨fun ⟨g, hg⟩ => ?_, fun hxy => ?_⟩
  · rw [← (h g).1 hg, mul_eq_zero, or_iff_right (Units.ne_zero _)]
  · by_cases hx : x.hom X = 0
    · exact ⟨1, (h 1).2 (by rw [hx, hxy.1 hx, mul_zero])⟩
    · obtain ⟨g, hg⟩ := bijective_unitOfPoint (k := k).2
        (Units.mk0 _ (mt hxy.2 hx) * (Units.mk0 _ hx)⁻¹)
      exact ⟨g, (h g).2 (by rw [hg]; simp [hx])⟩

end Line

end SatakeTheory.DerivedFoundations
