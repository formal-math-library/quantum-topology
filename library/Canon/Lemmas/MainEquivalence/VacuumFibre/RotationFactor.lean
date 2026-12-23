import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.SatakeTheory.Parabolic.Attractor
import Canon.LanglandsStatement.RootSection
import Canon.MainEquivalence.RotatedBundle

/-!
# Square roots at rotated bundles

A square root of the pulled back line on the bundles with a fixed torus bundle gives a root of the
line at each such bundle.  If the bundle is rotated by a point of the torus, then the root stays and
its pairing changes by a unit.  Over a polynomial ring and for a cocharacter this unit is an even
power of the variable, as soon as the torus acts on the line by squares.

## Main definitions

* `SatakeTheory.MainEquivalence.rotateMap`: maps of rotated bundles.
* `SatakeTheory.MainEquivalence.IsRotationFactor`: the unit by which the pairing changes.
* `SatakeTheory.MainEquivalence.IsRotationFactor.rootMap`: the map of square roots given by a root of
  this unit.

## Main results

* `SatakeTheory.MainEquivalence.exists_isRotationFactor_zpow`: the unit for a cocharacter.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsStatement ClassicalLanglands DerivedGeometry LaurentPolynomial BunUnipotent
  BunUnipotent.Cospan
open Multiplicative (ofAdd)
open SatakeTheory.Parabolic (cocharacterPoint)

namespace SatakeTheory.MainEquivalence

section Pairings

variable {R N Q : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
  [Module.Invertible R Q] {f g : N →ₗ[R] N →ₗ[R] Q}

/-- Two isomorphisms of the square of an invertible module with another differ by a unit. -/
theorem exists_unit_pairing_eq [Module.Invertible R N]
    (hf : Function.Surjective (TensorProduct.lift f))
    (hg : Function.Surjective (TensorProduct.lift g)) :
    ∃ c : Rˣ, ∀ x y, f x y = (c : R) • g x y := by
  let f' := LinearEquiv.ofBijective _ (Module.Invertible.bijective_of_surjective hf)
  let g' := LinearEquiv.ofBijective _ (Module.Invertible.bijective_of_surjective hg)
  obtain ⟨c, hc⟩ := (Module.Invertible.toModuleEnd_bijective (R := R) (M := Q)).2
    (g'.symm.trans f').toLinearMap
  obtain ⟨d, hd⟩ := (Module.Invertible.toModuleEnd_bijective (R := R) (M := Q)).2
    (f'.symm.trans g').toLinearMap
  have hc' (z : Q) : c • z = f' (g'.symm z) := LinearMap.congr_fun hc z
  have hd' (z : Q) : d • z = g' (f'.symm z) := LinearMap.congr_fun hd z
  have h : c * d = 1 := FaithfulSMul.eq_of_smul_eq_smul (α := Q) fun z => by
    rw [mul_smul, hd', hc', g'.symm_apply_apply, f'.apply_symm_apply, one_smul]
  refine ⟨⟨c, d, h, (mul_comm _ _).trans h⟩, fun x y => ?_⟩
  have e : g' (x ⊗ₜ y) = g x y := rfl
  have e' : f' (x ⊗ₜ y) = f x y := rfl
  rw [← e, ← e', hc', g'.symm_apply_apply]

/-- Scalars that act in the same way on the values of a pairing at a set that spans are equal. -/
theorem eq_of_forall_smul_pairing_eq (hf : Function.Surjective (TensorProduct.lift f)) {s : Set N}
    (hs : Submodule.span R s = ⊤) {c d : R} (h : ∀ x ∈ s, ∀ y ∈ s, c • f x y = d • f x y) :
    c = d := by
  have e : c • f = d • f :=
    LinearMap.ext_on hs fun x hx => LinearMap.ext_on hs fun y hy => h x hx y hy
  refine FaithfulSMul.eq_of_smul_eq_smul (α := Q) fun z => ?_
  obtain ⟨w, rfl⟩ := hf z
  induction w with
  | zero => simp
  | tmul x y => exact LinearMap.congr_fun (LinearMap.congr_fun e x) y
  | add x y hx hy => rw [map_add, smul_add, smul_add, hx, hy]

end Pairings

section Laurent

variable {k : Type*} [Field k]

/-- The units of the Laurent polynomials over a polynomial ring are the monomials with constant
coefficients. -/
theorem exists_eq_C_mul_T {A : Type*} [CommRing A] [Algebra k A] {n : ℕ} {x : Fin n → A}
    (hx : Function.Bijective (MvPolynomial.aeval (R := k) x)) {f : A[T;T⁻¹]} (hf : IsUnit f) :
    ∃ (c : kˣ) (N : ℤ), f = C (algebraMap k A c) * T N := by
  let e := AlgEquiv.ofBijective _ hx
  have : IsDomain A := e.symm.injective.isDomain e.symm.toRingHom
  obtain ⟨N, a, ha, rfl⟩ := isUnit_iff_exists_C_mul_T.1 hf
  obtain ⟨r, hr, h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (ha.map e.symm)
  refine ⟨hr.unit, N, ?_⟩
  rw [IsUnit.unit_spec, ← e.commutes, MvPolynomial.algebraMap_eq, ← h, e.apply_symm_apply]

/-- Maps out of the Laurent polynomials are given by their values at constants and the variable. -/
theorem exists_algHom_laurent {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (u : Bˣ) :
    ∃ g : A[T;T⁻¹] →ₐ[k] B, (∀ a, g (C a) = f a) ∧ ∀ n, g (T n) = (u ^ n : Bˣ) :=
  ⟨{ eval₂ f.toRingHom u with commutes' := fun c => (eval₂_C _ _ _).trans (f.commutes c) },
    eval₂_C f.toRingHom u, eval₂_T f.toRingHom u⟩

/-- A homomorphism of the units of an algebraically closed field whose square is a monomial is a
power. -/
theorem exists_eq_zpow [IsAlgClosed k] [CharZero k] {g : kˣ →* kˣ} {c : kˣ} {N : ℤ}
    (h : ∀ σ, g σ * g σ = c * σ ^ N) : c = 1 ∧ ∃ q : ℤ, N = 2 * q ∧ ∀ σ, g σ = σ ^ q := by
  obtain rfl : c = 1 := by simpa using (h 1).symm
  refine ⟨rfl, ?_⟩
  have hN : Even N := by
    by_contra hN
    have h1 := h (-1)
    rw [← map_mul, neg_mul_neg, one_mul, map_one, one_mul,
      (Int.not_even_iff_odd.1 hN).neg_one_zpow] at h1
    exact one_ne_zero (self_eq_neg.1 (congrArg Units.val h1))
  obtain ⟨q, hq⟩ := hN.two_dvd
  refine ⟨q, hq, fun σ => ?_⟩
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (σ : k) two_pos
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    exact σ.ne_zero (by simpa using hρ.symm)
  obtain rfl : Units.mk0 ρ hρ0 ^ 2 = σ := Units.ext (by simpa using hρ)
  rw [map_pow, sq, h, one_mul, hq, zpow_mul, zpow_ofNat]

end Laurent

section Roots

variable {k : Type u} [CommRing k]

/-- Multiplication by a unit, between two pairings on one root that differ by its square. -/
def scaledRoot {X : ClassicalPrestack k} {L : StackLine X} (A : SquareRootPoint L)
    {q : A.root →ₗ[X.p.obj A.point] A.root →ₗ[X.p.obj A.point] L.module A.point}
    (hq : Function.Surjective (TensorProduct.lift q)) (d : (X.p.obj A.point)ˣ)
    (h : ∀ x y, q x y = (d * d : X.p.obj A.point) • A.square x y) :
    (⟨A.point, A.root, A.invertible, q, hq⟩ : SquareRootPoint L) ⟶ A where
  point := 𝟙 _
  root := (LinearMap.lsmul (X.p.obj A.point) A.root d).toAddMonoidHom
  root_smul r x := by simp [smul_smul]
  span_range_root := by
    refine (congrArg _ (Set.range_eq_univ.2 fun y =>
      ⟨((d⁻¹ : (X.p.obj A.point)ˣ) : X.p.obj A.point) • y, ?_⟩)).trans Submodule.span_univ
    simp [smul_smul]
  map_square x y := by simp [h, L.map_id, smul_smul]

/-- A map of algebras that fixes the values of another fixes its values on tensor products. -/
theorem rTensor_rTensor {A B : CommAlgCat.{u} k} (M : ModuleCat.{u} k) {f : A ⟶ B} {g : B ⟶ B}
    (h : f ≫ g = f) (y : TensorProduct k A M) :
    g.hom.toLinearMap.rTensor M (f.hom.toLinearMap.rTensor M y) =
      f.hom.toLinearMap.rTensor M y := by
  induction y with
  | zero => simp only [map_zero]
  | tmul a m =>
    have e : g.hom (f.hom a) = f.hom a := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) a
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, e]
  | add y z hy hz => simp only [map_add, hy, hz]

end Roots

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup X}

/-- A map of bundles with a fixed torus bundle, between rotations by corresponding points of the
torus. -/
def rotateMap {a b : BunUnipotentPoint P X F} (m : a ⟶ b) {t : Multiplicative Λ →* a.borel.algebra}
    {t' : Multiplicative Λ →* b.borel.algebra} (h : ∀ x, m.borel.map (t x) = t' x) :
    a.rotate t ⟶ b.rotate t' where
  borel := m.borel
  group := m.group
  group_map := m.group_map
  hom_toGroup := m.hom_toGroup
  hom_toFixed := by
    have e : affineMap m.borel.map ≫ charPoint t = charPoint t' :=
      (affineMap_charPoint m.borel.map t).trans (congrArg charPoint (MonoidHom.ext h))
    have w := m.borel.torsor.isPullback.w
    simp only [BunUnipotentPoint.rotate, comp_lift_assoc, m.hom_toFixed]
    rw [reassoc_of% w, whiskerLeft_snd_assoc, ← e]

/-- A bundle has a value at each point of its parameter space over the field. -/
theorem exists_hom_of_algHom (a : BunUnipotentPoint P X F) (f : a.borel.algebra →ₐ[k] k) :
    ∃ (b : BunUnipotentPoint P X F) (φ : a ⟶ b),
      Function.Injective (algebraMap k b.borel.algebra) ∧
        ∀ y, φ.borel.map y = algebraMap k b.borel.algebra (f y) := by
  let π := BunUnipotentPoint.toAlgebra P X F
  obtain ⟨b, φ, h⟩ := a.exists_lift (CommAlgCat.ofHom f : a.borel.algebra ⟶ CommAlgCat.of k k)
  obtain ⟨j, hj⟩ : ∃ j : CommAlgCat.of k k ≅ b.borel.algebra,
      φ.borel.map = CommAlgCat.ofHom f ≫ j.hom :=
    ⟨eqToIso (IsHomLift.codomain_eq π (CommAlgCat.ofHom f) φ).symm,
      (IsHomLift.fac' π (CommAlgCat.ofHom f) φ).trans (Category.id_comp _)⟩
  have hj' (y : k) : j.hom y = algebraMap k b.borel.algebra y := j.hom.hom.commutes y
  refine ⟨b, φ, fun y z h => ?_, fun y => ?_⟩
  · rw [← hj', ← hj'] at h
    exact (CommAlgCat.algEquivOfIso j).injective h
  · rw [hj, ← hj']
    rfl

variable {L : StackLine (bunStack X P.ambientGroup)} {M : ModuleCat.{u} k} [Module.Invertible k M]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F) M).tensor
    (StackLine.constant (bunUnipotentStack P X F) M))
      (L.pullback (bunUnipotentToBunGroup P X F)))

/-- The pairing of the square root at a bundle changes by the factor `c` if the bundle is
rotated. -/
def IsRotationFactor (a : BunUnipotentPoint P X F) (t : Multiplicative Λ →* a.borel.algebra)
    (c : a.borel.algebra) : Prop :=
  let A : SquareRootPoint L := (rootSection (bunUnipotentToBunGroup P X F) i).obj a
  ∀ x y : A.root,
    SquareRootPoint.square (L := L)
        ((rootSection (bunUnipotentToBunGroup P X F) i).obj (a.rotate t)) x y =
      (show (bunStack X P.ambientGroup).p.obj A.point from c) • A.square x y

/-- The pairing changes by a unit. -/
theorem exists_isRotationFactor (a : BunUnipotentPoint P X F)
    (t : Multiplicative Λ →* a.borel.algebra) :
    ∃ c : a.borel.algebraˣ, IsRotationFactor i a t c := by
  let A : SquareRootPoint L := (rootSection (bunUnipotentToBunGroup P X F) i).obj a
  have := A.invertible
  exact exists_unit_pairing_eq (R := (bunStack X P.ambientGroup).p.obj A.point) (N := A.root)
    (Q := L.module A.point) (SquareRootPoint.square_surjective
      ((rootSection (bunUnipotentToBunGroup P X F) i).obj (a.rotate t))) A.square_surjective

variable {i}

/-- **The factor of a rotation is the action of the torus on the line** at a bundle that is
isomorphic to its rotation. -/
theorem IsRotationFactor.map_eq {a b : BunUnipotentPoint P X F} (φ : a ⟶ b)
    {t : Multiplicative Λ →* a.borel.algebra} {t' : Multiplicative Λ →* b.borel.algebra}
    (h : ∀ x, φ.borel.map (t x) = t' x) {c : a.borel.algebra} (hc : IsRotationFactor i a t c)
    (u : b ⟶ b.rotate t') (hu : u.borel.map = 𝟙 b.borel.algebra)
    {g : (bunStack X P.ambientGroup).p.obj b.groupPoint}
    (hg : ∀ y : L.module b.groupPoint, L.map u.group y = g • y) : φ.borel.map c = g := by
  let Q := rootSection (bunUnipotentToBunGroup P X F) i
  let A : SquareRootPoint L := Q.obj a
  let B : SquareRootPoint L := Q.obj b
  let φ' : A ⟶ B := Q.map φ
  let u' : B ⟶ Q.obj (b.rotate t') := Q.map u
  have hu' (x : B.root) : u'.root x = x := by
    have h (f : b.borel.algebra ⟶ b.borel.algebra) (hf : f = 𝟙 _)
        (x : TensorProduct k b.borel.algebra M) : f.hom.toLinearMap.rTensor M x = x := by
      subst hf
      exact LinearMap.congr_fun (LinearMap.rTensor_id M b.borel.algebra) x
    exact h u.borel.map hu x
  rw [← φ.group_map]
  refine eq_of_forall_smul_pairing_eq (R := (bunStack X P.ambientGroup).p.obj B.point)
    B.square_surjective φ'.span_range_root ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have h₁ : L.map φ.group (A.square x y) = B.square (φ'.root x) (φ'.root y) := φ'.map_square x y
  have h₂ := u'.map_square (φ'.root x) (φ'.root y)
  have h₃ := SquareRootPoint.Hom.map_square (L := L) (Q.map (rotateMap φ h)) x y
  rw [hu', hu'] at h₂
  exact (congrArg (((bunStack X P.ambientGroup).p.map φ.group).hom c • ·) h₁.symm).trans
    ((L.map_smul φ.group c (A.square x y)).symm.trans
      ((congrArg (L.map φ.group) (hc x y).symm).trans (h₃.trans (h₂.symm.trans (hg _)))))

/-- The map from the square root at a rotated bundle, if the pairing changes by a square. -/
def IsRotationFactor.rootMap {a : BunUnipotentPoint P X F}
    {t : Multiplicative Λ →* a.borel.algebra} {d : a.borel.algebraˣ}
    (h : IsRotationFactor i a t (d * d)) :
    (rootSection (bunUnipotentToBunGroup P X F) i).obj (a.rotate t) ⟶
      (rootSection (bunUnipotentToBunGroup P X F) i).obj a :=
  scaledRoot ((rootSection (bunUnipotentToBunGroup P X F) i).obj a : SquareRootPoint L)
    (q := SquareRootPoint.square (L := L)
      ((rootSection (bunUnipotentToBunGroup P X F) i).obj (a.rotate t)))
    (SquareRootPoint.square_surjective (L := L)
      ((rootSection (bunUnipotentToBunGroup P X F) i).obj (a.rotate t))) d h

/-- An endomorphism of a bundle that fixes the unit and the values of a map to the rotated bundle
commutes with the map of the square roots, up to an automorphism of the source. -/
theorem IsRotationFactor.comp_rootMap {a b : BunUnipotentPoint P X F}
    {t : Multiplicative Λ →* b.borel.algebra} {d : b.borel.algebraˣ}
    (h : IsRotationFactor i b t (d * d)) (s : a ⟶ b.rotate t) {τ : b ⟶ b}
    (hd : τ.borel.map (d : b.borel.algebra) = d) (hs : s.borel.map ≫ τ.borel.map = s.borel.map)
    (c : (rootSection (bunUnipotentToBunGroup P X F) i).obj a ⟶
      (rootSection (bunUnipotentToBunGroup P X F) i).obj a)
    (hc : s.group ≫ τ.group = SquareRootPoint.Hom.point (L := L) c ≫ s.group)
    (hc' : SquareRootPoint.Hom.root (L := L) c = AddMonoidHom.id _) :
    ((rootSection (bunUnipotentToBunGroup P X F) i).map s ≫ h.rootMap) ≫
      (rootSection (bunUnipotentToBunGroup P X F) i).map τ =
        c ≫ (rootSection (bunUnipotentToBunGroup P X F) i).map s ≫ h.rootMap := by
  refine SquareRootPoint.Hom.ext ?_ (AddMonoidHom.ext fun y => ?_)
  · let σ : a.groupPoint ⟶ b.groupPoint := s.group
    have e : σ ≫ 𝟙 b.groupPoint = σ := Category.comp_id σ
    exact (congrArg (· ≫ τ.group) e).trans (hc.trans (congrArg (_ ≫ ·) e.symm))
  · let Q := rootSection (bunUnipotentToBunGroup P X F) i
    let A : SquareRootPoint L := Q.obj a
    let B : SquareRootPoint L := Q.obj b
    let τ' : B ⟶ B := Q.map τ
    let s₁ : A ⟶ (Q.obj (b.rotate t) : SquareRootPoint L) := Q.map s
    let s' : A.root →+ B.root := s₁.root
    let d' : (bunStack X P.ambientGroup).p.obj B.point := (d : b.borel.algebra)
    have e₁ : τ'.root (d' • s' y) = d' • τ'.root (s' y) := (τ'.root_smul d' (s' y)).trans
      (congrArg (· • τ'.root (s' y)) ((DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom τ.group_map)
        (d : b.borel.algebra)).trans hd))
    have e₂ : τ'.root (s' y) = s' y := rTensor_rTensor M hs y
    have e₃ : SquareRootPoint.Hom.root (L := L) c y = y := DFunLike.congr_fun hc' y
    exact e₁.trans ((congrArg (d' • ·) e₂).trans (congrArg (fun y => d' • s' y) e₃.symm))

/-- **The factor of the rotation by a cocharacter** over a polynomial ring is an even power of the
variable, if the torus acts on the line by the square of a character. -/
theorem exists_isRotationFactor_zpow [CharZero k] {a b : BunUnipotentPoint P X F} {n : ℕ}
    {x : Fin n → a.borel.algebra} (hx : Function.Bijective (MvPolynomial.aeval (R := k) x))
    (m : a ⟶ b) (e : a.borel.algebra[T;T⁻¹] ≃ₐ[k] b.borel.algebra)
    (hm : ∀ y, m.borel.map y = e (C y)) (l : Λ →+ ℤ)
    (s : a ⟶ b.rotate (e.toAlgHom.toMonoidHom.comp (cocharacterPoint l _))) (j : Fin n → ℤ)
    (hs : ∀ q, s.borel.map (x q) = e (.single (j q) (x q))) (r : (Multiplicative Λ →* kˣ) →* kˣ)
    (hr : ∀ (a : BunUnipotentPoint P X F) (t : Multiplicative Λ →* kˣ) (u : a ⟶ a.rotate
      ((algebraMap k a.borel.algebra).toMonoidHom.comp ((Units.coeHom k).comp t))),
      u.borel.map = 𝟙 a.borel.algebra → ∀ y : L.module a.groupPoint, L.map u.group y =
        algebraMap k ((bunStack X P.ambientGroup).p.obj a.groupPoint) (r t * r t : kˣ) • y) :
    ∃ q : ℤ, IsRotationFactor i b (e.toAlgHom.toMonoidHom.comp (cocharacterPoint l _))
      (e (T q) * e (T q)) ∧ ∀ (σ : kˣ) (t : Multiplicative Λ →* kˣ),
        (∀ β, t (ofAdd β) = σ ^ l β) → r t = σ ^ q := by
  let t : Multiplicative Λ →* b.borel.algebra := e.toAlgHom.toMonoidHom.comp (cocharacterPoint l _)
  obtain ⟨c, hc⟩ := exists_isRotationFactor i b t
  obtain ⟨c₀, N, hcN⟩ := exists_eq_C_mul_T hx (c.isUnit.map e.symm)
  rw [e.symm_apply_eq] at hcN
  let v : kˣ →* Multiplicative Λ →* kˣ :=
    l.toMultiplicative.compHom'.comp (zpowersMulHom kˣ).toMonoidHom
  have hg (σ : kˣ) : r.comp v σ * r.comp v σ = c₀ * σ ^ N := by
    let ε := AlgEquiv.ofBijective _ hx
    obtain ⟨f, hf, hf'⟩ := exists_algHom_laurent ((MvPolynomial.aeval (0 : Fin n → k)).comp
      (ε.symm : a.borel.algebra →ₐ[k] MvPolynomial (Fin n) k)) σ
    obtain ⟨a₀, φ, hinj, hφ⟩ := exists_hom_of_algHom b (f.comp (e.symm : b.borel.algebra →ₐ[k] _))
    have hφ' (y : a.borel.algebra[T;T⁻¹]) : φ.borel.map (e y) = algebraMap k _ (f y) :=
      (hφ _).trans (congrArg (fun z => algebraMap k _ (f z)) (e.symm_apply_apply y))
    have hx₀ (q : Fin n) : f (C (x q)) = 0 := by
      have : ε.symm (x q) = .X q := by simp [ε, AlgEquiv.symm_apply_eq]
      rw [hf]
      exact (congrArg (MvPolynomial.aeval (0 : Fin n → k)) this).trans (by simp)
    have hφt (β : Multiplicative Λ) : φ.borel.map (t β) =
        (algebraMap k a₀.borel.algebra).toMonoidHom.comp ((Units.coeHom k).comp (v σ)) β :=
      (hφ' _).trans (congrArg (algebraMap k _) (hf' _))
    have hmap : m.borel.map ≫ φ.borel.map = s.borel.map ≫ φ.borel.map :=
      CommAlgCat.hom_ext ((AlgHom.cancel_right hx.2).1 (MvPolynomial.algHom_ext fun q => by
        have h₁ : φ.borel.map (m.borel.map (x q)) = 0 := by rw [hm, hφ', hx₀, map_zero]
        have h₂ : φ.borel.map (s.borel.map (x q)) = 0 := by
          rw [hs, hφ', single_eq_C_mul_T, map_mul, hx₀, zero_mul, map_zero]
        change φ.borel.map (m.borel.map (MvPolynomial.aeval x (.X q))) =
          φ.borel.map (s.borel.map (MvPolynomial.aeval x (.X q)))
        rw [MvPolynomial.aeval_X, h₁, h₂]))
    obtain ⟨u, ⟨hu, -⟩, -⟩ := (bunUnipotentStack P X F).existsUnique_factor
      (m ≫ φ) (s ≫ rotateMap φ hφt) (𝟙 a₀.borel.algebra) ((Category.comp_id _).trans hmap)
    refine Units.ext (hinj ?_)
    have h₁ := (hc.map_eq φ hφt u hu (hr a₀ (v σ) u hu)).symm
    rw [hcN, hφ', map_mul, hf, hf', AlgHom.commutes] at h₁
    exact h₁
  obtain ⟨rfl, q, rfl, hq⟩ := exists_eq_zpow hg
  refine ⟨q, ?_, fun σ t ht => (congrArg r (MonoidHom.ext fun β => ht β.toAdd)).trans (hq σ)⟩
  rw [Units.val_one, map_one, map_one, one_mul, two_mul, T_add, map_mul] at hcN
  exact hcN ▸ hc

end SatakeTheory.MainEquivalence

end
