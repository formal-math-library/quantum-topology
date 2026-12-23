import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Descent
import Canon.Lemmas.StatementNotions.AmpleGenerator.Cocycle
import Canon.Lemmas.StatementNotions.AmpleGenerator.ProjectiveLine
import Canon.Lemmas.StatementNotions.ModuliSpace.ScaledFunction

/-!
# Line bundles on tuples of functions up to units

On the stack of tuples of functions, read up to units, every line bundle is given by a power of the
units: it has a generator on affine space, from which all tuples come, and the two generators on
the product with the multiplicative group differ by a unit there.

## Main definitions

* `StatementNotions.ScaledFunction.universal k ι`: the coordinates of affine space.
* `StatementNotions.ScaledFunction.unitPair k ι`: these on the product with the multiplicative group.

## Main results

* `StatementNotions.ScaledFunction.exists_hasCocycle`: the line bundles on the stack.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace StackModule

noncomputable section

namespace StatementNotions

open Scheme.Modules hiding pullback

namespace ScaledFunction

variable {k ι : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {a b : ScaledFunction k ι}

/-- The scalars, as functions on a scheme over `k`. -/
def scalarHom (S : Over (Spec (CommRingCat.of k))) : k →+* Γ(S.left, ⊤) :=
  S.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

/-- Elements of a ring, as functions on its spectrum. -/
def ofRing (v : ι → R) : ScaledFunction k ι :=
  ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))),
    fun i => (Scheme.ΓSpecIso (CommRingCat.of R)).inv (v i)⟩

/-- A map to a spectrum is given by a map of rings. -/
theorem exists_toOfRing {v : ι → R} (ρ : R →+* Γ(a.base.left, ⊤))
    (hρ : ρ.comp (algebraMap k R) = scalarHom a.base) (u : Γ(a.base.left, ⊤)ˣ)
    (hu : ∀ i, ρ (v i) = u * a.val i) :
    ∃ f : a ⟶ ofRing v, f.unit = u ∧
      ∀ r, pullFunction f.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) = ρ r := by
  let g := a.base.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)
  have hg : g.appTop = (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom ρ := by
    simp [g]
  have hr (r : R) : g.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) = ρ r := by
    rw [hg]
    simp
  let g' : a.base ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    Over.homMk g <| ext_of_isAffine <| by
      have h : CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom ρ =
          (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ a.base.hom.appTop :=
        CommRingCat.hom_ext hρ
      refine (Scheme.Hom.comp_appTop _ _).trans ((congrArg (_ ≫ ·) hg).trans ?_)
      exact (Scheme.ΓSpecIso_naturality_assoc _ _).trans
        ((congrArg (_ ≫ ·) h).trans (Iso.hom_inv_id_assoc _ _))
  exact ⟨⟨g', u, fun i => (hr (v i)).trans (hu i)⟩, rfl, hr⟩

instance (v : ι → R) : IsAffine (ofRing (k := k) v).base.left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))

theorem pullFunction_scalarHom {S T : Over (Spec (CommRingCat.of k))} (f : S ⟶ T) (c : k) :
    pullFunction f (scalarHom T c) = scalarHom S c := by
  have h := congrArg (fun g => g.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) (Over.w f)
  rw [Scheme.Hom.comp_appTop] at h
  exact h

theorem scalarHom_ofRing (v : ι → R) (c : k) : scalarHom (ofRing (k := k) v).base c =
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv (algebraMap k R c) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))).symm c

/-- Maps to a spectrum are determined by the inverse images of the elements. -/
theorem hom_ofRing_ext {v : ι → R} {f g : a ⟶ ofRing v} (hu : f.unit = g.unit)
    (h : ∀ r, pullFunction f.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
      pullFunction g.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) : f = g := by
  refine ScaledFunction.Hom.ext (Over.OverMorphism.ext (ext_of_isAffine ?_)) hu
  refine (Iso.cancel_iso_inv_left (Scheme.ΓSpecIso (CommRingCat.of R)) _ _).1 ?_
  exact CommRingCat.hom_ext (RingHom.ext h)

variable (k ι) in
/-- The coordinates of affine space. -/
def universal : ScaledFunction k ι :=
  ofRing (R := MvPolynomial ι k) MvPolynomial.X

variable (a) in
/-- For every unit there is one map to affine space. -/
theorem existsUnique_toUniversal (u : Γ(a.base.left, ⊤)ˣ) :
    ∃! f : a ⟶ universal k ι, f.unit = u := by
  obtain ⟨f, hf, hρ⟩ := exists_toOfRing (a := a) (v := (MvPolynomial.X : ι → MvPolynomial ι k))
    (MvPolynomial.eval₂Hom (scalarHom a.base) fun i => u * a.val i)
    (RingHom.ext fun c => MvPolynomial.eval₂Hom_C _ _ c) u fun i => MvPolynomial.eval₂Hom_X' _ _ i
  have key (g : a ⟶ universal k ι) (hg : g.unit = u) :
      (pullFunction g.map).comp (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι k))).inv.hom =
        MvPolynomial.eval₂Hom (scalarHom a.base) fun i => u * a.val i := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · exact (congrArg _ (scalarHom_ofRing _ c).symm).trans ((pullFunction_scalarHom g.map c).trans
        (MvPolynomial.eval₂Hom_C _ _ c).symm)
    · exact (g.pull_val i).trans ((congrArg (fun w => w.val * a.val i) hg).trans
        (MvPolynomial.eval₂Hom_X' _ (fun i => u * a.val i) i).symm)
  exact ⟨f, hf, fun g hg => hom_ofRing_ext (hg.trans hf.symm) fun r =>
    (congr($(key g hg) r)).trans (congr($(key f hf) r)).symm⟩

/-- The units of the localization of a domain at a prime element are the multiples of its powers by
units of the domain. -/
theorem exists_unit_eq_mul_zpow {A : Type*} [CommRing A] [IsDomain A] {d : A} (hd : Prime d)
    (γ : (Localization.Away d)ˣ) :
    ∃ (c : Aˣ) (n : ℤ), γ = Units.map (algebraMap A _).toMonoidHom c *
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).unit ^ n := by
  obtain ⟨m, f, hf⟩ := IsLocalization.Away.surj d γ.val
  have hX := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
  obtain ⟨N, hN⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := Localization.Away d) d).1
    (hf ▸ γ.isUnit.mul (hX.pow m))
  obtain ⟨i, -, c, hc⟩ := (dvd_prime_pow hd _).1 hN
  have h : γ * hX.unit ^ m * Units.map (algebraMap A _).toMonoidHom c = hX.unit ^ i :=
    Units.ext ((congrArg (· * _) hf).trans
      ((map_mul _ _ _).symm.trans ((congrArg _ hc).trans (map_pow _ _ _))))
  refine ⟨c⁻¹, i - m, ?_⟩
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← h, map_inv, mul_right_comm γ, mul_inv_cancel_right,
    mul_comm γ, inv_mul_cancel_left]

section UnitPair

variable (k ι) in
/-- The functions on the product of affine space with the multiplicative group. -/
abbrev LaurentRing : Type u :=
  Localization.Away (Polynomial.X : Polynomial (MvPolynomial ι k))

variable (k ι) in
/-- The coordinate of the multiplicative group. -/
def laurentVariable : (LaurentRing k ι)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := LaurentRing k ι)
    (Polynomial.X : Polynomial (MvPolynomial ι k))).unit

/-- The units are the multiples of the powers of the coordinate by constants. -/
theorem exists_eq_mul_zpow (γ : (LaurentRing k ι)ˣ) : ∃ (c : MvPolynomial ι k) (n : ℤ),
    γ.val = algebraMap (Polynomial (MvPolynomial ι k)) _ (Polynomial.C c) *
      (laurentVariable k ι ^ n).val := by
  obtain ⟨c, n, rfl⟩ := exists_unit_eq_mul_zpow Polynomial.prime_X γ
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 c.isUnit
  exact ⟨r, n, congrArg (algebraMap _ (LaurentRing k ι) · * _) hr.symm⟩

variable (k ι) in
/-- The coordinates of affine space, on its product with the multiplicative group. -/
def unitPair : ScaledFunction k ι :=
  ofRing (R := LaurentRing k ι) fun i =>
    algebraMap (Polynomial (MvPolynomial ι k)) _ (Polynomial.C (MvPolynomial.X i))

variable (a) in
/-- A tuple of functions and a unit come from the universal ones. -/
theorem exists_toUnitPair (u : Γ(a.base.left, ⊤)ˣ) : ∃ r : a ⟶ unitPair k ι, r.unit = 1 ∧
    pullFunction r.map ((Scheme.ΓSpecIso (CommRingCat.of (LaurentRing k ι))).inv
      (laurentVariable k ι).val) = u ∧
    ∀ c, pullFunction r.map ((Scheme.ΓSpecIso (CommRingCat.of (LaurentRing k ι))).inv
      (algebraMap (Polynomial (MvPolynomial ι k)) _ (Polynomial.C c))) =
        MvPolynomial.eval₂Hom (scalarHom a.base) a.val c := by
  let φ : Polynomial (MvPolynomial ι k) →+* Γ(a.base.left, ⊤) :=
    Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (scalarHom a.base) a.val) u
  have hφ (c : MvPolynomial ι k) :
      φ (Polynomial.C c) = MvPolynomial.eval₂Hom (scalarHom a.base) a.val c :=
    Polynomial.eval₂_C _ _
  have hX : φ Polynomial.X = u := Polynomial.eval₂_X _ _
  let ρ : LaurentRing k ι →+* Γ(a.base.left, ⊤) :=
    IsLocalization.Away.lift Polynomial.X (hX ▸ u.isUnit : IsUnit (φ Polynomial.X))
  have hρ (p : Polynomial (MvPolynomial ι k)) : ρ (algebraMap _ _ p) = φ p :=
    IsLocalization.Away.lift_eq _ _ p
  have h1 : ρ.comp (algebraMap k (LaurentRing k ι)) = scalarHom a.base := RingHom.ext fun c => by
    have h := IsScalarTower.algebraMap_apply k (Polynomial (MvPolynomial ι k)) (LaurentRing k ι) c
    exact (congrArg ρ h).trans ((hρ _).trans ((hφ _).trans (MvPolynomial.eval₂Hom_C _ _ c)))
  have h2 (i : ι) : ρ (algebraMap (Polynomial (MvPolynomial ι k)) _
      (Polynomial.C (MvPolynomial.X i))) = (1 : Γ(a.base.left, ⊤)ˣ) * a.val i :=
    (hρ _).trans ((hφ _).trans ((MvPolynomial.eval₂Hom_X' _ _ i).trans (one_mul _).symm))
  obtain ⟨r, hr, hr'⟩ := exists_toOfRing ρ h1 1 h2
  exact ⟨r, hr, (hr' _).trans ((hρ _).trans hX), fun c => (hr' _).trans ((hρ _).trans (hφ c))⟩

end UnitPair

section Bundles

variable {L : StackModule (toBase (k := k) (ι := ι))} (hL : L.IsLineBundle)

include hL in
/-- Every line bundle is trivial on affine space. -/
theorem exists_isGenerator_universal :
    ∃ e : Γ(L.obj (universal k ι), ⊤), IsGenerator (L.obj (universal k ι)) e :=
  exists_isGenerator_of_factorial (R := MvPolynomial ι k)
    (isInvertible_of_rank_one (hL.isLocallyFree (universal k ι)))

include hL in
/-- The sections that come from affine space by two maps differ by a power of the unit. -/
theorem exists_restrictSection_eq {e : Γ(L.obj (universal k ι), ⊤)}
    (he : IsGenerator (L.obj (universal k ι)) e) :
    ∃ n : ℤ, ∀ (a : ScaledFunction k ι) (f g : a ⟶ universal k ι), f.unit = 1 →
      ∃ c : Γ((toBase.obj a).left, ⊤), c = (g.unit ^ n).val ∧
        restrictSection L g e = c • restrictSection L f e := by
  let B := unitPair k ι
  let ψ : LaurentRing k ι ≃+* Γ((toBase.obj B).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentRing k ι))).symm.commRingCatIsoToRingEquiv
  let φ : (LaurentRing k ι)ˣ →* Γ((toBase.obj B).left, ⊤)ˣ := Units.map ψ.toRingHom.toMonoidHom
  let t := φ (laurentVariable k ι)
  obtain ⟨f₁, hf₁, -⟩ := existsUnique_toUniversal B 1
  obtain ⟨g₁, hg₁, -⟩ := existsUnique_toUniversal B t
  obtain ⟨γ, hγ, h1⟩ := (isGenerator_restrictSection hL f₁ he).exists_isUnit_smul
    (isGenerator_restrictSection hL g₁ he)
  obtain ⟨c, n, hc⟩ := exists_eq_mul_zpow (Units.map ψ.symm.toRingHom.toMonoidHom hγ.unit)
  have hγ' : γ =
      ψ (algebraMap (Polynomial (MvPolynomial ι k)) _ (Polynomial.C c)) * (t ^ n).val := by
    refine (ψ.apply_symm_apply γ).symm.trans ((congrArg ψ hc).trans ((map_mul ψ _ _).trans ?_))
    exact congrArg (_ * ·) (congrArg Units.val (map_zpow φ (laurentVariable k ι) n))
  have key (a : ScaledFunction k ι) (f g : a ⟶ universal k ι) (hf : f.unit = 1) :
      ∃ r : Γ((toBase.obj a).left, ⊤), r = MvPolynomial.eval₂Hom (scalarHom a.base) a.val c *
        (g.unit ^ n).val ∧ restrictSection L g e = r • restrictSection L f e := by
    obtain ⟨r, hr, hr₁, hr₂⟩ := exists_toUnitPair a g.unit
    have hf' : f = r ≫ f₁ := (existsUnique_toUniversal a 1).unique hf <|
      (congrArg₂ (fun x y => Units.map _ x * y) hf₁ hr).trans ((mul_one _).trans (map_one _))
    have ht : Units.map (pullFunction r.map).toMonoidHom t = g.unit := Units.ext hr₁
    have hg' : g = r ≫ g₁ := (existsUnique_toUniversal a g.unit).unique rfl <|
      (congrArg₂ (fun x y => Units.map _ x * y) hg₁ hr).trans ((mul_one _).trans ht)
    refine ⟨(toBase.map r).left.appTop γ, ?_, ?_⟩
    · refine (congrArg (pullFunction r.map) hγ').trans ((map_mul _ _ _).trans ?_)
      exact congrArg₂ (· * ·) (hr₂ c) (congrArg Units.val
        ((map_zpow (Units.map (pullFunction r.map).toMonoidHom) t n).trans (congrArg (· ^ n) ht)))
    · rw [hf', hg', restrictSection_comp r hL, restrictSection_comp r hL, ← h1,
        restrictSection_smul]
  refine ⟨n, fun a f g hf => ?_⟩
  obtain ⟨r, hr, h2⟩ := key a f f hf
  obtain ⟨r', hr', h3⟩ := key a f g hf
  have h4 : r = 1 := (isGenerator_restrictSection hL f he ⊤ le_rfl).1 <| by
    dsimp only
    rw [res_self, one_smul]
    exact h2.symm
  refine ⟨r', hr'.trans ?_, h3⟩
  rw [hf, one_zpow, Units.val_one, mul_one] at hr
  rw [← hr, h4]
  exact one_mul _

include hL in
/-- **Every line bundle on the stack is given by a power of the units.** -/
theorem exists_hasCocycle : ∃ n : ℤ, HasCocycle L fun f => (f.unit ^ n).val := by
  obtain ⟨e, he⟩ := exists_isGenerator_universal hL
  obtain ⟨n, hn⟩ := exists_restrictSection_eq hL he
  choose T hT using fun a : ScaledFunction k ι => (existsUnique_toUniversal a 1).exists
  refine ⟨n, fun a => restrictSection L (T a) e, fun a => isGenerator_restrictSection hL _ he,
    fun {a b} f => ?_⟩
  obtain ⟨c, hc, h⟩ := hn a (T a) (f ≫ T b) (hT a)
  have hu : (f ≫ T b).unit = f.unit :=
    (congrArg (fun x => Units.map _ x * f.unit) (hT b)).trans
      ((congrArg (· * f.unit) (map_one _)).trans (one_mul _))
  rw [hu] at hc
  exact (restrictSection_comp f hL (T b) e).symm.trans (h.trans (congrArg (· • _) hc))

end Bundles

end ScaledFunction

end StatementNotions
