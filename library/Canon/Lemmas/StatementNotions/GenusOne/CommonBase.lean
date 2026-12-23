import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.RingTheory.EtaleComplete
import Canon.Lemmas.RingTheory.EtaleNeighbourhood
import Canon.Lemmas.RingTheory.RegularLocal.Localization
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Canon.Lemmas.SatakeCategory.DualGroup.ClassFunctions
import Canon.Lemmas.StatementNotions.GenusOne.FlagFunctionField
import Canon.Lemmas.StatementNotions.GenusOne.TorusEtale

/-!
# A common base for two orders

Two algebras `Z`, `Z'` are étale over the functions `H` on a smooth variety, with rational points
over one point `x`, and the functions on a torus that a finite group `W` fixes map to `H`, such that
`x` maps to a point `s` of the torus.  Then one regular local ring `R`, étale over `H`, receives
`Z`, `Z'` and the germs at `s` that the stabiliser of `s` fixes.

## Main results

* `StatementNotions.GenusOne.exists_etale_germs`: the germs over `H`.
* `StatementNotions.GenusOne.exists_commonBase`: the ring `R`.
* `StatementNotions.GenusOne.exists_commonBase_of_torus`: the same for the functions on a group.
* `StatementNotions.GenusOne.existsUnique_algHom_comp_eq`: the maps of `R` to complete rings.
-/

noncomputable section

open HopfAlgebra IsLocalRing Multiplicative SatakeCategory TensorProduct

universe u

namespace StatementNotions.GenusOne

/-- **The base ring maps to complete rings** over the same point. -/
theorem existsUnique_algHom_of_point {k O R S : Type*} [Field k] [CommRing O] [CommRing R]
    [CommRing S] [Algebra k S] [Algebra O R] [Algebra.FormallyEtale O R] [Algebra O S]
    [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S] {π : R →+* k} {ε : S →ₐ[k] k}
    (h : ∀ x, ε (algebraMap O S x) = π (algebraMap O R x)) :
    ∃! F : R →ₐ[O] S, ∀ r, ε (F r) = π r := by
  have hε : RingHom.ker ε = maximalIdeal S :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ε fun a => ⟨algebraMap k S a, by simp⟩)
  have hm (a b : S) : Ideal.Quotient.mk (maximalIdeal S) a = Ideal.Quotient.mk _ b ↔ ε a = ε b := by
    rw [Ideal.Quotient.eq, ← hε, RingHom.mem_ker, map_sub, sub_eq_zero]
  let f : R →ₐ[O] S ⧸ maximalIdeal S :=
    { (Ideal.Quotient.mk (maximalIdeal S)).comp ((algebraMap k S).comp π) with
      commutes' := fun x => (hm _ _).2 ((ε.commutes _).trans (h x).symm) }
  obtain ⟨F, hF, hF'⟩ := Algebra.FormallyEtale.existsUnique_algHom (maximalIdeal S) f
  refine ⟨F, fun r => ?_, fun G hG => hF' G (AlgHom.ext fun r => (hm _ _).2 ?_)⟩
  · exact ((hm _ _).1 (DFunLike.congr_fun hF r)).trans (ε.commutes _)
  · exact (hG r).trans (ε.commutes _).symm

/-- **Maps of the base ring to complete rings** over the same point, with given values on a ring
below. -/
theorem existsUnique_algHom_comp_eq {k O R S : Type*} [Field k] [CommRing O] [CommRing R]
    [CommRing S] [Algebra k O] [Algebra k R] [Algebra k S] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] {y : O →ₐ[k] R} (hy : y.toRingHom.FormallyEtale)
    {x : O →ₐ[k] S} {π : R →ₐ[k] k} {ε : S →ₐ[k] k} (h : ∀ a, ε (x a) = π (y a)) :
    ∃! F : R →ₐ[k] S, F.comp y = x ∧ ε.comp F = π := by
  let _ : Algebra O R := y.toRingHom.toAlgebra
  let _ : Algebra O S := x.toRingHom.toAlgebra
  have : IsScalarTower k O R := .of_algebraMap_eq fun r => (y.commutes r).symm
  have : IsScalarTower k O S := .of_algebraMap_eq fun r => (x.commutes r).symm
  have : Algebra.FormallyEtale O R := hy
  obtain ⟨F, hF, hF'⟩ := existsUnique_algHom_of_point (O := O) (π := (π : R →+* k)) h
  refine ⟨F.restrictScalars k, ⟨AlgHom.ext F.commutes, AlgHom.ext hF⟩, fun G hG => ?_⟩
  exact AlgHom.ext fun r => DFunLike.congr_fun (hF' { (G : R →+* S) with
    commutes' := DFunLike.congr_fun hG.1 } (DFunLike.congr_fun hG.2)) r

/-- The values at a point of the torus after a map of the characters. -/
theorem torusValue_mapDomain {k Λ M : Type*} [Field k] [AddCommGroup Λ] [AddCommGroup M]
    {f : Λ → M} {t : Multiplicative M →* kˣ} {s : Multiplicative Λ →* kˣ}
    (h : ∀ x, t (ofAdd (f x)) = s (ofAdd x)) (a : AddMonoidAlgebra k Λ) :
    torusValue t (AddMonoidAlgebra.mapDomain f a) = torusValue s a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, ha, hb]
  | single x r => rw [AddMonoidAlgebra.mapDomain_single, torusValue_single, torusValue_single, h]

section Germs

variable {k Λ : Type u} [Field k] [AddCommGroup Λ]

/-- The value of an invariant germ at the unit. -/
theorem exists_apply_expandInvariants_eq (W : Subgroup (Λ ≃ₗ[ℤ] Λ)) (s : Multiplicative Λ →* kˣ)
    (N : ℕ) : ∃ e : stableGerms W s →ₐ[k] k,
      ∀ f, e (expandInvariants W s N f) = torusValue s (f : AddMonoidAlgebra k Λ) := by
  obtain ⟨e, he⟩ := torusGerm.exists_algHom k Λ
  refine ⟨e.comp (stableGerms W s).val, fun f => ?_⟩
  refine AlgHom.congr_fun (φ₁ := e.comp (torusGerm.expand s N)) (φ₂ := torusValue s)
    (AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)) (f : AddMonoidAlgebra k Λ)
  rw [torusValue_single, one_mul]
  change e (torusGerm.expand s N (AddMonoidAlgebra.single _ 1)) = _
  rw [torusGerm.expand_single, map_mul, map_pow, he, one_pow, mul_one, one_mul, AlgHom.commutes]
  rfl

variable [CharZero k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W]
  {s : Multiplicative Λ →* kˣ} {N : ℕ} (hN : N ≠ 0) {H : Type u} [CommRing H] [Algebra k H]
  {χ : torusInvariants k W →ₐ[k] H}

include hN

/-- **The germs at a point of a torus** over a ring to which the invariant functions map. -/
theorem exists_etale_germs {p : H →+* k}
    (hp : ∀ f, p (χ f) = torusValue s (f : AddMonoidAlgebra k Λ)) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra H E) (κ : stableGerms W s →+* E) (q : E →+* k),
      Algebra.FormallyEtale H E ∧ Algebra.EssFiniteType H E ∧
      (∀ f, κ (expandInvariants W s N f) = algebraMap H E (χ f)) ∧
      (∀ x, q (algebraMap H E x) = p x) ∧ IsLocalHom (q.comp κ) := by
  let _ : Algebra (torusInvariants k W) (stableGerms W s) :=
    (expandInvariants W s N).toRingHom.toAlgebra
  let _ : Algebra (torusInvariants k W) H := χ.toRingHom.toAlgebra
  obtain ⟨-, h1, h2⟩ := etale_stableGerms W s hN fun f => rfl
  obtain ⟨e, he⟩ := exists_apply_expandInvariants_eq W s N
  let _ : Algebra (torusInvariants k W) k := (p.comp (χ : torusInvariants k W →+* H)).toAlgebra
  let p' : H →ₐ[torusInvariants k W] k := { p with commutes' := fun f => rfl }
  let e' : stableGerms W s →ₐ[torusInvariants k W] k :=
    { (e : stableGerms W s →+* k) with commutes' := fun f => (he f).trans (hp f).symm }
  refine ⟨H ⊗[torusInvariants k W] stableGerms W s, inferInstance, inferInstance,
    (Algebra.TensorProduct.includeRight :
      _ →ₐ[torusInvariants k W] H ⊗[torusInvariants k W] stableGerms W s).toRingHom,
    (Algebra.TensorProduct.productMap p' e').toRingHom, inferInstance, inferInstance, fun f => ?_,
    fun x => ?_, Function.Surjective.isLocalHom _ fun a => ⟨algebraMap k _ a, ?_⟩⟩
  · exact (Algebra.TensorProduct.includeRight :
      _ →ₐ[torusInvariants k W] H ⊗[torusInvariants k W] stableGerms W s).commutes f
  · exact Algebra.TensorProduct.productMap_left_apply p' e' x
  · exact (Algebra.TensorProduct.productMap_right_apply p' e' _).trans (e.commutes a)

/-- **A common base for two orders.** -/
theorem exists_commonBase [Algebra.EssFiniteType k H] [Algebra.FormallySmooth k H]
    -- the étale algebras and their points
    {Z Z' : Type u} [CommRing Z] [CommRing Z'] [Algebra k Z] [Algebra k Z'] [Algebra H Z]
    [Algebra H Z'] [IsScalarTower k H Z] [IsScalarTower k H Z'] [Algebra.FormallyEtale H Z]
    [Algebra.FormallyEtale H Z'] [Algebra.EssFiniteType H Z] [Algebra.EssFiniteType H Z']
    {p : Z →ₐ[k] k} {p' : Z' →ₐ[k] k} (hp : ∀ x, p (algebraMap H Z x) = p' (algebraMap H Z' x))
    (hχ : ∀ f, p (algebraMap H Z (χ f)) = torusValue s (f : AddMonoidAlgebra k Λ)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra H R) (_ : Algebra Z R)
      (_ : Algebra Z' R) (_ : Algebra (stableGerms W s) R) (_ : IsScalarTower k H R)
      (_ : IsScalarTower H Z R) (_ : IsScalarTower H Z' R) (_ : IsScalarTower k Z R)
      (_ : IsScalarTower k Z' R) (π : R →ₐ[k] k),
      (IsRegularLocalRing R ∧ IsDomain R ∧ IsIntegrallyClosed R ∧ IsLocalHom π) ∧
      (Algebra.FormallyEtale H R ∧ Algebra.EssFiniteType H R) ∧
      (∀ f, algebraMap (stableGerms W s) R (expandInvariants W s N f) = algebraMap H R (χ f)) ∧
      IsLocalHom (algebraMap (stableGerms W s) R) ∧
      (∀ z, π (algebraMap Z R z) = p z) ∧ (∀ z, π (algebraMap Z' R z) = p' z) ∧
      (Module.Flat Z R ∧ Algebra.FormallyUnramified Z R ∧ Algebra.EssFiniteType Z R) ∧
      Module.Flat Z' R ∧ Algebra.FormallyUnramified Z' R ∧ Algebra.EssFiniteType Z' R := by
  have : IsNoetherianRing H := Algebra.EssFiniteType.isNoetherianRing k H
  obtain ⟨E, _, _, κ, q, h1, h2, h3, h4, h5⟩ :=
    exists_etale_germs (s := s) (p := (p : Z →+* k).comp (algebraMap H Z)) hN hχ
  obtain ⟨R₁, _, _, f, f', π₁, h6, h7, h8, h9, h10, h11⟩ :=
    Algebra.FormallyEtale.exists_isRegularLocalRing (p : Z →+* k) (p' : Z' →+* k) hp
  obtain ⟨R, _, _, g, g', π, h12, h13, h14, h15, h16, h17⟩ :=
    Algebra.FormallyEtale.exists_isRegularLocalRing π₁ q fun x => by
      rw [h4, ← f.commutes, h10]
      rfl
  let _ : Algebra k R := ((algebraMap H R).comp (algebraMap k H)).toAlgebra
  let _ : Algebra Z R := (g.comp f).toRingHom.toAlgebra
  let _ : Algebra Z' R := (g.comp f').toRingHom.toAlgebra
  let _ : Algebra (stableGerms W s) R := ((g' : E →+* R).comp κ).toAlgebra
  have t1 : IsScalarTower k H R := .of_algebraMap_eq fun _ => rfl
  have t2 : IsScalarTower H Z R := .of_algebraMap_eq fun x => ((g.comp f).commutes x).symm
  have t3 : IsScalarTower H Z' R := .of_algebraMap_eq fun x => ((g.comp f').commutes x).symm
  have t4 : IsScalarTower k Z R := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k H Z, ← IsScalarTower.algebraMap_apply H Z R]
    rfl
  have t5 : IsScalarTower k Z' R := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k H Z', ← IsScalarTower.algebraMap_apply H Z' R]
    rfl
  have h18 (z : Z) : π (algebraMap Z R z) = p z := (h16 _).trans (h10 _)
  have h19 (z : Z') : π (algebraMap Z' R z) = p' z := (h16 _).trans (h11 _)
  have : Module.Flat H R := Algebra.FormallySmooth.flat_of_essFiniteType H R
  have h20 := IsRegularLocalRing.isDomain R
  have := IsRegularLocalRing.isRegularRing R
  have := IsRegularLocalRing.uniqueFactorizationMonoid R
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, t1, t2, t3, t4, t5, { π with commutes' := fun r => ?_ },
    ⟨h12, h20, inferInstance, ⟨h15.map_nonunit⟩⟩, ⟨h14, h13⟩, fun F => ?_,
    ⟨fun y hy => h5.map_nonunit y ?_⟩, h18, h19,
    ⟨Algebra.FormallyUnramified.flat_of_restrictScalars H Z R, .of_restrictScalars H Z R,
      .of_comp H Z R⟩,
    Algebra.FormallyUnramified.flat_of_restrictScalars H Z' R, .of_restrictScalars H Z' R,
    .of_comp H Z' R⟩
  · change π (algebraMap k R r) = r
    rw [IsScalarTower.algebraMap_apply k Z R, h18, AlgHom.commutes]
    rfl
  · exact (congrArg g' (h3 F)).trans (g'.commutes _)
  · exact (h17 (κ y)) ▸ hy.map π

end Germs

/-- **The base ring of two orders.**  The functions `H` on a group map to two étale algebras `Z`,
`Z'`, which have points over the point `s` of the torus. -/
theorem exists_commonBase_of_torus {H Λ : Type} [CommRing H] [HopfAlgebra ℂ H]
    [Algebra.FiniteType ℂ H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W]
    (hcl : ∀ a ∈ classFunctions ℂ H, φ a = 0 → a = 0)
    (hcl' : (classFunctions ℂ H).map (φ : H →ₐ[ℂ] AddMonoidAlgebra ℂ Λ) = torusInvariants ℂ W)
    -- the étale algebras
    {Z Z' : Type} [CommRing Z] [CommRing Z'] [Algebra ℂ Z] [Algebra ℂ Z'] {i : H →ₐ[ℂ] Z}
    {i' : H →ₐ[ℂ] Z'} (hi : i.toRingHom.FormallyEtale ∧ i.toRingHom.EssFiniteType)
    (hi' : i'.toRingHom.FormallyEtale ∧ i'.toRingHom.EssFiniteType)
    -- the point
    {s : Multiplicative Λ →* ℂˣ} {p : Z →ₐ[ℂ] ℂ} {p' : Z' →ₐ[ℂ] ℂ}
    (hp : ∀ a, p (i a) = torusValue s (φ a)) (hp' : ∀ a, p' (i' a) = torusValue s (φ a)) {N : ℕ}
    (hN : N ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (_ : Algebra H R) (_ : Algebra Z R)
      (_ : Algebra Z' R) (_ : Algebra (stableGerms W s) R) (_ : IsScalarTower ℂ H R)
      (_ : IsScalarTower ℂ Z R) (_ : IsScalarTower ℂ Z' R) (ε : R →ₐ[ℂ] ℂ),
      (IsRegularLocalRing R ∧ IsDomain R ∧ IsIntegrallyClosed R ∧ IsLocalHom ε) ∧
      (Algebra.FormallyEtale H R ∧ Algebra.EssFiniteType H R) ∧
      (∀ f : torusInvariants ℂ W, ∀ a ∈ classFunctions ℂ H, φ a = f →
        algebraMap (stableGerms W s) R (expandInvariants W s N f) = algebraMap H R a) ∧
      IsLocalHom (algebraMap (stableGerms W s) R) ∧
      (∀ a, algebraMap Z R (i a) = algebraMap H R a) ∧
      (∀ a, algebraMap Z' R (i' a) = algebraMap H R a) ∧
      (∀ a, ε (algebraMap H R a) = torusValue s (φ a)) ∧
      (∀ z, ε (algebraMap Z R z) = p z) ∧ (∀ z, ε (algebraMap Z' R z) = p' z) ∧
      (Module.Flat Z R ∧ Algebra.FormallyUnramified Z R ∧ Algebra.EssFiniteType Z R) ∧
      Module.Flat Z' R ∧ Algebra.FormallyUnramified Z' R ∧ Algebra.EssFiniteType Z' R := by
  have : Algebra.Smooth ℂ H := smooth_of_finiteType_of_charZero ℂ H
  let φ₁ : classFunctions ℂ H →ₐ[ℂ] torusInvariants ℂ W :=
    ((φ : H →ₐ[ℂ] AddMonoidAlgebra ℂ Λ).comp (classFunctions ℂ H).val).codRestrict _ fun a =>
      hcl'.le ⟨a, a.2, rfl⟩
  let e : classFunctions ℂ H ≃ₐ[ℂ] torusInvariants ℂ W := AlgEquiv.ofBijective φ₁
    ⟨(injective_iff_map_eq_zero φ₁).2 fun a ha => Subtype.ext (hcl a a.2 (congrArg Subtype.val ha)),
      fun f => by
        obtain ⟨a, ha, hf⟩ := hcl'.ge f.2
        exact ⟨⟨a, ha⟩, Subtype.ext hf⟩⟩
  have he (a) : (e a : AddMonoidAlgebra ℂ Λ) = φ a := rfl
  let χ : torusInvariants ℂ W →ₐ[ℂ] H := (classFunctions ℂ H).val.comp e.symm
  have hχ (f) : φ (χ f) = f := by rw [← e.apply_symm_apply f, he]; simp [χ]
  let _ : Algebra H Z := i.toRingHom.toAlgebra
  let _ : Algebra H Z' := i'.toRingHom.toAlgebra
  have : IsScalarTower ℂ H Z := .of_algebraMap_eq fun r => (i.commutes r).symm
  have : IsScalarTower ℂ H Z' := .of_algebraMap_eq fun r => (i'.commutes r).symm
  have h1 : Algebra.FormallyEtale H Z := hi.1
  have h2 : Algebra.EssFiniteType H Z := hi.2
  have h3 : Algebra.FormallyEtale H Z' := hi'.1
  have h4 : Algebra.EssFiniteType H Z' := hi'.2
  obtain ⟨R, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, ε, h8, h9, h10, h11, h12, h13, h14⟩ :=
    exists_commonBase hN (χ := χ) (s := s) (p := p) (p' := p')
      (fun a => (hp a).trans (hp' a).symm) fun f => (hp _).trans (congrArg _ (hχ f))
  have h16 (a : H) : algebraMap Z R (i a) = algebraMap H R a :=
    (IsScalarTower.algebraMap_apply H Z R a).symm
  refine ⟨R, r1, r2, r3, r4, r5, r6, r7, r10, r11, ε, h8, h9, fun f a ha hf => ?_, h11, h16,
    fun a => (IsScalarTower.algebraMap_apply H Z' R a).symm, fun a => ?_, h12, h13, h14⟩
  · rw [h10, ← show e ⟨a, ha⟩ = f from Subtype.ext hf]
    simp [χ]
  · rw [← h16, h12]
    exact hp a

end StatementNotions.GenusOne
