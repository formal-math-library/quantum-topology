import Canon.Lemmas.Supplements.EtaleCohomology.Gluing
import Canon.Lemmas.Supplements.EtaleCohomology.LineGerms
import Canon.Lemmas.Supplements.EtaleCohomology.Scaling

/-!
# Contraction to the origin of affine space

Let `P` be a polynomial ring over an algebraically closed field and `M` an algebra over `P` on which
the scalings of affine space act, for example the localisation at a homogeneous polynomial. Then `M`
has the same cohomology of roots of unity as its restriction to a strict localisation of `P` at the
origin.

A class near the origin is moved along the scaling. By excision it is the difference of a class on
the product of `M` with the punctured line and a class near the fibre at `0` which is constant by
smooth base change.

## Main results

* `EtaleCohomology.isTorsionEquiv_of_scale`: the theorem for all algebras with an action of the
  scalings.
* `EtaleCohomology.isTorsionEquiv_away_of_isHomogeneous`: the complement of the zeros of a
  homogeneous polynomial has the same cohomology as its germ at the origin.
-/

universe u v

open CategoryTheory StatementNotions StatementNotions.EtaleCohomology
open StatementNotions.EtaleCohomology.FunctorComplex ComparisonTheorems.GeometricCanonicalBasis
open scoped TensorProduct Polynomial

namespace Supplements.EtaleCohomology

attribute [local instance] Polynomial.algebra

/-- Two homomorphisms that agree on the base ring give one on the tensor product. -/
theorem exists_algHom_tensorProduct {k R A B S : Type*} [CommRing k] [CommRing R] [CommRing A]
    [CommRing B] [CommRing S] [Algebra k A] [Algebra R A] [Algebra R B] [Algebra k S]
    (f : A →ₐ[k] S) (g : B →+* S)
    (h : (f : A →+* S).comp (algebraMap R A) = g.comp (algebraMap R B)) :
    ∃ φ : A ⊗[R] B →ₐ[k] S, (∀ a, φ (a ⊗ₜ 1) = f a) ∧ ∀ b, φ (1 ⊗ₜ b) = g b := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_ringHom_tensorProduct (f : A →+* S) g h
  exact ⟨{ φ with commutes' c := (hφ _).trans (f.commutes c) }, hφ, hφ'⟩

variable {ι : Type} {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0) {M O B : Type u} [CommRing M] [Algebra k M] [Algebra (MvPolynomial ι k) M]
  [IsScalarTower k (MvPolynomial ι k) M]
  (a : M →ₐ[k] Localization.Away (Polynomial.X : M[X]))
  (ha : ∀ p, a (algebraMap (MvPolynomial ι k) M p) =
    algebraMap M[X] _ (algebraMap (MvPolynomial ι k)[X] M[X] (scale ι k p)))
  (hM : ∀ t : k, t ≠ 0 → ∃ l : Localization.Away (Polynomial.X : M[X]) →ₐ[k] M,
    l.comp a = .id k M ∧ ∀ p, l (algebraMap M[X] _ (algebraMap (MvPolynomial ι k)[X] M[X] p)) =
      algebraMap (MvPolynomial ι k) M (unscale t p))
  [CommRing O] [IsLocalRing O] [HasEtaleSections O] [Algebra (MvPolynomial ι k) O]
  [Algebra.WeaklyEtale (MvPolynomial ι k) O] {ε : O →+* k} [IsLocalHom ε]
  (hε : ε.comp (algebraMap (MvPolynomial ι k) O) = MvPolynomial.constantCoeff) [CommRing B]
  [Algebra (MvPolynomial ι k) B] [Algebra.Etale (MvPolynomial ι k) B]
  (hB : ∀ b : B, ∃ p : MvPolynomial ι k, b - algebraMap _ B p ∈
    (RingHom.ker (MvPolynomial.constantCoeff (σ := ι) (R := k))).map (algebraMap _ B))
  (β : B →ₐ[MvPolynomial ι k] O)

include hN ha hM hε hB in
/-- A cocycle `x` over `M` that becomes the coboundary of `y` over an étale neighbourhood `B` of the
origin is the coboundary of some `w`, and `w` and `y` differ by a coboundary over the strict
localisation `O`. -/
theorem exists_d_eq_of_scale {n : ℤ} {x : (J.torsionComplex N).obj (n + 1 + 1) (.of k M)}
    {y : (J.torsionComplex N).obj (n + 1) (.of k (M ⊗[MvPolynomial ι k] B))}
    (hx : (J.torsionComplex N).d _ _ x = 0) (hy : (J.torsionComplex N).map _
      (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : M →ₐ[k] M ⊗[MvPolynomial ι k] B)) x =
        (J.torsionComplex N).d _ _ y) :
    ∃ w v, (J.torsionComplex N).d _ _ w = x ∧ (J.torsionComplex N).map _
      (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : M →ₐ[k] M ⊗[MvPolynomial ι k] O)) w -
        (J.torsionComplex N).d n _ v = (J.torsionComplex N).map _ (CommAlgCat.ofHom
          ((Algebra.TensorProduct.map (AlgHom.id M M) β).restrictScalars k)) y := by
  let P := MvPolynomial ι k
  obtain ⟨E, _, _, j, φ, _, hj, hφ, hE, hW⟩ := exists_etale_scale hε hB β
  have hj' (r : P) : j (algebraMap P B r) = algebraMap P[X] E (scale ι k r) := congr($hj r)
  have hφ' (r : P[X]) : φ (algebraMap P[X] E r) = r.eval 0 := congr($hφ r)
  let C := Localization.Away (Polynomial.X : M[X])
  let E' := M[X] ⊗[P[X]] E
  let i₂ : E →ₐ[P[X]] E' := Algebra.TensorProduct.includeRight
  let D := Localization.Away (algebraMap M[X] E' Polynomial.X)
  -- the section at the origin of the line
  let e₀ : M[X] →ₐ[k] M := (Polynomial.aeval (R := M) (0 : M)).restrictScalars k
  have he₀ (r : P[X]) : e₀ (algebraMap P[X] M[X] r) = algebraMap P M (r.eval 0) := by
    change Polynomial.aeval 0 (r.map _) = _
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.eval_map, ← map_zero (algebraMap P M),
      Polynomial.eval₂_at_apply]
  obtain ⟨p, hp, hp'⟩ := exists_algHom_tensorProduct (R := P[X]) (B := E) e₀
    ((algebraMap P M).comp φ)
    (RingHom.ext fun r ↦ (he₀ r).trans (congr_arg (algebraMap P M) (hφ' r)).symm)
  let s : E' →ₐ[M[X]] M[X] ⧸ Ideal.span {(Polynomial.X : M[X])} :=
    { toRingHom := (Ideal.Quotient.mk _).comp (Polynomial.C.comp p.toRingHom)
      commutes' m := by
        refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (Polynomial.X_dvd_iff.2 ?_))
        rw [Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero m]
        exact sub_eq_zero.2 (Polynomial.coeff_C_zero.trans (hp m)) }
  have hp₀ : IsEquiv (J.torsionComplex N)
      (CommAlgCat.ofHom (p.comp (IsScalarTower.toAlgHom k M[X] E'))) := by
    refine FlasqueComplex.isTorsionEquiv_iff.1 (.of_comp_right (J.isTorsionEquiv_CAlgHom hN M) ?_)
    convert FlasqueComplex.isTorsionEquiv_algEquiv (AlgEquiv.refl : M ≃ₐ[k] M) using 1
    exact AlgHom.ext fun m ↦ (hp _).trans (Polynomial.aeval_C ..)
  -- the homomorphism given by the scaling
  have hX : IsUnit (algebraMap M[X] D Polynomial.X) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap M[X] E' Polynomial.X)
  let α : C →ₐ[M[X]] D := IsLocalization.liftAlgHom (M := .powers (Polynomial.X : M[X]))
    (f := Algebra.ofId M[X] D) (by rintro ⟨_, n, rfl⟩; simpa using hX.pow n)
  obtain ⟨aB, haB, haB'⟩ := exists_algHom_tensorProduct (R := P) (B := B)
    ((α.restrictScalars k).comp a)
    (((algebraMap E' D).comp i₂.toRingHom).comp j) (by
      refine RingHom.ext fun r ↦ ?_
      change α (a (algebraMap P M r)) = algebraMap E' D (i₂ (j (algebraMap P B r)))
      rw [ha, α.commutes, hj']
      exact congr_arg (algebraMap E' D) (i₂.commutes _).symm)
  obtain ⟨c, b, hc, hb, ⟨v, hv⟩, hcb⟩ := exists_d_eq_of_away (J.isFlasque_torsionComplex N)
    (exists_dvd_sub_algebraMap (I := Ideal.span {(Polynomial.X : P[X])}) (fun e ↦ by
      obtain ⟨r, hr⟩ := hE e
      refine ⟨r, ?_⟩
      rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]) (fun r hr ↦ by
      rw [← Polynomial.map_X (algebraMap P M)]
      exact map_dvd (algebraMap P[X] M[X]) (Ideal.mem_span_singleton.1 hr))) s α p hp₀
    (x := (J.torsionComplex N).map _ (CommAlgCat.ofHom a) x)
    (y := (J.torsionComplex N).map _ (CommAlgCat.ofHom aB) y)
    (by rw [d_map, hx, map_zero]) (by
      rw [d_map, ← hy, ← map_comp, ← map_comp]
      congr 2
      exact CommAlgCat.hom_ext (AlgHom.ext fun m ↦ (haB m).symm))
  -- a neighbourhood of the section where the class `b` vanishes
  let : Algebra P[X] O := ((algebraMap P O).comp (Polynomial.evalRingHom 0)).toAlgebra
  have : IsScalarTower P P[X] O := .of_algebraMap_eq fun r ↦
    (congr_arg (algebraMap P O) Polynomial.eval_C).symm
  let φO : E →ₐ[P[X]] O :=
    { toRingHom := (algebraMap P O).comp φ
      commutes' r := congr_arg (algebraMap P O) (hφ' r) }
  let q : M →ₐ[k] M[X] ⊗[P[X]] O := (IsScalarTower.toAlgHom k M[X] _).comp Polynomial.CAlgHom
  have hO (r : P[X]) : algebraMap P[X] M[X] r ⊗ₜ[P[X]] (1 : O) = 1 ⊗ₜ algebraMap P O (r.eval 0) :=
    (Algebra.TensorProduct.algebraMap_apply r).symm.trans
      (Algebra.TensorProduct.algebraMap_apply' r)
  have hq : q.comp p = (Algebra.TensorProduct.map (AlgHom.id M[X] M[X]) φO).restrictScalars k := by
    refine AlgHom.coe_ringHom_injective (Algebra.TensorProduct.ringHom_ext
      (Polynomial.ringHom_ext (fun m ↦ ?_) ?_) (RingHom.ext fun e ↦ ?_))
    · change q (p (Polynomial.C m ⊗ₜ 1)) = Polynomial.C m ⊗ₜ φO 1
      rw [hp, map_one φO]
      exact congr_arg q (Polynomial.aeval_C ..)
    · change q (p (Polynomial.X ⊗ₜ 1)) = Polynomial.X ⊗ₜ φO 1
      have h := hO Polynomial.X
      rw [Polynomial.eval_X, map_zero, TensorProduct.tmul_zero] at h
      rw [hp, map_one φO, show e₀ Polynomial.X = 0 from Polynomial.aeval_X 0, map_zero, ← h]
      exact congr_arg (· ⊗ₜ 1) (Polynomial.map_X _)
    · change q (p (1 ⊗ₜ e)) = 1 ⊗ₜ φO e
      have h := hO (Polynomial.C (φ e))
      rw [Polynomial.eval_C] at h
      rw [hp']
      exact (congr_arg (· ⊗ₜ (1 : O)) (Polynomial.map_C (algebraMap P M)).symm).trans h
  obtain ⟨W, _, _, i, ψ, _, hi, z, hz⟩ := exists_etale_d_eq J hN φO M hb
    ⟨(J.torsionComplex N).map _ (CommAlgCat.ofHom q) v, by
      rw [d_map, hv, ← map_comp, ← CommAlgCat.ofHom_comp, hq]⟩
  let : Algebra E W := i.toRingHom.toAlgebra
  have : IsScalarTower P[X] E W := .of_algebraMap_eq fun r ↦ (i.commutes r).symm
  have : Algebra.Etale E W := .of_restrictScalars P[X] E W
  obtain ⟨t, ht, g, hg, hgj⟩ := hW W ψ.toRingHom (RingHom.ext fun e ↦ congr($hi e))
  obtain ⟨l, hl, hl'⟩ := hM t ht
  -- the specialisation at `t`
  let o₁ : M →ₐ[k] M ⊗[P] O := Algebra.TensorProduct.includeLeft
  let o₂ : O →ₐ[P] M ⊗[P] O := Algebra.TensorProduct.includeRight
  obtain ⟨γ, hγ, hγ'⟩ := exists_algHom_tensorProduct (R := P[X]) (B := W)
    ((o₁.comp l).comp (IsScalarTower.toAlgHom k M[X] C)) (o₂.toRingHom.comp g) (by
      refine RingHom.ext fun r ↦ ?_
      change o₁ (l (algebraMap M[X] C (algebraMap P[X] M[X] r))) = o₂ (g (algebraMap P[X] W r))
      have hg' : g (algebraMap P[X] W r) = algebraMap P O (unscale t r) := by
        rw [IsScalarTower.algebraMap_apply P[X] E W]
        exact congr($hg r)
      rw [hl', hg', o₂.commutes]
      rfl)
  let γ' : E' →ₐ[k] M ⊗[P] O :=
    γ.comp ((Algebra.TensorProduct.map (AlgHom.id M[X] M[X]) i).restrictScalars k)
  have hγ₁ (m : M[X]) : γ' (algebraMap M[X] E' m) = o₁ (l (algebraMap M[X] C m)) :=
    (congr_arg (fun w ↦ γ (m ⊗ₜ w)) (map_one i)).trans (hγ m)
  let δ : D →ₐ[k] M ⊗[P] O := IsLocalization.liftAlgHom
    (M := .powers (algebraMap M[X] E' Polynomial.X)) (f := γ') (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow, hγ₁]
      exact (((IsLocalization.Away.algebraMap_isUnit _).map l).map o₁).pow n)
  have hδ : δ.comp (IsScalarTower.toAlgHom k E' D) = γ' :=
    AlgHom.ext fun e ↦ IsLocalization.lift_eq _ e
  have hδα : δ.comp (α.restrictScalars k) = o₁.comp l :=
    AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (.powers (Polynomial.X : M[X]))
      (RingHom.ext fun m ↦ by
        change δ (α (algebraMap M[X] C m)) = o₁ (l (algebraMap M[X] C m))
        rw [α.commutes, IsScalarTower.algebraMap_apply M[X] E' D]
        exact congr($hδ _).trans (hγ₁ m)))
  have hδB : δ.comp aB = (Algebra.TensorProduct.map (AlgHom.id M M) β).restrictScalars k := by
    refine AlgHom.coe_ringHom_injective (Algebra.TensorProduct.ringHom_ext
      (RingHom.ext fun m ↦ ?_) (RingHom.ext fun b ↦ ?_))
    · change δ (aB (m ⊗ₜ 1)) = m ⊗ₜ β 1
      rw [haB, map_one β]
      exact (congr($hδα (a m))).trans (congr_arg o₁ congr($hl m))
    · change δ (aB (1 ⊗ₜ b)) = 1 ⊗ₜ β b
      rw [haB']
      exact congr($hδ (i₂ (j b))).trans ((hγ' _).trans (congr_arg o₂ congr($hgj b)))
  refine ⟨(J.torsionComplex N).map _ (CommAlgCat.ofHom l) c,
    (J.torsionComplex N).map _ (CommAlgCat.ofHom γ) z, ?_, ?_⟩
  · rw [d_map, hc, ← map_comp, ← CommAlgCat.ofHom_comp, hl]
    exact map_id ..
  · rw [d_map, hz, ← hδB, CommAlgCat.ofHom_comp, map_comp, ← hcb, map_sub, ← map_comp, ← map_comp,
      ← map_comp, ← map_comp, ← CommAlgCat.ofHom_comp, ← CommAlgCat.ofHom_comp,
      ← CommAlgCat.ofHom_comp, ← CommAlgCat.ofHom_comp, hδ, hδα]

omit [CommRing B] [Algebra (MvPolynomial ι k) B] [Algebra.Etale (MvPolynomial ι k) B] in
include hN ha hM hε in
/-- **Contraction to the origin**: an algebra `M` over affine space with an action of the scalings
has the same cohomology as its restriction to a strict localisation `O` at the origin. -/
theorem isTorsionEquiv_of_scale : J.IsTorsionEquiv N
    (Algebra.TensorProduct.includeLeft : M →ₐ[k] M ⊗[MvPolynomial ι k] O) := by
  let P := MvPolynomial ι k
  have hO : IsStrictLocalization P O := isStrictLocalization_of_weaklyEtale P O
  refine FlasqueComplex.isTorsionEquiv_iff.2 fun n x y hx hy ↦ ?_
  let T := baseChange k P M
  let r (A : CommAlgCat.{u} P) : CommAlgCat.of k M ⟶ T.obj A :=
    CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : M →ₐ[k] M ⊗[P] A)
  have hr {A A' : CommAlgCat.{u} P} (f : A ⟶ A') : r A ≫ T.map f = r A' :=
    CommAlgCat.hom_ext (AlgHom.ext fun m ↦ congr_arg (m ⊗ₜ ·) (map_one f.hom))
  obtain ⟨B₀, h, β₀, hB₀, hβ₀, y₀, hy₀, hy⟩ := exists_d_eq_of_ind (J.isFlasque_torsionComplex N)
    hO.ind_etaleAlgebras (B := P) (CommAlgCat.ofHom (Algebra.ofId P O)) (A := M) (k := k)
    (b := (J.torsionComplex N).map _ (r (.of P P)) x) (z := y)
    (by rw [← map_comp, hr]; exact hy.symm)
  have : Algebra.Etale P B₀ := hB₀
  let e := RingHom.quotientKerEquivOfSurjective (f := MvPolynomial.constantCoeff (σ := ι) (R := k))
    fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.constantCoeff_C _ _⟩
  let ρ : B₀ →ₐ[P] P ⧸ RingHom.ker (MvPolynomial.constantCoeff (σ := ι) (R := k)) :=
    { toRingHom := e.symm.toRingHom.comp (ε.comp β₀.hom.toRingHom)
      commutes' p := e.symm_apply_eq.2
        ((congr_arg ε (β₀.hom.commutes p)).trans congr($hε p)) }
  obtain ⟨b, hb, hB⟩ := exists_forall_sub_mem _ ρ
  have hb' : IsUnit (β₀.hom b) := .of_map ε _ (by
    have h : ε (β₀.hom b) = e 1 := e.symm_apply_eq.1 hb
    rw [h, map_one]
    exact isUnit_one)
  let B := Localization.Away b
  have : Algebra.Etale B₀ B := .of_isLocalizationAway b
  have : Algebra.Etale P B := .comp P B₀ B
  let β : B →ₐ[P] O := IsLocalization.liftAlgHom (M := .powers b) (f := β₀.hom)
    (by rintro ⟨_, n, rfl⟩; simpa using hb'.pow n)
  let l : B₀ ⟶ .of P B := CommAlgCat.ofHom (IsScalarTower.toAlgHom P B₀ B)
  have hβ : l ≫ CommAlgCat.ofHom β = β₀ :=
    CommAlgCat.hom_ext (AlgHom.ext fun x ↦ IsLocalization.lift_eq _ x)
  have hl : (J.torsionComplex N).map _ (r (.of P B)) x =
      (J.torsionComplex N).d _ _ ((J.torsionComplex N).map _ (T.map l) y₀) := by
    rw [d_map, hy₀, ← map_comp, ← map_comp, ← hr (h ≫ l), T.map_comp]
  obtain ⟨w, v, hw, hv⟩ := exists_d_eq_of_scale J hN a ha hM hε hB β hx hl
  refine ⟨w, v, hw, hv.trans (Eq.trans ?_ hy)⟩
  rw [← hβ, T.map_comp, map_comp]
  rfl

include hN hε in
/-- The localisation of affine space at a homogeneous polynomial has the same cohomology as its
restriction to a strict localisation `O` at the origin. -/
theorem isTorsionEquiv_away_of_isHomogeneous {g : MvPolynomial ι k} {d : ℕ}
    (hg : g.IsHomogeneous d) : J.IsTorsionEquiv N (Algebra.TensorProduct.includeLeft :
      Localization.Away g →ₐ[k] Localization.Away g ⊗[MvPolynomial ι k] O) := by
  let P := MvPolynomial ι k
  let M := Localization.Away g
  let C := Localization.Away (Polynomial.X : M[X])
  have hg₀ : IsUnit (algebraMap P M g) := IsLocalization.Away.algebraMap_isUnit g
  let i := IsScalarTower.toAlgHom k P M
  have hX : IsUnit (algebraMap M[X] C Polynomial.X) := IsLocalization.Away.algebraMap_isUnit _
  let f : P →ₐ[k] C :=
    (IsScalarTower.toAlgHom k M[X] C).comp ((Polynomial.mapAlgHom i).comp (scale ι k))
  have hf : IsUnit (f g) := by
    change IsUnit (algebraMap M[X] C ((scale ι k g).map i.toRingHom))
    rw [scale_of_isHomogeneous hg, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, map_mul, map_pow]
    exact (hX.pow d).mul ((hg₀.map Polynomial.C).map (algebraMap M[X] C))
  refine isTorsionEquiv_of_scale J hN (IsLocalization.liftAlgHom (M := .powers g) (f := f)
    (by rintro ⟨_, n, rfl⟩; simpa using hf.pow n)) (fun p ↦ IsLocalization.lift_eq _ p)
    (fun t ht ↦ ?_) hε
  let s : P →ₐ[k] M := i.comp ((unscale t).comp Polynomial.CAlgHom)
  have hs : IsUnit (s g) := by
    have h := congr_arg (algebraMap P M) (unscale_scale ht g)
    rw [scale_of_isHomogeneous hg, map_mul, map_mul] at h
    exact isUnit_of_mul_isUnit_right (h ▸ hg₀)
  let sM : M →ₐ[k] M := IsLocalization.liftAlgHom (M := .powers g) (f := s)
    (by rintro ⟨_, n, rfl⟩; simpa using hs.pow n)
  let l₀ : M[X] →ₐ[k] M := Polynomial.eval₂AlgHom sM (algebraMap k M t) fun _ ↦ .all _ _
  let l : C →ₐ[k] M := IsLocalization.liftAlgHom (M := .powers (Polynomial.X : M[X])) (f := l₀) (by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, show l₀ Polynomial.X = algebraMap k M t from Polynomial.eval₂_X ..]
    exact ((IsUnit.mk0 t ht).map (algebraMap k M)).pow n)
  have h : l₀.comp (Polynomial.mapAlgHom i) = i.comp (unscale t) := by
    refine Polynomial.algHom_ext' (AlgHom.ext fun p ↦ ?_) ?_
    · exact (congr_arg l₀ (Polynomial.map_C _)).trans
        ((Polynomial.eval₂_C ..).trans (IsLocalization.lift_eq _ p))
    · refine (congr_arg l₀ (Polynomial.map_X _)).trans ((Polynomial.eval₂_X ..).trans ?_)
      exact ((congr_arg i (unscale_X t)).trans (i.commutes t)).symm
  have hl (p : P[X]) : l (algebraMap M[X] C (algebraMap P[X] M[X] p)) =
      algebraMap P M (unscale t p) := (IsLocalization.lift_eq _ _).trans congr($h p)
  refine ⟨l, AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (.powers g)
    (RingHom.ext fun p ↦ (congr_arg l (IsLocalization.lift_eq _ p)).trans
      ((hl _).trans (congr_arg _ (unscale_scale ht p))))), hl⟩

end Supplements.EtaleCohomology
