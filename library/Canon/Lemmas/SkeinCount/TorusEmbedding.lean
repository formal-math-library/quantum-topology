/-
Lemmas only: the skein of the solid torus in its completion.
-/
import Canon.Lemmas.Homfly.FramedSkein.Spanning.AnnulusPolynomial
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.SkeinCount.Completion
import Canon.Lemmas.SkeinCount.SpaceSkein
import Canon.Lemmas.Skein.HeightMirror

/-!
# The skein of the solid torus in its completion

The framed HOMFLYPT skein of the solid torus over the Laurent series in `z` with coefficients in
`ℚ[a^±]` has the products of closed curves as a basis.  In the coordinates of a link the coefficient
of `z ^ (-k)` is divisible by `(a - a⁻¹) ^ k`, so an element that vanishes in the completed skein
has coordinates divisible by all powers of `a - a⁻¹`.

* `SkeinsOnBranes.exists_coordinates`: the coordinates.
* `SkeinsOnBranes.exists_injective_framedSkein`: **the skein of the solid torus lies in the
  completed skein.**

This file contains lemmas and auxiliary definitions only.
-/

open Homfly Skein MvPolynomial
open LaurentPolynomial (T)
open EllipticHall (qDiff)
open SkeinCount (framingVar rootVar)
open scoped Manifold ContDiff LaurentPolynomial LaurentSeries

noncomputable section

namespace SkeinsOnBranes

/-! ### The coefficients -/

/-- Laurent polynomials in `z` as Laurent series, with a map of the coefficients. -/
def seriesHom {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) : A[T;T⁻¹] →+* B⸨X⸩ :=
  AddMonoidAlgebra.liftNCRingHom (HahnSeries.C.comp g)
    { toFun := fun n => HahnSeries.single n.toAdd 1
      map_one' := rfl
      map_mul' := fun m n => by rw [HahnSeries.single_mul_single, one_mul]; rfl }
    fun _ _ => Commute.all _ _

/-- The series of a monomial. -/
theorem seriesHom_single {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (n : ℤ) (r : A) :
    seriesHom g (.single n r) = HahnSeries.single n (g r) := by
  refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
  change HahnSeries.single 0 (g r) * HahnSeries.single n 1 = _
  rw [HahnSeries.single_mul_single, zero_add, mul_one]

/-- The coefficients of the series. -/
theorem coeff_seriesHom {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (p : A[T;T⁻¹])
    (n : ℤ) : (seriesHom g p).coeff n = g (p.coeff n) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact (map_zero g).symm
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq]
    exact (map_add g _ _).symm
  | single m r =>
    rw [seriesHom_single, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases h : n = m
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), map_zero]

/-- An injective map of the coefficients loses nothing. -/
theorem seriesHom_injective {A B : Type*} [CommRing A] [CommRing B] {g : A →+* B}
    (hg : Function.Injective g) : Function.Injective (seriesHom g) := fun p q h =>
  LaurentPolynomial.ext fun n => hg (by rw [← coeff_seriesHom, ← coeff_seriesHom, h])

/-- The ring `ℤ[a^±]` in `ℚ[a^±]`. -/
abbrev toRational : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)

/-- No coefficient is lost. -/
theorem toRational_injective : Function.Injective toRational := fun p q h =>
  LaurentPolynomial.ext fun n => Int.cast_injective (α := ℚ) <| by
    have h1 := congrArg (fun r : ℚ[T;T⁻¹] => r.coeff n) h
    simpa using h1

/-- The differences of the powers of `q ^ (1/2)` are invertible series. -/
theorem isUnit_qDiff_rootVar (n : ℤ) (hn : n ≠ 0) : IsUnit (qDiff rootVar n) := by
  have hpos : ∀ k : ℕ, 0 < k → IsUnit (qDiff rootVar (k : ℤ)) := fun k hk => by
    have h := LowDimensionalTopology.OoguriVafa.isUnit_halfPower_pow_sub_one ℚ[T;T⁻¹] hk
    have h1 := Supplements.pow_two_mul_sub_one rootVar k
    exact isUnit_of_mul_isUnit_right (h1 ▸ h)
  rcases Int.natAbs_eq n with h | h
  · exact h ▸ hpos _ (Int.natAbs_pos.2 hn)
  · have h1 := (hpos _ (Int.natAbs_pos.2 hn)).neg
    rw [h]
    simpa [qDiff] using h1

section Connected

variable (M : Type*) [TopologicalSpace M]

/-- The coefficients `ℤ[a_j^±]` in `ℚ[a^±]`, where all framing variables are `a`. -/
def toPlaneCoefficients : FramingRing M →+* ℚ[T;T⁻¹] :=
  toRational.comp
    (AddMonoidAlgebra.mapDomainRingHom ℤ (Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ))

/-- The value of a monomial. -/
theorem toPlaneCoefficients_single (e : ConnectedComponents M →₀ ℤ) :
    toPlaneCoefficients M (.single e 1) = LaurentPolynomial.T (e.sum fun _ k => k) := by
  refine (congrArg toRational AddMonoidAlgebra.mapDomain_single).trans ?_
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]
  rfl

/-- A connected manifold has one framing variable, so no coefficient is lost. -/
theorem toPlaneCoefficients_injective [ConnectedSpace M] :
    Function.Injective (toPlaneCoefficients M) := by
  refine toRational_injective.comp (AddMonoidAlgebra.mapDomain_injective fun e e' h => ?_)
  have h1 (e : ConnectedComponents M →₀ ℤ) (x : ConnectedComponents M) :
      (e.sum fun _ k => k) = e x := by
    have h2 : e = Finsupp.single x (e x) := Finsupp.ext fun y => by
      rw [Subsingleton.elim y x, Finsupp.single_eq_same]
    exact (congrArg (Finsupp.sum · fun _ k => k) h2).trans (Finsupp.sum_single_index rfl)
  exact Finsupp.ext fun x => (h1 e x).symm.trans (Eq.trans h (h1 e' x))

end Connected

/-- The series of weight at least `N`: the coefficient of `z ^ i` is divisible by
`(a - a⁻¹) ^ (N - i)`. -/
def weightSubgroup (N : ℤ) : AddSubgroup ℚ[T;T⁻¹]⸨X⸩ where
  carrier := {r | ∀ i, framingDiff ^ (N - i).toNat ∣ r.coeff i}
  zero_mem' _ := dvd_zero _
  add_mem' hr hs i := dvd_add (hr i) (hs i)
  neg_mem' hr i := (dvd_neg).2 (hr i)

/-- A series of every weight is zero. -/
theorem eq_zero_of_forall_mem_weightSubgroup {r : ℚ[T;T⁻¹]⸨X⸩} (h : ∀ N, r ∈ weightSubgroup N) :
    r = 0 :=
  HahnSeries.ext <| funext fun i => eq_zero_of_forall_pow_dvd fun n => by
    have h1 := h (i + n) i
    rwa [add_sub_cancel_left, Int.toNat_natCast] at h1

/-- A monomial in `z` times a series of weight zero. -/
theorem single_mul_mem_weightSubgroup {n N : ℤ} (hn : N ≤ n) (r : ℚ[T;T⁻¹]) {s : ℚ[T;T⁻¹]⸨X⸩}
    (hs : s ∈ spaceRing) : HahnSeries.single n r * s ∈ weightSubgroup N := fun i => by
  rw [HahnSeries.coeff_single_mul]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (hs (i - n))) _

/-- The difference of opposite powers of `a` is divisible by `a - a⁻¹`. -/
theorem framingDiff_dvd (w : ℤ) : framingDiff ∣ T w - T (-w) := by
  have h (n : ℕ) : framingDiff ∣ (T n - T (-n) : ℚ[T;T⁻¹]) := by
    have h1 := sub_dvd_pow_sub_pow (T 1 : ℚ[T;T⁻¹]) (T (-1)) n
    rwa [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, mul_one, mul_neg_one] at h1
  rcases Int.natAbs_eq w with hw | hw
  · exact hw ▸ h _
  · rw [hw, neg_neg, ← neg_sub]
    exact (dvd_neg).2 (h _)

/-! ### The solid torus -/

section SolidTorus

variable {M : Type*} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)
  (D : M ≃ₘ^∞⟮I, (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ Circle × ℂ)

include D in
/-- A solid torus with either orientation is the thickened annulus with the standard one. -/
theorem exists_annulus_diffeomorph :
    ∃ D' : ((Circle × ℝ) × ℝ) ≃ₘ^∞⟮((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ), I⟯ M,
      (thickenedOrientation annulusOrientation).Preserves o D' := by
  have hφ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun p : Circle × ℂ => ((p.1, p.2.re), p.2.im) :=
    (contMDiff_fst.prodMk (Complex.reCLM.contDiff.contMDiff.comp contMDiff_snd)).prodMk
      (Complex.imCLM.contDiff.contMDiff.comp contMDiff_snd)
  have hψ : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun p : (Circle × ℝ) × ℝ => (p.1.1, Complex.equivRealProdCLM.symm (p.1.2, p.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd))
  let D₁ : ((Circle × ℝ) × ℝ) ≃ₘ^∞⟮((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯
      Circle × ℂ :=
    { toFun := fun p => (p.1.1, Complex.equivRealProdCLM.symm (p.1.2, p.2))
      invFun := fun p => ((p.1, p.2.re), p.2.im)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := hψ
      contMDiff_invFun := hφ }
  rcases Manifold.Orientation.preserves_or_neg_of_diffeomorph
    (thickenedOrientation annulusOrientation) o (D₁.trans D.symm) with h | h
  · exact ⟨_, h⟩
  · let R : ((Circle × ℝ) × ℝ) ≃ₘ^∞⟮((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ),
        ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ) × ℝ :=
      { toFun := heightMirror
        invFun := heightMirror
        left_inv := heightMirror_heightMirror
        right_inv := heightMirror_heightMirror
        contMDiff_toFun := contMDiff_heightMirror
        contMDiff_invFun := contMDiff_heightMirror }
    exact ⟨R.trans (D₁.trans D.symm), Manifold.Orientation.Preserves.diffeomorph_trans (f := R)
      (g := D₁.trans D.symm) (preserves_heightMirror annulusOrientation)
        (Manifold.Orientation.neg_preserves_iff.2 h)⟩

include D in
/-- **The coordinates of the skein of a solid torus.**  The skein over a ring `A` is generated by
the monomials in closed curves.  Each homomorphism of `A` to the Laurent series that takes `z` to
`z` and `a` to a power of `a` gives coordinates, and in those of links the coefficient of `z ^ (-k)`
is divisible by `(a - a⁻¹) ^ k`. -/
theorem exists_coordinates [T2Space M] {A : Type*} [CommRing A] {a z δ : A} (ha : IsUnit a) :
    ∃ Θ : MvPolynomial {m : ℤ // m ≠ 0} A →ₗ[A] FramedSkein o a z δ, Function.Surjective Θ ∧
      ∀ (f : A →+* ℚ[T;T⁻¹]⸨X⸩) (w : ℤ), f a = HahnSeries.single 0 (T w) →
        f z = HahnSeries.single 1 1 →
        f z * f δ = HahnSeries.single 0 (T w) - HahnSeries.single 0 (T (-w)) →
        ∃ l : FramedSkein o a z δ →ₛₗ[f] MvPolynomial {m : ℤ // m ≠ 0} ℚ[T;T⁻¹]⸨X⸩,
          (∀ p, l (Θ p) = map f p) ∧ ∀ n (b : Fin n → ℝ × ℝ → M) hb d,
            (l (.mk _ _ _ _ b hb)).coeff d ∈ spaceRing := by
  obtain ⟨D', hD'⟩ := exists_annulus_diffeomorph o D
  have hD₀ := Manifold.Orientation.Preserves.diffeomorph_symm hD'
  let J := FramedSkein.map a z δ D'.contMDiff D'.injective hD'
  let J' := FramedSkein.map a z δ D'.symm.contMDiff D'.symm.injective hD₀
  have hJ (x) : J (J' x) = x := by
    refine LinearMap.congr_fun (f := J.comp J') (g := LinearMap.id)
      (FramedSkein.hom_ext fun m b hb => ?_) x
    refine (congrArg J (FramedSkein.map_mk ..)).trans ((FramedSkein.map_mk ..).trans ?_)
    exact FramedSkein.mk_congr _ _ _ _ <| OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _)
      fun i => funext fun q => D'.apply_symm_apply _
  have hJ' (x) : J' (J x) = x := by
    refine LinearMap.congr_fun (f := J'.comp J) (g := LinearMap.id)
      (FramedSkein.hom_ext fun m b hb => ?_) x
    refine (congrArg J' (FramedSkein.map_mk ..)).trans ((FramedSkein.map_mk ..).trans ?_)
    exact FramedSkein.mk_congr _ _ _ _ <| OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _)
      fun i => funext fun q => D'.symm_apply_apply _
  obtain ⟨Θ, hΘ, hs⟩ := FramedAnnulus.exists_polynomialMap (z := z) (δ := δ) ha
  refine ⟨J.comp Θ.toLinearMap, fun x => (hs (J' x)).imp fun p hp => (congrArg J hp).trans (hJ x),
    fun f w hfa hfz hfδ => ?_⟩
  -- the polynomial algebra over the series
  let v : ℚ[T;T⁻¹]⸨X⸩ˣ := Units.mk (HahnSeries.single 0 (T (-w))) (HahnSeries.single 0 (T w))
    (by rw [HahnSeries.single_mul_single, ← LaurentPolynomial.T_add, neg_add_cancel]; rfl)
    (by rw [HahnSeries.single_mul_single, ← LaurentPolynomial.T_add, add_neg_cancel]; rfl)
  obtain ⟨Θ', hΘ', hs'⟩ := FramedAnnulus.exists_polynomialMap (z := f z) (δ := f δ) (ha.map f)
  have hi : Function.Injective Θ' := FramedAnnulus.injective_polynomialMap (s := rootVar)
    (v := v) isUnit_qDiff_rootVar hfa (hfz.trans rootVar_sub.symm) hfδ hΘ'
  let Ξ := AlgEquiv.ofBijective Θ' ⟨hi, hs'⟩
  obtain ⟨e, he, hmul, -⟩ := FurtherTheory.FramedSkein.exists_extendScalars f annulusOrientation
    (a := a) (z := z) (δ := δ) rfl rfl rfl
  refine ⟨(Ξ.symm.toLinearMap.comp e).comp J', fun p => ?_, fun n b hb d => ?_⟩
  · refine (congrArg (fun x => Ξ.symm (e x)) (hJ' _)).trans (Ξ.symm_apply_eq.2 ?_)
    exact FramedAnnulus.map_polynomialMap hΘ hΘ' he hmul p
  -- the subring that contains the coefficients of links
  have hfδ' : f δ = HahnSeries.single (-1) (T w - T (-w)) := by
    have h := congrArg (HahnSeries.single (-1) 1 * ·) hfδ
    simp only [hfz] at h
    rw [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul, ← HahnSeries.single_sub,
      HahnSeries.single_mul_single, add_zero, one_mul] at h
    exact (one_mul (f δ)).symm.trans h
  let a₀ (k : ℤ) : spaceRing := ⟨HahnSeries.single 0 (T k), single_mem_spaceRing (by simp)⟩
  let z₀ : spaceRing := ⟨HahnSeries.single 1 1, single_mem_spaceRing (by simp)⟩
  let δ₀ : spaceRing := ⟨HahnSeries.single (-1) (T w - T (-w)),
    single_mem_spaceRing (by simpa using framingDiff_dvd w)⟩
  have ha₀ : IsUnit (a₀ w) := .of_mul_eq_one (a₀ (-w)) (Subtype.ext v.inv_mul)
  obtain ⟨Θ₀, hΘ₀, hs₀⟩ := FramedAnnulus.exists_polynomialMap (z := z₀) (δ := δ₀) ha₀
  obtain ⟨e₀, he₀, hmul₀, -⟩ := FurtherTheory.FramedSkein.exists_extendScalars spaceRing.subtype
    annulusOrientation (a := a₀ w) (z := z₀) (δ := δ₀) hfa hfz hfδ'
  obtain ⟨p, hp⟩ := hs₀ (FramedSkein.mk _ _ _ _ _
    (hb.comp_of_preserves D'.symm.contMDiff D'.symm.injective hD₀))
  have h1 := FramedAnnulus.map_polynomialMap hΘ₀ hΘ' he₀ hmul₀ p
  rw [hp, he₀] at h1
  have h2 : e (J' (.mk _ _ _ _ b hb)) = Θ' (map spaceRing.subtype p) :=
    (congrArg e (FramedSkein.map_mk ..)).trans ((he _ _ _).trans h1)
  have h3 : Ξ.symm (e (J' (.mk _ _ _ _ b hb))) = map spaceRing.subtype p := Ξ.symm_apply_eq.2 h2
  refine (congrArg (fun q => coeff d q ∈ spaceRing) h3).mpr ?_
  rw [coeff_map]
  exact (p.coeff d).2

end SolidTorus

/-- **The skein of the solid torus lies in the completed skein.**  The framed skein of `S¹ × ℂ` over
`ℤ[a^±, z^±]`, with `δ = (a - a⁻¹) / z`, maps injectively to the completed skein, links to links. -/
theorem exists_injective_framedSkein
    (o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (p : Circle × ℂ)
    {a δ : LaurentPolynomial (FramingRing (Circle × ℂ))} (ha : a = framingVariable ↑p 1)
    (hδ : T 1 * δ = a - framingVariable ↑p (-1)) :
    ∃ Φ : FramedSkein o a (T 1) δ →+ CompletedSkein o, Function.Injective Φ ∧
      ∀ r m (b : Fin m → ℝ × ℝ → Circle × ℂ) hb, Φ (r • .mk o a _ δ b hb) =
        .mk o (toLaurentSeries (Circle × ℂ) r • .link (.mk b hb)) := by
  obtain ⟨Φ, F, e, hΦ, hF, he, -⟩ := exists_limit_framedSkein o p ha hδ
  refine ⟨Φ, (injective_iff_map_eq_zero Φ).2 fun x hx => ?_, hΦ⟩
  let f := seriesHom (toPlaneCoefficients (Circle × ℂ))
  have hf : Function.Injective f := seriesHom_injective (toPlaneCoefficients_injective _)
  have hv (k : ℤ) : f (framingVariable ↑p k) = HahnSeries.single 0 (T k) := by
    refine (seriesHom_single _ 0 _).trans (congrArg _ ((toPlaneCoefficients_single _ _).trans ?_))
    rw [Finsupp.sum_single_index rfl]
  have hfa : f a = HahnSeries.single 0 (T 1) := ha ▸ hv 1
  have hfz : f (T 1) = HahnSeries.single 1 1 :=
    (seriesHom_single _ 1 1).trans (congrArg _ (map_one _))
  have hfδ : f (T 1) * f δ = HahnSeries.single 0 (T 1) - HahnSeries.single 0 (T (-1)) := by
    rw [← map_mul, hδ, map_sub, hfa, hv]
  have hu : a * framingVariable ↑p (-1) = 1 := hf <| by
    rw [map_mul, hfa, hv, HahnSeries.single_mul_single, ← LaurentPolynomial.T_add, map_one]
    rfl
  obtain ⟨Θ, hΘ, hc⟩ := exists_coordinates o (Diffeomorph.refl _ _ _) (.of_mul_eq_one _ hu)
  obtain ⟨l, hl, hlm⟩ := hc f 1 hfa hfz hfδ
  obtain ⟨q, rfl⟩ := hΘ x
  -- the coordinates have every weight
  refine (congrArg Θ (MvPolynomial.ext q 0 fun d => hf ?_)).trans (map_zero Θ)
  rw [coeff_zero, map_zero, ← coeff_map, ← hl]
  refine eq_zero_of_forall_mem_weightSubgroup fun N => ?_
  let g : FramedSkein o a (T 1) δ →+ ℚ[T;T⁻¹]⸨X⸩ :=
    (lcoeff ℚ[T;T⁻¹]⸨X⸩ d).toAddMonoidHom.comp l.toAddMonoidHom
  have h1 : F N ≤ (weightSubgroup N).comap g := by
    rw [hF, AddSubgroup.closure_le]
    rintro _ ⟨n, hn, r, m, b, hb, rfl⟩
    have h2 : g ((.single n r : LaurentPolynomial (FramingRing (Circle × ℂ))) • .mk o a _ δ b hb) =
        HahnSeries.single n (toPlaneCoefficients _ r) * coeff d (l (.mk o a _ δ b hb)) :=
      (congrArg (coeff d) (map_smulₛₗ l _ _)).trans
        ((coeff_smul _ _ _).trans (congrArg (· * _) (seriesHom_single _ n r)))
    exact (congrArg (· ∈ weightSubgroup N) h2).mpr
      (single_mul_mem_weightSubgroup hn _ (hlm m b hb d))
  exact h1 ((QuotientAddGroup.eq_zero_iff _).1 ((he _ N).symm.trans
    (congrFun ((congrArg e hx).trans (map_zero e)) N)))

end SkeinsOnBranes
