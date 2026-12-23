/-
Lemmas only: the empty link in the completed skein of three-space.
-/
import Canon.Lemmas.SkeinCount.PlaneSkein
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.Existence
import Mathlib.RingTheory.Filtration

/-!
# The empty link in the completed skein of three-space

Links in three-space have values in `ℚ[a^±]((z))`, the framed HOMFLYPT polynomial. The coefficient
of `z ^ (-k)` is divisible by `(a - a⁻¹) ^ k`. So the coefficient of `z ^ 0` of a series of links is
well defined modulo each power of `a - a⁻¹`, and a series of multiples of the empty link is zero
only if all its coefficients are.

* `SkeinsOnBranes.spaceValue_mem`: the coefficients of the value.

This file contains lemmas and auxiliary definitions only.
-/

open Skein SkeinStructure.BandBridge SkeinStructure.UnknotEvaluation
open SkeinCount (framingVar rootVar CountSkein)
open scoped Manifold ContDiff LaurentPolynomial LaurentSeries

noncomputable section

namespace SkeinsOnBranes

/-- The difference `a - a⁻¹`. -/
def framingDiff : ℚ[T;T⁻¹] := LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)

/-- The series in which the coefficient of `z ^ (-k)` is divisible by `(a - a⁻¹) ^ k`. -/
def spaceRing : Subring ℚ[T;T⁻¹]⸨X⸩ where
  carrier := {p | ∀ i : ℤ, framingDiff ^ (-i).toNat ∣ p.coeff i}
  zero_mem' _ := dvd_zero _
  one_mem' i := by
    rw [HahnSeries.coeff_one]
    split_ifs with h
    · simp [h]
    · exact dvd_zero _
  add_mem' hp hq i := dvd_add (hp i) (hq i)
  neg_mem' hp i := (dvd_neg).2 (hp i)
  mul_mem' {p q} hp hq i := by
    rw [HahnSeries.coeff_mul]
    refine Finset.dvd_sum fun ij hij => ?_
    have h := (Finset.mem_antidiagonal.1 hij).2.2
    exact (pow_dvd_pow _ (by omega)).trans
      ((pow_add _ _ _).dvd.trans (mul_dvd_mul (hp ij.1) (hq ij.2)))

/-- A series of one term in this ring. -/
theorem single_mem_spaceRing {n : ℤ} {p : ℚ[T;T⁻¹]} (h : framingDiff ^ (-n).toNat ∣ p) :
    HahnSeries.single n p ∈ spaceRing := fun i => by
  rw [HahnSeries.coeff_single]
  split_ifs with hi
  · rwa [hi]
  · exact dvd_zero _

/-- An element divisible by all powers of `a - a⁻¹` is zero. -/
theorem eq_zero_of_forall_pow_dvd {p : ℚ[T;T⁻¹]} (h : ∀ n : ℕ, framingDiff ^ n ∣ p) : p = 0 := by
  have : IsNoetherianRing ℚ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℚ)) _ inferInstance
  have h1 : Ideal.span {framingDiff} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h2
    have h3 := h2.map (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1)
    rw [framingDiff, map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T] at h3
    simp at h3
  have h2 := Ideal.iInf_pow_eq_bot_of_isDomain _ h1
  rw [← Ideal.mem_bot, ← h2, Ideal.mem_iInf]
  intro n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h n

/-- The variable `z` is invertible. -/
theorem isUnit_rootVar_sub : IsUnit (↑rootVar - ↑rootVar⁻¹ : ℚ[T;T⁻¹]⸨X⸩) := by
  refine rootVar_sub ▸ IsUnit.of_mul_eq_one (HahnSeries.single (-1) 1) ?_
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
  rfl

/-- **The value of a link** in three-space, its framed HOMFLYPT polynomial. -/
def spaceValue (c : OrientedLinkClass (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : ℚ[T;T⁻¹]⸨X⸩ :=
  Homfly.planeValue 1 framingVar⁻¹ isUnit_rootVar_sub (planeLink isPlacement_id c)

/-- The value of the empty link. -/
theorem spaceValue_empty :
    spaceValue (.mk Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1 := by
  have h : planeLink isPlacement_id (.mk Fin.elim0 (IsBandFamily.of_fin_zero _)) =
      Homfly.ClosedSkein.mk 1 framingVar⁻¹ _ (Homfly.ClosedLink.empty Set.univ) := by
    refine (bandValue_eq_mk rfl).trans (congrArg _ (Subtype.ext ?_))
    exact congrArg (fun p => (⟨0, 0, p⟩ : Homfly.FramedCurves))
      (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  rw [spaceValue, h, Homfly.planeValue_empty]

/-- The coefficients of the value of a link. -/
theorem spaceValue_mem (c : OrientedLinkClass (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    spaceValue c ∈ spaceRing := by
  obtain ⟨⟨k, b, hb⟩, rfl⟩ := Quotient.exists_rep c
  let a (k : ℤ) : spaceRing := ⟨HahnSeries.single 0 (LaurentPolynomial.T k),
    single_mem_spaceRing (by simp)⟩
  let z : spaceRing := ⟨HahnSeries.single 1 1, single_mem_spaceRing (by simp)⟩
  let δ : spaceRing := ⟨HahnSeries.single (-1) framingDiff, single_mem_spaceRing (by simp)⟩
  have ha : IsUnit (a 1) := by
    refine IsUnit.of_mul_eq_one (a (-1)) (Subtype.ext ?_)
    change HahnSeries.single 0 _ * HahnSeries.single 0 _ = (1 : ℚ[T;T⁻¹]⸨X⸩)
    rw [HahnSeries.single_mul_single, ← LaurentPolynomial.T_add]
    rfl
  have hδ : HahnSeries.single (-1) framingDiff * (rootVar.val - rootVar⁻¹.val) =
      (framingVar⁻¹)⁻¹.val - framingVar⁻¹.val := by
    rw [rootVar_sub, HahnSeries.single_mul_single, neg_add_cancel, mul_one, inv_inv, framingDiff,
      HahnSeries.single_sub]
    rfl
  let Φ : Homfly.FramedSkein (Manifold.Orientation.euclidean 3) (a 1) z δ →ₗ[spaceRing]
      ℚ[T;T⁻¹]⸨X⸩ := Homfly.FramedSkein.lift spaceValue
    (fun n m bp bm bz hp hm hz h => by
      refine (map_sub _ _ _).symm.trans ((congrArg _ (linkValue_triple _ hp hm hz h)).trans ?_)
      exact (map_smul _ _ _).trans (congrArg (· • spaceValue (.mk bz hz)) rootVar_sub))
    (fun n b k c hb hc h => by
      refine (congrArg _ (linkValue_twist _ hb hc h)).trans ?_
      rw [map_smul, inv_inv]
      rfl)
    (fun n b φ hb hb' hφ hd => by
      refine (congrArg _ (linkValue_circle _ isUnit_rootVar_sub hδ hb hb' hφ hd)).trans ?_
      rw [map_smul]
      rfl)
  obtain ⟨r, hr⟩ := exists_eq_smul_mk_empty ha (Homfly.FramedSkein.mk _ (a 1) z δ b hb)
  have hΦ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hb : IsBandFamily (𝓡 3) b) :
      Φ (Homfly.FramedSkein.mk _ (a 1) z δ b hb) = spaceValue (.mk b hb) :=
    Homfly.FramedSkein.lift_mk _ _ _ _ b hb
  have h := congrArg Φ hr
  rw [map_smul, hΦ, hΦ, spaceValue_empty] at h
  exact (show spaceValue (.mk b hb) = r.1 from h.trans (mul_one _)) ▸ r.2

/-- The coefficient of `z ^ 0` of a series of links in space, modulo a power of `a - a⁻¹`. -/
theorem exists_coeffMap (N : ℕ) :
    ∃ γ : CompletedSkein (Manifold.Orientation.euclidean 3) →+
        ℚ[T;T⁻¹] ⧸ Ideal.span {framingDiff ^ N},
      (∀ f, (∀ n < (N : ℤ), f.coeff n = 0) → γ (CompletedSkein.mk _ f) = 0) ∧
        ∀ n e c, γ (CompletedSkein.mk _ (.monomial n e c)) =
          Ideal.Quotient.mk _ ((planeScalar n e * spaceValue c).coeff 0) := by
  let ψ : CountSkein Set.univ →+ ℚ[T;T⁻¹] ⧸ Ideal.span {framingDiff ^ N} :=
    ((Ideal.Quotient.mk _).toAddMonoidHom.comp (HahnSeries.coeff.addMonoidHom 0)).comp
      (Homfly.planeValue 1 framingVar⁻¹ isUnit_rootVar_sub).toAddMonoidHom
  have hψ (n : ℤ) (e : ConnectedComponents (EuclideanSpace ℝ (Fin 3)) →₀ ℤ)
      (c : OrientedLinkClass (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
      ψ (planeScalar n e • planeLink isPlacement_id c) =
        Ideal.Quotient.mk _ ((planeScalar n e * spaceValue c).coeff 0) :=
    congrArg (fun x : ℚ[T;T⁻¹]⸨X⸩ => Ideal.Quotient.mk _ (x.coeff 0))
      (map_smul (Homfly.planeValue 1 framingVar⁻¹ isUnit_rootVar_sub) _ _)
  refine (CompletedSkein.existsUnique_addMonoidHom _
    (φ := fun n e c => ψ (planeScalar n e • planeLink isPlacement_id c)) (N := N)
    (fun n hn => funext₂ fun e c => ?_) (fun n e _ _ _ _ _ hp hm hz ht => ?_)
    (fun n e _ _ _ _ hb hc ht => ?_) fun n e _ _ _ hb hb' hψ hd => ?_).exists.imp
      fun γ hγ => ⟨hγ.1, fun n e c => (hγ.2 n e c).trans (hψ n e c)⟩
  · rw [hψ, planeScalar, HahnSeries.coeff_single_mul, zero_sub]
    refine Ideal.Quotient.eq_zero_iff_dvd _ _ |>.2 (dvd_mul_of_dvd_right ?_ _)
    exact (pow_dvd_pow _ (by omega)).trans (spaceValue_mem c (-n))
  · rw [← map_sub, smul_planeLink_triple _ _ _ hp hm hz ht]
  · exact congrArg ψ (smul_planeLink_twist _ n e hb hc ht _)
  · rw [← map_sub]
    exact congrArg ψ (smul_planeLink_circle _ n e hb hb' hψ hd _)

/-- A coefficient with the variable `a` for all framing variables. -/
def spaceScalar : FramingRing (EuclideanSpace ℝ (Fin 3)) →+ ℚ[T;T⁻¹] :=
  (Finsupp.liftAddHom fun e => zmultiplesHom _ (LaurentPolynomial.T (e.sum fun _ k => k))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- The value of a monomial. -/
theorem spaceScalar_single (e : ConnectedComponents (EuclideanSpace ℝ (Fin 3)) →₀ ℤ) :
    spaceScalar (.single e 1) = LaurentPolynomial.T (e.sum fun _ k => k) :=
  (Finsupp.liftAddHom_apply_single _ _ _).trans (by simp)

/-- Space has one framing variable, so no coefficient is lost. -/
theorem spaceScalar_injective : Function.Injective spaceScalar := by
  refine (injective_iff_map_eq_zero _).2 fun p hp =>
    AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  have h : ((Finsupp.applyAddHom (e.sum fun _ k => k)).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom).comp spaceScalar =
      (Int.castAddHom ℚ).comp ((Finsupp.applyAddHom e).comp
        AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom) :=
    AddMonoidAlgebra.addHom_ext' fun e' => AddMonoidHom.ext_int <| by
      let x₀ : ConnectedComponents (EuclideanSpace ℝ (Fin 3)) := (0 : EuclideanSpace ℝ (Fin 3))
      have hs (e : ConnectedComponents (EuclideanSpace ℝ (Fin 3)) →₀ ℤ) :
          e = Finsupp.single x₀ (e.sum fun _ k => k) := by
        have h1 : e = Finsupp.single x₀ (e x₀) := Finsupp.ext fun x => by
          rw [Subsingleton.elim x x₀, Finsupp.single_eq_same]
        exact h1.trans (congrArg _ ((congrArg (Finsupp.sum · fun _ k => k) h1).trans
          (Finsupp.sum_single_index rfl)).symm)
      change (spaceScalar (.single e' 1)).coeff _ =
        (((AddMonoidAlgebra.single e' 1 : FramingRing (EuclideanSpace ℝ (Fin 3))).coeff e : ℤ) : ℚ)
      rw [spaceScalar_single]
      change Finsupp.single _ _ _ = ((Finsupp.single e' 1 e : ℤ) : ℚ)
      rw [Finsupp.single_apply, Finsupp.single_apply]
      by_cases he : e' = e
      · rw [if_pos he, if_pos (by rw [he]), Int.cast_one]
      · rw [if_neg he, if_neg fun h => he ((hs e').trans ((congrArg _ h).trans (hs e).symm)),
          Int.cast_zero]
  have h1 := DFunLike.congr_fun h p
  refine Int.cast_injective (α := ℚ) (h1.symm.trans ?_)
  change (spaceScalar p).coeff _ = _
  rw [hp]
  rfl

/-- **The empty link in three-space.**  A series of multiples of the empty link is zero only if all
its coefficients are. -/
theorem eq_zero_of_mk_eq_zero {f : SeriesSpace (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {c : ℤ → FramingRing (EuclideanSpace ℝ (Fin 3))}
    (hf : ∀ n, f.coeff n = Finsupp.single (.mk Fin.elim0 (IsBandFamily.of_fin_zero _)) (c n))
    (h : CompletedSkein.mk (Manifold.Orientation.euclidean 3) f = 0) (m : ℤ) : c m = 0 := by
  let g : SeriesSpace (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := (HahnSeries.single (-m) 1 :
    LaurentSeries (FramingRing (EuclideanSpace ℝ (Fin 3)))) • f
  have hg : CompletedSkein.mk (Manifold.Orientation.euclidean 3) g = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.smul_mem _ _ ((Submodule.Quotient.mk_eq_zero _).1 h))
  refine spaceScalar_injective (Eq.trans (eq_zero_of_forall_pow_dvd fun N => ?_)
    (map_zero spaceScalar).symm)
  obtain ⟨γ, h0, h1⟩ := exists_coeffMap (N + 1)
  obtain ⟨n₀, hn⟩ : ∃ n₀ : ℤ, ∀ n < n₀, g.coeff n = 0 := g.2
  have h2 := CompletedSkein.map_mk (n₀ := min n₀ 0) h0 h1 fun n h => hn n (by omega)
  have h3 (n : ℤ) : SeriesSpace.combine (fun e c => Ideal.Quotient.mk
      (Ideal.span {framingDiff ^ (N + 1)}) ((planeScalar n e * spaceValue c).coeff 0))
        (g.coeff n) = if n = 0 then Ideal.Quotient.mk _ (spaceScalar (c m)) else 0 := by
    have h4 : (SeriesSpace.combine fun e c => Ideal.Quotient.mk
        (Ideal.span {framingDiff ^ (N + 1)}) ((planeScalar n e * spaceValue c).coeff 0)).comp
          (Finsupp.singleAddHom (.mk Fin.elim0 (IsBandFamily.of_fin_zero _))) =
        if n = 0 then (Ideal.Quotient.mk _).toAddMonoidHom.comp spaceScalar else 0 :=
      AddMonoidAlgebra.addHom_ext' fun e => AddMonoidHom.ext_int <| by
        refine (SeriesSpace.combine_single _ _ e).trans ?_
        rw [spaceValue_empty, mul_one, planeScalar, HahnSeries.coeff_single]
        by_cases hn : n = 0
        · rw [if_pos hn.symm, if_pos hn]
          exact congrArg _ (spaceScalar_single e).symm
        · rw [if_neg (Ne.symm hn), if_neg hn, map_zero]
          rfl
    rw [SeriesSpace.coeff_single_smul, one_smul, hf]
    refine (DFunLike.congr_fun h4 _).trans ?_
    split_ifs with hn
    · rw [hn, sub_neg_eq_add, zero_add]
      rfl
    · rfl
  rw [hg, map_zero] at h2
  simp only [h3] at h2
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ico.2 ⟨min_le_right _ _, by omega⟩)] at h2
  exact (pow_dvd_pow _ N.le_succ).trans ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 h2.symm)

/-- **The framed HOMFLYPT polynomial.** Each link in three-space is a multiple of the empty link, by
exactly one series. -/
theorem existsUnique_smul_mk_empty {k : ℕ} {b : Fin k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily (𝓡 3) b) : ∃! r : LaurentSeries (FramingRing (EuclideanSpace ℝ (Fin 3))),
      CompletedSkein.mk (Manifold.Orientation.euclidean 3) (.link (.mk b hb)) =
        r • CompletedSkein.mk (Manifold.Orientation.euclidean 3)
          (.link (.mk Fin.elim0 (IsBandFamily.of_fin_zero _))) := by
  have hδ : (HahnSeries.single 1 1 : LaurentSeries (FramingRing (EuclideanSpace ℝ (Fin 3)))) *
      (HahnSeries.single (-1) 1 * (framingPower 0 1 - framingPower 0 (-1))) =
        framingPower 0 1 - framingPower 0 (-1) := by
    rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    exact one_mul _
  obtain ⟨Φ, hΦ, -⟩ := exists_skeinMap (Manifold.Orientation.euclidean 3) 0 hδ
  have ha : IsUnit (framingPower (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine IsUnit.of_mul_eq_one (framingPower 0 (-1)) ?_
    rw [framingPower, framingPower, HahnSeries.single_mul_single,
      AddMonoidAlgebra.single_mul_single,
      ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, add_zero, mul_one]
    rfl
  obtain ⟨r, hr⟩ := exists_eq_smul_mk_empty ha (Homfly.FramedSkein.mk _ _ _ _ b hb)
  have h := congrArg Φ hr
  rw [map_smul, hΦ, hΦ] at h
  refine ⟨r, h, fun s hs => sub_eq_zero.1 (HahnSeries.ext (funext fun n =>
    eq_zero_of_mk_eq_zero (SeriesSpace.coeff_smul_link (s - r) _) ?_ n))⟩
  rw [CompletedSkein.mk_smul, sub_smul, ← hs, ← h, sub_self]

end SkeinsOnBranes
