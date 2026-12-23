/-
Lemmas only: the skein of several solid tori in its completion.
-/
import Canon.Lemmas.SkeinCount.TensorCompletion
import Canon.Lemmas.SkeinCount.TorusEmbedding

/-!
# The skein of several solid tori in its completion

The skein of a manifold whose components are solid tori, the tensor product over `ℤ[z^±]` of the
framed skeins of the components, lies in the completed skein.

* `SkeinsOnBranes.exists_injective_tensorSkein`: **the embedding.**

This file contains lemmas and auxiliary definitions only.
-/

open Homfly Skein TopologicalSpace
open MvPolynomial (coeff coeff_map coeff_monomial coeff_smul map monomial)
open LaurentPolynomial (T C)
open scoped Manifold ContDiff LaurentPolynomial LaurentSeries TensorProduct

noncomputable section

namespace SkeinsOnBranes

/-- Finitely many nonzero integral vectors have nonzero products with one vector. -/
theorem exists_sum_mul_ne_zero {J : Type*} [Fintype J] {S : Set (J → ℤ)} (hS : S.Finite)
    (h0 : 0 ∉ S) : ∃ w : J → ℤ, ∀ v ∈ S, ∑ j, w j * v j ≠ 0 := by
  classical
  have := hS.to_subtype
  obtain ⟨u, hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun v : S => ∑ j, (v.1 j : ℚ) • (LinearMap.proj j : (J → ℚ) →ₗ[ℚ] ℚ)) fun v => by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (ne_of_mem_of_not_mem v.2 h0)
      exact ⟨Pi.single j 1, by simpa [Pi.single_apply] using hj⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) u
  choose w hw using hb
  refine ⟨w, fun v hv h => hu ⟨v, hv⟩ ?_⟩
  have h1 (j) : (w j : ℚ) = (b : ℤ) * u j := (hw j).trans (zsmul_eq_mul _ _)
  have h2 : ((b : ℤ) : ℚ) * ∑ j, (v j : ℚ) * u j = 0 := by
    rw [Finset.mul_sum, ← Int.cast_zero, ← h, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul, h1]
    ring
  simpa using (mul_eq_zero.1 h2).resolve_left (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero b.2))

/-- Laurent polynomials in `a` and `z` as series in `z`, where `a` goes to a power of `a`. -/
theorem exists_powerHom (w : ℤ) : ∃ f : ℤ[T;T⁻¹][T;T⁻¹] →+* ℚ[T;T⁻¹]⸨X⸩,
    (∀ k, f (T k) = HahnSeries.single 0 (T (w * k))) ∧
      ∀ r, f (C r) = seriesHom (Int.castRingHom _) r :=
  ⟨AddMonoidAlgebra.liftNCRingHom (seriesHom (Int.castRingHom _))
      { toFun := fun n => HahnSeries.single 0 (T (w * n.toAdd))
        map_one' := by rw [toAdd_one, mul_zero]; rfl
        map_mul' := fun m n => by
          rw [toAdd_mul, mul_add, LaurentPolynomial.T_add, HahnSeries.single_mul_single, add_zero] }
      fun _ _ => Commute.all _ _,
    fun k => (AddMonoidAlgebra.liftNC_single _ _ _ _).trans (by simp),
    fun r => (AddMonoidAlgebra.liftNC_single _ _ _ _).trans (by simp)⟩

/-- Products of powers of the variable `a`. -/
theorem prod_single_T {J : Type*} (t : Finset J) (w : J → ℤ) :
    ∏ j ∈ t, (HahnSeries.single 0 (T (w j)) : ℚ[T;T⁻¹]⸨X⸩) =
      HahnSeries.single 0 (T (∑ j ∈ t, w j)) := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, HahnSeries.single_mul_single,
      ← LaurentPolynomial.T_add, add_zero]

/-- The coefficients of a Laurent polynomial in `z` times a power of `a`. -/
theorem coeff_seriesHom_mul_single (r : ℤ[T;T⁻¹]) (n s t : ℤ) :
    ((seriesHom (Int.castRingHom ℚ[T;T⁻¹]) r * HahnSeries.single 0 (T s)).coeff n).coeff t =
      if s = t then (r.coeff n : ℚ) else 0 := by
  rw [mul_comm, HahnSeries.coeff_single_mul, sub_zero, coeff_seriesHom, mul_comm,
    eq_intCast (Int.castRingHom ℚ[T;T⁻¹]), ← zsmul_eq_mul]
  refine (congrArg (r.coeff n • ·) (Finsupp.single_apply (a := s) (b := (1 : ℚ)))).trans ?_
  split_ifs <;> simp

/-- Sums of monomials in several framing variables are determined by their values where these are
powers of one variable. -/
theorem eq_zero_of_sum_eq_zero {J K : Type*} [Fintype J] [DecidableEq K]
    {c : (J → ℤ × K) →₀ ℤ[T;T⁻¹]} (h : ∀ (w : J → ℤ) (d : J → K),
      (c.sum fun q r => seriesHom (Int.castRingHom ℚ[T;T⁻¹]) r *
        ∏ j, if (q j).2 = d j then HahnSeries.single 0 (T (w j * (q j).1)) else 0) = 0) :
    c = 0 := by
  by_contra hc
  obtain ⟨q₀, hq₀⟩ := Finsupp.support_nonempty_iff.2 hc
  -- exponents that separate the monomials
  let S : Set (J → ℤ) := (fun q : J → ℤ × K => fun j => (q j).1 - (q₀ j).1) '' c.support \ {0}
  obtain ⟨w, hw⟩ := exists_sum_mul_ne_zero (S := S) ((c.support.finite_toSet.image _).sdiff)
    fun h0 => h0.2 rfl
  refine Finsupp.mem_support_iff.1 hq₀ (LaurentPolynomial.ext fun n => ?_)
  let ε : ℚ[T;T⁻¹]⸨X⸩ →+ ℚ := AddMonoidHom.mk'
    (fun r => (r.coeff n).coeff (∑ j, w j * (q₀ j).1)) fun _ _ => rfl
  have h1 := congrArg ε (h w fun j => (q₀ j).2)
  rw [Finsupp.sum, map_sum, map_zero, Finset.sum_eq_single_of_mem q₀ hq₀ fun q hq hne => ?_] at h1
  · simp only [if_true, prod_single_T] at h1
    exact Int.cast_eq_zero.1 ((if_pos rfl).symm.trans
      ((coeff_seriesHom_mul_single _ _ _ _).symm.trans h1))
  · by_cases hd : ∀ j, (q j).2 = (q₀ j).2
    · simp only [hd, if_true, prod_single_T]
      refine (coeff_seriesHom_mul_single _ _ _ _).trans (if_neg fun h2 => ?_)
      refine hw _ ⟨⟨q, hq, rfl⟩, fun h3 => hne (funext fun j => Prod.ext ?_ (hd j))⟩ ?_
      · exact sub_eq_zero.1 (congrFun h3 j)
      · simp only [mul_sub, Finset.sum_sub_distrib, h2, sub_self]
    · obtain ⟨j, hj⟩ := not_forall.1 hd
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero, map_zero]

/-- The monomials in `a` and further variables generate a quotient of the polynomials. -/
theorem span_monomial {K Y : Type*} [AddCommGroup Y] [Module ℤ[T;T⁻¹][T;T⁻¹] Y] [Module ℤ[T;T⁻¹] Y]
    (h : ∀ (r : ℤ[T;T⁻¹]) (y : Y), (C r : ℤ[T;T⁻¹][T;T⁻¹]) • y = r • y)
    {Θ : MvPolynomial K ℤ[T;T⁻¹][T;T⁻¹] →ₗ[ℤ[T;T⁻¹][T;T⁻¹]] Y} (hΘ : Function.Surjective Θ) :
    Submodule.span ℤ[T;T⁻¹]
      (Set.range fun q : ℤ × (K →₀ ℕ) => Θ (monomial q.2 (T q.1))) = ⊤ := by
  set P := Submodule.span ℤ[T;T⁻¹] (Set.range fun q : ℤ × (K →₀ ℕ) => Θ (monomial q.2 (T q.1)))
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨p, rfl⟩ := hΘ y
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact P.add_mem (hp trivial) (hq trivial)
  | monomial u r =>
    induction r using AddMonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, map_zero]
      exact P.zero_mem
    | add r s hr hs =>
      rw [map_add, map_add]
      exact P.add_mem (hr trivial) (hs trivial)
    | single k r =>
      rw [LaurentPolynomial.single_eq_C_mul_T, ← smul_eq_mul, ← MvPolynomial.smul_monomial,
        map_smul, h]
      exact P.smul_mem r (Submodule.subset_span ⟨(k, u), rfl⟩)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]

attribute [local instance] skeinModule

/-- **The skein of several solid tori lies in the completed skein.**  Let the components `V j` of a
manifold be finitely many solid tori.  The tensor product over `ℤ[z^±]` of their framed skeins over
`ℤ[a^±, z^±]`, with `δ = (a - a⁻¹) / z`, maps injectively to the completed skein, the parts of a
link to the link. -/
theorem exists_injective_tensorSkein [T2Space M] [Finite (ConnectedComponents M)]
    (o : Manifold.Orientation IM M) {V : ConnectedComponents M → Opens M}
    (hV : ∀ x j, x ∈ V j ↔ ↑x = j)
    (D : ∀ j, Nonempty (V j ≃ₘ^∞⟮IM, (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ Circle × ℂ))
    {a z δ : ℤ[T;T⁻¹][T;T⁻¹]} (ha : a = T 1) (hz : z = C (T 1)) (hδ : z * δ = T 1 - T (-1)) :
    ∃ Φ : TensorSkein V o a z δ →+ CompletedSkein o, Function.Injective Φ ∧
      ∀ n e m (b : Fin m → ℝ × ℝ → M) (hb : IsBandFamily IM b) (k : _ → ℕ)
        (c : ∀ j, Fin (k j) → ℝ × ℝ → V j) (hc : ∀ j, IsPart (V j) b (c j)),
        Φ (tensorMonomial o a z δ n e fun j => .mk (c j) ((hc j).isBandFamily hb)) =
          .mk o (.monomial n e (.mk b hb)) := by
  obtain ⟨Φ, F, f, hΦ, hF, hf, -⟩ := exists_limit_tensorSkein o hV ha hz hδ
  refine ⟨Φ, (injective_iff_map_eq_zero Φ).2 fun x hx => ?_, hΦ⟩
  have hxF (N) : x ∈ F N := (QuotientAddGroup.eq_zero_iff _).1 ((hf x N).symm.trans
    (congrFun ((congrArg f hx).trans (map_zero f)) N))
  classical
  cases nonempty_fintype (ConnectedComponents M)
  choose φ hφT hφC using exists_powerHom
  have hcoord (j) : ∃ Θ : MvPolynomial {m : ℤ // m ≠ 0} ℤ[T;T⁻¹][T;T⁻¹] →ₗ[ℤ[T;T⁻¹][T;T⁻¹]]
      FramedSkein (o.restrictOpens (V j)) a z δ, Function.Surjective Θ ∧ ∀ w, ∃ l :
        FramedSkein (o.restrictOpens (V j)) a z δ →ₛₗ[φ w]
          MvPolynomial {m : ℤ // m ≠ 0} ℚ[T;T⁻¹]⸨X⸩,
        (∀ p, l (Θ p) = map (φ w) p) ∧ ∀ n (b : Fin n → ℝ × ℝ → V j) hb d,
          (l (.mk _ _ _ _ b hb)).coeff d ∈ spaceRing := by
    obtain ⟨Θ, hΘ, h⟩ := exists_coordinates (o.restrictOpens (V j)) (D j).some (z := z) (δ := δ)
      (ha ▸ LaurentPolynomial.isUnit_T 1 : IsUnit a)
    exact ⟨Θ, hΘ, fun w => h (φ w) w (by rw [ha, hφT, mul_one])
      (by rw [hz, hφC]; exact (seriesHom_single _ 1 1).trans (congrArg _ (map_one _)))
      (by rw [← map_mul, hδ, map_sub, hφT, hφT, mul_one, mul_neg_one])⟩
  choose Θ hΘ l hl hlm using hcoord
  have hspan := PiTensorProduct.submodule_span_eq_top (R := ℤ[T;T⁻¹])
    (g := fun j (q : ℤ × ({m : ℤ // m ≠ 0} →₀ ℕ)) => Θ j (monomial q.2 (T q.1)))
    fun j => span_monomial (fun _ _ => rfl) (hΘ j)
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1
    (hspan.ge (Submodule.mem_top (x := x)))
  suffices c = 0 by rw [this, Finsupp.sum_zero_index]
  refine eq_zero_of_sum_eq_zero fun w d => ?_
  -- the coordinate `d` where `a` goes to a power of `a` that depends on the component
  obtain ⟨G, hG⟩ := exists_addMonoidHom_of_semilinear
    (ρ := seriesHom (Int.castRingHom ℚ[T;T⁻¹]))
    (X := fun j => FramedSkein (o.restrictOpens (V j)) a z δ)
    (MultilinearMap.mkPiAlgebra ℚ[T;T⁻¹]⸨X⸩ (ConnectedComponents M) ℚ[T;T⁻¹]⸨X⸩) fun j =>
      { toFun := fun y => coeff (d j) (l j (w j) y)
        map_add' := fun y y' => by rw [map_add, MvPolynomial.coeff_add]
        map_smul' := fun r y => (congrArg (coeff (d j)) ((l j (w j)).map_smulₛₗ (C r) y)).trans
          ((coeff_smul _ _ _).trans (by rw [hφC])) }
  have h1 (N) : F N ≤ (weightSubgroup N).comap G := by
    rw [hF, AddSubgroup.closure_le]
    rintro _ ⟨n, hn, e, c', rfl⟩
    have h2 : seriesHom (Int.castRingHom ℚ[T;T⁻¹]) (T n) = HahnSeries.single n 1 :=
      (seriesHom_single _ n 1).trans (congrArg _ (map_one _))
    refine (congrArg (· ∈ weightSubgroup N) ((hG (T n) _).trans (congrArg (· • _) h2))).mpr
      (single_mul_mem_weightSubgroup hn 1 (prod_mem fun j _ => ?_))
    obtain ⟨⟨m, b, hb⟩, hc'⟩ := Quotient.exists_rep (c' j)
    refine (congrArg (· ∈ spaceRing) ((congrArg (coeff (d j)) ((l j (w j)).map_smulₛₗ _ _)).trans
      (coeff_smul _ _ _))).mpr (mul_mem ?_ ?_)
    · rw [hφT]
      exact single_mem_spaceRing (by simp)
    · rw [← hc']
      exact hlm j (w j) m b hb (d j)
  refine Eq.trans ?_ (eq_zero_of_forall_mem_weightSubgroup fun N => h1 N (hxF N))
  rw [map_finsuppSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Eq.trans (congrArg _ (Finset.prod_congr rfl fun j _ => ?_)) (hG _ _).symm
  refine Eq.trans ?_ (congrArg (coeff (d j)) (hl j (w j) _)).symm
  rw [coeff_map, coeff_monomial, apply_ite (φ (w j)), map_zero, hφT]

end SkeinsOnBranes
