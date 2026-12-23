import Canon.Lemmas.MainEquivalence.Slice.IntegralForms
import Canon.Lemmas.MainEquivalence.Slice.SpecialGauge
import Canon.Lemmas.MainEquivalence.Slice.TranscendentalZero
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The general member of a slice

The members `c₀ + A + t B` of a slice with a transcendental parameter `t` have no horizontal
reductions to parabolic subgroups: `t` has a zero, where a reduction would specialise to one over
Laurent series.

## Main results

* `MainEquivalence.exists_zero_of_quotients`: zeros of the parameter.
* `MainEquivalence.exists_isMember`: the connection at a zero.
* `MainEquivalence.IsSliceDatum.fixedIdeal_eq_bot_of_transcendental`: **no reductions.**
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic TrivSqZeroExt
open DualNumber (mapAlgHom)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open scoped PowerSeries LaurentSeries TensorProduct

namespace MainEquivalence

section Values

variable {k K F : Type u} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F]

/-- The coefficients of the expansion of a product. -/
theorem coeff_loopHom_tmul {R A L : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    [Field L] [Algebra k L] (β : A →ₐ[k] L) (e : R →ₐ[k] k⸨X⸩) (r : R) (a : A) (m : ℤ) :
    (loopHom β e (r ⊗ₜ a)).coeff m = (e r).coeff m • β a := by
  have h : ((LaurentSeries.ofPowerSeriesAlgHom k L).comp (IsScalarTower.toAlgHom k L L⟦X⟧)).comp β a
      = HahnSeries.C (β a) := HahnSeries.ofPowerSeries_C (β a)
  rw [loopHom, Algebra.TensorProduct.productMap_apply_tmul, h, mul_comm, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul, Algebra.smul_def, mul_comm]
  rfl

/-- A tensor has finitely many coefficients. It does not vanish in Laurent series if their inverses
have values there. -/
theorem exists_finite_loopHom_ne_zero (z : K ⊗[k] F) : ∃ s : Set K, s.Finite ∧
    ∀ (R : Subalgebra k K) (χ : R →ₐ[k] k⸨X⸩), s ⊆ R →
      ∃ z' : R ⊗[k] F, Algebra.TensorProduct.map R.val (AlgHom.id k F) z' = z ∧
        (z ≠ 0 → loopHom (AlgHom.id k F) χ z' ≠ 0) := by
  let e := Module.Basis.ofVectorSpace k F
  obtain ⟨r, rfl⟩ := TensorProduct.eq_repr_basis_right e z
  refine ⟨r '' r.support ∪ (fun m => (r m)⁻¹) '' r.support,
    (r.support.finite_toSet.image _).union (r.support.finite_toSet.image _), fun R χ h => ?_⟩
  have hr (m) (hm : m ∈ r.support) : r m ∈ R := h (.inl ⟨m, hm, rfl⟩)
  have hr' (m) (hm : m ∈ r.support) : (r m)⁻¹ ∈ R := h (.inr ⟨m, hm, rfl⟩)
  refine ⟨∑ m : r.support, ⟨r m, hr m m.2⟩ ⊗ₜ e m, ?_, fun hz h0 => hz ?_⟩
  · exact (map_sum _ _ _).trans (Finset.sum_coe_sort r.support fun m => r m ⊗ₜ[k] e m)
  · have h1 (m : r.support) : χ ⟨r m, hr m m.2⟩ = 0 := HahnSeries.ext (funext fun n => by
      refine Fintype.linearIndependent_iff.1 (e.linearIndependent.comp _ Subtype.val_injective)
        (fun m : r.support => (χ ⟨r m, hr m m.2⟩).coeff n) ?_ m
      have h2 := congrArg (fun f => f.coeff n) h0
      simp only [map_sum, HahnSeries.coeff_sum, coeff_loopHom_tmul] at h2
      exact h2)
    refine Finset.sum_eq_zero fun m hm => absurd (congrArg χ (Subtype.ext (mul_inv_cancel₀
      (Finsupp.mem_support_iff.1 hm)) : (⟨r m, hr m hm⟩ * ⟨(r m)⁻¹, hr' m hm⟩ : R) = 1)) ?_
    rw [map_mul, h1 ⟨m, hm⟩, zero_mul, map_one]
    exact zero_ne_one

/-- The expansion of a product is a power series if that of the first factor is one. -/
theorem loopHom_tmul_of_eq {R A L : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    [Field L] [Algebra k L] (β : A →ₐ[k] L) {e : R →ₐ[k] k⸨X⸩} {r : R} {f : k⟦X⟧} (h : e r = f)
    (a : A) : loopHom β e (r ⊗ₜ a) = ((f.map (algebraMap k L) * PowerSeries.C (β a) : L⟦X⟧)) := by
  ext m
  rw [coeff_loopHom_tmul, h, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  · exact zero_smul _ _
  · rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map, Algebra.smul_def]

/-- Power series over the dual numbers. -/
theorem exists_eq_dualSeries {R E : Type u} [CommRing R] [Algebra k R] [Field E] [Algebra k E]
    {φ : R →ₐ[k] E⸨X⸩} {z : DualNumber R} {u v : E⟦X⟧} (hu : φ z.fst = u) (hv : φ z.snd = v) :
    ∃ w : (DualNumber E)⟦X⟧, (w : (DualNumber E)⸨X⸩) = dualSeries φ z ∧
      ∀ m, PowerSeries.coeff m w = inl (PowerSeries.coeff m u) + inr (PowerSeries.coeff m v) := by
  refine ⟨.mk fun m => inl (PowerSeries.coeff m u) + inr (PowerSeries.coeff m v), ?_,
    fun m => PowerSeries.coeff_mk m _⟩
  ext m : 2
  rw [coeff_dualSeries, hu, hv, PowerSeries.coeff_coe, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  · rw [inl_zero, inr_zero, add_zero]
  · exact PowerSeries.coeff_mk _ _

/-- A transcendental element `t` of `K` has a zero at which finitely many elements of a field of
quotients of `K ⊗ F` have values. -/
theorem exists_zero_of_quotients [IsAlgClosed k] [CharZero k] {L : Type u} [Field L] [Algebra k L]
    {i : K ⊗[k] F →ₐ[k] L} (hi : Function.Injective i) (hL : ∀ z, ∃ a b, z = i a / i b) {t : K}
    (ht : Transcendental k t) {ι : Type*} [Finite ι] (z : ι → L) :
    ∃ (R : Subalgebra k K) (χ : R →ₐ[k] k⸨X⸩) (β : k⟦X⟧) (h : t ∈ R), χ ⟨t, h⟩ = β ∧ β ≠ 0 ∧
      PowerSeries.X ∣ β ∧ ∀ m, ∃ a b, loopHom (AlgHom.id k F) χ b ≠ 0 ∧
        z m * i (Algebra.TensorProduct.map R.val (AlgHom.id k F) b) =
          i (Algebra.TensorProduct.map R.val (AlgHom.id k F) a) := by
  have hL' (z : L) : ∃ a b : K ⊗[k] F, b ≠ 0 ∧ z * i b = i a := by
    obtain ⟨a, b, rfl⟩ := hL z
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨0, 1, one_ne_zero, by simp⟩
    · exact ⟨a, b, hb, div_mul_cancel₀ _ ((map_ne_zero_iff i hi).2 hb)⟩
  choose a b hb hab using fun m => hL' (z m)
  choose s hs hsR using exists_finite_loopHom_ne_zero (k := k) (K := K) (F := F)
  obtain ⟨R, χ, β, htR, hR, hχ, hβ0, hβ⟩ := exists_zero_of_transcendental ht
    (Set.finite_iUnion fun m => (hs (a m)).union (hs (b m)))
  refine ⟨R, χ, β, htR, hχ, hβ0, hβ, fun m => ?_⟩
  have hm := (Set.subset_iUnion (fun m => s (a m) ∪ s (b m)) m).trans hR
  obtain ⟨a', ha', -⟩ := hsR (a m) R χ (Set.subset_union_left.trans hm)
  obtain ⟨b', hb', h0⟩ := hsR (b m) R χ (Set.subset_union_right.trans hm)
  exact ⟨a', b', h0 (hb m), by rw [ha', hb', hab]⟩

end Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {F : Type u} [Field F] [Algebra k F]
  {D : Derivation k F F} {V : WeightRep P.torus n} {l : Λ →+ ℤ}

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The members of a slice over a ring of coefficients have values over power series. -/
theorem exists_isMember (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {c₀ : Points k H (DualNumber F)} {A B : Matrix (Fin n) (Fin n) F} {R : Type u} [CommRing R]
    [Algebra k R] {χ : R →ₐ[k] k⸨X⸩} {α β : k⟦X⟧} {s t : R} (hs : χ s = α) (ht : χ t = β)
    {c : Points k H (DualNumber (R ⊗[k] F))} (hc : ∀ p q, V.mat c p q =
      inl ((1 : Matrix (Fin n) (Fin n) (R ⊗[k] F)) p q) +
        inr (1 ⊗ₜ (V.mat c₀ p q).snd + s ⊗ₜ A p q + t ⊗ₜ B p q)) :
    ∃ c' : ArcGroup k H (DualNumber F),
      IsMember V c₀ A B (α.map (algebraMap k F)) (β.map (algebraMap k F)) c' ∧
        ArcGroup.toLoopGroup k H _ c' =
          pointsMap k H (dualSeries (loopHom (AlgHom.id k F) χ)) c := by
  have hφ (f : F) : loopHom (AlgHom.id k F) χ (1 ⊗ₜ f) = (PowerSeries.C f : F⟦X⟧) := by
    refine (loopHom_tmul_of_eq (AlgHom.id k F) (f := 1) ?_ f).trans ?_
    · rw [map_one, map_one]
    · rw [map_one, one_mul]
      rfl
  have hw (p q) := exists_eq_dualSeries (φ := loopHom (AlgHom.id k F) χ) (z := V.mat c p q)
    (u := PowerSeries.C ((1 : Matrix (Fin n) (Fin n) F) p q))
    (v := PowerSeries.C (V.mat c₀ p q).snd + α.map (algebraMap k F) * PowerSeries.C (A p q) +
      β.map (algebraMap k F) * PowerSeries.C (B p q))
    (by
      rw [hc, fst_add, fst_inl, fst_inr, add_zero, ← hφ, Matrix.one_apply, Matrix.one_apply]
      split_ifs
      · rfl
      · rw [TensorProduct.tmul_zero])
    (by
      rw [hc, snd_add, snd_inl, snd_inr, zero_add, map_add, map_add, hφ,
        loopHom_tmul_of_eq (AlgHom.id k F) hs, loopHom_tmul_of_eq (AlgHom.id k F) ht, map_add,
        map_add]
      rfl)
  choose w hw hw' using hw
  let c₂ : LoopGroup k H (DualNumber F) :=
    pointsMap k H (dualSeries (loopHom (AlgHom.id k F) χ)) c
  obtain ⟨c', hc'⟩ := mem_range_toLoopGroup V hV (g := c₂) fun p q => ⟨w p q, hw p q⟩
  have hm (p q) : V.mat c' p q = w p q := HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    ((congrArg (fun g => V.mat g p q) hc').trans (hw p q).symm)
  refine ⟨c', ⟨V.ext_mat (Matrix.ext fun p q => PowerSeries.ext fun m => ?_), fun p q m => ?_⟩, hc'⟩
  · refine (congrArg (fun f => (PowerSeries.coeff m f).fst) (hm p q)).trans ?_
    rw [hw', fst_add, fst_inl, fst_inr, add_zero, V.mat_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs
    exacts [by rw [map_one], by rw [map_zero]]
  · rw [hm, hw', snd_add, snd_inl, snd_inr, zero_add]

/-- **A member of a slice with a transcendental parameter has no horizontal reductions** to
parabolic subgroups. -/
theorem IsSliceDatum.fixedIdeal_eq_bot_of_transcendental (hH : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {α : Λ} (hl : P.IsFundamental α l) {c₀ : Points k H (DualNumber F)}
    {A B : Matrix (Fin n) (Fin n) F} (h : IsSliceDatum V D l c₀ A B) {K L : Type u} [Field K]
    [Algebra k K] [Field L] [Algebra k L]
    {i : K ⊗[k] F →ₐ[k] L} (hi : Function.Injective i) (hL : ∀ z, ∃ a b, z = i a / i b)
    {D' : Derivation k L L} (hD : ∀ s, D' (i s) = i (baseDerivation K D s)) {t : K}
    (ht : Transcendental k t) {c : Points k H (DualNumber L)}
    (hc : pointsMap k H (fstHom k L L) c = 1)
    (hc' : ∀ p q, (V.mat c p q).snd =
      i (1 ⊗ₜ (V.mat c₀ p q).snd + 1 ⊗ₜ A p q + t ⊗ₜ B p q)) {g : Points k H L} {x : Λ →+ ℤ}
    (hg : ∀ f ∈ attractorIdeal (innerAction P.torus) x, pointHom (gauge D' c g) f = 0) :
    fixedIdeal (innerAction P.torus) x = ⊥ := by
  obtain ⟨R, χ, β, htR, hχ, hβ0, ⟨β, rfl⟩, hR⟩ := exists_zero_of_quotients hi hL ht
    fun p : Fin n × Fin n => V.mat g p.1 p.2
  let j : R ⊗[k] F →ₐ[k] L := i.comp (Algebra.TensorProduct.map R.val (AlgHom.id k F))
  have hj : Function.Injective j := hi.comp
    (Module.Flat.rTensor_preserves_injective_linearMap (M := F) R.val.toLinearMap
      Subtype.val_injective)
  have hd (s) : D' (j s) = j (baseDerivation R D s) := by
    refine (hD _).trans (congrArg i ?_)
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => rfl
  -- the connection is defined over the ring of coefficients
  let z (p q) : DualNumber (R ⊗[k] F) := inl ((1 : Matrix (Fin n) (Fin n) (R ⊗[k] F)) p q) +
    inr (1 ⊗ₜ (V.mat c₀ p q).snd + 1 ⊗ₜ A p q + ⟨t, htR⟩ ⊗ₜ B p q)
  have hz (p q) : mapAlgHom j 1 (z p q) = V.mat c p q := by
    refine TrivSqZeroExt.ext ?_ ?_
    · have h1 : (V.mat c p q).fst = (1 : Matrix (Fin n) (Fin n) L) p q :=
        (congrArg (fun g => V.mat g p q) hc).trans (congrFun (congrFun V.mat_one p) q)
      rw [DualNumber.fst_mapAlgHom, h1, fst_add, fst_inl, fst_inr, add_zero, Matrix.one_apply,
        Matrix.one_apply]
      split_ifs
      exacts [map_one j, map_zero j]
    · rw [DualNumber.snd_mapAlgHom, hc', snd_add, snd_inl, snd_inr, zero_add, mul_one]
      exact congrArg i (by simp only [map_add]; rfl)
  obtain ⟨c, rfl⟩ := exists_pointsMap_eq_of_mat V hV (injective_mapAlgHom hj) c
    fun p q => ⟨z p q, hz p q⟩
  obtain ⟨c₁, hc₁, hc₂⟩ := exists_isMember hV (α := 1) (s := 1) (by rw [map_one, map_one]) hχ
    (c := c) (c₀ := c₀) (A := A) (B := B) fun p q => (injective_mapAlgHom hj (hz p q)).symm
  rw [map_one] at hc₁
  obtain ⟨g', hg'⟩ := exists_forall_loopGauge_eq_zero V hV hj hd
    (loopHom_baseDerivation (β := AlgHom.id k F) (fun _ => rfl) χ) (fun p q => hR (p, q)) c
  refine h.fixedIdeal_eq_bot_of_attractor hH hV hl (fun m => ?_) (fun m => ?_) ?_ hc₁ one_ne_zero
    ((map_ne_zero_iff _ (PowerSeries.map_injective _ (algebraMap k F).injective)).2 hβ0)
    fun f hf => hc₂ ▸ hg' f (hg f hf)
  · rw [PowerSeries.coeff_one]
    split_ifs
    exacts [D.map_one_eq_zero, map_zero D]
  · rw [PowerSeries.coeff_map, D.map_algebraMap]
  · exact ⟨β.map (algebraMap k F), by rw [map_mul, PowerSeries.map_X]⟩

end MainEquivalence
