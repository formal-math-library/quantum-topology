/-
Frames of a twist from a unit.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Locality
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.EvaluationRank
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.TwoFrames

/-!
# Frames of a twist from a unit

Let a twist of the bundle of a self-paired comatrix on a family of torsors have a frame and no
first cohomology.  Border the matrix of the pairings of the frame at infinity by the values of
functionals, as many as a smaller twist should have sections.  If the determinant is a unit, the
smaller twist has no first cohomology either, and the functionals are dual to a frame of it.

* `SatakeTheory.CoarseFunctor.exists_sum_smul_eq`: sections with given values.
* `SatakeTheory.CoarseFunctor.exists_isFrame_of_isUnit_det_bordered`: the frame.
-/

noncomputable section

open TensorProduct Matrix Polynomial
open HopfAlgebra (AffineTorsor IsSelfPairing)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

attribute [local instance] AffineTorsor.rowsModule

section

variable {k H R A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] {n : ℕ} {c : Fin n → Fin n → H} {P : AffineTorsor k H (R ⊗[k] A)}

/-- The sections that vanish on the zeros of a function are its multiples. -/
theorem EvalModule.mk_span_singleton_eq_zero {s : A} {v : P.rows c} :
    mk P c (Ideal.span {s}) v = 0 ↔ ∃ w : P.rows c, ((1 : R) ⊗ₜ[k] s) • w = v := by
  rw [mk_eq_zero, constIdeal, Ideal.map_span, Set.image_singleton,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {R : Type u} [CommRing R] [Algebra k R]
  {T : TwoChartTorsor H C R} {a a' : ℕ} {m : ℤ} {j : ℕ}

/-- The functions on a multiple of the zeros of the coordinate at infinity are finite. -/
theorem finite_quotient_span_s_pow (C : TwoChartCurve k) (j : ℕ) :
    Module.Finite k (C.A₁ ⧸ Ideal.span {C.s ^ j}) := by
  let π := Ideal.Quotient.mk (Ideal.span {C.s ^ j})
  let f : k[X] →+* C.A₁ ⧸ Ideal.span {C.s ^ j} := π.comp (aeval C.s : k[X] →ₐ[k] C.A₁).toRingHom
  have hf : f.Finite := (RingHom.Finite.of_surjective π Ideal.Quotient.mk_surjective).comp C.finite₁
  let g := Ideal.Quotient.lift (Ideal.span {(X : k[X]) ^ j}) f fun x hx ↦ by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ⟨aeval C.s y, ?_⟩)
    simp
  have hg : g.Finite := RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk _) hf
  have := (monic_X_pow (R := k) j).finite_quotient
  have h := hg.comp (RingHom.finite_algebraMap.2 this)
  rw [show g.comp (algebraMap k _) = algebraMap k _ from RingHom.ext fun r ↦
    congrArg π (aeval_C C.s r)] at h
  exact RingHom.finite_algebraMap.1 h

variable {v' : Fin a' → T.P₀.rows c × T.P₁.rows c} {τ : C.A₁ →ₗ[k] k}
  {r : Fin a → T.P₀.rows c →ₗ[R] R}

/-- The bordered matrix of the pairing at infinity, on the coordinates of a section. -/
theorem bordered_mulVec (hσ : IsSelfPairing c σ) (x : Fin a' → R) :
    bordered (infinityGram hσ τ v') (Matrix.of fun l i ↦ r l (v' i).1) *ᵥ Sum.elim x 0 =
      Sum.elim (fun l ↦ functionalPairing hσ τ T.P₁ (v' l).2 (∑ i, x i • (v' i).2))
        fun l ↦ r l (∑ i, x i • (v' i).1) := by
  rw [bordered, fromBlocks_mulVec]
  refine congrArg₂ Sum.elim (funext fun l ↦ ?_) (funext fun l ↦ ?_)
  · simp [Matrix.mulVec, dotProduct, infinityGram, mul_comm]
  · simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **Sections of the larger twist with given values** at infinity and under functionals. -/
theorem exists_sum_smul_eq (hc : FDComod.IsComatrix (k := k) c) (hσ : IsSelfPairing c σ)
    (hτ : IsDualising (C.s ^ j) τ)
    (ha : a' = a + n * Module.finrank k (C.A₁ ⧸ Ideal.span {C.s ^ j}))
    (hu : IsUnit (bordered (infinityGram hσ τ v') (Matrix.of fun l i ↦ r l (v' i).1)).det)
    (y : T.P₁.rows c) (z : Fin a → R) : ∃ (x : Fin a' → R) (w : T.P₁.rows c),
      ∑ i, x i • (v' i).2 = y + ((1 : R) ⊗ₜ[k] (C.s ^ j)) • w ∧
        ∀ l, r l (∑ i, x i • (v' i).1) = z l := by
  have := finite_quotient_span_s_pow C j
  let Q := EvalModule T.P₁ c (Ideal.span {C.s ^ j})
  have := T.P₁.isScalarTower_rows (c := c)
  let q : T.P₁.rows c →ₗ[R] Q := (EvalModule.mk T.P₁ c (Ideal.span {C.s ^ j})).restrictScalars R
  have hq : Function.Surjective q := EvalModule.mk_surjective T.P₁ c _
  have hφ (l : Fin a') :
      ∃ φ : Q →ₗ[R] R, ∀ y, φ (q y) = functionalPairing hσ τ T.P₁ (v' l).2 y := by
    let φ := (LinearMap.ker q).liftQ (functionalPairing hσ τ T.P₁ (v' l).2) fun y hy ↦ by
      obtain ⟨w, rfl⟩ := EvalModule.mk_span_singleton_eq_zero.1 (LinearMap.mem_ker.1 hy)
      exact functionalPairing_smul_right hσ hτ T.P₁ _ w
    refine ⟨φ ∘ₗ (q.quotKerEquivOfSurjective hq).symm.toLinearMap, fun y ↦ ?_⟩
    exact congrArg φ ((LinearEquiv.symm_apply_eq _).2 rfl : _ = Submodule.Quotient.mk y)
  choose φ hφ using hφ
  let M := bordered (infinityGram hσ τ v') (Matrix.of fun l i ↦ r l (v' i).1)
  let F : (Fin a' → R) →ₗ[R] Q × (Fin a → R) :=
    LinearMap.prod (q ∘ₗ Fintype.linearCombination R fun i ↦ (v' i).2)
      (LinearMap.pi fun l ↦ r l ∘ₗ Fintype.linearCombination R fun i ↦ (v' i).1)
  let S : Q × (Fin a → R) →ₗ[R] (Fin a' ⊕ Fin a → R) := LinearMap.pi
    (Sum.elim (fun l ↦ φ l ∘ₗ LinearMap.fst R Q _) fun l ↦ LinearMap.proj l ∘ₗ LinearMap.snd R Q _)
  let G : Q × (Fin a → R) →ₗ[R] Fin a' → R := LinearMap.funLeft R R Sum.inl ∘ₗ M⁻¹.mulVecLin ∘ₗ S
  have hS (x : Fin a' → R) : S (F x) = M *ᵥ Sum.elim x 0 := by
    refine Eq.trans (funext fun l ↦ ?_) (bordered_mulVec hσ x).symm
    rcases l with l | l
    · exact hφ l _
    · rfl
  have hG (x : Fin a' → R) : G (F x) = x := by
    have h : M⁻¹ *ᵥ (S (F x)) = Sum.elim x 0 := by
      rw [hS, mulVec_mulVec, nonsing_inv_mul M hu, one_mulVec]
    exact funext fun i ↦ congrFun h (Sum.inl i)
  obtain ⟨_, _⟩ := EvalModule.finite_projective T.P₁ hc (Ideal.span {C.s ^ j})
  have hG' : Function.Injective G :=
    Module.injective_of_surjective_of_rankAtStalk_eq G (fun x ↦ ⟨_, hG x⟩) fun p ↦ by
      have := p.nontrivial
      rw [Module.rankAtStalk_prod, Pi.add_apply, EvalModule.rankAtStalk_eq T.P₁ hc]
      simp [ha, add_comm]
  have hF : F (G (q y, z)) = (q y, z) := hG' (hG _)
  obtain ⟨w, hw⟩ := EvalModule.mk_span_singleton_eq_zero.1
    ((map_sub q _ _).trans (sub_eq_zero.2 (congrArg Prod.fst hF)))
  exact ⟨_, w, by rw [hw, add_sub_cancel]; rfl, congrFun (congrArg Prod.snd hF)⟩

/-- Sections of the smaller twist on which the functionals vanish. -/
theorem eq_zero_of_forall_apply_eq_zero (hc : FDComod.IsComatrix (k := k) c)
    (hσ : IsSelfPairing c σ) (hτ : IsDualising (C.s ^ j) τ) (hv' : T.IsFrame c (m + j) v')
    (hu : IsUnit (bordered (infinityGram hσ τ v') (Matrix.of fun l i ↦ r l (v' i).1)).det)
    {w : T.P₀.rows c × T.P₁.rows c} (hw : w ∈ T.sections c m) (hr : ∀ l, r l w.1 = 0) : w = 0 := by
  have hw' : twistUp T c j w ∈ T.sections c (m + j) := by
    rw [LinearMap.mem_ker, cech_twistUp]
    exact hw
  obtain ⟨x, hx⟩ := (hv'.existsUnique _ hw').exists
  have hx₀ : ∑ i, x i • (v' i).1 = w.1 := Prod.fst_sum.symm.trans (congrArg Prod.fst hx)
  have hx₁ : ∑ i, x i • (v' i).2 = ((1 : R) ⊗ₜ[k] (C.s ^ j)) • w.2 :=
    Prod.snd_sum.symm.trans (congrArg Prod.snd hx)
  have h := bordered_mulVec (r := r) (τ := τ) (v' := v') hσ x
  rw [hx₀, hx₁, show Sum.elim _ _ = (0 : Fin a' ⊕ Fin a → R) from funext fun l ↦
    l.rec (fun l ↦ functionalPairing_smul_right hσ hτ T.P₁ _ w.2) hr] at h
  have h₁ : (Sum.elim x 0 : Fin a' ⊕ Fin a → R) = 0 := by
    rw [← one_mulVec (Sum.elim x 0), ← nonsing_inv_mul _ hu, ← mulVec_mulVec, h, mulVec_zero]
  refine twistUp_injective hc T j ?_
  rw [map_zero, ← hx]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [show x i = 0 from congrFun h₁ (Sum.inl i)]
    exact zero_smul R (v' i)

/-- **Frames of a twist from a unit**: if the determinant of the pairing at infinity of a frame of a
larger twist, bordered by functionals, is a unit, then the functionals are dual to a frame. -/
theorem exists_isFrame_of_isUnit_det_bordered (hc : FDComod.IsComatrix (k := k) c)
    (hσ : IsSelfPairing c σ) (hτ : IsDualising (C.s ^ j) τ)
    (hT : Function.Surjective (T.cech c (m + j))) (hv' : T.IsFrame c (m + j) v')
    (ha : a' = a + n * Module.finrank k (C.A₁ ⧸ Ideal.span {C.s ^ j}))
    (hu : IsUnit (bordered (infinityGram hσ τ v') (Matrix.of fun l i ↦ r l (v' i).1)).det) :
    Function.Surjective (T.cech c m) ∧ ∃ v : Fin a → T.P₀.rows c × T.P₁.rows c,
      T.IsFrame c m v ∧ ∀ l i, r l (v i).1 = if l = i then 1 else 0 := by
  have hsmul {b : ℕ} {i : ℤ} {v : Fin b → T.P₀.rows c × T.P₁.rows c}
      (hv : ∀ l, v l ∈ T.sections c i) (x : Fin b → R) : ∑ l, x l • v l ∈ T.sections c i :=
    Submodule.sum_mem _ fun l _ ↦ LinearMap.mem_ker.2 <|
      (T.cech_baseSMul (x l) (v l)).trans (by rw [LinearMap.mem_ker.1 (hv l), smul_zero])
  have key (u : T.P₀.rows c × T.P₁.rows c) (z : Fin a → R) :
      ∃ u', T.cech c m u' = T.cech c (m + j) u ∧ ∀ l, r l u'.1 = r l u.1 + z l := by
    obtain ⟨x, w, hw, hz⟩ := exists_sum_smul_eq hc hσ hτ ha hu u.2 (-z)
    refine ⟨(u.1 - ∑ i, x i • (v' i).1, -w), ?_, fun l ↦ ?_⟩
    · have hs : ∑ i, x i • v' i = (∑ i, x i • (v' i).1, ∑ i, x i • (v' i).2) :=
        Prod.ext Prod.fst_sum Prod.snd_sum
      have h : twistUp T c j (u.1 - ∑ i, x i • (v' i).1, -w) = u - ∑ i, x i • v' i := by
        rw [hs, hw]
        refine Prod.ext rfl ?_
        rw [Prod.snd_sub, sub_add_cancel_left]
        exact smul_neg _ w
      rw [← cech_twistUp m j, h, map_sub, LinearMap.mem_ker.1 (hsmul hv'.mem x), sub_zero]
    · rw [map_sub, hz, Pi.neg_apply, sub_neg_eq_add]
  refine ⟨fun y ↦ ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hT y
    obtain ⟨u', hu', -⟩ := key u 0
    exact ⟨u', hu'⟩
  · choose v hv hrv using fun i ↦ key 0 (Pi.single i 1)
    have hr (l i) : r l (v i).1 = if l = i then 1 else 0 := by
      rw [hrv, Prod.fst_zero, map_zero, zero_add, Pi.single_apply]
    have hv (i) : v i ∈ T.sections c m := LinearMap.mem_ker.2 ((hv i).trans (map_zero _))
    have hsum (x : Fin a → R) (l) : r l (∑ i, x i • v i).1 = x l := by
      rw [Prod.fst_sum, map_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ((r l).map_smul (x i) (v i).1).trans
        (congrArg _ (hr l i))).trans ?_
      simp
    refine ⟨v, ⟨hv, fun w hw ↦
      ⟨fun l ↦ r l w.1, sub_eq_zero.1 ?_, fun x hx ↦ funext fun l ↦ ?_⟩⟩, hr⟩
    · refine eq_zero_of_forall_apply_eq_zero hc hσ hτ hv' hu (sub_mem (hsmul hv _) hw) fun l ↦ ?_
      exact (map_sub (r l) _ _).trans (sub_eq_zero.2 (hsum _ l))
    · exact (hsum x l).symm.trans (congrArg (fun w ↦ r l w.1) hx)

end SatakeTheory.CoarseFunctor
