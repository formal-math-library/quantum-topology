import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.DotSpectrum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Spanning
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# The tensor product algebras are finitely generated modules

A violated triple is zero in `T^lam`, so every dot is nilpotent there: a dot on a black strand
next to a red one is related by a double crossing to a dot one step further left, and two
neighbouring black strands pass nilpotency on by the quiver Hecke relations. As `T^lam` is
spanned by products of dots with finitely many words in the crossings, it is finitely generated
as a module over the ground ring.

## Main statements

* `Canon.TensorProductAlgebra.isNilpotent_ofStendhal_x`: every dot is nilpotent in `T^lam`.
* `Canon.TensorProductAlgebra.instModuleFinite`: `T^lam` is a finite module.
-/

noncomputable section

namespace Canon

universe u v

open scoped IsMulCommutative

/-- Finitely many commuting integral elements generate an algebra that is a finite module. -/
lemma fg_adjoin_of_commute {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {s : Set A}
    (hs : s.Finite) (hc : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) (hi : ∀ a ∈ s, IsIntegral k a) :
    (Subalgebra.toSubmodule (Algebra.adjoin k s)).FG := by
  have := Algebra.isMulCommutative_adjoin k hc
  let C := Algebra.adjoin k s
  have h := fg_adjoin_of_finite (R := k) (A := C) (s := ((↑) : C → A) ⁻¹' s)
    (hs.preimage Subtype.val_injective.injOn)
    fun a ha => (isIntegral_algHom_iff C.val Subtype.val_injective).1 (hi _ ha)
  rw [Algebra.adjoin_adjoin_coe_preimage, Algebra.top_toSubmodule] at h
  have h' := h.map C.val.toLinearMap
  rwa [Submodule.map_top, show LinearMap.range C.val.toLinearMap = Subalgebra.toSubmodule C from
    Submodule.range_subtype (Subalgebra.toSubmodule C)] at h'

namespace TensorProductAlgebra

open Stendhal KLR
open IsCrossingFamily (strandSpan cycleProd)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)

/-- On every triple some power of each dot is zero in `T^lam`. -/
theorem exists_x_pow_mul_e_eq_zero (a : ℕ) : ∀ w : Triple ν ℓ, ∃ N : ℕ,
    ofStendhal P lam ν (StendhalAlgebra.x P lam ν a) ^ N * e P lam w = 0 := by
  classical
  induction a with
  | zero =>
    intro w
    rcases hl : w.1 with _ | ⟨_ | i, l⟩
    · refine ⟨1, ?_⟩
      have h := w.length_eq
      rw [hl, List.length_nil] at h
      rw [pow_one, StendhalAlgebra.x_out P lam (by omega), map_zero, zero_mul]
    · exact ⟨1, by rw [pow_one, e, ← map_mul,
        StendhalAlgebra.x_red P lam (a := 0) (l₁ := []) hl rfl, map_zero]⟩
    · exact ⟨0, by rw [e_eq_zero_of_isViolated P lam ⟨i, l, hl⟩, mul_zero]⟩
  | succ a ih =>
    intro w
    rcases le_or_gt (KLR.size ν + ℓ) (a + 1) with h | h
    · exact ⟨1, by rw [pow_one, StendhalAlgebra.x_out P lam h, map_zero, zero_mul]⟩
    obtain ⟨l₁, l₂, p, q, hw, ha⟩ := w.exists_split₂ h
    rcases q with _ | i
    · refine ⟨1, ?_⟩
      rw [pow_one, e, ← map_mul, StendhalAlgebra.x_red P lam (l₁ := l₁ ++ [p]) (l₂ := l₂)
        (by simp [hw]) (by simp [ha]), map_zero]
    have hw' := Triple.swap_val_append hw ha
    set f := ofStendhal P lam ν with hf
    set x := f (StendhalAlgebra.x P lam ν a) with hx
    set y := f (StendhalAlgebra.x P lam ν (a + 1)) with hy
    set t := f (StendhalAlgebra.tau P lam ν a) with ht
    have cxe (z : Triple ν ℓ) (b : ℕ) :
        Commute (f (StendhalAlgebra.x P lam ν b)) (e P lam z) :=
      (show Commute _ _ from StendhalAlgebra.x_mul_e P lam b z).map f
    have cxy : Commute x y :=
      (show Commute _ _ from StendhalAlgebra.x_mul_x P lam (ν := ν) a (a + 1)).map f
    obtain ⟨N, hN⟩ := ih (w.swap a)
    by_cases hp : p = some i
    · -- two strands of one colour
      subst hp
      obtain ⟨N, hN⟩ := ih w
      have hs : w.swap a = w := Triple.ext (hw'.trans hw.symm)
      have hte : Commute (e P lam w) t := by
        have := congrArg f (StendhalAlgebra.tau_mul_e P lam a w)
        rw [hs, map_mul, map_mul] at this
        exact this.symm
      refine ⟨N * 2, ?_⟩
      have key := aeval_sq_mul_eq_zero (k := k) (x := x) (x' := y) (t := t) (p := e P lam w)
        (ψ := Polynomial.X ^ N) cxy (cxe w a).symm (cxe w (a + 1)).symm hte
        (by rw [e, ← map_mul, StendhalAlgebra.e_mul_self])
        (by
          have := congrArg f (StendhalAlgebra.tau_mul_x_left P lam hw ha)
          simpa [e, hx, hy, ht, hf] using this)
        (by
          have := congrArg f (StendhalAlgebra.x_mul_tau_left P lam hw ha)
          simpa [e, hx, hy, ht, hf] using this)
        (by
          have := congrArg f (StendhalAlgebra.tau_sq_black P lam hw ha)
          simpa [e, hx, hy, ht, hf, P.Q_self] using this)
        (by simpa using hN)
      simpa [← pow_mul] using key
    -- the crossing carries the dot on the left to the dot on the right
    have hpass : t * x * e P lam (w.swap a) = y * t * e P lam (w.swap a) := by
      have := congrArg f (StendhalAlgebra.tau_mul_x_left P lam hw' ha)
      rw [if_neg fun h => hp h.1.symm, map_zero, map_mul, map_sub, map_mul, map_mul, sub_mul,
        sub_eq_zero] at this
      exact this
    have cx : Commute x (e P lam (w.swap a)) := cxe _ a
    have hpow : ∀ n, t * x ^ n * e P lam (w.swap a) = y ^ n * t * e P lam (w.swap a) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih' =>
        calc t * x ^ (n + 1) * e P lam (w.swap a) = t * x ^ n * e P lam (w.swap a) * x := by
              rw [pow_succ, mul_assoc _ (e P lam (w.swap a)) x, ← cx.eq]
              simp only [mul_assoc]
          _ = y ^ n * (t * x * e P lam (w.swap a)) := by
              rw [ih', mul_assoc _ (e P lam (w.swap a)) x, ← cx.eq]
              simp only [mul_assoc]
          _ = y ^ (n + 1) * t * e P lam (w.swap a) := by
              rw [hpass, pow_succ]
              simp only [mul_assoc]
    have hzero : y ^ N * (t * t * e P lam w) = 0 := by
      have hte : t * e P lam w = e P lam (w.swap a) * t := by
        rw [ht, e, e, ← map_mul, StendhalAlgebra.tau_mul_e, map_mul]
      rw [mul_assoc t, hte, ← mul_assoc t, ← mul_assoc (y ^ N), ← mul_assoc (y ^ N), ← hpow,
        mul_assoc t, hN, mul_zero, zero_mul]
    rcases p with _ | j
    · -- a red strand on the left
      obtain ⟨m, hm⟩ := w.exists_label hw
      refine ⟨N + lam m i, ?_⟩
      have := congrArg f (StendhalAlgebra.tau_sq_red_black P lam hw hm ha)
      rw [map_mul, map_mul, map_mul, map_pow] at this
      rw [← hzero, show t * t * e P lam w = y ^ lam m i * e P lam w from this, pow_add, mul_assoc]
    -- a black strand of another colour on the left
    have hji : j ≠ i := fun h' => hp (congrArg some h')
    obtain ⟨M, hM⟩ := ih w
    have hsq : t * t * e P lam w = evalPair (P.Q j i) x y * e P lam w := by
      have := congrArg f (StendhalAlgebra.tau_sq_black P lam hw ha)
      rwa [map_mul, map_mul, map_mul, map_evalPair] at this
    have hcomm : ∀ b ∈ ({x, y, e P lam w} : Set _), ∀ c ∈ ({x, y, e P lam w} : Set _),
        b * c = c * b := by
      intro b hb c hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb hc
      rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
        first | rfl | exact cxy.eq | exact cxy.symm.eq | exact (cxe w _).eq |
          exact (cxe w _).symm.eq
    have := Algebra.isMulCommutative_adjoin k hcomm
    let C := Algebra.adjoin k ({x, y, e P lam w} : Set (TensorProductAlgebra P lam ν))
    let X : C := ⟨x, Algebra.subset_adjoin (by simp)⟩
    let Y : C := ⟨y, Algebra.subset_adjoin (by simp)⟩
    let E : C := ⟨e P lam w, Algebra.subset_adjoin (by simp)⟩
    have hE : E * E = E := Subtype.ext (by
      show e P lam w * e P lam w = e P lam w
      rw [e, ← map_mul, StendhalAlgebra.e_mul_self])
    have hEpow : ∀ n, n ≠ 0 → E ^ n = E := fun n hn =>
      (show IsIdempotentElem E from hE).pow_eq hn
    have hXE : IsNilpotent (X * E) := ⟨M + 1, Subtype.ext (by
      show ((x * e P lam w) ^ (M + 1)) = 0
      rw [(cxe w a).mul_pow, pow_succ' x, mul_assoc]
      obtain hEp : e P lam w ^ (M + 1) = e P lam w :=
        (show IsIdempotentElem (e P lam w) from congrArg Subtype.val hE).pow_succ_eq M
      rw [hEp, hM, mul_zero])⟩
    have hYQ : (Y * E) ^ (N + 1) * evalPair (P.Q j i) (X * E) (Y * E) = 0 := by
      have h1 : (Y * E) ^ (N + 1) * evalPair (P.Q j i) (X * E) (Y * E) =
          Y ^ (N + 1) * evalPair (P.Q j i) X Y * E := by
        rw [evalPair, evalPair, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_pow, mul_pow, mul_pow]
        congr 1
        calc Y ^ (N + 1) * E ^ (N + 1) * (X ^ n 0 * E ^ n 0 * (Y ^ n 1 * E ^ n 1)) =
            Y ^ (N + 1) * (X ^ n 0 * Y ^ n 1) * (E ^ (N + 1) * E ^ n 0 * E ^ n 1) := by ring
          _ = _ := by rw [← pow_add, ← pow_add, hEpow _ (by omega)]
      rw [h1]
      refine Subtype.ext ?_
      show C.val (Y ^ (N + 1) * evalPair (P.Q j i) X Y * E) = 0
      rw [map_mul, map_mul, map_pow, map_evalPair]
      show y ^ (N + 1) * evalPair (P.Q j i) x y * e P lam w = 0
      rw [mul_assoc, ← hsq, pow_succ', mul_assoc, hzero, mul_zero]
    obtain ⟨K, hK⟩ := KLR.isNilpotent_of_mul_evalPair_eq_zero P hji hXE hYQ
    refine ⟨K + 1, ?_⟩
    have hK' : (y * e P lam w) ^ (K + 1) = 0 := by
      rw [pow_succ, show (y * e P lam w) ^ K = 0 from congrArg Subtype.val hK, zero_mul]
    rwa [(cxe w (a + 1)).mul_pow,
      (show IsIdempotentElem (e P lam w) from congrArg Subtype.val hE).pow_succ_eq K] at hK'

/-- Every dot is nilpotent in `T^lam`. -/
theorem isNilpotent_ofStendhal_x (a : ℕ) :
    IsNilpotent (ofStendhal P lam ν (StendhalAlgebra.x P lam ν a)) := by
  classical
  choose N hN using exists_x_pow_mul_e_eq_zero P lam ν a
  refine ⟨∑ w, N w, ?_⟩
  rw [← mul_one (_ ^ _), ← map_one (ofStendhal P lam ν), ← StendhalAlgebra.sum_e P lam, map_sum,
    Finset.mul_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
    (Finset.single_le_sum (fun z _ => Nat.zero_le (N z)) (Finset.mem_univ w))
  rw [hd, add_comm, pow_add, mul_assoc]
  exact (congrArg _ (hN w)).trans (mul_zero _)

/-- The image of the algebra of dots in `T^lam` is a finite module. -/
lemma fg_map_dotAlgebra : (Subalgebra.toSubmodule
    ((dotAlgebra P lam ν).map (ofStendhal P lam ν))).FG := by
  classical
  set f := ofStendhal P lam ν
  let s : Set (TensorProductAlgebra P lam ν) :=
    (fun a => f (StendhalAlgebra.x P lam ν a)) '' Set.Iio (KLR.size ν + ℓ) ∪
      Set.range fun w : Triple ν ℓ => e P lam w
  have hle : (dotAlgebra P lam ν).map f = Algebra.adjoin k s := by
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rw [dotAlgebra, AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨_, ⟨a, rfl⟩ | ⟨w, rfl⟩, rfl⟩
      · rcases lt_or_ge a (KLR.size ν + ℓ) with h | h
        · exact Algebra.subset_adjoin (.inl ⟨a, h, rfl⟩)
        · rw [StendhalAlgebra.x_out P lam h, map_zero]
          exact zero_mem _
      · exact Algebra.subset_adjoin (.inr ⟨w, rfl⟩)
    · rintro _ (⟨a, -, rfl⟩ | ⟨w, rfl⟩)
      exacts [⟨_, x_mem_dotAlgebra a, rfl⟩, ⟨_, e_mem_dotAlgebra w, rfl⟩]
  rw [hle]
  refine fg_adjoin_of_commute (((Set.finite_Iio _).image _).union (Set.finite_range _))
    ?_ ?_
  · rintro _ (⟨a, -, rfl⟩ | ⟨w, rfl⟩) _ (⟨b, -, rfl⟩ | ⟨z, rfl⟩) <;>
      simp only [e, f, ← map_mul]
    · rw [StendhalAlgebra.x_mul_x]
    · rw [StendhalAlgebra.x_mul_e]
    · rw [StendhalAlgebra.x_mul_e]
    · rcases eq_or_ne w z with rfl | h
      · rfl
      · rw [StendhalAlgebra.e_mul_of_ne P lam h, StendhalAlgebra.e_mul_of_ne P lam h.symm]
  · rintro _ (⟨a, -, rfl⟩ | ⟨w, rfl⟩)
    · obtain ⟨n, hn⟩ := isNilpotent_ofStendhal_x P lam ν a
      exact ⟨Polynomial.X ^ n, Polynomial.monic_X_pow n, by simpa using hn⟩
    · have h : e P lam w * e P lam w = e P lam w := by
        rw [e, ← map_mul, StendhalAlgebra.e_mul_self]
      exact ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub
          (Polynomial.degree_X_le.trans_lt (by norm_num)),
        by simp [pow_two, h]⟩

/-- `T^lam` is finitely generated as a module over the ground ring. -/
instance instModuleFinite : Module.Finite k (TensorProductAlgebra P lam ν) := by
  classical
  set f := ofStendhal P lam ν
  set S := fun n => strandSpan (dotAlgebra P lam ν) (StendhalAlgebra.tau P lam ν) n
  have key : ∀ n, ∃ M : Submodule k (TensorProductAlgebra P lam ν), M.FG ∧
      ∀ r ∈ S n, f r ∈ M := by
    intro n
    induction n with
    | zero =>
      refine ⟨_, fg_map_dotAlgebra P lam ν, fun r hr => ⟨r, ?_, rfl⟩⟩
      simpa [S, strandSpan, Algebra.adjoin_eq] using hr
    | succ n ih =>
      obtain ⟨M, hM, hle⟩ := ih
      let W : Submodule k (TensorProductAlgebra P lam ν) := Submodule.span k
        ((fun l => f (cycleProd (StendhalAlgebra.tau P lam ν) n l)) ''
          {l | l ≤ n})
      have hW : W.FG := Submodule.fg_span ((Set.finite_le_nat n).image _)
      refine ⟨M * W, hM.mul hW, fun r hr => ?_⟩
      have hr' := IsCrossingFamily.span_succ_le (isCrossingFamily P lam ν) n hr
      refine IsCrossingFamily.cycleSpan_induction (C := fun r => f r ∈ M * W) hr'
        (fun b hb l hl => ?_) fun y z hy hz => by rw [map_add]; exact add_mem hy hz
      rw [map_mul]
      exact Submodule.mul_mem_mul (hle b hb) (Submodule.subset_span ⟨l, hl, rfl⟩)
  obtain ⟨M, hM, hle⟩ := key (KLR.size ν + ℓ)
  refine ⟨?_⟩
  convert hM
  refine (eq_top_iff.2 fun r _ => ?_).symm
  obtain ⟨r, rfl⟩ := ofStendhal_surjective P lam r
  refine hle r ?_
  simp only [S, strandSpan_eq_top fun a ha => ⟨a, ha, rfl⟩]
  trivial

end TensorProductAlgebra

end Canon

end
