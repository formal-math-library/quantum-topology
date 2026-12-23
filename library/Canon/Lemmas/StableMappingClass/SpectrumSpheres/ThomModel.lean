import Canon.CobordismProgram.MadsenTillmann
import Canon.Lemmas.CobordismProgram.Theta.InfiniteGrassmannian
import Canon.Lemmas.StableMappingClass.ComplexLines.Theta
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A model of the Thom spaces of the complements of complex lines

A point of the Thom space over the lines of `ℂ^M` is given by a unit vector `u` and a vector `v` of
length at most one orthogonal to it, up to the phase of `u`, all `v` of length one being one point.
The pair `((1 - |v|²) u u^*, (1 - |v|²) v)` embeds it in a finite dimensional space.

## Main definitions

* `StableMappingClass.cornerMap`: the pair.
* `StableMappingClass.thomModel M k`: the image of the part over the lines of `ℂ^k`.

## Main results

* `StableMappingClass.exists_retraction_thomModel`: the Thom space maps into the model with a
  left inverse.
-/

noncomputable section

namespace StableMappingClass

open CobordismProgram CobordismProgram.MadsenTillmann TopCat Set
open scoped InnerProductSpace ComplexConjugate

/-- A continuous map from a compact space factors through a surjection onto a Hausdorff space
whose fibres it respects. -/
theorem exists_continuous_factor {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] (f : C(X, Y))
    (hf : Function.Surjective f) (g : C(X, Z)) (h : ∀ a b, f a = f b → g a = g b) :
    ∃ G : C(Y, Z), ∀ x, G (f x) = g x := by
  have hq : Topology.IsQuotientMap f :=
    f.continuous.isClosedMap.isQuotientMap f.continuous hf
  exact ⟨hq.lift g fun a b hab => h a b hab,
    DFunLike.congr_fun (hq.lift_comp g fun a b hab => h a b hab)⟩

variable {M : ℕ}

/-- The ambient space of the model. -/
abbrev ThomTarget (M : ℕ) : Type :=
  (Fin M → Fin M → ℂ) × EuclideanSpace ℂ (Fin M)

/-- The pairs of vectors of `ℂ^M`. -/
abbrev VectorPair (M : ℕ) : Type :=
  EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M)

/-- The map to the model. -/
def cornerMap (M : ℕ) : C(VectorPair M, ThomTarget M) :=
  ⟨fun p => (fun i j => ((1 - ‖p.2‖ ^ 2 : ℝ) : ℂ) * (p.1 i * conj (p.1 j)),
      ((1 - ‖p.2‖ ^ 2 : ℝ) : ℂ) • p.2), by fun_prop⟩

/-- The parameters over the lines of `ℂ^k`, with those of the base point. -/
def thomParam (M k : ℕ) : Set (VectorPair M) :=
  {p | ‖p.2‖ ≤ 1 ∧ ⟪p.1, p.2⟫_ℂ = 0 ∧ (∀ j : Fin M, k ≤ (j : ℕ) → p.1 j = 0) ∧
    (‖p.1‖ = 1 ∨ (p.1 = 0 ∧ ‖p.2‖ = 1))}

/-- The model over the lines of `ℂ^k`. -/
def thomModel (M k : ℕ) : Set (ThomTarget M) :=
  cornerMap M '' thomParam M k

/-- The parameters form a compact set. -/
theorem isCompact_thomParam (M k : ℕ) : IsCompact (thomParam M k) := by
  refine ((isCompact_closedBall (0 : EuclideanSpace ℂ (Fin M)) 1).prod
    (isCompact_closedBall 0 1)).of_isClosed_subset ?_ fun p ⟨hv, _, _, hu⟩ => ?_
  · have h1 : IsClosed {p : VectorPair M | ∀ j : Fin M, k ≤ (j : ℕ) → p.1 j = 0} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((PiLp.continuous_apply 2 _ j).comp continuous_fst) continuous_const
    exact (isClosed_le continuous_snd.norm continuous_const).inter
      ((isClosed_eq (continuous_fst.inner continuous_snd) continuous_const).inter (h1.inter
        ((isClosed_eq continuous_fst.norm continuous_const).union
          ((isClosed_eq continuous_fst continuous_const).inter
            (isClosed_eq continuous_snd.norm continuous_const)))))
  · refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 hv⟩
    rcases hu with h | ⟨h, -⟩
    · exact h.le
    · rw [h, norm_zero]
      exact zero_le_one

/-- A vector of length one gives the base point. -/
theorem cornerMap_eq_zero {p : VectorPair M} (h : ‖p.2‖ = 1) : cornerMap M p = 0 := by
  show (_, _) = (0, 0)
  simp only [h, one_pow, sub_self, Complex.ofReal_zero, zero_mul, zero_smul]
  rfl

/-- The model does not see the phase. -/
theorem cornerMap_smul {z : ℂ} (hz : ‖z‖ = 1) (u v : EuclideanSpace ℂ (Fin M)) :
    cornerMap M (z • u, v) = cornerMap M (u, v) := by
  refine Prod.ext (funext fun i => funext fun j => ?_) rfl
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  show _ * ((z • u) i * conj ((z • u) j)) = _ * (u i * conj (u j))
  simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
  linear_combination (((1 - ‖v‖ ^ 2 : ℝ) : ℂ) * u i * conj (u j)) * hzz

/-- The trace of the first entry. -/
theorem sum_cornerMap_fst (p : VectorPair M) :
    ∑ i, (cornerMap M p).1 i i = ((1 - ‖p.2‖ ^ 2) * ‖p.1‖ ^ 2 : ℝ) := by
  show ∑ i, _ * (p.1 i * conj (p.1 i)) = _
  rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq (p.1), Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A parameter goes to the base point only when its second vector has length one. -/
theorem norm_eq_one_of_cornerMap_eq_zero {k : ℕ} {p : VectorPair M} (hp : p ∈ thomParam M k)
    (h : cornerMap M p = 0) : ‖p.2‖ = 1 := by
  rcases hp.2.2.2 with hu | hu
  · have ht := sum_cornerMap_fst p
    rw [h, hu] at ht
    simp only [Prod.fst_zero, Pi.zero_apply, Finset.sum_const_zero, one_pow, mul_one] at ht
    have h' : (1 : ℝ) - ‖p.2‖ ^ 2 = 0 := Complex.ofReal_eq_zero.1 ht.symm
    nlinarith [norm_nonneg p.2]
  · exact hu.2

/-- The fibres of the map to the model. -/
theorem eq_base_or_phase_of_cornerMap_eq {k l : ℕ} {p q : VectorPair M} (hp : p ∈ thomParam M k)
    (hq : q ∈ thomParam M l) (h : cornerMap M p = cornerMap M q) :
    (‖p.2‖ = 1 ∧ ‖q.2‖ = 1) ∨
      (‖p.1‖ = 1 ∧ ‖q.1‖ = 1 ∧ q.2 = p.2 ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ q.1 = z • p.1) := by
  by_cases hp1 : ‖p.2‖ = 1
  · exact .inl ⟨hp1, norm_eq_one_of_cornerMap_eq_zero hq (h ▸ cornerMap_eq_zero hp1)⟩
  have hq1 : ‖q.2‖ ≠ 1 := fun e =>
    hp1 (norm_eq_one_of_cornerMap_eq_zero hp (h.trans (cornerMap_eq_zero e)))
  have hpu : ‖p.1‖ = 1 := hp.2.2.2.resolve_right fun e => hp1 e.2
  have hqu : ‖q.1‖ = 1 := hq.2.2.2.resolve_right fun e => hq1 e.2
  have hs : (1 : ℝ) - ‖p.2‖ ^ 2 = 1 - ‖q.2‖ ^ 2 := by
    have := sum_cornerMap_fst p
    rw [h, sum_cornerMap_fst, hpu, hqu, one_pow, mul_one, mul_one] at this
    exact (Complex.ofReal_inj.1 this).symm
  have hs0 : ((1 - ‖p.2‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun e =>
    hp1 (by nlinarith [norm_nonneg p.2])
  have hv : q.2 = p.2 := by
    have := congrArg Prod.snd h
    change ((1 - ‖p.2‖ ^ 2 : ℝ) : ℂ) • p.2 = ((1 - ‖q.2‖ ^ 2 : ℝ) : ℂ) • q.2 at this
    rw [← hs] at this
    exact (smul_right_injective _ hs0 this).symm
  have hm : ∀ i j, p.1 i * conj (p.1 j) = q.1 i * conj (q.1 j) := fun i j => by
    have := congrFun (congrFun (congrArg Prod.fst h) i) j
    change ((1 - ‖p.2‖ ^ 2 : ℝ) : ℂ) * _ = ((1 - ‖q.2‖ ^ 2 : ℝ) : ℂ) * _ at this
    rw [← hs] at this
    exact mul_left_cancel₀ hs0 this
  have hz : q.1 = ⟪p.1, q.1⟫_ℂ • p.1 := by
    ext i
    have e : ∑ j, q.1 i * conj (q.1 j) * q.1 j = ∑ j, p.1 i * conj (p.1 j) * q.1 j :=
      Finset.sum_congr rfl fun j _ => by rw [hm i j]
    have el : ∑ j, q.1 i * conj (q.1 j) * q.1 j = q.1 i * ⟪q.1, q.1⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [RCLike.inner_apply]; ring
    rw [el, inner_self_eq_norm_sq_to_K, hqu] at e
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.sum_mul]
    refine (Eq.trans (by norm_num) (e.trans (Finset.sum_congr rfl fun j _ => ?_)))
    rw [RCLike.inner_apply]
    ring
  refine .inr ⟨hpu, hqu, hv, _, ?_, hz⟩
  have := congrArg norm hz
  rw [norm_smul, hpu, hqu, mul_one] at this
  exact this.symm

/-- The identification of `ℝ^{2M}` with `ℂ^M`: the pairs of coordinates. -/
def pairCoord (M : ℕ) : Fin M × Fin 2 ≃ Fin (2 * M) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm M 2))

/-- The vector of real and imaginary parts. -/
def realify (v : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℝ (Fin (2 * M)) :=
  WithLp.toLp 2 fun i =>
    if ((pairCoord M).symm i).2 = 0 then (v ((pairCoord M).symm i).1).re
      else (v ((pairCoord M).symm i).1).im

/-- The coordinates of the real and imaginary parts. -/
theorem realify_apply (v : EuclideanSpace ℂ (Fin M)) (j : Fin M) :
    realify v (pairCoord M (j, 0)) = (v j).re ∧ realify v (pairCoord M (j, 1)) = (v j).im := by
  simp [realify]

/-- Taking real and imaginary parts is continuous. -/
theorem continuous_realify : Continuous (realify (M := M)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs <;> fun_prop

/-- Every real vector has a complex one. -/
theorem exists_realify_eq (w : EuclideanSpace ℝ (Fin (2 * M))) : ∃ v, realify v = w := by
  refine ⟨WithLp.toLp 2 fun j => ⟨w (pairCoord M (j, 0)), w (pairCoord M (j, 1))⟩,
    PiLp.ext fun i => ?_⟩
  obtain ⟨⟨j, b⟩, rfl⟩ := (pairCoord M).surjective i
  fin_cases b
  · exact (realify_apply _ j).1
  · exact (realify_apply _ j).2

/-- Real and imaginary parts determine the vector. -/
theorem realify_injective : Function.Injective (realify (M := M)) := fun v w h => by
  refine PiLp.ext fun j => Complex.ext ?_ ?_
  · rw [← (realify_apply v j).1, h, (realify_apply w j).1]
  · rw [← (realify_apply v j).2, h, (realify_apply w j).2]

/-- The real inner product is the real part of the complex one. -/
theorem inner_realify (x y : EuclideanSpace ℂ (Fin M)) :
    ⟪realify x, realify y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← (pairCoord M).sum_comp, Fintype.sum_prod_type,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two, (realify_apply x j).1, (realify_apply x j).2, (realify_apply y j).1,
    (realify_apply y j).2]
  simp [RCLike.inner_apply]

/-- Lengths agree. -/
theorem norm_realify (v : EuclideanSpace ℂ (Fin M)) : ‖realify v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_realify, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Real combinations. -/
theorem realify_smul_eq (c : ℂ) (v : EuclideanSpace ℂ (Fin M)) :
    realify (c • v) = c.re • realify v + c.im • realify (Complex.I • v) := by
  refine PiLp.ext fun i => ?_
  obtain ⟨⟨j, b⟩, rfl⟩ := (pairCoord M).surjective i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases b
  · rw [Fin.zero_eta, (realify_apply _ j).1, (realify_apply _ j).1, (realify_apply _ j).1]
    simp
    ring
  · rw [Fin.mk_one, (realify_apply _ j).2, (realify_apply _ j).2, (realify_apply _ j).2]
    simp

/-- A complex number times a vector, as a vector of the real sequences. -/
abbrev seqVector (v : EuclideanSpace ℂ (Fin M)) : ℕ →₀ ℝ :=
  finiteCoordinates (2 * M) (realify v)

/-- Multiplication by `i` commutes with real and imaginary parts. -/
theorem complexJ_seqVector (v : EuclideanSpace ℂ (Fin M)) :
    complexJ (seqVector v) = seqVector (Complex.I • v) := by
  ext n
  rw [complexJ_apply, finiteCoordinates_apply, finiteCoordinates_apply]
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rw [pairSign, pairIndex, if_pos (even_two_mul j), if_pos (even_two_mul j)]
    by_cases hj : j < M
    · rw [dif_pos (show 2 * j + 1 < 2 * M by omega), dif_pos (show 2 * j < 2 * M by omega),
        show (⟨2 * j + 1, by omega⟩ : Fin (2 * M)) = pairCoord M (⟨j, hj⟩, 1) from
          Fin.ext (Nat.add_comm _ _),
        show (⟨2 * j, by omega⟩ : Fin (2 * M)) = pairCoord M (⟨j, hj⟩, 0) from
          Fin.ext (Nat.zero_add _).symm,
        (realify_apply v _).2, (realify_apply _ _).1]
      simp
    · rw [dif_neg (show ¬2 * j + 1 < 2 * M by omega), dif_neg (show ¬2 * j < 2 * M by omega),
        mul_zero]
  · rw [pairSign, pairIndex, if_neg (Nat.not_even_two_mul_add_one j),
      if_neg (Nat.not_even_two_mul_add_one j), one_mul]
    by_cases hj : j < M
    · rw [dif_pos (show 2 * j + 1 - 1 < 2 * M by omega), dif_pos (show 2 * j + 1 < 2 * M by omega),
        show (⟨2 * j + 1 - 1, by omega⟩ : Fin (2 * M)) = pairCoord M (⟨j, hj⟩, 0) from
          Fin.ext (show 2 * j + 1 - 1 = 0 + 2 * j by omega),
        show (⟨2 * j + 1, by omega⟩ : Fin (2 * M)) = pairCoord M (⟨j, hj⟩, 1) from
          Fin.ext (Nat.add_comm _ _),
        (realify_apply v _).1, (realify_apply _ _).2]
      simp
    · rw [dif_neg (show ¬2 * j + 1 - 1 < 2 * M by omega),
        dif_neg (show ¬2 * j + 1 < 2 * M by omega)]

/-- The real frame of a unit vector. -/
theorem orthonormal_realify {u : EuclideanSpace ℂ (Fin M)} (hu : ‖u‖ = 1) :
    Orthonormal ℝ ![realify u, realify (Complex.I • u)] := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> simp [norm_realify, norm_smul, hu]
  · fin_cases i <;> fin_cases j <;>
      simp [inner_realify, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
        at hij ⊢

/-- The plane of a unit vector. -/
abbrev linePlane (u : {u : EuclideanSpace ℂ (Fin M) // ‖u‖ = 1}) : infiniteGrassmannian 2 :=
  infiniteGrassmannianSpan (n := 2) (q := 2 * M) ⟨_, orthonormal_realify u.2⟩

/-- The plane of a unit vector consists of its complex multiples. -/
theorem mem_linePlane_iff {u : {u : EuclideanSpace ℂ (Fin M) // ‖u‖ = 1}} {w : ℕ →₀ ℝ} :
    w ∈ (linePlane u).1 ↔ ∃ c : ℂ, seqVector (c • u.1) = w := by
  show w ∈ Submodule.span ℝ (range fun i => finiteCoordinates (2 * M)
    (![realify u.1, realify (Complex.I • u.1)] i)) ↔ _
  rw [show (range fun i => finiteCoordinates (2 * M)
    (![realify u.1, realify (Complex.I • u.1)] i)) =
      {seqVector u.1, seqVector (Complex.I • u.1)} by
    ext x; simp [Fin.exists_fin_two, eq_comm], Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, b⟩, by rw [seqVector, realify_smul_eq, map_add, map_smul, map_smul]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c.re, c.im, by rw [seqVector, seqVector, seqVector, realify_smul_eq c, map_add, map_smul,
      map_smul]⟩

/-- The unit parameters. -/
abbrev UnitParam (M : ℕ) : Type :=
  {p : VectorPair M // p ∈ thomParam M M ∧ ‖p.1‖ = 1}

/-- The point of the disc bundle of a parameter. -/
def paramDisc (p : UnitParam M) : Disc complexTheta (2 * M) :=
  ⟨(⟨linePlane ⟨p.1.1, p.2.2⟩, fun w hw => by
    obtain ⟨c, rfl⟩ := mem_linePlane_iff.1 hw
    rw [complexJ_seqVector, smul_smul]
    exact mem_linePlane_iff.2 ⟨Complex.I * c, rfl⟩⟩, realify p.1.2), fun w hw => by
    obtain ⟨c, rfl⟩ := mem_linePlane_iff.1 hw
    exact LinearMap.mem_range_self _ _, fun w hw => by
    obtain ⟨c, rfl⟩ := mem_linePlane_iff.1 hw
    have h : ⟪realify (c • p.1.1), realify p.1.2⟫_ℝ = 0 := by
      rw [inner_realify, inner_smul_left, p.2.1.2.1, mul_zero, Complex.zero_re]
    rw [PiLp.inner_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    rw [finiteCoordinates_apply, dif_pos i.2, RCLike.inner_apply, conj_trivial], by
    rw [norm_realify]
    exact p.2.1.1⟩

/-- The length of the vector of the point of the disc bundle. -/
theorem norm_paramDisc (p : UnitParam M) : ‖(paramDisc p).1.2‖ = ‖p.1.2‖ := norm_realify p.1.2

/-- The point of the disc bundle is continuous in the parameter. -/
theorem continuous_paramDisc : Continuous (paramDisc (M := M)) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine Continuous.subtype_mk ((Theta.continuous_plane (d := 2) (2 * M)).comp
      (Continuous.subtype_mk (continuous_pi fun i => ?_) _)) _
    fin_cases i
    · exact continuous_realify.comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_realify.comp
        ((continuous_fst.comp continuous_subtype_val).const_smul Complex.I)
  · exact continuous_realify.comp (continuous_snd.comp continuous_subtype_val)

/-- Every point of the disc bundle has a parameter. -/
theorem paramDisc_surjective : Function.Surjective (paramDisc (M := M)) := by
  rintro ⟨⟨⟨W, hJ⟩, w⟩, hW, horth, hw⟩
  have := Theta.finiteDimensional W
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W.1) fun h => by
    have h2 := Theta.finrank_eq W
    rw [h, finrank_bot] at h2
    exact two_ne_zero h2.symm
  obtain ⟨a, rfl⟩ := hW hx
  obtain ⟨u₀, rfl⟩ := exists_realify_eq a
  obtain ⟨v, rfl⟩ := exists_realify_eq w
  have hu₀ : u₀ ≠ 0 := fun h => hx0 (by
    show finiteCoordinates (2 * M) (realify u₀) = 0
    rw [h, show realify (0 : EuclideanSpace ℂ (Fin M)) = 0 from PiLp.ext fun i => by simp [realify],
      map_zero])
  let u : EuclideanSpace ℂ (Fin M) := ((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hu₀)
  have hmem : seqVector u ∈ W.1 := by
    rw [seqVector, realify_smul_eq, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero,
      map_smul]
    exact W.1.smul_mem _ hx
  have hI : seqVector (Complex.I • u) ∈ W.1 := complexJ_seqVector u ▸ hJ _ hmem
  have hle : (linePlane ⟨u, hu⟩).1 = W.1 := by
    refine Submodule.eq_of_le_of_finrank_eq (fun y hy => ?_)
      ((Theta.finrank_eq _).trans (Theta.finrank_eq W).symm)
    obtain ⟨c, rfl⟩ := mem_linePlane_iff.1 hy
    rw [seqVector, realify_smul_eq, map_add, map_smul, map_smul]
    exact add_mem (W.1.smul_mem _ hmem) (W.1.smul_mem _ hI)
  have hre : ∀ y, seqVector y ∈ W.1 → (⟪y, v⟫_ℂ).re = 0 := fun y hy => by
    rw [← inner_realify, PiLp.inner_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (horth _ hy)
    rw [finiteCoordinates_apply, dif_pos i.2, RCLike.inner_apply, conj_trivial]
  have huv : ⟪u, v⟫_ℂ = 0 := by
    refine Complex.ext (hre u hmem) ?_
    have := hre _ hI
    rw [inner_smul_left, Complex.conj_I] at this
    simpa using this
  refine ⟨⟨(u, v), ⟨(norm_realify v).ge.trans hw, huv,
    fun j hj => absurd j.2 (not_lt.2 hj), .inl hu⟩, hu⟩, ?_⟩
  exact Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext hle)) rfl)

/-- Parameters of one point of the disc bundle differ by a phase. -/
theorem cornerMap_eq_of_paramDisc_eq {p q : UnitParam M} (h : paramDisc p = paramDisc q) :
    cornerMap M p.1 = cornerMap M q.1 := by
  have hv : p.1.2 = q.1.2 :=
    realify_injective (congrArg (fun d : Disc complexTheta (2 * M) => d.1.2) h)
  have hW : (linePlane ⟨p.1.1, p.2.2⟩).1 = (linePlane ⟨q.1.1, q.2.2⟩).1 :=
    congrArg (fun d : Disc complexTheta (2 * M) => d.1.1.1.1) h
  obtain ⟨c, hc⟩ := mem_linePlane_iff.1
    (hW ▸ mem_linePlane_iff.2 ⟨1, by rw [one_smul]⟩ : seqVector q.1.1 ∈
      (linePlane ⟨p.1.1, p.2.2⟩).1)
  replace hc : c • p.1.1 = q.1.1 := realify_injective (finiteCoordinates_injective _ hc)
  have hn := congrArg norm hc
  rw [norm_smul, p.2.2, q.2.2, mul_one] at hn
  rw [show q.1 = (c • p.1.1, p.1.2) from Prod.ext hc.symm hv.symm, cornerMap_smul hn]

/-- Parameters with one image in the model give one point of the Thom space. -/
theorem mk_paramDisc_congr {p q : UnitParam M} (h : cornerMap M p.1 = cornerMap M q.1) :
    ThomSpace.mk complexTheta (paramDisc p) = ThomSpace.mk complexTheta (paramDisc q) := by
  rcases eq_base_or_phase_of_cornerMap_eq p.2.1 q.2.1 h with ⟨hp, hq⟩ | ⟨-, -, hv, z, hz, hu⟩
  · exact (ThomSpace.mk_eq_base complexTheta ((norm_paramDisc p).trans hp)).trans
      (ThomSpace.mk_eq_base complexTheta ((norm_paramDisc q).trans hq)).symm
  · refine congrArg (ThomSpace.mk complexTheta)
      (Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext ?_)) (congrArg realify hv.symm)))
    refine le_antisymm (fun w hw => ?_) fun w hw => ?_
    · obtain ⟨c, rfl⟩ := mem_linePlane_iff.1 hw
      refine mem_linePlane_iff.2 ⟨c * z⁻¹, ?_⟩
      show seqVector ((c * z⁻¹) • q.1.1) = seqVector (c • p.1.1)
      rw [hu, smul_smul, mul_assoc, inv_mul_cancel₀ (fun e => by simp [e] at hz), mul_one]
    · obtain ⟨c, rfl⟩ := mem_linePlane_iff.1 hw
      refine mem_linePlane_iff.2 ⟨c * z, ?_⟩
      show seqVector ((c * z) • p.1.1) = seqVector (c • q.1.1)
      rw [hu, smul_smul]

/-- **The Thom space is a retract of the model**, the base point going to the base point. -/
theorem exists_retraction_thomModel (hM : 0 < M) :
    ∃ (t : C((madsenTillmann complexTheta).space (2 * M), thomModel M M))
      (g : C(thomModel M M, (madsenTillmann complexTheta).space (2 * M))),
      (∀ x, g (t x) = x) ∧ (t ((madsenTillmann complexTheta).base (2 * M))).1 = 0 := by
  have hT : T2Space (Disc complexTheta (2 * M)) := by
    have := Theta.t2Space (d := 2)
    exact inferInstanceAs (T2Space {p : ComplexLine × EuclideanSpace ℝ (Fin (2 * M)) //
      p.1 ∈ stage complexTheta (2 * M) ∧
        (∀ w ∈ (complexTheta p.1).1, ∑ i : Fin (2 * M), p.2 i * w i = 0) ∧ ‖p.2‖ ≤ 1})
  have : CompactSpace (UnitParam M) := isCompact_iff_compactSpace.1
    ((isCompact_thomParam M M).inter_right (isClosed_eq (by fun_prop) continuous_const) :
      IsCompact {p : VectorPair M | p ∈ thomParam M M ∧ ‖p.1‖ = 1})
  let e : EuclideanSpace ℂ (Fin M) := EuclideanSpace.single ⟨0, hM⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hbase : cornerMap M (0, e) ∈ thomModel M M :=
    ⟨(0, e), ⟨he.le, inner_zero_left _, fun _ _ => rfl, .inr ⟨rfl, he⟩⟩, rfl⟩
  let F : C(UnitParam M, thomModel M M) :=
    ⟨fun p => ⟨cornerMap M p.1, p.1, p.2.1, rfl⟩,
      ((map_continuous (cornerMap M)).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨t, ht⟩ := exists_continuous_factor ⟨paramDisc, continuous_paramDisc⟩ paramDisc_surjective
    F fun p q h => Subtype.ext (cornerMap_eq_of_paramDisc_eq h)
  let t' : C((madsenTillmann complexTheta).space (2 * M), thomModel M M) :=
    ⟨Quot.lift (Sum.elim t fun _ => ⟨_, hbase⟩) (by
      rintro _ _ ⟨d, rfl, rfl, hd⟩
      obtain ⟨p, rfl⟩ := paramDisc_surjective d
      refine (ht p).trans (Subtype.ext ?_)
      exact (cornerMap_eq_zero ((norm_paramDisc p).symm.trans hd)).trans
        (cornerMap_eq_zero (p := (0, e)) he).symm),
      continuous_quot_lift _ (t.continuous.sumElim continuous_const)⟩
  let P : C(UnitParam M ⊕ Unit, thomModel M M) :=
    ⟨Sum.elim F fun _ => ⟨_, hbase⟩, F.continuous.sumElim continuous_const⟩
  let Q : C(UnitParam M ⊕ Unit, (madsenTillmann complexTheta).space (2 * M)) :=
    ⟨Sum.elim (fun p => ThomSpace.mk complexTheta (paramDisc p)) fun _ =>
      ThomSpace.base complexTheta (2 * M),
      (continuous_quot_mk.comp (continuous_inl.comp continuous_paramDisc)).sumElim continuous_const⟩
  have hP : Function.Surjective P := by
    rintro ⟨_, p, hp, rfl⟩
    rcases hp.2.2.2 with hu | hu
    · exact ⟨.inl ⟨p, hp, hu⟩, rfl⟩
    · exact ⟨.inr (), Subtype.ext ((cornerMap_eq_zero (p := (0, e)) he).trans
        (cornerMap_eq_zero hu.2).symm)⟩
  have hb : ∀ p : UnitParam M, cornerMap M p.1 = cornerMap M (0, e) →
      ThomSpace.mk complexTheta (paramDisc p) = ThomSpace.base complexTheta (2 * M) := fun p hp =>
    ThomSpace.mk_eq_base complexTheta ((norm_paramDisc p).trans
      (norm_eq_one_of_cornerMap_eq_zero p.2.1 (hp.trans (cornerMap_eq_zero he))))
  obtain ⟨g, hg⟩ := exists_continuous_factor P hP Q (by
    rintro (p | ⟨⟩) (q | ⟨⟩) h
    exacts [mk_paramDisc_congr (congrArg Subtype.val h), hb p (congrArg Subtype.val h),
      (hb q (congrArg Subtype.val h).symm).symm, rfl])
  refine ⟨t', g, fun x => ?_, cornerMap_eq_zero (p := (0, e)) he⟩
  induction x using Quot.ind with
  | _ a =>
    cases a with
    | inl d =>
      obtain ⟨p, rfl⟩ := paramDisc_surjective d
      exact (congrArg g (ht p)).trans (hg (.inl p))
    | inr u => exact hg (.inr u)

end StableMappingClass
