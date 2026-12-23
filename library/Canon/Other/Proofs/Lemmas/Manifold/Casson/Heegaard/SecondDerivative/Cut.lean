import Canon.Other.Proofs.Manifold.Casson.AlexanderPolynomial
import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Cut
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderTransport
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SecondDerivative.CircleMaps
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected

/-!
# The complement of the boundary of the handle, cut along the handle

The complement of the boundary circle of the handle is the union of the space without the closed
handle and the collar of the open handle. The maps to the circle of the first have on the two
sides of the collar degrees that differ by the identity, so they give bases in which the Alexander
module is presented by the block of the projection and that less one.

## Main definitions

* `Canon.CassonHeegaard.handleCollar`, `Canon.CassonHeegaard.handleCut`

## Main results

* `Canon.CassonHeegaard.associated_det_handleBlock`
-/

noncomputable section

open Set Topology Real Matrix
open scoped Manifold ContDiff unitInterval LaurentPolynomial
open Path.Homotopic.Quotient (mk)
open LaurentPolynomial (T C invert)

namespace Canon.CassonHeegaard

/-- The circle of radius two is what the closed handle has and the open one lacks. -/
theorem mem_range_boundary_iff {w : Circle × Circle} :
    (∃ t : ℝ, (Circle.exp (2 * Real.cos t), Circle.exp (2 * Real.sin t)) = w) ↔
      w ∈ closedHandle ∧ w ∉ openHandle := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, fun h => h ⟨(2 * cos t, 2 * sin t),
      show (2 * cos t) ^ 2 + (2 * sin t) ^ 2 ≤ 2 ^ 2 by nlinarith [sin_sq_add_cos_sq t], rfl⟩⟩
    rintro ⟨v, hv, e⟩
    have hsq : ∀ {u c : ℝ}, u ^ 2 < 4 → |c| ≤ 1 → Circle.exp u = Circle.exp (2 * c) → u = 2 * c := by
      intro u c hu hc he
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
      have h1 : |u| < 2 := by
        rw [← abs_of_pos (two_pos (α := ℝ)), ← sq_lt_sq]
        linarith
      rw [abs_le] at hc
      rw [abs_lt] at h1
      rcases lt_trichotomy n 0 with h | rfl | h
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        nlinarith [pi_gt_three]
      · simpa using hn
      · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith [pi_gt_three]
    have h1 := hsq (by nlinarith [hv.out]) (abs_cos_le_one t) (Prod.ext_iff.1 e).1
    have h2 := hsq (by nlinarith [hv.out]) (abs_sin_le_one t) (Prod.ext_iff.1 e).2
    have := hv.out
    rw [h1, h2] at this
    nlinarith [sin_sq_add_cos_sq t]
  · rintro ⟨hc, ho⟩
    obtain ⟨v, hv, rfl⟩ := not_not.1 ho
    have h4 : v.1 ^ 2 + v.2 ^ 2 = 4 := le_antisymm (by linarith [hv.out])
      (le_of_not_gt fun h => hc ⟨v, h, rfl⟩)
    have hn : ‖(⟨v.1, v.2⟩ : ℂ)‖ = 2 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h4]
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    refine ⟨Complex.arg ⟨v.1, v.2⟩, ?_⟩
    have h1 := Complex.norm_mul_cos_arg (⟨v.1, v.2⟩ : ℂ)
    have h2 := Complex.norm_mul_sin_arg (⟨v.1, v.2⟩ : ℂ)
    rw [hn] at h1 h2
    rw [h1, h2]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M}
  {e : (Circle × Circle) × ℝ → M} {g : ℕ} {U V : Set M}

/-- The knot lies on the closed handle. -/
theorem subset_handlePatch (hT : IsThickSurface o K e) : K ⊆ handlePatch e := by
  rw [← hT.image_boundary]
  refine image_mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨(mem_range_boundary_iff.1 ⟨t, rfl⟩).1, rfl⟩

/-- The knot misses the collar of the open handle. -/
theorem notMem_of_mem_openHandle (hT : IsThickSurface o K e) (z : openHandle) (s : ℝ) :
    e ((z : Circle × Circle), s) ∉ K := by
  rw [← hT.image_boundary]
  rintro ⟨_, ⟨t, rfl⟩, he⟩
  have h := mem_range_boundary_iff.1 ⟨t, rfl⟩
  have := (Prod.ext_iff.1 (hT.injOn
    (prod_closedHandle_subset_thickDomain ⟨h.1, mem_univ _⟩) (mk_mem_thickDomain z s) he)).1
  exact h.2 ((show (Circle.exp (2 * cos t), Circle.exp (2 * sin t)) = (z : Circle × Circle) from
    this) ▸ z.2)

/-- The collar of the open handle over an interval of heights, in the complement of the knot. -/
def handleCollar (K : Set M) (e : (Circle × Circle) × ℝ → M) (a b : ℝ) : Set {y // y ∉ K} :=
  Subtype.val ⁻¹' (e '' (openHandle ×ˢ Ioo a b))

theorem isOpen_handleCollar (hT : IsThickSurface o K e) (a b : ℝ) :
    IsOpen (handleCollar K e a b) :=
  (hT.isOpen_image (isOpen_openHandle.prod isOpen_Ioo) fun q hq =>
    mk_mem_thickDomain ⟨q.1, hq.1⟩ q.2).preimage continuous_subtype_val

/-- The collar is the product of the handle and the interval. -/
def handleCollarMap (hT : IsThickSurface o K e) (a b : ℝ) :
    C(openHandle × Ioo a b, handleCollar K e a b) where
  toFun q := ⟨⟨e ((q.1 : Circle × Circle), q.2), notMem_of_mem_openHandle hT q.1 q.2⟩,
    ⟨_, ⟨q.1.2, q.2.2⟩, rfl⟩⟩
  continuous_toFun := ((hT.contMDiffOn.continuousOn.comp_continuous (by fun_prop)
    fun q : openHandle × Ioo a b => mk_mem_thickDomain q.1 q.2).subtype_mk _).subtype_mk _

theorem isHomeomorph_handleCollarMap (hT : IsThickSurface o K e) (a b : ℝ) :
    IsHomeomorph (handleCollarMap hT a b) := by
  refine ⟨(handleCollarMap hT a b).continuous, fun W hW => ?_, fun p q h => ?_, ?_⟩
  · have hval : IsOpenEmbedding fun q : openHandle × Ioo a b =>
        ((q.1 : Circle × Circle), (q.2 : ℝ)) :=
      isOpen_openHandle.isOpenEmbedding_subtypeVal.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
    have himg : IsOpen (e '' ((fun q : openHandle × Ioo a b => ((q.1 : Circle × Circle),
        (q.2 : ℝ))) '' W)) :=
      hT.isOpen_image (hval.isOpenMap W hW) (by
        rintro _ ⟨q, _, rfl⟩
        exact mk_mem_thickDomain q.1 q.2)
    convert (himg.preimage (continuous_subtype_val.comp continuous_subtype_val) :
      IsOpen ((fun y : handleCollar K e a b => ((y : {y // y ∉ K}) : M)) ⁻¹' _)) using 1
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, he⟩
      exact ⟨q, hq, Subtype.ext (Subtype.ext he)⟩
  · have h' := hT.injOn (mk_mem_thickDomain p.1 p.2) (mk_mem_thickDomain q.1 q.2)
      (congrArg (fun y : handleCollar K e a b => ((y : {y // y ∉ K}) : M)) h)
    exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h').1) (Subtype.ext (Prod.ext_iff.1 h').2)
  · rintro ⟨y, ⟨z, s⟩, ⟨hz, hs⟩, he⟩
    exact ⟨(⟨z, hz⟩, ⟨s, hs⟩), Subtype.ext (Subtype.ext he)⟩

theorem pathConnectedSpace_handleCollar (hT : IsThickSurface o K e) {a b : ℝ} (hab : a < b) :
    PathConnectedSpace (handleCollar K e a b) := by
  have := pathConnectedSpace_openHandle
  have : PathConnectedSpace ↥(Ioo a b) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioo a b).isPathConnected (nonempty_Ioo.2 hab))
  exact (isHomeomorph_handleCollarMap hT a b).surjective.pathConnectedSpace
    (handleCollarMap hT a b).continuous

/-- The open handle at one height of the collar. -/
def handleCollarSlice (hT : IsThickSurface o K e) {a b r : ℝ} (hr : r ∈ Ioo a b) :
    C(openHandle, handleCollar K e a b) :=
  (handleCollarMap hT a b).comp ⟨fun z => (z, ⟨r, hr⟩), by fun_prop⟩

theorem bijective_reducedMap_handleCollarSlice (hT : IsThickSurface o K e) (n : ℕ) {a b r : ℝ}
    (hr : r ∈ Ioo a b) :
    Function.Bijective (reducedMap (handleCollarSlice hT hr) n) ∧
      ∀ {r' : ℝ} (hr' : r' ∈ Ioo a b),
        reducedMap (handleCollarSlice hT hr') n = reducedMap (handleCollarSlice hT hr) n := by
  obtain ⟨h1, h2⟩ := bijective_reducedMap_slice (n := n) (convex_Ioo a b)
    (isHomeomorph_handleCollarMap hT a b).homeomorph ⟨r, hr⟩ (handleCollarSlice hT hr)
    fun z => rfl
  exact ⟨h1, fun {r'} hr' => h2 ⟨r', hr'⟩ _ fun z => rfl⟩

variable [T2Space M]

theorem isClosed_handlePatch (hT : IsThickSurface o K e) : IsClosed (handlePatch e) :=
  ((isClosed_closedHandle.isCompact.prod isCompact_singleton).image_of_continuousOn
    (hT.contMDiffOn.continuousOn.mono fun _ hp =>
      prod_closedHandle_subset_thickDomain ⟨hp.1, mem_univ _⟩)).isClosed

/-- The complement of the knot cut along the handle. -/
def handleCut (hT : IsThickSurface o K e) : CyclicCut {y // y ∉ K} where
  M := Subtype.val ⁻¹' (handlePatch e)ᶜ
  N := handleCollar K e (-1) 1
  P := handleCollar K e 0 1
  Q := handleCollar K e (-1) 0
  isOpen_M := (isClosed_handlePatch hT).isOpen_compl.preimage continuous_subtype_val
  isOpen_N := isOpen_handleCollar hT _ _
  isOpen_P := isOpen_handleCollar hT _ _
  isOpen_Q := isOpen_handleCollar hT _ _
  union_eq := eq_univ_iff_forall.2 fun y => by
    by_cases hy : (y : M) ∈ handlePatch e
    · obtain ⟨⟨w, s⟩, ⟨hw, hs⟩, he⟩ := hy
      obtain rfl : s = 0 := hs
      by_cases ho : w ∈ openHandle
      · exact Or.inr ⟨(w, 0), ⟨ho, by norm_num⟩, he⟩
      · obtain ⟨t, rfl⟩ := mem_range_boundary_iff.2 ⟨hw, ho⟩
        exact (y.2 (hT.image_boundary.subset ⟨_, ⟨t, rfl⟩, he⟩)).elim
    · exact Or.inl hy
  inter_eq := by
    ext y
    constructor
    · rintro ⟨hy, ⟨z, s⟩, ⟨hz, hs⟩, he⟩
      rcases lt_trichotomy s 0 with h | rfl | h
      · exact Or.inr ⟨(z, s), ⟨hz, hs.1, h⟩, he⟩
      · exact absurd ⟨(z, 0), ⟨openHandle_subset_closedHandle hz, rfl⟩, he⟩ hy
      · exact Or.inl ⟨(z, s), ⟨hz, h, hs.2⟩, he⟩
    · rintro (⟨⟨z, s⟩, ⟨hz, hs⟩, he⟩ | ⟨⟨z, s⟩, ⟨hz, hs⟩, he⟩)
      · exact ⟨fun hy => notMem_handlePatch hT ⟨z, hz⟩ hs.1.ne' (he ▸ hy),
          ⟨(z, s), ⟨hz, by linarith [hs.1], hs.2⟩, he⟩⟩
      · exact ⟨fun hy => notMem_handlePatch hT ⟨z, hz⟩ hs.2.ne (he ▸ hy),
          ⟨(z, s), ⟨hz, hs.1, by linarith [hs.2]⟩, he⟩⟩
  disjoint := disjoint_left.2 fun y ⟨p, hp, he⟩ ⟨q, hq, he'⟩ => by
    have := hT.injOn (mk_mem_thickDomain ⟨p.1, hp.1⟩ p.2) (mk_mem_thickDomain ⟨q.1, hq.1⟩ q.2)
      (he.trans he'.symm)
    rw [show p = q from this] at hp
    linarith [hp.2.1, hq.2.2]

variable [CompactSpace M]

omit [CompactSpace M] in
/-- The space without the closed handle is path connected. -/
theorem isPathConnected_compl_handlePatch (hT : IsThickSurface o K e) (hS : SplitsAlong U V e)
    (hsp : IsHeegaardSplitting g U V) : IsPathConnected (handlePatch e)ᶜ := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hout : ((1.5 : ℝ), (0 : ℝ)).1 ^ 2 + ((1.5 : ℝ), (0 : ℝ)).2 ^ 2 < 4 := by norm_num
  set w : Circle × Circle := (Circle.exp 1.5, Circle.exp 0)
  have hw : w ∉ closedHandle := not_not.2 ⟨_, hout, rfl⟩
  have hwd : (w, (0 : ℝ)) ∈ thickDomain := by
    rintro ⟨v, hv, he⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 he).1
    have hv1 : |v.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hv.out])
    rw [abs_le] at hv1
    rcases lt_trichotomy n 0 with h | rfl | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [pi_gt_three]
    · simp only [Int.cast_zero, zero_mul, add_zero] at hn
      linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [pi_gt_three]
  have hp : e (w, 0) ∉ handlePatch e := fun ⟨q, hq, he⟩ =>
    hw ((show q.1 = w from (Prod.ext_iff.1 (hT.injOn
      (prod_closedHandle_subset_thickDomain ⟨hq.1, mem_univ _⟩) hwd he)).1) ▸ hq.1)
  have hpU : e (w, 0) ∈ U := (hS.mem_left _ hwd).2 le_rfl
  have hpV : e (w, 0) ∈ V := (hS.mem_right _ hwd).2 le_rfl
  have hsub : handlePatch e ⊆ U ∩ V := by
    rintro _ ⟨q, hq, rfl⟩
    have hd := prod_closedHandle_subset_thickDomain (⟨hq.1, mem_univ _⟩ : q ∈ closedHandle ×ˢ univ)
    exact ⟨(hS.mem_left _ hd).2 (mem_singleton_iff.1 hq.2).le,
      (hS.mem_right _ hd).2 (mem_singleton_iff.1 hq.2).ge⟩
  have hside : ∀ A B : Set M, IsHandlebody g A → Subtype.val '' manifoldBoundary 3 A = A ∩ B →
      handlePatch e ⊆ A ∩ B → IsPreconnected (A \ handlePatch e) := by
    intro A B hh hb hp
    have hman := hh.isTopologicalManifoldWithBoundary
    have := hh.connectedSpace
    refine (hman.isPreconnected_manifoldInterior.image _
      continuous_subtype_val.continuousOn).subset_closure ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨y.2, fun h => ?_⟩
      obtain ⟨y', hy', he⟩ := hb.symm.subset (hp h)
      obtain rfl : y' = y := Subtype.ext he
      exact hy' hy
    · intro y hy
      exact image_closure_subset_closure_image continuous_subtype_val
        ⟨⟨y, hy.1⟩, hman.dense_manifoldInterior.closure_eq.symm ▸ mem_univ _, rfl⟩
  have hpre : IsPreconnected ((U \ handlePatch e) ∪ (V \ handlePatch e)) :=
    (hside U V hsp.isHandlebody_left hsp.inter_eq_boundary_left hsub).union (e (w, 0))
      ⟨hpU, hp⟩ ⟨hpV, hp⟩ (hside V U hsp.isHandlebody_right
        (hsp.inter_eq_boundary_right.trans (inter_comm U V)) (inter_comm U V ▸ hsub))
  rw [← union_sdiff_distrib, hsp.union_eq_univ, ← compl_eq_univ_sdiff] at hpre
  exact (isClosed_handlePatch hT).isOpen_compl.isConnected_iff_isPathConnected.1
    ⟨⟨_, hp⟩, hpre⟩

/-- The pencil of two maps that differ by minus one is the pencil of the first, up to a unit. -/
theorem associated_det_pencil (P : Matrix (Fin 2) (Fin 2) ℤ) :
    Associated (1 + ((T 1 : ℤ[T;T⁻¹]) - 1) • P.map C).det
      (Matrix.of fun i j => C ((-P) j i) - T (-1) * C ((1 - P) j i) :
        Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]).det := by
  refine ⟨(LaurentPolynomial.isUnit_T (-2)).unit, ?_⟩
  rw [IsUnit.unit_spec, det_fin_two, det_fin_two]
  have h1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← LaurentPolynomial.T_add]; rfl
  have h2 : (T (-2) : ℤ[T;T⁻¹]) = T (-1) * T (-1) := by rw [← LaurentPolynomial.T_add]; rfl
  simp only [h2, Matrix.of_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, zero_ne_one, one_ne_zero,
    ↓reduceIte, map_neg, map_sub, map_one, map_zero, zero_add, zero_sub]
  set u := (T (-1) : ℤ[T;T⁻¹])
  set v := (T 1 : ℤ[T;T⁻¹])
  linear_combination (C (P 0 0) * u + C (P 1 1) * u +
    (C (P 0 0) * C (P 1 1) - C (P 0 1) * C (P 1 0)) * (v * u + 1 - 2 * u)) * h1

/-- The determinant of the pencil of the block is the normalised Alexander polynomial of the
knot, up to a unit. -/
theorem associated_det_handleBlock (hT : IsThickSurface o K e) (hS : SplitsAlong U V e)
    {m : HeegaardMarking o g U V} (h : IsSplittingPair m.leftWord m.rightWord)
    (hA : IsAdapted m e) (hg : 0 < g) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsNormalizedAlexanderPolynomialIn M K Δ) :
    Associated (1 + ((T 1 : ℤ[T;T⁻¹]) - 1) •
      (handleBlock hg m.leftWord m.rightWord).map C).det Δ := by
  set B := handleBlock hg m.leftWord m.rightWord
  obtain ⟨⟨x, t', ht', hord⟩, hsym, -⟩ := hΔ
  set c := handleCut hT
  -- the pieces are connected
  have := pathConnectedSpace_openHandle
  have hcM : PathConnectedSpace c.M := by
    have : PathConnectedSpace ↥(handlePatch e)ᶜ := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_handlePatch hT hS m.splitting)
    let j : C(↥(handlePatch e)ᶜ, c.M) :=
      ⟨fun y => ⟨⟨y, fun hy => y.2 (subset_handlePatch hT hy)⟩, y.2⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    exact Function.Surjective.pathConnectedSpace (f := j)
      (fun y => ⟨⟨y.1.1, y.2⟩, rfl⟩) j.continuous
  have hcN : PathConnectedSpace c.N := pathConnectedSpace_handleCollar hT (by norm_num)
  have hcP : PathConnectedSpace c.P := pathConnectedSpace_handleCollar hT (by norm_num)
  have hcQ : PathConnectedSpace c.Q := pathConnectedSpace_handleCollar hT (by norm_num)
  have h0N : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hhP : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hhQ : (-(1 / 2) : ℝ) ∈ Ioo (-1 : ℝ) 0 := by norm_num
  -- the sides carry the classes of the collar
  have hinc : ∀ {a b r : ℝ} (hr : r ∈ Ioo a b) (hN : handleCollar K e a b ⊆ c.N)
      (hr' : r ∈ Ioo (-1 : ℝ) 1),
      reducedMap (ContinuousMap.inclusion hN) (0 + 1) ∘ reducedMap (handleCollarSlice hT hr) (0 + 1)
        = reducedMap (handleCollarSlice hT h0N) (0 + 1) := by
    intro a b r hr hN hr'
    rw [← (bijective_reducedMap_handleCollarSlice hT (0 + 1) h0N).2 hr']
    funext u
    exact (reducedMap_comp _ _ _).symm
  have hbij : ∀ {a b r : ℝ} (hr : r ∈ Ioo a b) (hN : handleCollar K e a b ⊆ c.N)
      (hr' : r ∈ Ioo (-1 : ℝ) 1),
      Function.Bijective (reducedMap (ContinuousMap.inclusion hN) (0 + 1)) := fun hr hN hr' =>
    (Function.Bijective.of_comp_iff _
      (bijective_reducedMap_handleCollarSlice hT (0 + 1) hr).1).1
        (hinc hr hN hr' ▸ (bijective_reducedMap_handleCollarSlice hT (0 + 1) h0N).1)
  have hP := hbij hhP c.P_subset_N ⟨by norm_num, by norm_num⟩
  have hQ := hbij hhQ c.Q_subset_N ⟨by norm_num, by norm_num⟩
  -- degrees on the piece away from the handle
  choose F hF using exists_cutMap hT hS h hA hg
  let jS : C(c.M, ↥(handlePatch e)ᶜ) :=
    ⟨fun y => ⟨y.1.1, y.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨y⟩ : Nonempty c.M := hcM.nonempty
  let φ : Fin 2 → (AbelianizedFundamentalGroup c.M y →+ ℤ) := fun k =>
    MonoidHom.toAdditiveLeft (Abelianization.lift (windingHom ((F k).comp jS) y))
  let eH := AddEquiv.ofBijective _ (bijective_toReducedHomology y)
  let Φ : ReducedHomology c.M (0 + 1) →+ (Fin 2 → ℤ) :=
    (AddMonoidHom.pi φ).comp eH.symm.toAddMonoidHom
  let cls : Fin 2 → ReducedHomology openHandle (0 + 1) := fun i => toReducedHomology handleBase
    (abelianizedClass (FundamentalGroup.fromPath (mk (handleLoop i))))
  have hΦ : ∀ (j : C(openHandle, c.M)) i k,
      Φ (reducedMap j (0 + 1) (cls i)) k = (windingHom ((F k).comp (jS.comp j)) handleBase
        (FundamentalGroup.fromPath (mk (handleLoop i)))).toAdd := by
    intro j i k
    set l : Path (j handleBase) (j handleBase) := (handleLoop i).map j.continuous
    let p : Path (j handleBase) y := PathConnectedSpace.somePath _ _
    have : reducedMap j (0 + 1) (cls i) =
        toReducedHomology y (AbelianizedFundamentalGroup.conj p
          (abelianizedClass (FundamentalGroup.fromPath (mk l)))) := by
      rw [toReducedHomology_conj, reducedMap_toReducedHomology]
      rfl
    rw [this]
    show φ k (eH.symm (eH _)) = _
    rw [eH.symm_apply_apply, AbelianizedFundamentalGroup.conj_homologyClass]
    show (windingHom ((F k).comp jS) y _).toAdd = _
    obtain ⟨n, L, hL, hd⟩ := exists_lift_loop ((F k).comp jS) l
    rw [show FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.fromPath (mk l)) =
          FundamentalGroup.fromPath (mk ((p.symm.trans l).trans p.symm.symm)) by
        rw [Path.symm_symm]
        show (mk p).symm.trans ((mk l).trans (mk p)) = mk ((p.symm.trans l).trans p)
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc],
      windingHom_conj _ p.symm l L hL hd,
      windingHom_of_lift _ (handleLoop i) L hL hd]
  -- the two sides in these degrees
  let v : Fin 2 → ReducedHomology c.N (0 + 1) := fun i =>
    reducedMap (handleCollarSlice hT h0N) (0 + 1) (cls i)
  let sP : C(openHandle, c.M) :=
    (ContinuousMap.inclusion c.P_subset_M).comp (handleCollarSlice hT hhP)
  let sQ : C(openHandle, c.M) :=
    (ContinuousMap.inclusion c.Q_subset_M).comp (handleCollarSlice hT hhQ)
  have hA' : ∀ i k, Φ (c.sideP hP (v i)) k = (-B) k i := fun i k => by
    have e1 : c.sideP hP (v i) = reducedMap sP (0 + 1) (cls i) := by
      show reducedMap _ _ ((AddEquiv.ofBijective _ hP).symm _) =
        reducedMap ((ContinuousMap.inclusion c.P_subset_M).comp (handleCollarSlice hT hhP)) _ _
      refine Eq.trans ?_ (reducedMap_comp _ _ _).symm
      refine congrArg (reducedMap _ (0 + 1)) ((AddEquiv.symm_apply_eq _).2 ?_)
      exact (congrFun (hinc hhP c.P_subset_N ⟨by norm_num, by norm_num⟩) _).symm
    rw [e1, hΦ, hF k (1 / 2) (jS.comp sP) (by norm_num) (fun z => rfl) i, if_pos (by norm_num)]
    rfl
  have hB' : ∀ i k, Φ (c.sideQ hQ (v i)) k = (1 - B) k i := fun i k => by
    have e1 : c.sideQ hQ (v i) = reducedMap sQ (0 + 1) (cls i) := by
      show reducedMap _ _ ((AddEquiv.ofBijective _ hQ).symm _) =
        reducedMap ((ContinuousMap.inclusion c.Q_subset_M).comp (handleCollarSlice hT hhQ)) _ _
      refine Eq.trans ?_ (reducedMap_comp _ _ _).symm
      refine congrArg (reducedMap _ (0 + 1)) ((AddEquiv.symm_apply_eq _).2 ?_)
      exact (congrFun (hinc hhQ c.Q_subset_N ⟨by norm_num, by norm_num⟩) _).symm
    rw [e1, hΦ, hF k (-(1 / 2)) (jS.comp sQ) (by norm_num) (fun z => rfl) i, if_neg (by norm_num)]
    rfl
  -- the two circles generate the classes of the collar
  let V₀ : (Fin 2 → ℤ) →+ ReducedHomology c.N (0 + 1) :=
    ((Fintype.linearCombination ℤ v).toAddMonoidHom)
  have hV₀ : ∀ i, V₀ (Pi.single i 1) = v i := fun i => by
    show Fintype.linearCombination ℤ v (Pi.single i 1) = v i
    rw [Fintype.linearCombination_apply_single, one_smul]
  have hV₀surj : Function.Surjective V₀ := by
    intro u
    obtain ⟨u, rfl⟩ := (bijective_reducedMap_handleCollarSlice hT (0 + 1) h0N).1.2 u
    obtain ⟨a, rfl⟩ := (bijective_toReducedHomology handleBase).2 u
    obtain ⟨γ, hγ⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul a)
    obtain rfl : abelianizedClass γ = a := congrArg Additive.ofMul hγ
    clear hγ
    show reducedMap _ _ _ ∈ V₀.range
    have hγ : γ ∈ Subgroup.closure
        (range fun j => FundamentalGroup.fromPath (mk (handleLoop j))) :=
      closure_handleLoop_eq_top ▸ Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem _ hγ => obtain ⟨i, rfl⟩ := hγ; exact ⟨_, hV₀ i⟩
    | one =>
      rw [show abelianizedClass (1 : FundamentalGroup openHandle handleBase) = 0 from
        congrArg Additive.ofMul (map_one _), map_zero, map_zero]
      exact zero_mem _
    | mul p q _ _ hp hq =>
      rw [show abelianizedClass (p * q) = abelianizedClass p + abelianizedClass q from
        congrArg Additive.ofMul (map_mul _ p q), map_add, map_add]
      exact add_mem hp hq
    | inv p _ hp =>
      rw [show abelianizedClass p⁻¹ = -abelianizedClass p from
        congrArg Additive.ofMul (map_inv _ p), map_neg, map_neg]
      exact neg_mem hp
  -- the complement of the knot has cyclic first homology
  have : PathConnectedSpace {y // y ∉ K} := by
    rw [pathConnectedSpace_iff_univ, ← c.union_eq]
    refine (isPathConnected_iff_pathConnectedSpace.2 hcM).union
      (isPathConnected_iff_pathConnectedSpace.2 hcN) ?_
    obtain ⟨p⟩ := hcP.nonempty
    exact ⟨p, c.P_subset_M p.2, c.P_subset_N p.2⟩
  have hX : ∃ u : ReducedHomology {y // y ∉ K} (0 + 1), ∀ w, ∃ n : ℤ, n • u = w := by
    refine ⟨toReducedHomology x (abelianizedClass t'), fun w => ?_⟩
    obtain ⟨a, rfl⟩ := (bijective_toReducedHomology x).2 w
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
      (ht' ▸ Subgroup.mem_top (Additive.toMul a) : Additive.toMul a ∈ _)
    exact ⟨n, by rw [← map_zsmul]; exact congrArg _ (congrArg Additive.ofMul hn)⟩
  have hsurj := (c.sideP_sub_sideQ_surjective hP hQ (Set.nonempty_coe_sort.1 hcP.nonempty)
    (Set.nonempty_coe_sort.1 hcQ.nonempty) hX).comp hV₀surj
  have hneg : ∀ n : Fin 2 → ℤ, Φ ((c.sideP hP - c.sideQ hQ) (V₀ n)) = -n := by
    refine DFunLike.congr_fun (f := Φ.comp ((c.sideP hP - c.sideQ hQ).comp V₀))
      (g := -AddMonoidHom.id (Fin 2 → ℤ)) (AddMonoidHom.functions_ext' _ _ _ fun i =>
        AddMonoidHom.ext_int (funext fun k => ?_))
    show Φ ((c.sideP hP - c.sideQ hQ) (V₀ (Pi.single i 1))) k = (-Pi.single i (1 : ℤ) : Fin 2 → ℤ) k
    rw [hV₀, AddMonoidHom.sub_apply, map_sub, Pi.sub_apply, hA', hB']
    fin_cases i <;> fin_cases k <;> simp <;> ring
  have hV₀inj : Function.Injective V₀ := fun a b he => neg_injective (by rw [← hneg, ← hneg, he])
  have hΦbij : Function.Bijective Φ := by
    refine ⟨fun a b he => ?_, fun n => ⟨_, (hneg (-n)).trans (neg_neg n)⟩⟩
    obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨b, rfl⟩ := hsurj b
    rw [Function.comp_apply, Function.comp_apply, hneg, hneg, neg_inj] at he
    rw [he]
  let eN := AddEquiv.ofBijective V₀ ⟨hV₀inj, hV₀surj⟩
  let eM := (AddEquiv.ofBijective Φ hΦbij).symm
  obtain ⟨t, ht, hfit⟩ := c.exists_fittingIdeal_alexanderModule_eq hP hQ x ⟨t', ht'⟩ eN eM
  set d := (Matrix.of fun i j => C ((-B) j i) - T (-1) * C ((1 - B) j i) :
    Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]).det with hd
  have hfit' : fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t) = Ideal.span {d} := by
    rw [hfit, hd]
    congr 4
    funext i j
    show C (Φ (c.sideP hP (V₀ (Pi.single i 1))) j) -
      T (-1) * C (Φ (c.sideQ hQ (V₀ (Pi.single i 1))) j) = _
    rw [hV₀, hA', hB']
  -- both generators have degree plus or minus one
  have hp := c.isInfiniteCyclicCover (Set.nonempty_coe_sort.1 hcP.nonempty)
    (Set.nonempty_coe_sort.1 hcQ.nonempty)
  obtain ⟨ψ, -, -, hψ⟩ := hp.exists_degree (c.point x 0)
  let δ : FundamentalGroup {y // y ∉ K} x →* Multiplicative ℤ :=
    MonoidHom.mk' (fun γ => (ψ γ).unop) fun γ γ' =>
      (congrArg MulOpposite.unop (map_mul ψ γ γ')).trans (mul_comm _ _)
  set t₀ : FundamentalGroup {y // y ∉ K} x := hp.deckLoop (c.point x 0)
  have ht₀ : δ t₀ = Multiplicative.ofAdd 1 := congrArg MulOpposite.unop hψ
  have hcl : Abelianization.of t' = Abelianization.of t ∨
      Abelianization.of t' = Abelianization.of t⁻¹ := by
    rcases AlexanderModule.abelianization_of_eq_or_eq_inv ht₀ ht with h1 | h1 <;>
      rcases AlexanderModule.abelianization_of_eq_or_eq_inv ht₀ ht' with h2 | h2 <;>
        simp only [map_inv, h1, h2, inv_inv, true_or, or_true]
  have hiso : ∀ {s : FundamentalGroup {y // y ∉ K} x}, Abelianization.of t' = Abelianization.of s →
      fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t') = fittingIdeal ℤ[T;T⁻¹] (AlexanderModule s) :=
    fun h' => le_antisymm
      (fittingIdeal_le_of_surjective _ (AlexanderModule.equivOfClassEq h').surjective)
      (fittingIdeal_le_of_surjective _ (AlexanderModule.equivOfClassEq h').symm.surjective)
  have key : ∀ {d' : ℤ[T;T⁻¹]},
      fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t') = Ideal.span {d'} → Associated d' Δ := by
    intro d' hd'
    refine Ideal.span_singleton_eq_span_singleton.1 (le_antisymm ?_ (hord.2 d' hd'.le))
    exact hd' ▸ hord.1
  refine (associated_det_pencil B).trans ?_
  rcases hcl with h' | h'
  · exact key ((hiso h').trans hfit')
  · have h'' := (key ((hiso h').trans (AlexanderModule.fittingIdeal_inv_eq_span hfit'))).map
      (invert (R := ℤ)).toRingHom.toMonoidHom
    have hinv : invert (invert d) = d := by
      conv_lhs => arg 1; rw [← LaurentPolynomial.invert_symm]
      exact invert.apply_symm_apply d
    change Associated (invert (invert d)) (invert Δ) at h''
    rwa [hinv, hsym] at h''

end Canon.CassonHeegaard

end
