/-
The lattice of maps to the circle in the first cohomology of a closed manifold.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold.CircleLattice.Cocycle
import Canon.Lemmas.Manifold.CircleLattice.Cover
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# The lattice of maps to the circle

On a closed manifold every closed one-form is a real combination of finitely many angular forms
of maps to the circle plus the differential of a function.  In a finite dimensional space `W`
representing the classes of closed one-forms, as the harmonic forms do, the angular forms give a
discrete subgroup which spans: the group of components of the gauge group `Map(M, S¹)`.

## Main results

* `CircleLattice.exists_angularForm_span`: angular forms span the closed forms modulo exact ones.
* `CircleLattice.eventually_eq_zero_of_angularForm`: only zero is an angular form near zero.
* `CircleLattice.exists_bound_sub_angularForm`: every class is within a bound of an angular form.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace CircleLattice

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [CompactSpace M] in
/-- The differential of a combination of functions plus a function. -/
theorem mvfderiv_sum_mul_add {α : Type*} [Fintype α] (s : α → ℝ) {f : α → M → ℝ} {g : M → ℝ}
    {x : M} (hf : ∀ a, MDifferentiableAt I 𝓘(ℝ) (f a) x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => ∑ a, s a * f a y + g y) x v =
      ∑ a, s a * mvfderiv I (f a) x v + mvfderiv I g x v := by
  classical
  have key : ∀ t : Finset α, MDifferentiableAt I 𝓘(ℝ) (fun y => ∑ a ∈ t, s a * f a y) x ∧
      mvfderiv I (fun y => ∑ a ∈ t, s a * f a y) x v = ∑ a ∈ t, s a * mvfderiv I (f a) x v := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [mvfderiv_const, mdifferentiableAt_const]
    | @insert a t ha ih =>
      have h1 : MDifferentiableAt I 𝓘(ℝ) (fun y => s a * f a y) x :=
        mdifferentiableAt_const.mul (hf a)
      simp only [Finset.sum_insert ha]
      refine ⟨h1.add ih.1, ?_⟩
      rw [mvfderiv_fun_add h1 ih.1, add_apply, ih.2,
        mvfderiv_fun_mul mdifferentiableAt_const (hf a), mvfderiv_const]
      simp
  rw [mvfderiv_fun_add (key Finset.univ).1 hg, add_apply, (key Finset.univ).2]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [CompactSpace M] in
/-- Functions equal near a point have the same differential there. -/
theorem mvfderiv_congr {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv I f x = mvfderiv I g x :=
  ContinuousLinearMap.ext fun v =>
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) h.mfderiv_eq

omit [BoundarylessManifold I M] in
/-- An integral cocycle of a finite cover is given by differences of smooth functions, the
partial sums of its values weighted by a partition of unity. -/
theorem exists_cochain {n : ℕ} {U : Fin n → Set M} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ G : (Fin n × Fin n → ℝ) →ₗ[ℝ] Fin n → M → ℝ,
      (∀ c i, ContMDiff I 𝓘(ℝ) ∞ (G c i)) ∧
      ∀ c, (∀ i j k, (U i ∩ U j ∩ U k).Nonempty → c (i, j) + c (j, k) = c (i, k)) →
        ∀ i j, ∀ x ∈ U i ∩ U j, G c i x - G c j x = c (i, j) := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU
    fun x _ => mem_iUnion.2 (hcov x)
  refine ⟨{ toFun := fun c i x => ∑ k, ρ k x * c (i, k)
            map_add' := fun c d => by
              funext i x
              simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun r c => by
              funext i x
              simp [Finset.mul_sum, mul_left_comm] }, fun c i => ?_, fun c hc i j x hx => ?_⟩
  · exact (ContMDiff.sum fun k (_ : k ∈ Finset.univ) =>
      (contDiff_id.mul (contDiff_const (c := c (i, k)))).comp_contMDiff (ρ k).contMDiff :
        ContMDiff I 𝓘(ℝ) ∞ fun x => ∑ k, ρ k x * c (i, k))
  · have h1 : ∑ k, ρ k x = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (mem_univ x)
    show ∑ k, ρ k x * c (i, k) - ∑ k, ρ k x * c (j, k) = c (i, j)
    rw [← Finset.sum_sub_distrib]
    calc ∑ k, (ρ k x * c (i, k) - ρ k x * c (j, k)) = ∑ k, ρ k x * c (i, j) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : ρ k x = 0
          · simp [hk]
          · rw [← hc i j k ⟨x, hx, hρ k (subset_tsupport _ hk)⟩]
            ring
      _ = c (i, j) := by rw [← Finset.sum_mul, h1, one_mul]

/-- **Angular forms span the closed one-forms modulo exact ones.** -/
theorem exists_angularForm_span :
    ∃ (n : ℕ) (F : Fin n → M → ℂ), (∀ m, ContMDiff I 𝓘(ℝ, ℂ) ∞ (F m)) ∧
      (∀ m x, ‖F m x‖ = 1) ∧
      ∀ θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm I θ →
        Manifold.extDeriv I θ = 0 →
          ∃ (r : Fin n → ℝ) (h : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ h ∧ ∀ x v, θ x ![v] =
            ∑ m, r m * Manifold.angularForm I (F m) x ![v] + mvfderiv I h x v := by
  classical
  obtain ⟨N, U, V, hU, hV, hUc, hcov, hUV, hstar, hprim⟩ := exists_primitiveCover (I := I) (M := M)
  obtain ⟨G, hG, hGd⟩ := exists_cochain (I := I) hU hcov
  -- the integral cocycles
  let Z : Set (Fin N × Fin N → ℝ) := {c | (∃ q : Fin N × Fin N → ℤ, c = fun k => (q k : ℝ)) ∧
    ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → c (i, j) + c (j, k) = c (i, k)}
  obtain ⟨t, htZ, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Z).1
    (IsNoetherian.noetherian (Submodule.span ℝ Z))
  let e := t.equivFin
  have hmem : ∀ m, (e.symm m).1 ∈ Z := fun m => htZ (e.symm m).2
  have hint : ∀ m i j, ∀ x ∈ U i ∩ U j,
      ∃ k : ℤ, G (e.symm m).1 i x - G (e.symm m).1 j x = k := fun m i j x hx => by
    obtain ⟨q, hq⟩ := (hmem m).1
    exact ⟨q (i, j), by rw [hGd _ (hmem m).2 i j x hx, hq]⟩
  choose F hF hF1 hFd using fun m => exists_circleMap U hU hcov (G (e.symm m).1)
    (fun i x _ => (hG _ i) x) (hint m)
  refine ⟨t.card, F, hF, hF1, fun θ hθ hd => ?_⟩
  choose f hf hfd using fun i => hprim i θ hθ hd
  have hfU : ∀ i, ∀ x ∈ U i, MDifferentiableAt I 𝓘(ℝ) (f i) x := fun i x hx =>
    (hf i x (hUV i hx)).mdifferentiableAt (by simp)
  -- the cocycle of the primitives
  have hex : ∀ i j, ∃ c, ∀ x ∈ U i ∩ U j, f i x - f j x = c := fun i j => by
    by_cases hne : (U i ∩ U j).Nonempty
    · obtain ⟨c, hc⟩ := exists_eq_const_of_mvfderiv_eq (hU j) (hUc j)
        (fun x hx => (hf i x (hstar i j hne hx)).mdifferentiableAt (by simp)) (hfU j)
        (fun x hx => ContinuousLinearMap.ext fun v =>
          ((hfd i x (hstar i j hne hx) v).trans (hfd j x (hUV j hx) v).symm : _))
      exact ⟨c, fun x hx => hc x hx.2⟩
    · exact ⟨0, fun x hx => (hne ⟨x, hx⟩).elim⟩
  choose c hc using hex
  have hcoc : ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → c i j + c j k = c i k :=
    fun i j k ⟨x, ⟨hi, hj⟩, hk⟩ => by
      rw [← hc i j x ⟨hi, hj⟩, ← hc j k x ⟨hj, hk⟩, ← hc i k x ⟨hi, hk⟩]
      ring
  obtain ⟨m, r, q, hq, hrel⟩ := exists_int_solutions (fun k : Fin N × Fin N => c k.1 k.2)
  have hqZ : ∀ l, (fun k => (q l k : ℝ)) ∈ Z := fun l => ⟨⟨q l, rfl⟩, fun i j k hne => by
    let a : Fin N × Fin N → ℤ := fun p =>
      (if p = (i, j) then 1 else 0) + (if p = (j, k) then 1 else 0) - (if p = (i, k) then 1 else 0)
    have ha := hrel a ?_ l
    · simp only [a, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at ha
      have : q l (i, j) + q l (j, k) = q l (i, k) := by linarith
      show (q l (i, j) : ℝ) + q l (j, k) = q l (i, k)
      exact_mod_cast this
    · simp only [a, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul,
        sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linarith [hcoc i j k hne]⟩
  have hspan : (fun k : Fin N × Fin N => c k.1 k.2) ∈
      Submodule.span ℝ (range fun a => (e.symm a).1) := by
    have hrange : range (fun a => (e.symm a).1) = (t : Set (Fin N × Fin N → ℝ)) := by
      rw [← Function.comp_def, range_comp, e.symm.surjective.range_eq, image_univ,
        Subtype.range_coe]
    rw [hrange, ← ht, show (fun k : Fin N × Fin N => c k.1 k.2) =
      ∑ l, r l • fun k => (q l k : ℝ) from funext fun k => by simp [hq k]]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (hqZ l))
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
  -- the function that remains
  let h : Fin N → M → ℝ := fun i x => ∑ a, -s a * G (e.symm a).1 i x + f i x
  have hh : ∀ i, ∀ x ∈ U i, ContMDiffAt I 𝓘(ℝ) ∞ (h i) x := fun i x hx =>
    ContMDiffAt.add (ContMDiffAt.sum fun a _ =>
      (contDiff_const.mul contDiff_id).comp_contMDiffAt (hG _ i x)) (hf i x (hUV i hx))
  have hagree : ∀ i j, ∀ x ∈ U i ∩ U j, h i x = h j x := fun i j x hx => by
    have h2 := congrFun hs (i, j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    have h3 : ∑ a, s a * G (e.symm a).1 i x - ∑ a, s a * G (e.symm a).1 j x = c i j := by
      rw [← h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← mul_sub, hGd _ (hmem a).2 i j x hx]
    simp only [h, neg_mul, Finset.sum_neg_distrib]
    linarith [hc i j x hx]
  choose idx hidx using hcov
  have hev : ∀ i, ∀ x ∈ U i, (fun y => h (idx y) y) =ᶠ[𝓝 x] h i := fun i x hx =>
    eventually_of_mem ((hU i).mem_nhds hx) fun y hy => hagree _ _ y ⟨hidx y, hy⟩
  refine ⟨s, fun x => h (idx x) x, fun x =>
    (hh _ x (hidx x)).congr_of_eventuallyEq (hev _ x (hidx x)), fun x v => ?_⟩
  have hd2 := mvfderiv_sum_mul_add (fun a => -s a) (f := fun a => G (e.symm a).1 (idx x))
    (fun a => (hG _ _).mdifferentiableAt (by simp)) (hfU _ x (hidx x)) v
  rw [mvfderiv_congr (hev _ x (hidx x)), hd2, hfd (idx x) x (hUV _ (hidx x)) v]
  simp only [fun a => hFd a (idx x) x (hidx x) v, neg_mul, Finset.sum_neg_distrib]
  ring

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (Φ : W →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ))
  (hs : ∀ w, Manifold.IsSmoothForm I (Φ w)) (hd : ∀ w, Manifold.extDeriv I (Φ w) = 0)
  (hinj : ∀ (w : W) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
    (∀ x v, Φ w x ![v] = mvfderiv I f x v) → w = 0)

include hs hd hinj in
/-- **The angular forms are discrete in a space of representatives of the classes.** -/
theorem eventually_eq_zero_of_angularForm :
    ∀ᶠ w in 𝓝 (0 : W), ∀ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F → (∀ x, ‖F x‖ = 1) →
      Φ w = Manifold.angularForm I F → w = 0 := by
  classical
  obtain ⟨N, U, V, hU, hV, hUc, hcov, hUV, hstar, hprim⟩ := exists_primitiveCover (I := I) (M := M)
  let b := Module.finBasis ℝ W
  choose p hp hpd using fun i a => hprim i (Φ (b a)) (hs _) (hd _)
  -- primitives that depend linearly on the vector
  let P : W → Fin N → M → ℝ := fun w i x => ∑ a, b.repr w a * p i a x
  have hP : ∀ w i, ∀ x ∈ V i, ContMDiffAt I 𝓘(ℝ) ∞ (P w i) x := fun w i x hx =>
    ContMDiffAt.sum fun a _ => (contDiff_const.mul contDiff_id).comp_contMDiffAt (hp i a x hx)
  have hPd : ∀ w i, ∀ x ∈ V i, ∀ v, mvfderiv I (P w i) x v = Φ w x ![v] := by
    intro w i x hx v
    have h0 : P w i = fun y => ∑ a, b.repr w a * p i a y + 0 := by
      funext y
      simp [P]
    rw [h0, mvfderiv_sum_mul_add _ (fun a => (hp i a x hx).mdifferentiableAt (by simp))
      mdifferentiableAt_const, mvfderiv_const, zero_apply, add_zero]
    conv_rhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    rw [ContinuousAlternatingMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => congrArg (_ * ·) (hpd i a x hx v)
  have hex : ∀ i j, ∃ C : W →ₗ[ℝ] ℝ, ∀ w, ∀ x ∈ U i ∩ U j, P w i x - P w j x = C w := fun i j => by
    by_cases hne : (U i ∩ U j).Nonempty
    · have ⟨y, hy⟩ := id hne
      refine ⟨∑ a, (p i a y - p j a y) • b.coord a, fun w x hx => ?_⟩
      obtain ⟨c, hc⟩ := exists_eq_const_of_mvfderiv_eq (hU j) (hUc j)
        (fun z hz => (hP w i z (hstar i j hne hz)).mdifferentiableAt (by simp))
        (fun z hz => (hP w j z (hUV j hz)).mdifferentiableAt (by simp))
        (fun z hz => ContinuousLinearMap.ext fun v =>
          ((hPd w i z (hstar i j hne hz) v).trans (hPd w j z (hUV j hz) v).symm : _))
      rw [(hc x hx.2).trans (hc y hy.2).symm]
      simp only [P, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
        Module.Basis.coord_apply, smul_eq_mul, sub_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    · exact ⟨0, fun w x hx => (hne ⟨x, hx⟩).elim⟩
  choose C hC using hex
  obtain ⟨ε, hε, hεc⟩ := exists_pos_forall_coboundary (fun i j => (U i ∩ U j).Nonempty)
  have hsmall : ∀ᶠ w in 𝓝 (0 : W), ∀ i j, |C i j w| < ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have h := ((C i j).continuous_of_finiteDimensional.abs).tendsto 0
    rw [map_zero, abs_zero] at h
    exact h.eventually (gt_mem_nhds hε)
  filter_upwards [hsmall] with w hw F hF hF1 hwF
  -- the map is a turn of the primitives, up to constants
  have hturn : ∀ i, ∃ a : ℝ, ∀ x ∈ U i, F x = turn (P w i x + a) := fun i => by
    rcases (U i).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · exact ⟨0, by simp [he]⟩
    have : PreconnectedSpace (U i) := Subtype.preconnectedSpace (hUc i)
    have key : IsLocallyConstant fun x : U i => F x * turn (-P w i x) := by
      refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => ?_
      obtain ⟨g, O, hO, hzO, hg, hgF, hgd⟩ := exists_angle hF hF1 (z : M)
      have : LocallyConnectedSpace M := locallyConnectedSpace_of_boundaryless (I := I)
      have hz : (z : M) ∈ O ∩ U i := ⟨hzO, z.2⟩
      have hsub := connectedComponentIn_subset (O ∩ U i) (z : M)
      obtain ⟨c, hc⟩ := exists_eq_const_of_mvfderiv_eq (hO.inter (hU i)).connectedComponentIn
        isPreconnected_connectedComponentIn
        (fun q hq => (hg q (hsub hq).1).mdifferentiableAt (by simp))
        (fun q hq => (hP w i q (hUV i (hsub hq).2)).mdifferentiableAt (by simp))
        (fun q hq => ContinuousLinearMap.ext fun v => by
          refine Eq.trans ?_ (hPd w i q (hUV i (hsub hq).2) v).symm
          rw [hwF]
          exact (hgd q (hsub hq).1 v).symm)
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((hO.inter (hU i)).connectedComponentIn.mem_nhds (mem_connectedComponentIn hz))] with q hq
      rw [hgF, hgF, ← turn_add, ← turn_add, ← sub_eq_add_neg, ← sub_eq_add_neg, hc _ hq,
        hc _ (mem_connectedComponentIn hz)]
    obtain ⟨a, ha⟩ := exists_eq_turn (z := F y * turn (-P w i y)) (by simp [hF1, norm_turn])
    refine ⟨a, fun x hx => ?_⟩
    rw [turn_add, ← ha, ← key.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩, mul_left_comm,
      ← turn_add, add_neg_cancel, show turn 0 = 1 by simp [turn], mul_one]
  choose a ha using hturn
  obtain ⟨β, hβ⟩ := hεc (fun k => C k.1 k.2 w) hw ⟨a, fun i j ⟨x, hx⟩ => by
    obtain ⟨k, hk⟩ := turn_eq_turn_iff.1 ((ha i x hx.1).symm.trans (ha j x hx.2))
    exact ⟨k, by linarith [hC i j w x hx]⟩⟩
  -- so the form is exact
  choose idx hidx using hcov
  have hev : ∀ i, ∀ x ∈ U i,
      (fun y => P w (idx y) y - β (idx y)) =ᶠ[𝓝 x] fun y => P w i y - β i :=
    fun i x hx => eventually_of_mem ((hU i).mem_nhds hx) fun y hy => by
      linarith [hC (idx y) i w y ⟨hidx y, hy⟩, hβ (idx y) i ⟨y, hidx y, hy⟩]
  refine hinj w (fun y => P w (idx y) y - β (idx y)) (fun x => ?_) fun x v => ?_
  · exact ((hP w _ x (hUV _ (hidx x))).sub contMDiffAt_const).congr_of_eventuallyEq
      (hev _ x (hidx x))
  · rw [← hPd w (idx x) x (hUV _ (hidx x)) v, mvfderiv_congr (hev _ x (hidx x)),
      mvfderiv_fun_sub ((hP w _ x (hUV _ (hidx x))).mdifferentiableAt (by simp))
        mdifferentiableAt_const, mvfderiv_const, sub_zero]

omit [FiniteDimensional ℝ W] in
include hinj in
/-- **The angular forms are cocompact in a space of representatives of the classes.**  If every
closed one-form is some `Φ w` plus an exact form, every vector is within one bound of a vector
whose form is an angular form. -/
theorem exists_bound_sub_angularForm
    (hsurj : ∀ θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm I θ →
      Manifold.extDeriv I θ = 0 → ∃ (w : W) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f ∧
        ∀ x v, θ x ![v] = Φ w x ![v] + mvfderiv I f x v)
    (hs : ∀ w, Manifold.IsSmoothForm I (Φ w)) (hd : ∀ w, Manifold.extDeriv I (Φ w) = 0) :
    ∃ R : ℝ, ∀ w, ∃ (l : W) (F : M → ℂ), ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ (∀ x, ‖F x‖ = 1) ∧
      Φ l = Manifold.angularForm I F ∧ ‖w - l‖ ≤ R := by
  classical
  obtain ⟨n, F, hF, hF1, hspan⟩ := exists_angularForm_span (I := I) (M := M)
  choose u f hf huf using fun m => hsurj _ (smooth_closed_angularForm (hF m) (hF1 m)).1
    (smooth_closed_angularForm (hF m) (hF1 m)).2
  -- vectors whose forms are angular forms are a subgroup
  let S : AddSubgroup W :=
    { carrier := {l | ∃ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ (∀ x, ‖F x‖ = 1) ∧
        Φ l = Manifold.angularForm I F}
      add_mem' := fun {l l'} ⟨A, hA, hA1, hl⟩ ⟨B, hB, hB1, hl'⟩ =>
        ⟨fun x => A x * B x, (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hA.prodMk_space hB),
          fun x => by simp [hA1, hB1], by
            rw [map_add, hl, hl']
            funext x
            exact (Manifold.angularForm_mul I (hA.mdifferentiableAt (by simp))
              (hB.mdifferentiableAt (by simp)) (hA1 x) (hB1 x)).symm⟩
      zero_mem' := ⟨fun _ => 1, contMDiff_const, fun _ => norm_one,
        by rw [map_zero, angularForm_const]⟩
      neg_mem' := fun {l} ⟨A, hA, hA1, hl⟩ =>
        ⟨fun x => starRingEnd ℂ (A x), Complex.conjCLE.contDiff.comp_contMDiff hA,
          fun x => by simp [hA1], by rw [map_neg, hl, angularForm_conj hA hA1]⟩ }
  have hS : ∀ m, u m ∈ S := fun m => by
    obtain ⟨G, hG, hG1, hGd⟩ := exists_circleMap_add (hF m) (hF1 m) (hf m).neg
    refine ⟨G, hG, hG1, funext fun x => ContinuousAlternatingMap.ext_fin_one fun v => ?_⟩
    rw [hGd x v, huf m x v, mvfderiv_fun_neg, neg_apply, add_neg_cancel_right]
  refine ⟨∑ m, ‖u m‖, fun w => ?_⟩
  obtain ⟨r, h, hh, hr⟩ := hspan (Φ w) (hs w) (hd w)
  have hw : w = ∑ m, r m • u m := by
    refine sub_eq_zero.1 (hinj _ (fun x => ∑ m, r m * f m x + h x) ?_ fun x v => ?_)
    · exact ContMDiff.add (ContMDiff.sum fun m _ =>
        (contDiff_const.mul contDiff_id).comp_contMDiff (hf m)) hh
    · rw [mvfderiv_sum_mul_add r (fun m => (hf m).mdifferentiableAt (by simp))
        (hh.mdifferentiableAt (by simp))]
      simp only [map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
      rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply, hr x v]
      simp only [huf, ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      ring
  -- round the coefficients
  obtain ⟨F', hF', hF'1, hl⟩ : (∑ m, ⌊r m⌋ • u m) ∈ S :=
    sum_mem fun m _ => zsmul_mem (hS m) _
  refine ⟨_, F', hF', hF'1, hl, ?_⟩
  rw [hw, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs, Int.self_sub_floor,
    Int.abs_fract]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

end CircleLattice
