/-
The difference of the Pontryagin numbers across a framed surgery as a sum over boxes.
-/
import Canon.Lemmas.Manifold.Pontryagin.CoframeOn
import Canon.Lemmas.Manifold.Pontryagin.DataLocality
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberUnique
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.HandleBox

/-!
# Pontryagin numbers across a framed surgery

Interiors of two bounding manifolds and the handles of a surgery glue to a closed four-manifold.
Its tangent data may be split by the neck coframes of the framings of the two three-manifolds off
finitely many boxes over the set where the framings differ.  So the signature theorem gives the
difference of the Pontryagin numbers as the sum of the integrals over the boxes, once the
signature of the closed manifold is the difference of those of the bounding manifolds.

## Main definitions

* `BordismPresentation.Signature.HandleCobordism.outside g S`: the part off the boxes.
* `BordismPresentation.Signature.HandleCobordism.StepData g T T' S`: the manifold and the data.
* `BordismPresentation.Signature.HandleCobordism.HasSignatureDifference g`: the hypothesis on
  signatures.

## Main results

* `BordismPresentation.Signature.HandleCobordism.exists_stepData_sub_eq`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module BordismB
open Canon (coreCircle IsFramedSurgeryGluing exchangeCircles)
open Canon.RokhlinTrace
open Manifold (TangentData IsFramingNumber neckCoframe)

noncomputable section

namespace BordismPresentation.Signature.HandleCobordism

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

variable {N N' : BordismB.ClosedOrientedManifold 3} {ι : Type} {τ : ι → Circle × ℂ → N.carrier}
  {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)
  [Nonempty N.carrier]

/-- The signature of the interiors of two bounding manifolds glued by the handles is the
difference of theirs. -/
def HasSignatureDifference : Prop :=
  ∀ (W : Bounding (𝓡 3) N.carrier N.orientation) (W' : Bounding (𝓡 3) N'.carrier N'.orientation)
    (A : Filling N) (B : Filling N') (j : A.carrier → W.carrier) (j' : B.carrier → W'.carrier)
    [Nonempty N'.carrier] (s s' : ℤ),
    IsInterior W univ id A j → IsInterior W' univ id B j' →
    Manifold.IsSignature 1 W.orientation s → Manifold.IsSignature 1 W'.orientation s' →
    signatureHom ((A.extend (handleCobordism g)).delta B) = s - s'

/-- The part of bounded height off a set: levels at negative times below `-7/4` or off the set,
and the outgoing end above `7/4`. -/
def outside (S : Set N.carrier) : Set (Carrier g) :=
  level g '' {q | q ∈ levelDomain g ∧ q.1 ∈ Ioo (-4) 4 ∧ (q.1 < -(7 / 4) ∨ q.2 ∉ S)} ∪
    outPoint g '' {q | q.1 ∈ Ioo (7 / 4) 4}

/-- The part off a closed set is open. -/
theorem isOpen_outside {S : Set N.carrier} (hS : IsClosed S) : IsOpen (outside g S) :=
  (isOpen_image_level g ((isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).union
      (hS.isOpen_compl.preimage continuous_snd)))).union
    ((isLocalDiffeomorph_outPoint g).isOpenMap _ (isOpen_Ioo.preimage continuous_fst))

/-- The outgoing end at a time after one is at that height. -/
theorem height_outPoint {q : ℝ × N'.carrier} (hq : 1 ≤ q.1) : height g (outPoint g q) = q.1 := by
  rw [outPoint, height_topPoint g (isEndProfile_endProfile.pos _),
    isEndProfile_endProfile.eq_self _ hq]

/-- A point of positive height above one is on the outgoing end. -/
theorem exists_outPoint {x : Carrier g} (hx : 1 ≤ height g x) :
    ∃ y, outPoint g (height g x, y) = x := by
  obtain ⟨y, hy⟩ := exists_topPoint g (lt_of_lt_of_le one_pos hx)
  exact ⟨y, by rw [outPoint, isEndProfile_endProfile.eq_self _ hx, hy]⟩

/-- Over an unchanged point the outgoing end after time one is the level. -/
theorem outPoint_image {T : ℝ} (hT : 1 ≤ T) {x : N.carrier}
    (hx : x ∉ ⋃ i, coreCircle (τ i)) : outPoint g (T, ψ x) = level g (T, x) := by
  rw [outPoint, isEndProfile_endProfile.eq_self _ hT, topPoint_image g T hx]

/-- A point of bounded height in no box is off the union of their sets. -/
theorem mem_outside {β : Type*} {S : β → Set N.carrier} {J : β → Set ι}
    (hJ : ∀ k, ∀ i ∉ J k, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ i w ∉ S k) (hcov : ∀ i, ∃ k, i ∈ J k)
    {z : Carrier g} (hz : height g z ∈ Ioo (-4) 4) (hbox : ∀ k, z ∉ box g (S k) (J k)) :
    z ∈ outside g (⋃ k, S k) := by
  rcases lt_or_ge (height g z) (-(7 / 4)) with h | h
  · obtain ⟨y, hy⟩ := exists_level_of_height_neg g (show height g z < 0 by linarith)
    exact .inl ⟨_, ⟨.inl (show height g z < 0 by linarith), hz, .inl h⟩, hy⟩
  rcases lt_or_ge (7 / 4) (height g z) with h' | h'
  · obtain ⟨y, hy⟩ := exists_outPoint g (show 1 ≤ height g z by linarith)
    exact .inr ⟨_, ⟨h', hz.2⟩, hy⟩
  obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g z
  · rw [height_level g hq] at h h' hz
    refine .inl ⟨q, ⟨hq, hz, .inr fun hS => ?_⟩, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hS
    exact hbox k ((level_mem_box g (hJ k) hq).2 ⟨⟨h, h'⟩, hk⟩)
  · obtain ⟨k, hk⟩ := hcov i
    rw [height_handle] at h h'
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      at h h'
    exact absurd ((handle_mem_box g).2 ⟨⟨h, h'⟩, hk⟩) (hbox k)

variable (T : (p : N.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
  (T' : (p : N'.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

/-- A closed four-manifold which holds the handles, with tangent data split by the neck coframes
of the two framings off a set. -/
structure StepData (S : Set N.carrier) where
  /-- The manifold. -/
  space : BordismB.ClosedOrientedManifold 4
  /-- The inclusion of the handles. -/
  incl : Carrier g → space.carrier
  isLocalDiffeomorph_incl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ incl
  injective_incl : Injective incl
  preserves_incl : (orientation g).Preserves space.orientation incl
  /-- The number of complementary summands. -/
  dim : ℕ
  /-- The data. -/
  data : TangentData (𝓡 4) space.carrier ((ℝ × E₃) × (Fin dim → E₄))
  split_level : ∀ q : ℝ × N.carrier, q ∈ levelDomain g → q.1 ∈ Ioo (-4) 4 →
    (q.1 < -(7 / 4) ∨ q.2 ∉ S) →
    data.IsSplitAt (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (incl ∘ level g) (neckCoframe T) q
  split_out : ∀ q : ℝ × N'.carrier, q.1 ∈ Ioo (7 / 4) 4 →
    data.IsSplitAt (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (incl ∘ outPoint g) (neckCoframe T') q

namespace StepData

variable {g T T'} {S : Set N.carrier} (Z : StepData g T T' S)

open Classical in
/-- The integral of the form over a part of the handles. -/
def boxIntegral (B : Set (Carrier g)) : ℝ :=
  Manifold.integral (𝓡 4) Z.space.orientation ((Z.incl '' B).piecewise Z.data.form 0)

/-- The projection off the set is constant. -/
theorem projector_eq {z : Carrier g} (hz : z ∈ outside g S) :
    Z.data.projector (Z.incl z) = (ContinuousLinearMap.inl ℝ (ℝ × E₃) (Fin Z.dim → E₄)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × E₃) (Fin Z.dim → E₄)) := by
  obtain ⟨q, ⟨hq, h4, hS⟩, rfl⟩ | ⟨q, hq, rfl⟩ := hz
  · exact (Z.split_level q hq h4 hS).projector_eq (Manifold.isInvertible_neckCoframe T q)
  · exact (Z.split_out q hq).projector_eq (Manifold.isInvertible_neckCoframe T' q)

/-- The form vanishes off the set. -/
theorem form_eq_zero (hS : IsClosed S) {z : Carrier g} (hz : z ∈ outside g S) :
    Z.data.form (Z.incl z) = 0 := by
  refine Z.data.form_eq_zero_of_eventually_eq ?_
  filter_upwards [(Z.isLocalDiffeomorph_incl.isOpenMap _ (isOpen_outside g hS)).mem_nhds
    (mem_image_of_mem Z.incl hz)] with y hy
  obtain ⟨w, hw, rfl⟩ := hy
  rw [Z.projector_eq hw, Z.projector_eq hz]

end StepData

section Boxes

variable {T T'}

variable {β : Type*} {S V : β → Set N.carrier} {J : β → Set ι} (hSV : ∀ k, S k ⊆ V k)
  (hdisj : Pairwise fun k l => Disjoint (V k) (V l))
  (hJ : ∀ k, ∀ i ∈ J k, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ i w ∈ S k) (hcov : ∀ i, ∃ k, i ∈ J k)

include hSV hdisj hJ hcov

omit [Nonempty N.carrier] in
/-- The tubes of the other components avoid a set of the family. -/
theorem notMem_tube (k : β) : ∀ i ∉ J k, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ i w ∉ V k := by
  intro i hi w hw h
  obtain ⟨l, hl⟩ := hcov i
  exact disjoint_left.1 (hdisj (show l ≠ k from fun e => hi (e ▸ hl))) (hSV l (hJ l i hl w hw)) h

/-- A box lies in its region. -/
theorem box_subset_region_family (k : β) : box g (S k) (J k) ⊆ region g (V k) (J k) :=
  box_subset_region g (hSV k) (fun i hi w hw => hSV k (hJ k i hi w hw))
    fun i hi w hw h => notMem_tube hSV hdisj hJ hcov k i hi w hw (hSV k h)

/-- A region meets the box of its own part only. -/
theorem eq_of_mem_region_of_mem_box {k l : β} {z : Carrier g}
    (hzk : z ∈ region g (V k) (J k)) (hzl : z ∈ box g (S l) (J l)) : k = l := by
  by_contra hkl
  have hJ' : ∀ k, ∀ i ∈ J k, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ i w ∈ V k :=
    fun k i hi w hw => hSV k (hJ k i hi w hw)
  obtain ⟨r, hr', rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g z
  · exact disjoint_left.1 (hdisj hkl) ((level_mem_region g (hJ' k) hr').1 hzk).2
      (hSV l ((level_mem_box g (fun i hi w hw h =>
        notMem_tube hSV hdisj hJ hcov l i hi w hw (hSV l h)) hr').1 hzl).2)
  · exact disjoint_left.1 (hdisj hkl)
      (hJ' k i ((handle_mem_region g).1 hzk).2 (1, 0) (by simp))
      (hJ' l i ((handle_mem_box g).1 hzl).2 (1, 0) (by simp))

open Classical in
/-- The form cut off to a box is smooth. -/
theorem StepData.isSmoothForm_boxForm [Finite β] (Z : StepData g T T' (⋃ k, S k))
    (hS : ∀ k, IsCompact (S k)) (hV : ∀ k, IsOpen (V k)) (k : β) :
    Manifold.IsSmoothForm (𝓡 4) ((Z.incl '' box g (S k) (J k)).piecewise Z.data.form 0) := by
  refine Manifold.isSmoothForm_piecewise_of_eq_zero Z.data.isSmoothForm_form
    (Z.isLocalDiffeomorph_incl.isOpenMap _ (isOpen_region g (hV k) (J k)))
    ((isCompact_box g (hS k).isClosed (J k)).image
      Z.isLocalDiffeomorph_incl.contMDiff.continuous).isClosed
    (image_mono (box_subset_region_family g hSV hdisj hJ hcov k)) ?_
  rintro _ ⟨⟨z, hz, rfl⟩, hzb⟩
  refine Z.form_eq_zero (isClosed_iUnion_of_finite fun k => (hS k).isClosed) (mem_outside g
    (fun k i hi w hw h => notMem_tube hSV hdisj hJ hcov k i hi w hw (hSV k h)) hcov hz.1
    fun l hl => hzb ?_)
  exact mem_image_of_mem Z.incl
    ((eq_of_mem_region_of_mem_box g hSV hdisj hJ hcov hz hl).symm ▸ hl)

open Classical in
/-- The form is the sum of its parts on the two sides and over the boxes. -/
theorem StepData.form_eq_add_sum [Fintype β] (Z : StepData g T T' (⋃ k, S k))
    (hS : IsClosed (⋃ k, S k)) {KA KB : Set Z.space.carrier}
    (hKA : ∀ z, Z.incl z ∈ KA ↔ height g z ≤ -(13 / 4))
    (hKB : ∀ z, Z.incl z ∈ KB ↔ 13 / 4 ≤ height g z)
    (hout : ∀ x ∉ range Z.incl, (x ∈ KA ∨ x ∈ KB) ∧ ¬(x ∈ KA ∧ x ∈ KB)) :
    Z.data.form = fun x => KA.piecewise Z.data.form 0 x + (KB.piecewise Z.data.form 0 x +
      ∑ k, (Z.incl '' box g (S k) (J k)).piecewise Z.data.form 0 x) := funext fun x => by
  by_cases hx : x ∈ range Z.incl
  · obtain ⟨z, rfl⟩ := hx
    have hbox : ∀ k, Z.incl z ∈ Z.incl '' box g (S k) (J k) ↔ z ∈ box g (S k) (J k) := fun k =>
      Z.injective_incl.mem_set_image
    rcases le_or_gt (height g z) (-(13 / 4)) with h | h
    · rw [piecewise_eq_of_mem _ _ _ ((hKA z).2 h),
        piecewise_eq_of_notMem _ _ _ fun hb => absurd ((hKB z).1 hb) (by linarith),
        Finset.sum_eq_zero fun k _ => piecewise_eq_of_notMem _ _ _ fun hk => absurd
          ((hbox k).1 hk).1.1 (by linarith)]
      exact ((congrArg (Z.data.form (Z.incl z) + ·) (zero_add _)).trans (add_zero _)).symm
    rw [piecewise_eq_of_notMem _ _ _ fun ha => absurd ((hKA z).1 ha) (by linarith)]
    rcases le_or_gt (13 / 4) (height g z) with h' | h'
    · rw [piecewise_eq_of_mem _ _ _ ((hKB z).2 h'),
        Finset.sum_eq_zero fun k _ => piecewise_eq_of_notMem _ _ _ fun hk => absurd
          ((hbox k).1 hk).1.2 (by linarith)]
      exact ((zero_add _).trans (add_zero _)).symm
    rw [piecewise_eq_of_notMem _ _ _ fun hb => absurd ((hKB z).1 hb) (by linarith)]
    refine Eq.trans ?_ ((zero_add _).trans (zero_add _)).symm
    by_cases hk : ∃ k, z ∈ box g (S k) (J k)
    · obtain ⟨k, hk⟩ := hk
      rw [Finset.sum_eq_single k (fun l _ hlk => piecewise_eq_of_notMem _ _ _ fun hl =>
        hlk (eq_of_mem_region_of_mem_box g hSV hdisj hJ hcov
          (box_subset_region_family g hSV hdisj hJ hcov l ((hbox l).1 hl)) hk))
        fun h => absurd (Finset.mem_univ k) h]
      exact (piecewise_eq_of_mem _ _ _ ((hbox k).2 hk)).symm
    · simp only [not_exists] at hk
      rw [Finset.sum_eq_zero fun k _ => piecewise_eq_of_notMem _ _ _ fun h =>
        hk k ((hbox k).1 h)]
      exact Z.form_eq_zero hS (mem_outside g
        (fun k i hi w hw h => notMem_tube hSV hdisj hJ hcov k i hi w hw (hSV k h)) hcov
        ⟨by linarith, by linarith⟩ hk)
  · rw [Finset.sum_eq_zero fun k _ => piecewise_eq_of_notMem _ _ _ fun h =>
      hx ((image_subset_range _ _) h)]
    obtain ⟨hor | hor, hboth⟩ := hout x hx
    · rw [piecewise_eq_of_mem _ _ _ hor, piecewise_eq_of_notMem _ _ _ fun h => hboth ⟨hor, h⟩]
      exact ((congrArg (Z.data.form x + ·) (add_zero _)).trans (add_zero _)).symm
    · rw [piecewise_eq_of_mem KB _ _ hor, piecewise_eq_of_notMem _ _ _ fun h => hboth ⟨h, hor⟩]
      exact ((zero_add _).trans (add_zero _)).symm

end Boxes

/-- Sums of smooth forms of top degree integrate term by term. -/
theorem isSmoothForm_and_integral_finsetSum (C : BordismB.ClosedOrientedManifold 4) {β : Type*}
    {e : β → (x : C.carrier) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ}
    (he : ∀ k, Manifold.IsSmoothForm (𝓡 4) (e k)) (t : Finset β) :
    Manifold.IsSmoothForm (𝓡 4) (fun x => ∑ k ∈ t, e k x) ∧
      Manifold.integral (𝓡 4) C.orientation (fun x => ∑ k ∈ t, e k x) =
        ∑ k ∈ t, Manifold.integral (𝓡 4) C.orientation (e k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h0 : Manifold.IsSmoothForm (𝓡 4)
        (fun x : C.carrier => (0 : TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ)) :=
      Manifold.isSmoothForm_zero
    refine ⟨by simpa only [Finset.sum_empty] using h0, ?_⟩
    have h := Manifold.integral_add_of_continuousInCharts (𝓡 4) C.orientation
      h0.continuousInCharts h0.continuousInCharts finrank_euclideanSpace_fin.symm
    rw [show (fun x : C.carrier => (0 : TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ) + 0) =
      fun x => 0 from funext fun x => add_zero _] at h
    simp only [Finset.sum_empty]
    linarith
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    refine ⟨(he k).add ih.1, ?_⟩
    rw [Manifold.integral_add_of_continuousInCharts (𝓡 4) C.orientation (he k).continuousInCharts
      ih.1.continuousInCharts finrank_euclideanSpace_fin.symm, ih.2]

/-- An increasing reparametrisation of the line which moves times from `-2` on down by three. -/
theorem exists_shift_down :
    ∃ φ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      Manifold.lineOrientation.Preserves Manifold.lineOrientation φ ∧
      (∃ q, ∀ t ≤ q, φ t = t) ∧ StrictMono φ ∧ ∀ t, -2 ≤ t → φ t = t - 3 := by
  obtain ⟨φ₀, hφ₀o, hφ₀, Q, hQ⟩ := exists_lineShift 0 (-3)
  set c : ℝ := max Q 0 + 2
  let R : ℝ → ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ := fun a =>
    ⟨Equiv.addRight a, (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩
  have hR : ∀ a, Manifold.lineOrientation.Preserves Manifold.lineOrientation (R a) := fun a t =>
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos ((hasDerivAt_id t).add_const a)
      one_pos _
  set φ := ((R c).trans φ₀).trans (R (-c))
  have happ : ∀ t, φ t = φ₀ (t + c) + -c := fun t => rfl
  have hup : ∀ t, -2 ≤ t → φ t = t - 3 := fun t ht => by
    rw [happ, hQ _ (by linarith [le_max_left Q 0])]
    ring
  have hlow : ∀ t ≤ -c, φ t = t := fun t ht => by
    rw [happ, hφ₀ _ (by linarith)]
    ring
  refine ⟨φ, ((hR c).diffeomorph_trans hφ₀o).diffeomorph_trans (hR (-c)), ⟨-c, hlow⟩, ?_, hup⟩
  refine (φ.contMDiff.continuous.strictMono_of_inj φ.injective).resolve_right fun h => ?_
  have := h (show (0 : ℝ) < 1 from one_pos)
  rw [hup 0 (by norm_num), hup 1 (by norm_num)] at this
  linarith

variable {T T'} [Nonempty N'.carrier]

open Classical in
/-- **The difference of the Pontryagin numbers is the sum over the boxes.** -/
theorem exists_stepData_sub_eq {p p' : ℝ} (hT : IsFramingNumber N.orientation T p)
    (hT' : IsFramingNumber N'.orientation T' p') {β : Type*} [Fintype β] {K : Set N.carrier}
    (hK : IsClosed K) {S V : β → Set N.carrier} {J : β → Set ι} (hS : ∀ k, IsCompact (S k))
    (hV : ∀ k, IsOpen (V k)) (hSV : ∀ k, S k ⊆ V k)
    (hdisj : Pairwise fun k l => Disjoint (V k) (V l)) (hKS : K ⊆ ⋃ k, interior (S k))
    (hcK : (⋃ i, coreCircle (τ i)) ⊆ K)
    (hJ : ∀ k, ∀ i ∈ J k, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ i w ∈ S k)
    (hcov : ∀ i, ∃ k, i ∈ J k)
    (hTT : ∀ x ∉ K, ∀ v, (T' (ψ x) v : E₃) = mfderiv (𝓡 3) (𝓡 3) ψ x (T x v))
    (hσ : HasSignatureDifference g) :
    ∃ Z : StepData g T T' (⋃ k, S k), p' - p = ∑ k, Z.boxIntegral (box g (S k) (J k)) := by
  let : MeasurableSpace Manifold.BoundingModel := borel Manifold.BoundingModel
  have : BorelSpace Manifold.BoundingModel := ⟨rfl⟩
  obtain ⟨-, hτ, W, s, cov₀, hs, hcov₀, hpar₀, rfl⟩ := hT
  obtain ⟨-, hτ', W', s', cov₀', hs', hcov₀', hpar₀', rfl⟩ := hT'
  have hid : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (id : N.carrier → N.carrier) :=
    (Diffeomorph.refl (𝓡 3) N.carrier ∞).isLocalDiffeomorph
  have hid' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (id : N'.carrier → N'.carrier) :=
    (Diffeomorph.refl (𝓡 3) N'.carrier ∞).isLocalDiffeomorph
  obtain ⟨A, j, hA⟩ := exists_isInterior (Y := N) (W := W) (U := ⊤) finrank_euclideanSpace_fin
    hid injective_id (Manifold.Orientation.Preserves.id _) isClosed_univ
    fun x => by simp [BordismB.Bounding.boundaryPart]
  obtain ⟨B, j', hB⟩ := exists_isInterior (Y := N') (W := W') (U := ⊤) finrank_euclideanSpace_fin
    hid' injective_id (Manifold.Orientation.Preserves.id _) isClosed_univ
    fun x => by simp [BordismB.Bounding.boundaryPart]
  obtain ⟨φ, hφo, ⟨q₀, hφ₀⟩, hmono, hφ3⟩ := exists_shift_down
  have hle : ∀ u, φ.symm u ≤ -(1 / 4) ↔ u ≤ -(13 / 4) := fun u => by
    rw [← hmono.le_iff_le, φ.apply_symm_apply, hφ3 _ (by norm_num)]
    norm_num
  obtain ⟨JA, hJAo, hJA⟩ := A.exists_endShift φ hφo hφ₀
  obtain ⟨JB, hJBo, hJB⟩ := B.exists_endShift φ hφo hφ₀
  set H := handleCobordism g
  set A' := A.extend H
  set C := A'.double B
  let G := A'.doubleGluing B
  let X := A.extendGluing H
  let incl : Carrier g → C.carrier := G.inl ∘ X.inr
  let ιA : A.carrier → C.carrier := G.inl ∘ X.inl ∘ JA
  let ιB : B.carrier → C.carrier := G.inr ∘ JB
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ G.inl := A'.isLocalDiffeomorph_inl_double B
  have hr : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ G.inr := A'.isLocalDiffeomorph_inr_double B
  have hXl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ X.inl := fun x =>
    Manifold.OpenGluing.isLocalDiffeomorphAt_inl (A.isSmooth_extendGluing H) x
  have hXr : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ X.inr := fun x =>
    Manifold.OpenGluing.isLocalDiffeomorphAt_inr (A.isSmooth_extendGluing H) x
  have hincl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ incl := fun x => (hXr x).comp _ _ (hl _)
  have hιA : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ιA := fun x =>
    ((JA.isLocalDiffeomorph x).comp _ _ (hXl _)).comp _ _ (hl _)
  have hιB : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ιB := fun x =>
    (JB.isLocalDiffeomorph x).comp _ _ (hr _)
  have hinj : Injective incl := G.inl_injective.comp X.inr_injective
  have hιAi : Injective ιA := G.inl_injective.comp (X.inl_injective.comp JA.injective)
  have hιBi : Injective ιB := G.inr_injective.comp JB.injective
  have hpA : ∀ x, A.orientation.PreservesAt C.orientation ιA x := fun x =>
    ((A'.preserves_inl_double B) _).comp
      (((A.preserves_inl_extend H) _).comp (hJAo x)
        ((hXl _).contMDiffAt.mdifferentiableAt (by simp))
        (JA.mdifferentiable (by simp) x))
      ((hl _).contMDiffAt.mdifferentiableAt (by simp))
      (((JA.isLocalDiffeomorph x).comp _ _ (hXl _)).contMDiffAt.mdifferentiableAt (by simp))
  have hpB : ∀ x, (-B.orientation).PreservesAt C.orientation ιB x := fun x =>
    ((A'.preserves_inr_double B) _).comp
      (Manifold.Orientation.preserves_neg_neg_iff.2 hJBo x)
      ((hr _).contMDiffAt.mdifferentiableAt (by simp))
      (JB.mdifferentiable (by simp) x)
  have hpincl : (orientation g).Preserves C.orientation incl := fun x =>
    ((A'.preserves_inl_double B) _).comp ((A.preserves_inr_extend H) x)
      ((hl _).contMDiffAt.mdifferentiableAt (by simp))
      ((hXr x).contMDiffAt.mdifferentiableAt (by simp))
  have hAend : ∀ t y, ιA (A.endMap (t, y)) = incl (inPoint g (φ t, y)) := fun t y => by
    show G.inl (X.inl (JA (A.endMap (t, y)))) = G.inl (X.inr (H.inMap (φ t, y)))
    rw [hJA, A.inr_inMap H]
  have hBend : ∀ t y, ιB (B.endMap (t, y)) = incl (outPoint g (-φ t, y)) := fun t y => by
    show G.inr (JB (B.endMap (t, y))) = G.inl (A'.endMap (-φ t, y))
    rw [hJB, ← A'.inr_endMap B, neg_neg]
  -- the two coframes
  set h₁ : ℝ × N.carrier → C.carrier := incl ∘ level g
  set h₂ : ℝ × N'.carrier → C.carrier := incl ∘ outPoint g
  set V₁ : Set (ℝ × N.carrier) := {q | q ∈ levelDomain g ∧ (q.1 < -(3 / 2) ∨ q.2 ∉ K)}
  set V₂ : Set (ℝ × N'.carrier) := {q | 3 / 2 < q.1}
  have hV₁ : IsOpen V₁ := (levelDomain g).isOpen.inter
    ((isOpen_lt continuous_fst continuous_const).union (hK.isOpen_compl.preimage continuous_snd))
  have hV₂ : IsOpen V₂ := isOpen_lt continuous_const continuous_fst
  have hh₁ : ∀ q ∈ levelDomain g, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ h₁ q :=
    fun q hq => (isLocalDiffeomorphAt_level g hq).comp _ _ (hincl _)
  have hh₂ : ∀ q, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ h₂ q := fun q =>
    ((isLocalDiffeomorph_outPoint g) q).comp _ _ (hincl _)
  let P : Set (Carrier g) := height g ⁻¹' Icc (-(9 / 2)) (-(7 / 4)) ∪
    height g ⁻¹' Icc (7 / 4) (9 / 2) ∪ level g '' (Icc (-2) 2 ×ˢ (⋃ k, interior (S k))ᶜ)
  have hoff : ∀ x ∈ (⋃ k, interior (S k))ᶜ, x ∉ ⋃ i, coreCircle (τ i) :=
    fun x hx h => hx (hKS (hcK h))
  have hP : IsCompact P := ((isCompact_height_Icc g _ _).union (isCompact_height_Icc g _ _)).union
    ((isCompact_Icc.prod (isOpen_iUnion fun k => isOpen_interior).isClosed_compl.isCompact
      ).image_of_continuousOn fun q hq => (isLocalDiffeomorphAt_level g
        (.inr (hoff _ hq.2))).contMDiffAt.continuousAt.continuousWithinAt)
  obtain ⟨n, D, U, hU, hPU, hD₁, hD₂⟩ := Manifold.exists_tangentData_isSplitAt_two (I := 𝓡 4)
    (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) hV₁ (fun q hq => hh₁ q hq.1)
    (fun q hq r hr e => injOn_level g hq.1 hr.1 (hinj e))
    (fun q _ => Manifold.isSmoothCoframeAt_neckCoframe hτ q)
    (fun q _ => Manifold.isInvertible_neckCoframe T q) hV₂ (fun q _ => hh₂ q)
    (fun q _ r _ e => H.injective_outMap (hinj e))
    (fun q _ => Manifold.isSmoothCoframeAt_neckCoframe hτ' q)
    (fun q _ => Manifold.isInvertible_neckCoframe T' q)
    (by
      rintro q ⟨hq, hqK⟩ ⟨r, hr, he⟩
      have hh : r.1 = q.1 := by
        have h := congrArg (height g) (hinj he)
        rwa [height_outPoint g (show 1 ≤ r.1 by linarith [show 3 / 2 < r.1 from hr]),
          height_level g hq] at h
      have hq32 : 3 / 2 < q.1 := hh ▸ hr
      have hxK : q.2 ∉ K := hqK.resolve_left (by linarith)
      have hxc : q.2 ∉ ⋃ i, coreCircle (τ i) := hq.resolve_left (by linarith)
      have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ q.2 :=
        (isLocalDiffeomorphAt_surgeryMap g hxc).mdifferentiableAt (by simp)
      refine ⟨Prod.map id ψ, hq32, ?_, mdifferentiableAt_id.prodMap hψd, ?_⟩
      · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
          (show (1 : ℝ) < q.1 by linarith),
          ((isClosed_cores g).isOpen_compl.preimage continuous_snd).mem_nhds
            (show q.2 ∉ ⋃ i, coreCircle (τ i) from hxc)] with r hr hrc
        exact congrArg incl (outPoint_image g hr.le hrc)
      · refine ContinuousLinearMap.ext fun v => ?_
        have hd : (show ℝ × E₃ →L[ℝ] ℝ × E₃ from
            mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id ψ) q) v =
            (v.1, (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) ψ q.2) v.2) := by
          rw [show (show ℝ × E₃ →L[ℝ] ℝ × E₃ from
              mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id ψ) q) = _ from
            ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) q.1).prodMap hψd.hasMFDerivAt).mfderiv, mfderiv_id]
          rfl
        refine Eq.trans (congrArg (neckCoframe T' (Prod.map id ψ q)) hd) (Prod.ext rfl ?_)
        obtain ⟨u, hu⟩ : ∃ u, (T q.2 u : E₃) = v.2 :=
          ⟨(T q.2).symm v.2, (T q.2).apply_symm_apply v.2⟩
        show Manifold.framingCoframe T' (ψ q.2) _ = Manifold.framingCoframe T q.2 v.2
        rw [← hu]
        exact (congrArg (Manifold.framingCoframe T' (ψ q.2)) (hTT _ hxK u).symm).trans
          ((Manifold.framingCoframe_apply T' _ u).trans
            (Manifold.framingCoframe_apply T _ u).symm))
    (C := incl '' P) ((hP.image hincl.contMDiff.continuous).isClosed) (by
      rintro _ ⟨z, (h | h) | ⟨q, hq, rfl⟩, rfl⟩
      · obtain ⟨y, hy⟩ := exists_level_of_height_neg g (show height g z < 0 by linarith [h.2])
        exact .inl ⟨(height g z, y), ⟨.inl (show height g z < 0 by linarith [h.2]),
          .inl (show height g z < -(3 / 2) by linarith [h.2])⟩, congrArg incl hy⟩
      · obtain ⟨y, hy⟩ := exists_outPoint g (show 1 ≤ height g z by linarith [h.1])
        exact .inr ⟨(height g z, y), show 3 / 2 < height g z by linarith [h.1], congrArg incl hy⟩
      · exact .inl ⟨q, ⟨.inr (hoff _ hq.2), .inr fun h => hq.2 (hKS h)⟩, rfl⟩)
  let Z : StepData g T T' (⋃ k, S k) :=
    { space := C
      incl := incl
      isLocalDiffeomorph_incl := hincl
      injective_incl := hinj
      preserves_incl := hpincl
      dim := n
      data := D
      split_level := fun q hq h4 hS' => by
        refine hD₁ q ⟨hq, ?_⟩ (hPU (mem_image_of_mem incl ?_))
        · rcases hS' with h | h
          · exact .inl (by linarith)
          · exact .inr fun hk => h (iUnion_mono (fun k => interior_subset) (hKS hk))
        · rcases le_or_gt q.1 (-(7 / 4)) with h | h
          · exact .inl (.inl ⟨by rw [height_level g hq]; linarith [h4.1],
              by rw [height_level g hq]; exact h⟩)
          rcases le_or_gt (7 / 4) q.1 with h' | h'
          · exact .inl (.inr ⟨by rw [height_level g hq]; exact h',
              by rw [height_level g hq]; linarith [h4.2]⟩)
          · refine .inr ⟨q, ⟨⟨by linarith, by linarith⟩, fun hk => ?_⟩, rfl⟩
            exact hS'.resolve_left (by linarith) (iUnion_mono (fun k => interior_subset) hk)
      split_out := fun q hq => by
        refine hD₂ q (show 3 / 2 < q.1 by linarith [hq.1]) (hPU (mem_image_of_mem incl ?_))
        refine .inl (.inr ?_)
        rw [mem_preimage, height_outPoint g (by linarith [hq.1])]
        exact ⟨hq.1.le, by linarith [hq.2]⟩ }
  refine ⟨Z, ?_⟩
  -- the data on the two necks
  have hcongr : ∀ {Y : BordismB.ClosedOrientedManifold 3} (h h' : ℝ × Y.carrier → C.carrier)
      (Θ : ℝ × Y.carrier → ℝ × E₃ →L[ℝ] ℝ × E₃) (R : Set (ℝ × Y.carrier)), IsOpen R →
      EqOn h h' R → D.IsConstantIn (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) h' Θ R →
      D.IsConstantIn (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) h Θ R := by
    rintro Y h h' Θ R hR he ⟨A₀, B₀, hAB⟩
    refine ⟨A₀, B₀, fun r hrR => ?_⟩
    have he' : h =ᶠ[𝓝 r] h' := eventually_of_mem (hR.mem_nhds hrR) he
    rw [he'.mfderiv_eq, he hrR]
    exact hAB r hrR
  have hneck : IsOpen {q : ℝ × N.carrier | |q.1| < 1} :=
    isOpen_lt continuous_fst.abs continuous_const
  have hneck' : IsOpen {q : ℝ × N'.carrier | |q.1| < 1} :=
    isOpen_lt continuous_fst.abs continuous_const
  have hDA : D.IsConstantIn (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (ιA ∘ A.endMap) (neckCoframe T)
      {q | |q.1| < 1} := by
    have hk : ∀ q : ℝ × N.carrier, HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun r : ℝ × N.carrier => (r.1 - 3, r.2)) q
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ E₃)) := fun q => by
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - 3) q.1
          (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id q.1).sub_const 3).hasMFDerivAt
      refine HasMFDerivAt.congr_mfderiv (h1.prodMap (hasMFDerivAt_id (I := 𝓡 3) q.2)) ?_
      rw [h1.mfderiv, mfderiv_id]
      rfl
    refine hcongr _ (h₁ ∘ fun r => (r.1 - 3, r.2)) _ _ hneck (fun q hq => ?_) ?_
    · obtain ⟨ha, hb⟩ := abs_lt.1 (show |q.1| < 1 from hq)
      show ιA (A.endMap (q.1, q.2)) = incl (level g (q.1 - 3, q.2))
      rw [hAend, hφ3 _ (by linarith), inPoint,
        isEndProfile_endProfile.eq_self _ (show (1 : ℝ) ≤ -(q.1 - 3, q.2).1 by
          show (1 : ℝ) ≤ -(q.1 - 3); linarith), neg_neg]
    · refine TangentData.IsConstantIn.comp (S := {r | r.1 ∈ Ioo (-4 : ℝ) (-2)})
        (TangentData.isConstantIn_of_isSplitAt fun r hr => Z.split_level r
          (.inl (show r.1 < 0 by linarith [hr.2])) ⟨hr.1, by linarith [hr.2]⟩
          (.inl (by linarith [hr.2])))
        (ContinuousLinearEquiv.refl ℝ (ℝ × E₃))
        (fun r hr => by
          obtain ⟨ha, hb⟩ := abs_lt.1 (show |r.1| < 1 from hr)
          exact ⟨by show (-4 : ℝ) < r.1 - 3; linarith, by show r.1 - 3 < -2; linarith⟩)
        (fun r hr => (hh₁ _ (.inl (show r.1 - 3 < 0 by
          linarith [(abs_lt.1 (show |r.1| < 1 from hr)).2]))).mdifferentiableAt (by simp))
        (fun r _ => (hk r).mdifferentiableAt)
        (fun r _ => Manifold.isInvertible_neckCoframe T _)
        (fun r _ => Manifold.isInvertible_neckCoframe T _) fun r _ => ?_
      rw [show (show ℝ × E₃ →L[ℝ] ℝ × E₃ from mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3))
        (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun r : ℝ × N.carrier => (r.1 - 3, r.2)) r) = _ from (hk r).mfderiv]
      exact ContinuousLinearMap.ext fun v => rfl
  have hDB : D.IsConstantIn (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (ιB ∘ B.endMap) (neckCoframe T')
      {q | |q.1| < 1} := by
    have hk : ∀ q : ℝ × N'.carrier, HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun r : ℝ × N'.carrier => (3 - r.1, r.2)) q
        ((-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ E₃)) := fun q => by
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 3 - t) q.1
          (-ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id q.1).const_sub 3).hasMFDerivAt
      refine HasMFDerivAt.congr_mfderiv (h1.prodMap (hasMFDerivAt_id (I := 𝓡 3) q.2)) ?_
      rw [h1.mfderiv, mfderiv_id]
      rfl
    refine hcongr _ (h₂ ∘ fun r => (3 - r.1, r.2)) _ _ hneck' (fun q hq => ?_) ?_
    · show ιB (B.endMap (q.1, q.2)) = incl (outPoint g (3 - q.1, q.2))
      rw [hBend, hφ3 _ (by linarith [(abs_lt.1 (show |q.1| < 1 from hq)).1]), neg_sub]
    · refine TangentData.IsConstantIn.comp (S := {r | r.1 ∈ Ioo (2 : ℝ) 4})
        (TangentData.isConstantIn_of_isSplitAt fun r hr => Z.split_out r
          ⟨by linarith [hr.1], hr.2⟩)
        ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ E₃))
        (fun r hr => by
          obtain ⟨ha, hb⟩ := abs_lt.1 (show |r.1| < 1 from hr)
          exact ⟨by show (2 : ℝ) < 3 - r.1; linarith, by show 3 - r.1 < 4; linarith⟩)
        (fun r _ => (hh₂ _).mdifferentiableAt (by simp)) (fun r _ => (hk r).mdifferentiableAt)
        (fun r _ => Manifold.isInvertible_neckCoframe T' _)
        (fun r _ => Manifold.isInvertible_neckCoframe T' _) fun r _ => ?_
      rw [show (show ℝ × E₃ →L[ℝ] ℝ × E₃ from mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3))
        (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun r : ℝ × N'.carrier => (3 - r.1, r.2)) r) = _ from
          (hk r).mfderiv]
      refine ContinuousLinearMap.ext fun v => Prod.ext ?_ rfl
      simp [neckCoframe, Manifold.prodCoframe]
  obtain ⟨c, hc, hcpar, hint⟩ :=
    TangentData.exists_connection_integral_eq (ι := ιA) hτ hA hιA hιAi hDA
  obtain ⟨c', hc', hcpar', hint'⟩ :=
    TangentData.exists_connection_integral_eq (ι := ιB) hτ' hB hιB hιBi hDB
  have h₁' := hint A.orientation W.orientation C.orientation hA.preserves hpA
  have h₂' := hint' (-B.orientation) (-W'.orientation) C.orientation
    (Manifold.Orientation.preserves_neg_neg_iff.2 hB.preserves) hpB
  have hneg : Manifold.integral Manifold.boundingCorners (-W'.orientation)
      (Manifold.pontryaginForm c') =
        -Manifold.integral Manifold.boundingCorners W'.orientation
          (Manifold.pontryaginForm c') := by
    have h4 : (4 : ℕ) = finrank ℝ Manifold.BoundingModel := by simp
    unfold Manifold.integral
    rw [dif_pos h4, dif_pos h4]
    exact Manifold.chartSum_neg_orientation Manifold.boundingCorners W'.orientation
      (Manifold.pontryaginForm c') h4 (finBasis ℝ Manifold.BoundingModel)
      (finBasis ℝ Manifold.BoundingModel).addHaar _ _
  rw [hneg] at h₂'
  -- the places of the three parts
  set KA : Set C.carrier := ιA '' (A.endMap '' {q | -(1 / 4) < q.1})ᶜ
  set KB : Set C.carrier := ιB '' (B.endMap '' {q | -(1 / 4) < q.1})ᶜ
  have hKA : ∀ z, incl z ∈ KA ↔ height g z ≤ -(13 / 4) := fun z => by
    constructor
    · rintro ⟨a, ha, he⟩
      obtain ⟨⟨u, y⟩, hu, hz⟩ := (A.inl_eq_inr_extend_iff H).1 (G.inl_injective he)
      have ha' : a = A.endMap (φ.symm u, y) := JA.injective (by
        show JA a = JA (A.endMap (φ.symm u, y))
        rw [hJA, φ.apply_symm_apply]
        exact hu.symm)
      have hu4 : u ≤ -(13 / 4) :=
        (hle u).1 (le_of_not_gt fun h => ha (ha' ▸ mem_image_of_mem A.endMap h))
      rw [← hz, show height g (H.inMap (u, y)) = -endProfile (-u) from
        height_level g (inPoint_mem g (u, y)),
        isEndProfile_endProfile.eq_self _ (show (1 : ℝ) ≤ -u by linarith), neg_neg]
      exact hu4
    · intro h
      obtain ⟨y, hy⟩ := exists_level_of_height_neg g (show height g z < 0 by linarith)
      refine ⟨A.endMap (φ.symm (height g z), y), ?_, ?_⟩
      · rintro ⟨r, hr, he⟩
        have := congrArg Prod.fst (A.injective_endMap he)
        linarith [(hle _).2 h, show -(1 / 4) < r.1 from hr,
          show r.1 = φ.symm (height g z) from this]
      · rw [hAend, φ.apply_symm_apply, inPoint,
          isEndProfile_endProfile.eq_self _ (show (1 : ℝ) ≤ -(height g z, y).1 by
            show (1 : ℝ) ≤ -height g z; linarith), neg_neg]
        exact congrArg incl hy
  have hKB : ∀ z, incl z ∈ KB ↔ 13 / 4 ≤ height g z := fun z => by
    constructor
    · rintro ⟨b, hb, he⟩
      obtain ⟨⟨⟨u, y⟩, hu⟩, hσ'⟩ := G.inl_eq_inr_iff.1 he.symm
      have hz : H.outMap (u, y) = z := X.inr_injective hu
      have hb' : b = B.endMap (φ.symm (-u), y) := JB.injective (by
        show JB b = JB (B.endMap (φ.symm (-u), y))
        rw [hJB, φ.apply_symm_apply, ← A'.flipMap_endMap B u y, hu]
        exact hσ'.symm)
      have hu4 : -u ≤ -(13 / 4) :=
        (hle _).1 (le_of_not_gt fun h => hb (hb' ▸ mem_image_of_mem B.endMap h))
      rw [← hz, show height g (H.outMap (u, y)) = u from
        height_outPoint g (show (1 : ℝ) ≤ (u, y).1 by show (1 : ℝ) ≤ u; linarith)]
      linarith
    · intro h
      obtain ⟨y, hy⟩ := exists_outPoint g (show 1 ≤ height g z by linarith)
      refine ⟨B.endMap (φ.symm (-height g z), y), ?_, ?_⟩
      · rintro ⟨r, hr, he⟩
        have := congrArg Prod.fst (B.injective_endMap he)
        linarith [(hle (-height g z)).2 (by linarith), show -(1 / 4) < r.1 from hr,
          show r.1 = φ.symm (-height g z) from this]
      · rw [hBend, φ.apply_symm_apply, neg_neg]
        exact congrArg incl hy
  have hout : ∀ x ∉ range incl, (x ∈ KA ∨ x ∈ KB) ∧ ¬(x ∈ KA ∧ x ∈ KB) := fun x hx => by
    refine ⟨?_, ?_⟩
    · obtain ⟨a | b, rfl⟩ := G.surjective_proj x
      · obtain ⟨u | z, rfl⟩ := X.surjective_proj a
        · obtain ⟨a', rfl⟩ := JA.surjective u
          refine .inl ⟨a', ?_, rfl⟩
          rintro ⟨⟨t, y⟩, -, rfl⟩
          exact hx ⟨_, (hAend t y).symm⟩
        · exact absurd ⟨z, rfl⟩ hx
      · obtain ⟨b', rfl⟩ := JB.surjective b
        refine .inr ⟨b', ?_, rfl⟩
        rintro ⟨⟨t, y⟩, -, rfl⟩
        exact hx ⟨_, (hBend t y).symm⟩
    · rintro ⟨⟨a, -, rfl⟩, b, -, he⟩
      obtain ⟨⟨r, hr⟩, -⟩ := G.inl_eq_inr_iff.1 he.symm
      exact hx ⟨H.outMap r, congrArg G.inl hr⟩
  -- the sum
  have hScl : IsClosed (⋃ k, S k) := isClosed_iUnion_of_finite fun k => (hS k).isClosed
  set a := KA.piecewise D.form 0
  set b := KB.piecewise D.form 0
  set e : β → (x : C.carrier) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ := fun k =>
    (incl '' box g (S k) (J k)).piecewise D.form 0
  have hsplit : D.form = fun x => a x + (b x + ∑ k, e k x) :=
    StepData.form_eq_add_sum (g := g) hSV hdisj hJ hcov Z hScl hKA hKB hout
  have he : ∀ k, Manifold.IsSmoothForm (𝓡 4) (e k) :=
    fun k => StepData.isSmoothForm_boxForm (g := g) hSV hdisj hJ hcov Z hS hV k
  obtain ⟨hse, hie⟩ := isSmoothForm_and_integral_finsetSum C he Finset.univ
  set es : (x : C.carrier) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ := fun x => ∑ k, e k x
  have hsa : Manifold.IsSmoothForm (𝓡 4) a := TangentData.isSmoothForm_piecewise hιA hDA
  have hsb : Manifold.IsSmoothForm (𝓡 4) b := TangentData.isSmoothForm_piecewise hιB hDB
  have htot := Manifold.integral_form_eq_three_mul_signatureHom C D
  rw [show BordismGroup.mk C = A'.delta B from rfl, hσ W W' A B j j' s s' hA hB hs hs', hsplit,
    Manifold.integral_add_of_continuousInCharts (𝓡 4) _ hsa.continuousInCharts
      (show Manifold.IsSmoothForm (𝓡 4) (fun x => b x + es x) from hsb.add hse).continuousInCharts
      finrank_euclideanSpace_fin.symm,
    Manifold.integral_add_of_continuousInCharts (𝓡 4) _ hsb.continuousInCharts
      hse.continuousInCharts finrank_euclideanSpace_fin.symm, hie] at htot
  rw [← Manifold.integral_pontryaginForm_eq_of_isParallelNearBoundary W hτ hcov₀ hc hpar₀ hcpar,
    ← Manifold.integral_pontryaginForm_eq_of_isParallelNearBoundary W' hτ' hcov₀' hc' hpar₀'
      hcpar']
  push_cast at htot
  show _ = ∑ k, Manifold.integral (𝓡 4) C.orientation (e k)
  linarith

end BordismPresentation.Signature.HandleCobordism

end
