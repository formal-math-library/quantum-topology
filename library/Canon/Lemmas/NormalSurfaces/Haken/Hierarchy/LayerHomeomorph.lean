/-
A space with a layer inserted along a surface, as the space of a layered list.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.LayerList
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.SignDiscs
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyFinite

/-!
# The homeomorphism of a layered list

A space is made of two sides, read on tetrahedra through weights, and the product of a common part
of the sides, read on marked triangles, with an interval.  Then the layered list has this space,
and the bands of the signs of the copies are the middle bands of the layer.

## Main results

* `NormalSurfaces.Haken.IsLayering.iUnion_flatBand_sign`.
-/

open Set Function Manifold3 NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken

variable {n : ℕ}

/-- The weights supported on one of the members. -/
def supportedWeights (A : Finset (Finset (Fin n))) : Set (Fin n → ℝ) :=
  {w | w ∈ stdSimplex ℝ (Fin n) ∧ ∃ t ∈ A, ∀ v, w v ≠ 0 → v ∈ t}

/-- The data of a layer: the sides and the marked triangles read by `P`, and the three parts. -/
structure IsLayering {M : Type*} [TopologicalSpace M] (inS : Fin n → Bool)
    (Tp Tm Tr : Finset (Finset (Fin n))) (P : (Fin n → ℝ) → M) (α γ : M → M)
    (β : M × ℝ → M) : Prop where
  /-- The members of the upper side are tetrahedra. -/
  card_plus : ∀ t ∈ Tp, t.card = 4
  /-- The members of the lower side are tetrahedra. -/
  card_minus : ∀ t ∈ Tm, t.card = 4
  /-- The marked members are triangles of marked vertices. -/
  marked : ∀ u ∈ Tr, u.card = 3 ∧ ∀ v ∈ u, inS v = true
  /-- The marked part lies in both sides. -/
  subset_both : supportedWeights Tr ⊆ supportedWeights Tp ∩ supportedWeights Tm
  /-- Away from it the sides have no marked vertex in common. -/
  unmarked : ∀ w ∈ supportedWeights Tp ∩ supportedWeights Tm, w ∉ supportedWeights Tr →
    ∀ v, w v ≠ 0 → inS v = false
  /-- The weights are read continuously. -/
  continuousOn : ContinuousOn P (supportedWeights Tp ∪ supportedWeights Tm)
  /-- The weights are read injectively. -/
  injOn : InjOn P (supportedWeights Tp ∪ supportedWeights Tm)
  /-- The upper part is continuous. -/
  continuousOn_upper : ContinuousOn α (P '' supportedWeights Tp)
  /-- The lower part is continuous. -/
  continuousOn_lower : ContinuousOn γ (P '' supportedWeights Tm)
  /-- The layer is continuous. -/
  continuousOn_layer : ContinuousOn β ((P '' supportedWeights Tr) ×ˢ Icc 0 1)
  /-- The top of the layer is on the upper part. -/
  upper_eq : ∀ p ∈ P '' supportedWeights Tr, α p = β (p, 1)
  /-- The bottom of the layer is on the lower part. -/
  lower_eq : ∀ p ∈ P '' supportedWeights Tr, γ p = β (p, 0)
  /-- Away from the layer the parts agree. -/
  side_eq : ∀ p ∈ P '' supportedWeights Tp, p ∈ P '' supportedWeights Tm →
      p ∉ P '' supportedWeights Tr →
    α p = γ p
  /-- The layer is injective. -/
  injOn_layer : InjOn β ((P '' supportedWeights Tr) ×ˢ Icc 0 1)
  /-- The upper part is injective. -/
  injOn_upper : InjOn α (P '' supportedWeights Tp)
  /-- The lower part is injective. -/
  injOn_lower : InjOn γ (P '' supportedWeights Tm)
  /-- The upper part is off the layer. -/
  upper_notMem : ∀ p ∈ P '' supportedWeights Tp, p ∉ P '' supportedWeights Tr →
    α p ∉ β '' ((P '' supportedWeights Tr) ×ˢ Icc 0 1)
  /-- The lower part is off the layer. -/
  lower_notMem : ∀ p ∈ P '' supportedWeights Tm, p ∉ P '' supportedWeights Tr →
    γ p ∉ β '' ((P '' supportedWeights Tr) ×ˢ Icc 0 1)
  /-- The two parts meet only where they agree. -/
  eq_of_eq : ∀ p ∈ P '' supportedWeights Tp, ∀ q ∈ P '' supportedWeights Tm,
      p ∉ P '' supportedWeights Tr →
    q ∉ P '' supportedWeights Tr → α p = γ q → p = q
  /-- The three parts fill the space. -/
  cover : ∀ z, z ∈ α '' (P '' supportedWeights Tp) ∨ z ∈ γ '' (P '' supportedWeights Tm) ∨
    z ∈ β '' ((P '' supportedWeights Tr) ×ˢ Icc 0 1)

open scoped Classical in
/-- The point of a weight vector of the layered list. -/
noncomputable def layerMap {M : Type*} (inS : Fin n → Bool) (Tp Tr : Finset (Finset (Fin n)))
    (P : (Fin n → ℝ) → M) (α γ : M → M) (β : M × ℝ → M) (x : Fin (2 * n + 1) → ℝ) : M :=
  if P (mergeWeights inS x) ∈ P '' supportedWeights Tr then
    β (P (mergeWeights inS x), layerHeight inS x)
  else if P (mergeWeights inS x) ∈ P '' supportedWeights Tp then α (P (mergeWeights inS x))
  else γ (P (mergeWeights inS x))

/-- The merged weights vary continuously. -/
theorem continuous_mergeWeights (inS : Fin n → Bool) : Continuous (mergeWeights inS) := by
  refine continuous_pi fun v => ?_
  unfold mergeWeights
  split_ifs <;> fun_prop

/-- The height varies continuously. -/
theorem continuous_layerHeight (inS : Fin n → Bool) : Continuous (layerHeight inS) := by
  refine continuous_finsetSum _ fun v _ => ?_
  split_ifs <;> fun_prop

namespace IsLayering

variable {M : Type*} [TopologicalSpace M] {inS : Fin n → Bool}
  {Tp Tm Tr : Finset (Finset (Fin n))} {P : (Fin n → ℝ) → M} {α γ : M → M} {β : M × ℝ → M}
  (h : IsLayering inS Tp Tm Tr P α γ β)
  {x : Fin (2 * n + 1) → ℝ} (hx : x ∈ tetrahedraSpace (layerList inS Tp Tm Tr))

/-- The sign of a label: upper, in a member all of whose labels are copies of marked vertices. -/
def sign (_ : IsLayering inS Tp Tm Tr P α γ β) {τ : Type} (V : τ → Fin 4 → Fin (2 * n + 1))
    (t : τ) (b : Fin 4) : Bool :=
  if ∀ a, ∃ v c, inS v = true ∧ layerPlace inS v c = V t a then decide (n < (V t b : ℕ))
  else false

include h hx

/-- The weights of a point are on a side. -/
theorem merge_mem : mergeWeights inS x ∈ supportedWeights Tp ∪ supportedWeights Tm := by
  have hw := mergeWeights_mem_stdSimplex inS hx
  rcases layerCases inS hx with ⟨t, ht, hs, -⟩ | ⟨t, ht, hs, -⟩ | ⟨u, hu, -, -, hs, -⟩
  · exact .inl ⟨hw, t, ht, hs⟩
  · exact .inr ⟨hw, t, ht, hs⟩
  · exact .inl (h.subset_both ⟨hw, u, hu, hs⟩).1

/-- A point read on the marked part has only marked weights there. -/
theorem merge_mem_marked (hp : P (mergeWeights inS x) ∈ P '' supportedWeights Tr) :
    mergeWeights inS x ∈ supportedWeights Tr := by
  obtain ⟨w, hw, e⟩ := hp
  rwa [← h.injOn (.inl (h.subset_both hw).1) (h.merge_mem hx) e]

omit [TopologicalSpace M] h in
/-- On the marked part the height is a number between zero and one. -/
theorem height_mem : layerHeight inS x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hpos, -⟩ := (mem_space_iff_support.1 hx).1
  obtain ⟨hwpos, hwsum⟩ := mergeWeights_mem_stdSimplex inS hx
  refine ⟨Finset.sum_nonneg fun v _ => ?_, hwsum ▸ Finset.sum_le_sum fun v _ => ?_⟩
  · split_ifs
    exacts [hpos _, le_rfl]
  · unfold mergeWeights
    have := hpos (layerPlace inS v false)
    split_ifs <;> linarith

omit hx in
/-- The upper members lie over the marked part at height one. -/
theorem height_eq_one (hw : mergeWeights inS x ∈ supportedWeights Tr)
    (hz : ∀ v, inS v = true → x (layerPlace inS v false) = 0) : layerHeight inS x = 1 := by
  obtain ⟨⟨-, hsum⟩, u, hu, hsupp⟩ := hw
  rw [← hsum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hS : inS v = true
  · simp [mergeWeights, hS, hz v hS]
  · rw [if_neg hS]
    by_contra hne
    exact hS ((h.marked u hu).2 v (hsupp v (Ne.symm hne)))

omit h hx in
/-- The lower members have height zero. -/
theorem height_eq_zero (hz : ∀ v, inS v = true → x (layerPlace inS v true) = 0) :
    layerHeight inS x = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with hS
  exacts [hz v hS, rfl]

omit hx in
/-- A point strictly inside the layer is in a prism, and has copies on both sides. -/
theorem exists_both (hw : mergeWeights inS x ∈ supportedWeights Tr) (h0 : 0 < layerHeight inS x)
    (h1 : layerHeight inS x < 1) :
    (∃ v, inS v = true ∧ x (layerPlace inS v true) ≠ 0) ∧
      ∃ v, inS v = true ∧ x (layerPlace inS v false) ≠ 0 := by
  constructor <;> by_contra! hcon
  · exact h0.ne' (height_eq_zero hcon)
  · exact h1.ne (h.height_eq_one hw hcon)

omit hx in
/-- The layer map is continuous on the space of the layered list. -/
theorem continuousOn_layerMap :
    ContinuousOn (layerMap inS Tp Tr P α γ β) (tetrahedraSpace (layerList inS Tp Tm Tr)) := by
  classical
  set X := tetrahedraSpace (layerList inS Tp Tm Tr)
  let A : {l // l ∈ (layerList inS Tp Tm Tr).2} → Set (Fin (2 * n + 1) → ℝ) := fun l =>
    {x | x ∈ stdSimplex ℝ (Fin (2 * n + 1)) ∧ ∀ v : Fin (2 * n + 1), (v : ℕ) ∉ l.1 → x v = 0}
  have hAX : ∀ l, A l ⊆ X := fun l x hx => mem_space_iff_support.2
    ⟨hx.1, l.1, l.2, fun v hv => not_not.1 fun hn => hv (hx.2 v hn)⟩
  have hcover : X = ⋃ l, A l := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset hAX)
    obtain ⟨hx1, l, hl, hs⟩ := mem_space_iff_support.1 hx
    exact mem_iUnion.2 ⟨⟨l, hl⟩, hx1, fun v hv => not_not.1 fun hn => hv (hs v hn)⟩
  have hclosed : ∀ l, IsClosed (A l) := fun l => by
    simp only [A, ofPred_and, ofPred_forall]
    exact (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const)
  rw [hcover]
  have : Finite {l // l ∈ (layerList inS Tp Tm Tr).2} :=
    ((layerList inS Tp Tm Tr).2.finite_toSet).to_subtype
  refine (locallyFinite_of_finite A).continuousOn_iUnion hclosed fun l => ?_
  have hmerge : ∀ {B : Set (Fin n → ℝ)}, MapsTo (mergeWeights inS) (A l) B →
      B ⊆ supportedWeights Tp ∪ supportedWeights Tm →
        ContinuousOn (fun x => P (mergeWeights inS x)) (A l) := fun hB hsub =>
    h.continuousOn.comp (continuous_mergeWeights inS).continuousOn (hB.mono_right hsub)
  have hzero : ∀ x ∈ A l, ∀ {v : Fin n} {b : Bool},
      (layerPlace inS v b : ℕ) ∉ l.1 → x (layerPlace inS v b) = 0 := fun x hx _ _ h => hx.2 _ h
  have hsupp : ∀ (t : Finset (Fin n)), (∀ v b, (layerPlace inS v b : ℕ) ∈ l.1 → v ∈ t) →
      ∀ x ∈ A l, ∀ v, mergeWeights inS x v ≠ 0 → v ∈ t := fun t ht x hx v hv => by
    by_contra hvt
    refine hv ?_
    unfold mergeWeights
    rw [hzero x hx fun h => hvt (ht v _ h), hzero x hx fun h => hvt (ht v _ h)]
    simp
  have hw : ∀ x ∈ A l, mergeWeights inS x ∈ stdSimplex ℝ (Fin n) := fun x hx =>
    mergeWeights_mem_stdSimplex inS (hAX l hx)
  have hnot : ∀ {t : Finset (Fin n)} {c : Bool} {v : Fin n}, inS v = true →
      (layerPlace inS v !c : ℕ) ∉ sideMember inS t c := fun {t c v} hS hm => by
    obtain ⟨w, -, e⟩ := (mem_sideMember inS).1 hm
    obtain ⟨rfl, hc⟩ := (layerPlace_eq_iff inS).1 e
    simpa using hc hS
  rcases (mem_layerList inS).1 l.2 with ⟨t, ht, hl⟩ | ⟨t, ht, hl⟩ | ⟨u, hu, a, -, hl⟩
  · have hB : MapsTo (mergeWeights inS) (A l) (supportedWeights Tp) := fun x hx =>
      ⟨hw x hx, t, ht, hsupp t (fun v b hm => by
        obtain ⟨w, hwt, e⟩ := (mem_sideMember inS).1 (hl ▸ hm)
        exact ((layerPlace_eq_iff inS).1 e).1 ▸ hwt) x hx⟩
    refine (h.continuousOn_upper.comp (hmerge hB subset_union_left)
      fun x hx => mem_image_of_mem P (hB hx)).congr fun x hx => ?_
    unfold layerMap
    split_ifs with h1 h2
    · rw [h.height_eq_one (h.merge_mem_marked (hAX l hx) h1) fun v hS =>
        hzero x hx (hl ▸ hnot (c := true) hS), comp_apply, h.upper_eq _ h1]
    · rfl
    · exact absurd (mem_image_of_mem P (hB hx)) h2
  · have hB : MapsTo (mergeWeights inS) (A l) (supportedWeights Tm) := fun x hx =>
      ⟨hw x hx, t, ht, hsupp t (fun v b hm => by
        obtain ⟨w, hwt, e⟩ := (mem_sideMember inS).1 (hl ▸ hm)
        exact ((layerPlace_eq_iff inS).1 e).1 ▸ hwt) x hx⟩
    refine (h.continuousOn_lower.comp (hmerge hB subset_union_right)
      fun x hx => mem_image_of_mem P (hB hx)).congr fun x hx => ?_
    unfold layerMap
    split_ifs with h1 h2
    · rw [height_eq_zero fun v hS => hzero x hx (hl ▸ hnot (c := false) hS), comp_apply,
        h.lower_eq _ h1]
    · exact h.side_eq _ h2 (mem_image_of_mem P (hB hx)) h1
    · rfl
  · have hB : MapsTo (mergeWeights inS) (A l) (supportedWeights Tr) := fun x hx =>
      ⟨hw x hx, u, hu, hsupp u (fun v b hm => by
        obtain ⟨w, hwu, ⟨-, e⟩ | ⟨-, e⟩⟩ := (mem_stairMember inS).1 (hl ▸ hm) <;>
          exact ((layerPlace_eq_iff inS).1 e).1 ▸ hwu) x hx⟩
    refine (h.continuousOn_layer.comp
      ((hmerge hB fun w hw => .inl (h.subset_both hw).1).prodMk
        (continuous_layerHeight inS).continuousOn)
      fun x hx => ⟨mem_image_of_mem P (hB hx), height_mem (hAX l hx)⟩).congr fun x hx => ?_
    rw [layerMap, if_pos (mem_image_of_mem P (hB hx))]
    rfl

omit hx in
/-- The layer map is injective on the space of the layered list. -/
theorem injOn_layerMap :
    InjOn (layerMap inS Tp Tr P α γ β) (tetrahedraSpace (layerList inS Tp Tm Tr)) := by
  classical
  intro x hx y hy e
  set p := P (mergeWeights inS x) with hp
  set q := P (mergeWeights inS y) with hq
  have hside : ∀ {z : Fin (2 * n + 1) → ℝ}, z ∈ tetrahedraSpace (layerList inS Tp Tm Tr) →
      P (mergeWeights inS z) ∉ P '' supportedWeights Tr →
        P (mergeWeights inS z) ∈ P '' supportedWeights Tp ∨
          P (mergeWeights inS z) ∉ P '' supportedWeights Tp ∧
            P (mergeWeights inS z) ∈ P '' supportedWeights Tm := fun hz _ =>
    (em _).imp id fun hn => ⟨hn, (h.merge_mem hz).elim (fun h' => absurd ⟨_, h', rfl⟩ hn)
      fun h' => ⟨_, h', rfl⟩⟩
  have hmain : mergeWeights inS x = mergeWeights inS y ∧
      (p ∈ P '' supportedWeights Tr → layerHeight inS x = layerHeight inS y) := by
    suffices hpq : p = q ∧
        (p ∈ P '' supportedWeights Tr → layerHeight inS x = layerHeight inS y) from
      ⟨h.injOn (h.merge_mem hx) (h.merge_mem hy) hpq.1, hpq.2⟩
    by_cases h1 : p ∈ P '' supportedWeights Tr <;> by_cases h2 : q ∈ P '' supportedWeights Tr
    · rw [layerMap, layerMap, if_pos h1, if_pos h2] at e
      have := h.injOn_layer ⟨h1, height_mem hx⟩ ⟨h2, height_mem hy⟩ e
      exact ⟨congrArg Prod.fst this, fun _ => congrArg Prod.snd this⟩
    · rw [layerMap, layerMap, if_pos h1, if_neg h2] at e
      rcases hside hy h2 with h3 | ⟨h3, h4⟩
      · rw [if_pos h3] at e
        exact absurd ⟨_, ⟨h1, height_mem hx⟩, e⟩ (h.upper_notMem _ h3 h2)
      · rw [if_neg h3] at e
        exact absurd ⟨_, ⟨h1, height_mem hx⟩, e⟩ (h.lower_notMem _ h4 h2)
    · rw [layerMap, layerMap, if_neg h1, if_pos h2] at e
      rcases hside hx h1 with h3 | ⟨h3, h4⟩
      · rw [if_pos h3] at e
        exact absurd ⟨_, ⟨h2, height_mem hy⟩, e.symm⟩ (h.upper_notMem _ h3 h1)
      · rw [if_neg h3] at e
        exact absurd ⟨_, ⟨h2, height_mem hy⟩, e.symm⟩ (h.lower_notMem _ h4 h1)
    · refine ⟨?_, fun h' => absurd h' h1⟩
      rw [layerMap, layerMap, if_neg h1, if_neg h2] at e
      rcases hside hx h1 with h3 | ⟨h3, h4⟩ <;> rcases hside hy h2 with h5 | ⟨h5, h6⟩
      · rw [if_pos h3, if_pos h5] at e
        exact h.injOn_upper h3 h5 e
      · rw [if_pos h3, if_neg h5] at e
        exact h.eq_of_eq _ h3 _ h6 h1 h2 e
      · rw [if_neg h3, if_pos h5] at e
        exact (h.eq_of_eq _ h5 _ h4 h2 h1 e.symm).symm
      · rw [if_neg h3, if_neg h5] at e
        exact h.injOn_lower h4 h6 e
  obtain ⟨hw, hH⟩ := hmain
  -- the weights of both copies agree
  have hcopy : ∀ v, inS v = true →
      x (layerPlace inS v true) = y (layerPlace inS v true) := by
    intro v hv
    by_cases h1 : p ∈ P '' supportedWeights Tr
    · obtain ⟨-, u, hu, hs⟩ := h.merge_mem_marked hx h1
      have hS : ∀ w, mergeWeights inS x w ≠ 0 → inS w = true := fun w hne =>
        (h.marked u hu).2 w (hs w hne)
      rw [apply_layerPlace_eq_of_marked inS hx hS hv,
        apply_layerPlace_eq_of_marked inS hy (hw ▸ hS) hv, hw, hH h1]
    · have key : ∀ {z : Fin (2 * n + 1) → ℝ}, z ∈ tetrahedraSpace (layerList inS Tp Tm Tr) →
          mergeWeights inS z = mergeWeights inS x →
          ((∃ t ∈ Tp, ∀ v, mergeWeights inS x v ≠ 0 → v ∈ t) ∧
            z (layerPlace inS v true) = mergeWeights inS x v) ∨
          (∃ t ∈ Tm, ∀ v, mergeWeights inS x v ≠ 0 → v ∈ t) ∧ z (layerPlace inS v true) = 0 := by
        intro z hz hzw
        rcases layerCases inS hz with ⟨t, ht, hs, h0⟩ | ⟨t, ht, hs, h0⟩ | ⟨u, hu, -, -, hs, -⟩
        · refine .inl ⟨⟨t, ht, hzw ▸ hs⟩, ?_⟩
          rw [← hzw, mergeWeights, if_pos hv, h0 v hv, zero_add]
        · exact .inr ⟨⟨t, ht, hzw ▸ hs⟩, h0 v hv⟩
        · exact absurd (mem_image_of_mem P (show mergeWeights inS x ∈ supportedWeights Tr from
            ⟨mergeWeights_mem_stdSimplex inS hx, u, hu, hzw ▸ hs⟩)) h1
      have hnone : (∃ t ∈ Tp, ∀ v, mergeWeights inS x v ≠ 0 → v ∈ t) →
          (∃ t ∈ Tm, ∀ v, mergeWeights inS x v ≠ 0 → v ∈ t) → mergeWeights inS x v = 0 := by
        intro hP hM
        by_contra hne
        have := h.unmarked _ ⟨⟨mergeWeights_mem_stdSimplex inS hx, hP⟩,
          mergeWeights_mem_stdSimplex inS hx, hM⟩ (fun h' => h1 (mem_image_of_mem P h')) v hne
        rw [hv] at this
        exact absurd this (by decide)
      rcases key hx rfl with ⟨hP, e1⟩ | ⟨hM, e1⟩ <;>
        rcases key hy hw.symm with ⟨hP', e2⟩ | ⟨hM', e2⟩
      · rw [e1, e2]
      · rw [e1, e2, hnone hP hM']
      · rw [e1, e2, hnone hP' hM]
      · rw [e1, e2]
  funext p
  by_cases hp : ∃ v b, layerPlace inS v b = p
  · obtain ⟨v, b, rfl⟩ := hp
    have e0 := congrFun hw v
    by_cases hv : inS v = true
    · simp only [mergeWeights, if_pos hv, hcopy v hv, add_left_inj] at e0
      cases b
      exacts [e0, hcopy v hv]
    · rw [(layerPlace_eq_iff inS).2 ⟨rfl, fun h' => absurd h' hv⟩ |>.trans
        (rfl : layerPlace inS v false = _)]
      simpa [mergeWeights, hv] using e0
  · push Not at hp
    have hout : ∀ {z : Fin (2 * n + 1) → ℝ}, z ∈ tetrahedraSpace (layerList inS Tp Tm Tr) →
        z p = 0 := fun {z} hz => by
      obtain ⟨-, l, hl, hs⟩ := mem_space_iff_support.1 hz
      by_contra hne
      rcases (mem_layerList inS).1 hl with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨u, -, a, -, rfl⟩
      · obtain ⟨v, -, e⟩ := (mem_sideMember inS).1 (hs p hne)
        exact hp v _ e
      · obtain ⟨v, -, e⟩ := (mem_sideMember inS).1 (hs p hne)
        exact hp v _ e
      · obtain ⟨v, -, ⟨-, e⟩ | ⟨-, e⟩⟩ := (mem_stairMember inS).1 (hs p hne) <;> exact hp v _ e
    rw [hout hx, hout hy]

omit hx in
/-- The layer map is onto. -/
theorem surjOn_layerMap :
    SurjOn (layerMap inS Tp Tr P α γ β) (tetrahedraSpace (layerList inS Tp Tm Tr)) univ := by
  classical
  intro z _
  have hlayer : ∀ w ∈ supportedWeights Tr, ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ x ∈ tetrahedraSpace (layerList inS Tp Tm Tr),
        layerMap inS Tp Tr P α γ β x = β (P w, τ) := by
    rintro w ⟨hw, u, hu, hs⟩ τ hτ
    obtain ⟨x, hx, hxw, hxτ⟩ := exists_layerPoint_of_triangle inS (Tp := Tp) (Tm := Tm)
      (fun u hu => (h.marked u hu).2) hu hw hs hτ
    refine ⟨x, hx, ?_⟩
    simp only [layerMap, hxw, hxτ]
    rw [if_pos (mem_image_of_mem P (show w ∈ supportedWeights Tr from
      ⟨hw, u, hu, hs⟩))]
  rcases h.cover z with ⟨_, ⟨w, hw, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩ |
    ⟨⟨_, τ⟩, ⟨⟨w, hw, rfl⟩, hτ⟩, rfl⟩
  · by_cases h1 : P w ∈ P '' supportedWeights Tr
    · obtain ⟨w', hw', e⟩ := h1
      obtain ⟨x, hx, hxe⟩ := hlayer w' hw' 1 (right_mem_Icc.2 zero_le_one)
      exact ⟨x, hx, by rw [hxe, e, h.upper_eq _ ⟨w', hw', e⟩]⟩
    · obtain ⟨hw1, t, ht, hs⟩ := hw
      obtain ⟨x, hx, hxw⟩ := exists_layerPoint_of_side inS (Tp := Tp) (Tm := Tm) (Tr := Tr)
        (b := true) ht hw1 hs
      refine ⟨x, hx, ?_⟩
      simp only [layerMap, hxw]
      rw [if_neg h1, if_pos (mem_image_of_mem P (show w ∈ supportedWeights Tp from
        ⟨hw1, t, ht, hs⟩))]
  · by_cases h1 : P w ∈ P '' supportedWeights Tr
    · obtain ⟨w', hw', e⟩ := h1
      obtain ⟨x, hx, hxe⟩ := hlayer w' hw' 0 (left_mem_Icc.2 zero_le_one)
      exact ⟨x, hx, by rw [hxe, e, h.lower_eq _ ⟨w', hw', e⟩]⟩
    · obtain ⟨hw1, t, ht, hs⟩ := hw
      have hwm : w ∈ supportedWeights Tm := ⟨hw1, t, ht, hs⟩
      obtain ⟨x, hx, hxw⟩ := exists_layerPoint_of_side inS (Tp := Tp) (Tm := Tm) (Tr := Tr)
        (b := false) ht hw1 hs
      refine ⟨x, hx, ?_⟩
      simp only [layerMap, hxw]
      rw [if_neg h1]
      split_ifs with h2
      · exact h.side_eq _ h2 (mem_image_of_mem P hwm) h1
      · rfl
  · exact hlayer w hw τ hτ

omit hx in
/-- The signs differ alike on common edges. -/
theorem sign_eq_iff {τ : Type} {V : τ → Fin 4 → Fin (2 * n + 1)}
    (hV : ∀ t, ∃ l ∈ (layerList inS Tp Tm Tr).2, ∀ v, v ∈ range (V t) ↔ (v : ℕ) ∈ l)
    (t : τ) (b c : Fin 4) : h.sign V t b = h.sign V t c ↔
      ¬((∃ v e, inS v = true ∧ layerPlace inS v e = V t b) ∧
        (∃ v e, inS v = true ∧ layerPlace inS v e = V t c) ∧
          decide (n < (V t b : ℕ)) ≠ decide (n < (V t c : ℕ))) := by
  unfold sign
  split_ifs with hall
  · exact ⟨fun e h' => h'.2.2 e, fun h' => by_contra fun hne => h' ⟨hall b, hall c, hne⟩⟩
  simp only [true_iff]
  rintro ⟨⟨v, e, hv, hb⟩, ⟨w, f, hw, hc⟩, hne⟩
  obtain ⟨l, hl, hrange⟩ := hV t
  have hside : ∀ (s : Finset (Fin n)) (g : Bool), l = sideMember inS s g → False := by
    rintro s g rfl
    have key : ∀ a v e, inS v = true → layerPlace inS v e = V t a →
        decide (n < (V t a : ℕ)) = g := fun a v e hv he => by
      obtain ⟨v', -, he'⟩ := (mem_sideMember inS).1 ((hrange (V t a)).1 ⟨a, rfl⟩)
      rw [← he] at he' ⊢
      obtain ⟨rfl, hg⟩ := (layerPlace_eq_iff inS).1 he'
      show decide (n < layerLabel inS v' e) = g
      rw [hg hv]
      cases e <;> simp [lt_layerLabel_iff, hv]
    exact hne ((key b v e hv hb).trans (key c w f hw hc).symm)
  rcases (mem_layerList inS).1 hl with ⟨s, -, hs⟩ | ⟨s, -, hs⟩ | ⟨u, hu, a, -, hs⟩
  · exact hside s true hs
  · exact hside s false hs
  · refine hall fun d => ?_
    obtain ⟨v', hv', ⟨-, e'⟩ | ⟨-, e'⟩⟩ :=
      (mem_stairMember inS).1 (hs ▸ (hrange (V t d)).1 ⟨d, rfl⟩) <;>
      exact ⟨v', _, (h.marked u hu).2 v' hv', e'⟩

omit hx in
/-- **The bands of the signs are the middle bands of the layer.** -/
theorem iUnion_flatBand_sign {τ : Type} {V : τ → Fin 4 → Fin (2 * n + 1)}
    (hinj : ∀ t, Injective (V t))
    (hV : ∀ t, ∃ l ∈ (layerList inS Tp Tm Tr).2, ∀ v, v ∈ range (V t) ↔ (v : ℕ) ∈ l)
    (hspace : ∀ x, x ∈ tetrahedraSpace (layerList inS Tp Tm Tr) ↔
      ∃ t, ∃ y : stdSimplex ℝ (Fin 4), placeMap V t y = x)
    {R : Set ℝ} (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2)
    {x : Fin (2 * n + 1) → ℝ} :
    x ∈ ⋃ t, (fun y : stdSimplex ℝ (Fin 4) => placeMap V t y) ''
        flatBand (signCoords (h.sign V)) t R ↔
      x ∈ tetrahedraSpace (layerList inS Tp Tm Tr) ∧
        P (mergeWeights inS x) ∈ P '' supportedWeights Tr ∧ 2 * layerHeight inS x - 1 ∈ R := by
  classical
  have hsum : ∀ t (y : stdSimplex ℝ (Fin 4)),
      (∀ a, ∃ v c, inS v = true ∧ layerPlace inS v c = V t a) →
      (∑ b, if h.sign V t b = true then (y : Fin 4 → ℝ) b else 0) =
        layerHeight inS (placeMap V t y) := by
    intro t y hall
    have e1 : (∑ b, if h.sign V t b = true then (y : Fin 4 → ℝ) b else 0) =
        ∑ p : Fin (2 * n + 1), if n < (p : ℕ) then placeMap V t y p else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (V t))) fun p _ hp => by
        rw [placeMap_apply_of_notMem t _ fun b e => hp (Finset.mem_image.2
          ⟨b, Finset.mem_univ b, e⟩), ite_self], Finset.sum_image fun a _ b _ e => hinj t e]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [sign, if_pos hall, decide_eq_true_eq, placeMap_apply_label hinj]
    rw [e1, layerHeight]
    have himg : ∀ p : Fin (2 * n + 1), n < (p : ℕ) → placeMap V t y p ≠ 0 →
        ∃ v, inS v = true ∧ layerPlace inS v true = p := by
      intro p hp hne
      obtain ⟨b, rfl⟩ : ∃ b, V t b = p := by
        by_contra hno
        push Not at hno
        exact hne (placeMap_apply_of_notMem t _ hno)
      obtain ⟨v, c, hv, e⟩ := hall b
      refine ⟨v, hv, ?_⟩
      rw [← e] at hp ⊢
      rw [((lt_layerLabel_iff inS).1 hp).2]
    refine (Finset.sum_of_injOn (fun v => layerPlace inS v true)
      (s := Finset.univ.filter fun v => inS v = true)
      (f := fun v => placeMap V t (y : Fin 4 → ℝ) (layerPlace inS v true))
      (fun v _ w _ e => ((layerPlace_eq_iff inS).1 e).1) (fun v _ => Finset.mem_univ _)
      (fun p _ hp => ?_) fun v hv => ?_).symm.trans ?_
    · by_contra hne
      have hp' : n < (p : ℕ) := by
        by_contra hle
        exact hne (if_neg hle)
      rw [if_pos hp'] at hne
      obtain ⟨v, hv, e⟩ := himg p hp' hne
      exact hp ⟨v, by simp [hv], e⟩
    · have hv' := (Finset.mem_filter.1 hv).2
      exact (if_pos ((lt_layerLabel_iff inS).2 ⟨hv', rfl⟩)).symm
    · rw [Finset.sum_filter]
  simp only [mem_iUnion, mem_image, mem_flatBand_signCoords _ hneg]
  constructor
  · rintro ⟨t, y, ⟨⟨a, b, hab⟩, hR⟩, rfl⟩
    have hall : ∀ a, ∃ v c, inS v = true ∧ layerPlace inS v c = V t a := by
      by_contra hall
      exact hab (by simp only [sign, if_neg hall])
    obtain ⟨l, hl, hrange⟩ := hV t
    have hmem := (hspace _).2 ⟨t, y, rfl⟩
    have hw := mergeWeights_mem_stdSimplex inS hmem
    refine ⟨hmem, ?_, by rwa [← hsum t y hall]⟩
    obtain ⟨u, hu, hlu⟩ : ∃ u ∈ Tr, ∃ a, l = stairMember inS u a := by
      have hside : ∀ (s : Finset (Fin n)) (g : Bool), l = sideMember inS s g → False := by
        rintro s g rfl
        refine hab ?_
        have key : ∀ d, decide (n < (V t d : ℕ)) = g := fun d => by
          obtain ⟨v, c, hv, he⟩ := hall d
          obtain ⟨v', -, he'⟩ := (mem_sideMember inS).1 ((hrange (V t d)).1 ⟨d, rfl⟩)
          rw [← he] at he' ⊢
          obtain ⟨rfl, hg⟩ := (layerPlace_eq_iff inS).1 he'
          show decide (n < layerLabel inS v' c) = g
          rw [hg hv]
          cases c <;> simp [lt_layerLabel_iff, hv]
        simp only [sign, if_pos hall, key]
      rcases (mem_layerList inS).1 hl with ⟨s, -, hs⟩ | ⟨s, -, hs⟩ | ⟨u, hu, a, -, hs⟩
      exacts [(hside s true hs).elim, (hside s false hs).elim, ⟨u, hu, a, hs⟩]
    obtain ⟨c, rfl⟩ := hlu
    refine mem_image_of_mem P ⟨hw, u, hu, fun v hv => ?_⟩
    by_contra hvu
    have hz : ∀ g, placeMap V t (y : Fin 4 → ℝ) (layerPlace inS v g) = 0 := fun g =>
      placeMap_apply_of_notMem t _ fun d hd => by
        obtain ⟨v', hv', ⟨-, e⟩ | ⟨-, e⟩⟩ :=
          (mem_stairMember inS).1 ((hrange (V t d)).1 ⟨d, rfl⟩) <;>
          exact hvu (((layerPlace_eq_iff inS).1 (e.trans hd)).1 ▸ hv')
    exact hv (by simp [mergeWeights, hz])
  · rintro ⟨hx, hp, hR⟩
    obtain ⟨t, y, rfl⟩ := (hspace x).1 hx
    have hw := h.merge_mem_marked hx hp
    have hb := abs_lt.1 (hsmall _ hR)
    obtain ⟨⟨v, hv, hvne⟩, w, hw', hwne⟩ := h.exists_both hw (by linarith) (by linarith)
    have hget : ∀ {p : Fin (2 * n + 1)}, placeMap V t (y : Fin 4 → ℝ) p ≠ 0 → ∃ b, V t b = p :=
      fun {p} hne => by
        by_contra hno
        push Not at hno
        exact hne (placeMap_apply_of_notMem t _ hno)
    obtain ⟨b, hb'⟩ := hget hvne
    obtain ⟨c, hc'⟩ := hget hwne
    have hdiff : h.sign V t b ≠ h.sign V t c := fun e => (h.sign_eq_iff hV t b c).1 e
      ⟨⟨v, true, hv, hb'.symm⟩, ⟨w, false, hw', hc'.symm⟩, by
        rw [hb', hc']
        show decide (n < layerLabel inS v true) ≠ decide (n < layerLabel inS w false)
        simp [lt_layerLabel_iff, hv]⟩
    have hall : ∀ a, ∃ v c, inS v = true ∧ layerPlace inS v c = V t a := by
      by_contra hall
      exact hdiff (by simp only [sign, if_neg hall])
    exact ⟨t, y, ⟨⟨b, c, hdiff⟩, by rwa [hsum t y hall]⟩, rfl⟩

end IsLayering

end NormalSurfaces.Haken
