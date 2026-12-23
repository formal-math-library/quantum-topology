/-
The two ends of a height that increases along a flow.
-/
import Canon.Lemmas.SingularHomology.EulerFlowDescent

/-!
# The ends of a height along a flow

A height increases along a flow on a compact space and a band of levels has no fixed points
except at its end.  If a neighbourhood of the bottom end moves in the space onto it, fixing it,
the sublevel sets just above are homotopy equivalent to the end.  If the space can be pushed
below the top end, it is homotopy equivalent to the sublevel sets just below that end.

## Main results

* `Flow.Increases.nonempty_homotopyEquiv_bottom`: the bottom end and a sublevel set above it.
* `Flow.Increases.nonempty_homotopyEquiv_top`: the space and a sublevel set below the top end.
-/

open Set Function HandleCalculus
open scoped unitInterval

noncomputable section

namespace Flow

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {φ : Flow ℝ X} {f : X → ℝ}
  (hφ : Increases φ f)
include hφ

/-- A sublevel set just above the bottom end is homotopy equivalent to the end, if a neighbourhood
of the end moves in the space onto it with the end fixed. -/
theorem Increases.nonempty_homotopyEquiv_bottom (hf : Continuous f) {E : Set X} {m a : ℝ}
    (hE : ∀ x, f x ≤ m ↔ x ∈ E) (hma : m < a)
    (hfix : ∀ z, (∀ t, φ t z = z) → f z ∉ Ioc m a) {N : Set X} (hN : IsOpen N) (hEN : E ⊆ N)
    (H : C(N × I, X)) (h0 : ∀ x, H (x, 0) = x) (h1 : ∀ x, H (x, 1) ∈ E)
    (hH : ∀ x : N, (x : X) ∈ E → ∀ t, H (x, t) = x) :
    Nonempty (ContinuousMap.HomotopyEquiv E {x | f x ≤ a}) := by
  -- a level below which the points stay below `a` during the motion
  let good : Set N := {x | ∀ t, f (H (x, t)) < a}
  have hgood : IsOpen good := isOpen_iff_eventually.2 fun x hx => by
    refine (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (y : N) (t : I) => f (H (y, t)) < a) fun t _ =>
        (hf.comp H.continuous).continuousAt.preimage_mem_nhds (Iio_mem_nhds (hx t))).mono
      fun y hy t => hy t (mem_univ t)
  set W : Set X := Subtype.val '' good
  have hW : IsOpen W := hN.isOpenEmbedding_subtypeVal.isOpenMap _ hgood
  have hEW : E ⊆ W := fun x hx => ⟨⟨x, hEN hx⟩, fun t => by
    rw [hH _ hx]; exact ((hE x).2 hx).trans_lt hma, rfl⟩
  obtain ⟨a', ha', hle⟩ := hW.isClosed_compl.isCompact.exists_forall_le' (f := f) hf.continuousOn
    (a := m) fun x hx => not_le.1 fun h => hx (hEW ((hE x).1 h))
  obtain ⟨b, hmb, hba, hba'⟩ : ∃ b, m < b ∧ b ≤ a ∧ b < a' :=
    ⟨min a ((m + a') / 2), lt_min hma (by linarith), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  have hsub : {x | f x ≤ b} ⊆ W := fun x hx => by
    by_contra h
    linarith [hle x h, show f x ≤ b from hx]
  have hmemN : ∀ x, f x ≤ b → x ∈ N := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hsub hx
    exact y.2
  have hlow : ∀ (x : X) (hx : f x ≤ b) (t : I), f (H (⟨x, hmemN x hx⟩, t)) ≤ a := fun x hx t => by
    obtain ⟨y, hy, rfl⟩ := hsub hx
    exact (hy t).le
  obtain ⟨hba_sub, D, hD0, hD1, hDfix⟩ := hφ.deformsTo_of_band hf
    (fun x hx => (show f x ≤ b from hx).trans hba) subset_rfl
    (fun x hx t ht => (hφ.le_self (by linarith) x).trans hx)
    fun z hz h => hfix z hz ⟨hmb.trans_le h.1, h.2⟩
  let k : C(↥{x | f x ≤ a}, ↥{x | f x ≤ b}) :=
    ⟨fun x => ⟨D (x, 1), hD1 x⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let incl : C(↥{x | f x ≤ b}, N) := ⟨fun x => ⟨x, hmemN x x.2⟩, by fun_prop⟩
  let r : C(↥{x | f x ≤ b}, E) :=
    ⟨fun x => ⟨H (incl x, 1), h1 _⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let i : C(E, ↥{x | f x ≤ a}) :=
    ⟨fun x => ⟨x, ((hE x).2 x.2).trans hma.le⟩, by fun_prop⟩
  have hke : ∀ e : E, (k (i e) : X) = e := fun e =>
    congrArg Subtype.val (hDfix (i e) (((hE e).2 e.2).trans hmb.le) 1)
  let F : ContinuousMap.Homotopy (i.comp (r.comp k))
      ((ContinuousMap.inclusion (show {x | f x ≤ b} ⊆ {x | f x ≤ a} from hba_sub)).comp k) :=
    { toFun := fun p => ⟨H (incl (k p.2), σ p.1), hlow _ (k p.2).2 _⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun x => Subtype.ext (by simp [i, r])
      map_one_left := fun x => Subtype.ext (by simp [h0, incl]; rfl) }
  let G : ContinuousMap.Homotopy
      ((ContinuousMap.inclusion (show {x | f x ≤ b} ⊆ {x | f x ≤ a} from hba_sub)).comp k)
      (ContinuousMap.id _) :=
    { toFun := fun p => D (p.2, σ p.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp only [unitInterval.symm_zero]; exact Subtype.ext rfl
      map_one_left := fun x => by simp [hD0] }
  refine ⟨⟨i, r.comp k, ?_, ⟨F.trans G⟩⟩⟩
  convert ContinuousMap.Homotopic.refl (ContinuousMap.id E)
  ext e
  show H (incl (k (i e)), 1) = e
  rw [show incl (k (i e)) = ⟨e, hEN e.2⟩ from Subtype.ext (hke e), hH _ e.2]

/-- The space is homotopy equivalent to a sublevel set just below the top end, if it can be
pushed below that end by a homotopy that keeps the points below it there. -/
theorem Increases.nonempty_homotopyEquiv_top (hf : Continuous f) {m b : ℝ} (hbm : b < m)
    (hfix : ∀ z, (∀ t, φ t z = z) → f z ∉ Ico b m)
    (K : C(X × I, X)) (h0 : ∀ x, K (x, 0) = x) (h1 : ∀ x, f (K (x, 1)) < m)
    (hK : ∀ x t, f x ≤ b → f (K (x, t)) < m) :
    Nonempty (ContinuousMap.HomotopyEquiv {x | f x ≤ b} X) := by
  have hB : IsCompact {x | f x ≤ b} := (isClosed_le hf continuous_const).isCompact
  obtain ⟨l, hl, hle⟩ := (((isCompact_univ (X := X)).prod (isCompact_singleton (x := (1 : I)))).union
    (hB.prod isCompact_univ)).exists_forall_le' (f := fun p => -f (K p))
    (hf.comp K.continuous).neg.continuousOn (a := -m) fun p hp => by
      rcases hp with ⟨-, hp⟩ | ⟨hp, -⟩
      · rw [neg_lt_neg_iff, show p = (p.1, (1 : I)) from Prod.ext rfl hp]; exact h1 _
      · exact neg_lt_neg (hK p.1 p.2 hp)
  obtain ⟨u, hbu, hum, hlu⟩ : ∃ u, b ≤ u ∧ u < m ∧ -l ≤ u :=
    ⟨max b (-l), le_max_left _ _, max_lt hbm (by linarith), le_max_right _ _⟩
  have hu1 : ∀ x, f (K (x, 1)) ≤ u := fun x => by
    have := hle (x, 1) (.inl ⟨mem_univ _, rfl⟩); linarith
  have hut : ∀ x t, f x ≤ b → f (K (x, t)) ≤ u := fun x t hx => by
    have := hle (x, t) (.inr ⟨hx, mem_univ _⟩); linarith
  obtain ⟨hbu', D, hD0, hD1, hDfix⟩ := hφ.deformsTo_of_band hf
    (fun x hx => (show f x ≤ b from hx).trans hbu) subset_rfl
    (fun x hx t ht => (hφ.le_self (by linarith) x).trans hx)
    fun z hz h => hfix z hz ⟨h.1, h.2.trans_lt hum⟩
  let k : C(↥{x | f x ≤ u}, ↥{x | f x ≤ b}) :=
    ⟨fun x => ⟨D (x, 1), hD1 x⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let push : C(X, ↥{x | f x ≤ u}) :=
    ⟨fun x => ⟨K (x, 1), hu1 x⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let j : C(↥{x | f x ≤ b}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let F : ContinuousMap.Homotopy ((k.comp push).comp j) (ContinuousMap.id _) :=
    { toFun := fun p => k ⟨K ((p.2 : X), σ p.1), hut _ _ p.2.2⟩
      continuous_toFun := k.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      map_zero_left := fun x => Subtype.ext (by simp [push, j])
      map_one_left := fun x => by
        refine Subtype.ext (Eq.trans (congrArg (fun y => ((k y : ↥{x | f x ≤ b}) : X))
          (show (_ : ↥{x | f x ≤ u}) = ⟨x, (show f x ≤ b from x.2).trans hbu⟩ from
            Subtype.ext (by simp [h0]))) ?_)
        have e := congrArg Subtype.val (hDfix ⟨x, (show f x ≤ b from x.2).trans hbu⟩ x.2 1)
        exact e }
  let G₁ : ContinuousMap.Homotopy (j.comp (k.comp push))
      ⟨fun x => (push x : X), continuous_subtype_val.comp push.continuous⟩ :=
    { toFun := fun p => (D (push p.2, σ p.1) : X)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp [j, k]
      map_one_left := fun x => by simp [hD0] }
  let G₂ : ContinuousMap.Homotopy
      ⟨fun x => (push x : X), continuous_subtype_val.comp push.continuous⟩ (ContinuousMap.id X) :=
    { toFun := fun p => K (p.2, σ p.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp [push]
      map_one_left := fun x => by simp [h0] }
  exact ⟨⟨j, k.comp push, ⟨F⟩, ⟨G₁.trans G₂⟩⟩⟩

end Flow

end
