/-
The special points of the model curve and the connectedness of the nodal model curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Glue
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Connected

/-!
# The special points of the model curve

The marks are moved in their coordinates.  Every cut disc has a distinguished point in its model:
the critical point, the branch of a node that is not smoothed, or one of the two critical points
of a neck.  The branches of the nodal model curve are those with `t = 0`; its nodal curve is
connected.

## Main definitions

* `CoverDiscs.markPoint`, `CoverDiscs.specialPiece`, `CoverDiscs.specialPoint`.
* `CoverDiscs.keptNode`: the nodes that are not smoothed.

## Main results

* `CoverDiscs.connectedComponents_ofPiece`, `CoverDiscs.exists_componentMap`.
* `CoverDiscs.connectedSpace_glued`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A square root. -/
def halfPow (t : ℂ) : ℂ :=
  t ^ (2⁻¹ : ℂ)

/-- It squares to the number. -/
theorem halfPow_sq (t : ℂ) : halfPow t ^ 2 = t := by
  simp [halfPow]

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)
  (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8)

/-- A mark, moved in its coordinate. -/
def markPoint (i : Fin n) : F.Carrier w hw :=
  F.ofCore w hw ⟨(F.coord (.inr i)).symm (w.2.2 i),
    (F.symm_mem_core_iff ((Param.norm_mark_lt hw i).le.trans (by norm_num))).2 fun h => by
      simp at h⟩

/-- The distinguished number in the model of a cut disc. -/
def specialValue : Cut F.crit C.nodes → ℂ
  | .inl _ => 0
  | .inr (k, b) => if b then -halfPow (w.2.1 k).2 else halfPow (w.2.1 k).2

/-- The value of a neck at a critical point is twice the square root. -/
theorem specialValue_inr (k : Fin C.nodes) (b : Bool) :
    F.specialValue w (.inr (k, b)) ^ 2 = (w.2.1 k).2 := by
  rcases b with _ | _ <;> simp [specialValue, halfPow_sq]

variable {F w}
include hw

/-- The distinguished numbers lie in their models, inside radius `1`. -/
theorem specialValue_mem (s : Cut F.crit C.nodes) :
    F.specialValue w s ∈ pieceDom w (pieceSource w s) ∧
      pieceRadius w (pieceSource w s) (F.specialValue w s) < 1 := by
  suffices h : F.specialValue w s ∈ pieceRoom w (pieceSource w s) ∧
      pieceRadius w (pieceSource w s) (F.specialValue w s) < 1 from
    ⟨⟨h.1, h.2.trans one_lt_two⟩, h.2⟩
  rcases s with j | ⟨k, b⟩
  · refine ⟨trivial, ?_⟩
    simp only [pieceSource, pieceRadius, specialValue]
    rw [Real.sqrt_lt' one_pos]
    simpa using (Param.norm_crit_lt hw j).trans (by norm_num)
  · set u := F.specialValue w (.inr (k, b))
    have hu : u ^ 2 = (w.2.1 k).2 := F.specialValue_inr w k b
    obtain ⟨hd, ht⟩ := Param.norm_node_lt hw k
    simp only [pieceSource, pieceRoom, pieceRadius, mem_ofPred_eq]
    constructor
    · by_cases h : (w.2.1 k).2 = 0
      · exact Or.inl h
      · exact Or.inr ⟨fun h0 => h (by rw [← hu, h0]; simp), by simp [h]⟩
    · have hdiv : (w.2.1 k).2 / u = u := by
        rcases eq_or_ne u 0 with h | h
        · simp [h]
        · rw [← hu, sq, mul_div_assoc, div_self h, mul_one]
      have hn : ‖u‖ ^ 2 < 1 / 8 := by rw [← norm_pow, hu]; exact ht
      rw [hdiv]
      refine (norm_add_le _ _).trans_lt ?_
      have h2 : ‖u + u‖ ≤ 2 * ‖u‖ := (norm_add_le _ _).trans (by linarith)
      nlinarith [norm_nonneg u]

variable (F w)

/-- The distinguished point of a cut disc among the models. -/
def specialPiece (s : Cut F.crit C.nodes) : F.pieces w :=
  ⟨F.shift (pieceSource w s) + F.specialValue w s, shift_add_mem (specialValue_mem hw s).1⟩

/-- The distinguished point of a cut disc in the glued surface. -/
def specialPoint (s : Cut F.crit C.nodes) : F.Carrier w hw :=
  F.ofPiece w hw (F.specialPiece w hw s)

/-- The distinguished points are not glued to the core. -/
theorem specialPoint_ne_ofCore (s : Cut F.crit C.nodes) (x : F.core) :
    F.ofCore w hw x ≠ F.specialPoint w hw s := by
  intro h
  obtain ⟨⟨s', hs'⟩, he⟩ := (F.ofCore_eq_ofPiece w hw).1 h
  have hedge := F.gluingMap_mem_edge w hw hs'
  have he' : (F.gluingMap w hw x : ℂ) =
      F.shift (pieceSource w s) + F.specialValue w s := by rw [he]; rfl
  rw [he'] at hedge
  have hp : pieceSource w s = pieceSource w s' := by
    refine piece_unique hw (y := F.shift (pieceSource w s) + F.specialValue w s) ?_ hedge.1
    rw [add_sub_cancel_left]
    exact (specialValue_mem hw s).1
  rw [← hp, add_sub_cancel_left] at hedge
  exact (specialValue_mem hw s).2.not_gt hedge.2

omit hw in
/-- The nodes that are not smoothed. -/
abbrev keptNode : Type :=
  {k : Fin C.nodes // (w.2.1 k).2 = 0}

open scoped Classical in
/-- The distinguished points of different cut discs differ. -/
theorem specialPoint_injective : Injective (F.specialPoint w hw) := by
  intro s s' h
  have h' : F.shift (pieceSource w s) + F.specialValue w s =
      F.shift (pieceSource w s') + F.specialValue w s' :=
    congrArg Subtype.val ((F.model w hw).inr_injective h)
  have hp : pieceSource w s = pieceSource w s' := by
    refine piece_unique hw (y := F.shift (pieceSource w s) + F.specialValue w s) ?_ ?_
    · rw [add_sub_cancel_left]; exact (specialValue_mem hw s).1
    · rw [h', add_sub_cancel_left]; exact (specialValue_mem hw s').1
  rw [hp, add_right_inj] at h'
  rcases s with j | ⟨k, b⟩ <;> rcases s' with j' | ⟨k', b'⟩ <;>
    simp only [pieceSource, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hp
  · exact congrArg Sum.inl hp
  · obtain ⟨rfl, hb⟩ := hp
    by_cases ht : (w.2.1 k).2 = 0
    · simp only [ht, decide_true, Bool.and_true] at hb
      rw [hb]
    · have hne : halfPow (w.2.1 k).2 ≠ 0 := fun h0 => ht (by
        rw [← halfPow_sq (w.2.1 k).2, h0]
        simp)
      rcases b with _ | _ <;> rcases b' with _ | _ <;>
        simp only [specialValue, Bool.false_eq_true, if_false, if_true] at h'
      · rfl
      · exact absurd (self_eq_neg.1 h') hne
      · exact absurd (self_eq_neg.1 h'.symm) hne
      · rfl

omit hw in
/-- The model of the source of a cut disc is itself its own source. -/
theorem pieceSource_self {p : Cut F.crit C.nodes} (hp : (pieceDom w p).Nonempty) :
    pieceSource w p = p := by
  obtain ⟨u, hu, -⟩ := hp
  rcases p with j | ⟨k, b⟩
  · rfl
  · simp only [pieceSource, Sum.inr.injEq, Prod.mk.injEq, true_and]
    rcases hu with ht | ⟨-, rfl⟩
    · simp [ht]
    · simp

omit hw in
/-- A point of the middle circle of a collar. -/
def collarPoint (s : Cut F.crit C.nodes) : F.core :=
  ⟨(F.coord (.inl s)).symm (3 / 2), F.collar_subset_core s (F.symm_mem_collar
    (by norm_num) (by norm_num))⟩

/-- A continuous map to a discrete space is constant on a model, with the value that it has on
the collar glued to it. -/
theorem apply_ofPiece_eq {β : Type*} [TopologicalSpace β] [DiscreteTopology β]
    {φ : F.Carrier w hw → β} (hφ : Continuous φ) (y : F.pieces w) (s : Cut F.crit C.nodes)
    (hy : (y : ℂ) - F.shift (pieceSource w s) ∈ pieceDom w (pieceSource w s)) :
    φ (F.ofPiece w hw y) = φ (F.ofCore w hw (F.collarPoint s)) := by
  have hs : ((F.collarPoint s : F.core) : C.carrier) ∈ F.collar s :=
    F.symm_mem_collar (by norm_num) (by norm_num)
  have hglue : F.ofCore w hw (F.collarPoint s) =
      F.ofPiece w hw (F.gluingMap w hw (F.collarPoint s)) :=
    (F.ofCore_eq_ofPiece w hw).2 ⟨⟨s, hs⟩, rfl⟩
  rw [hglue]
  set S : Set ↥(F.pieces w) :=
    {y | (y : ℂ) - F.shift (pieceSource w s) ∈ pieceDom w (pieceSource w s)} with hS
  have hpre : IsPreconnected S := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have e : Subtype.val '' S =
        (fun u => F.shift (pieceSource w s) + u) '' pieceDom w (pieceSource w s) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, add_sub_cancel _ _⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨⟨_, shift_add_mem hu⟩, ?_, rfl⟩
        change F.shift (pieceSource w s) + u - F.shift (pieceSource w s) ∈
          pieceDom w (pieceSource w s)
        rwa [add_sub_cancel_left]
    exact (congrArg IsPreconnected e).mpr
      ((isPreconnected_pieceDom hw _).image _ (by fun_prop))
  exact hpre.constant (hφ.comp (F.model w hw).continuous_inr).continuousOn hy
    (F.gluingMap_mem_edge w hw hs).1

/-- A point of a model lies in the component of the collar glued to it. -/
theorem connectedComponents_ofPiece (y : F.pieces w) (s : Cut F.crit C.nodes)
    (hy : (y : ℂ) - F.shift (pieceSource w s) ∈ pieceDom w (pieceSource w s)) :
    ConnectedComponents.mk (F.ofPiece w hw y) =
      ConnectedComponents.mk (F.ofCore w hw (F.collarPoint s)) := by
  have := F.riemannSurface_carrier w hw
  have : LocallyConnectedSpace (F.Carrier w hw) :=
    ChartedSpace.locallyConnectedSpace ℂ (F.Carrier w hw)
  exact F.apply_ofPiece_eq w hw ConnectedComponents.continuous_coe y s hy

/-- The components of the glued surface are the images of those of `C`, with each cut disc in the
component of its collar. -/
theorem exists_componentMap :
    ∃ Φ : ConnectedComponents C.carrier → ConnectedComponents (F.Carrier w hw), Surjective Φ ∧
      (∀ x : F.core, ConnectedComponents.mk (F.ofCore w hw x) = Φ (x : C.carrier)) ∧
      ∀ s, ConnectedComponents.mk (F.specialPoint w hw s) = Φ (F.center (.inl s)) := by
  have := F.riemannSurface_carrier w hw
  have : LocallyConnectedSpace (F.Carrier w hw) :=
    ChartedSpace.locallyConnectedSpace ℂ (F.Carrier w hw)
  have hne : ∀ v : ConnectedComponents C.carrier, ∃ x : F.core, ((x : C.carrier) :
      ConnectedComponents C.carrier) = v := by
    intro v
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe v
    obtain ⟨x, hx⟩ := (F.isConnected_component_inter_core a).nonempty
    exact ⟨x, ConnectedComponents.coe_eq_coe'.2 hx⟩
  choose pt hpt using hne
  set Φ := fun v => ConnectedComponents.mk (F.ofCore w hw (pt v))
  have hΦ : ∀ x : F.core, ConnectedComponents.mk (F.ofCore w hw x) = Φ (x : C.carrier) := by
    intro x
    exact (F.isConnected_component_inter_core (x : C.carrier)).isPreconnected.constant
      (ConnectedComponents.continuous_coe.comp (F.model w hw).continuous_inl).continuousOn
      mem_connectedComponent (ConnectedComponents.coe_eq_coe'.1 (hpt _))
  refine ⟨Φ, ?_, hΦ, fun s => ?_⟩
  · intro K
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨x | y, rfl⟩ := (F.model w hw).surjective_proj p
    · exact ⟨_, (hΦ x).symm⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.1 y.2
      have hq' := F.pieceSource_self w ⟨_, hq⟩
      exact ⟨_, ((F.connectedComponents_ofPiece w hw y q (by rwa [hq'])).trans (hΦ _)).symm⟩
  · have h : (((F.collarPoint s : F.core) : C.carrier) : ConnectedComponents C.carrier) =
        F.center (.inl s) := by
      refine ConnectedComponents.coe_eq_coe'.2
        (((convex_closedBall (0 : ℂ) 2).isPreconnected.image _
        ((F.coord (.inl s)).continuousOn_symm.mono
          (F.closedBall_subset _))).subset_connectedComponent
        ⟨0, mem_closedBall_self (by norm_num), rfl⟩ ⟨3 / 2, ?_, rfl⟩)
      simp only [mem_closedBall_zero_iff]
      norm_num
    rw [← h, ← hΦ]
    exact F.connectedComponents_ofPiece w hw _ s (by
      simp only [specialPiece, add_sub_cancel_left]
      exact (specialValue_mem hw s).1)

/-- The model curve with the kept nodes glued is connected. -/
theorem connectedSpace_glued {m : ℕ} (node : Fin m → F.Carrier w hw × F.Carrier w hw)
    (hnode : ∀ k : F.keptNode w, ∃ l, node l =
      (F.specialPoint w hw (.inr (k.1, false)), F.specialPoint w hw (.inr (k.1, true)))) :
    ConnectedSpace (Quot fun a b => ∃ l, node l = (a, b)) := by
  have := C.connected
  have hne : Nonempty (Quot fun a b => ∃ l, node l = (a, b)) :=
    ⟨Quot.mk _ (F.ofPiece w hw (F.somePiece w hw))⟩
  refine connectedSpace_iff_univ.2 ⟨univ_nonempty,
    isPreconnected_of_forall_constant fun f hf a _ b _ => ?_⟩
  rw [continuousOn_univ] at hf
  set φ := fun p : F.Carrier w hw => f (Quot.mk _ p)
  have hφ : Continuous φ := hf.comp continuous_quot_mk
  obtain ⟨ψ, hψ, hψφ, hdisc⟩ :=
    F.exists_extension (φ ∘ F.ofCore w hw) (hφ.comp (F.model w hw).continuous_inl)
  have hcol : ∀ s, ψ (F.center (.inl s)) = φ (F.specialPoint w hw s) := by
    intro s
    rw [specialPoint, F.apply_ofPiece_eq w hw hφ _ s (by
      simp only [specialPiece, add_sub_cancel_left]
      exact (specialValue_mem hw s).1), ← hdisc s (3 / 2) (by norm_num)]
    exact hψφ (F.collarPoint s)
  have hcompat : ∀ x y, (∃ k, C.node k = (x, y)) → ψ x = ψ y := by
    rintro x y ⟨k, hk⟩
    have hx : F.center (.inl (.inr (k, false))) = x := by
      rw [center, F.coord_branch, hk]; rfl
    have hy : F.center (.inl (.inr (k, true))) = y := by
      rw [center, F.coord_branch, hk]; rfl
    rw [← hx, ← hy, hcol, hcol]
    by_cases ht : (w.2.1 k).2 = 0
    · obtain ⟨l, hl⟩ := hnode ⟨k, ht⟩
      exact congrArg f (Quot.sound ⟨l, hl⟩)
    · have he : pieceSource w (.inr (k, true)) = (.inr (k, false) : Cut F.crit C.nodes) := by
        simp [pieceSource, ht]
      have he' : pieceSource w (.inr (k, false)) = (.inr (k, false) : Cut F.crit C.nodes) := by
        simp [pieceSource]
      have hy := (specialValue_mem hw (F := F) (.inr (k, true))).1
      rw [specialPoint, specialPoint, F.apply_ofPiece_eq w hw hφ (F.specialPiece w hw _)
        (.inr (k, false)) (by simp only [specialPiece, add_sub_cancel_left]
                              exact (specialValue_mem hw _).1),
        F.apply_ofPiece_eq w hw hφ (F.specialPiece w hw (.inr (k, true))) (.inr (k, false)) (by
          simp only [specialPiece, he, he', add_sub_cancel_left]
          rwa [he] at hy)]
  have hlift : Continuous (Quot.lift ψ hcompat) := continuous_quot_lift hcompat hψ
  have hconst : ∀ x y : C.carrier, ψ x = ψ y := fun x y =>
    isPreconnected_univ.constant hlift.continuousOn (x := Quot.mk _ x) (y := Quot.mk _ y)
      (mem_univ _) (mem_univ _)
  have key : ∀ p : F.Carrier w hw, φ p = ψ (F.collarPoint (.inl ⟨0, F.crit_pos⟩) : F.core) := by
    intro p
    obtain ⟨x | y, rfl⟩ := (F.model w hw).surjective_proj p
    · exact (hψφ x).symm.trans (hconst _ _)
    · obtain ⟨q, hq⟩ := mem_iUnion.1 y.2
      have hq' := F.pieceSource_self w ⟨_, hq⟩
      exact (F.apply_ofPiece_eq w hw hφ y q (by rwa [hq'])).trans
        ((hψφ (F.collarPoint q)).symm.trans (hconst _ _))
  induction a using Quot.ind with
  | mk a => induction b using Quot.ind with
    | mk b => exact (key a).trans (key b).symm

end CoverDiscs

end StableMappingClass.Moduli
