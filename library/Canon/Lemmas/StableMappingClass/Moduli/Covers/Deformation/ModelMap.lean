/-
The map from one model curve, discs at the nodes removed, to a nearby one.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.BranchMap
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.MarkMove
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Patches
import Canon.Lemmas.Manifold.OpenGluingDesc

/-!
# The map of model curves

Maps of the models and a move of the marks of the core fit together to a map between the
normalisations of two model curves.  Away from small discs at the nodes it is an embedding of
small dilatation, and it misses only the necks.

## Main definitions

* `CoverDiscs.IsModelMove`: the maps of the models and of the core that are fitted together.
* `CoverDiscs.modelMap`, `CoverDiscs.movedSet`.

## Main results

* `CoverDiscs.IsModelMove.injOn_modelMap`, `CoverDiscs.IsModelMove.exists_eq_modelMap`.
* `CoverDiscs.IsModelMove.contMDiffAt_hasDilatationLE`.
* `CoverDiscs.eventually_isModelMove`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- Maps of the models, the identity round the nodes that are not smoothed at `w₀`, and of the
core, moving only the marks, all of dilatation at most `ε`. -/
structure IsModelMove (w₀ w : Param F.crit C.nodes n) (r ε : ℝ)
    (G : Cut F.crit C.nodes → ℂ ≃ₜ ℂ) (Φ : C.carrier → C.carrier) : Prop where
  smallBase : ‖w₀‖ < 1 / 8
  small : ‖w‖ < 1 / 8
  radius_pos : 0 < r
  radius_le : r ≤ 1 / 2
  node_small : ∀ k, (w₀.2.1 k).2 = 0 → ‖(w.2.1 k).2‖ < r * r
  smoothed : ∀ k, (w.2.1 k).2 = 0 → (w₀.2.1 k).2 = 0
  piece_smooth : ∀ p, ContDiff ℝ 1 (G p) ∧ HasDilatationLE (G p) univ ε
  piece_id : ∀ p, IsNodeAt w₀ p → ∀ u, ‖u‖ ≤ 1 / 2 → G p u = u
  piece_band : ∀ p, ∀ u ∈ modelDomain w₀ r p, 5 / 4 ≤ pieceRadius w₀ p u →
    pieceSource w (fromSide w₀ p u) = pieceSource w p ∧
      modelFlip w p (G p u) = toPiece w (fromSide w₀ p u) (fromPiece w₀ p u)
  piece_mem : ∀ p, ∀ u ∈ modelDomain w₀ r p, modelFlip w p (G p u) ∈ pieceDom w (pieceSource w p)
  piece_cover : ∀ q, ∀ y ∈ pieceDom w q, pieceRadius w q y ≤ 3 / 2 →
    (∃ p, ∃ u ∈ modelDomain w₀ r p, pieceSource w p = q ∧ modelFlip w p (G p u) = y) ∨
      ∃ k b, (w₀.2.1 k).2 = 0 ∧ q = .inr (k, b) ∧ ‖y‖ < r ∧
        ((w.2.1 k).2 = 0 ∨ ‖(w.2.1 k).2‖ < r * ‖y‖)
  piece_inj : ∀ p p', ∀ u ∈ modelDomain w₀ r p, ∀ u' ∈ modelDomain w₀ r p',
    pieceSource w p = pieceSource w p' →
      modelFlip w p (G p u) = modelFlip w p' (G p' u') → p = p' ∧ u = u'
  core_bijective : Bijective Φ
  core_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ ∧ HasDilatationLE Φ univ ε
  core_fixed : ∀ x, Φ x = x ∨ ∃ i, x ∈ F.markDisc i ∧ Φ x ∈ F.markDisc i
  core_mark : ∀ i, Φ ((F.coord (.inr i)).symm (w₀.2.2 i)) = (F.coord (.inr i)).symm (w.2.2 i)

variable {F}

/-- For parameters near `w₀` there are maps to fit together. -/
theorem eventually_isModelMove {w₀ : Param F.crit C.nodes n} (hw₀ : ‖w₀‖ < 1 / 8) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 w₀, ∃ G Φ, F.IsModelMove w₀ w r ε G Φ := by
  have hk : ∀ᶠ w in 𝓝 w₀, ∀ k, ((w₀.2.1 k).2 = 0 → ‖(w.2.1 k).2‖ < r * r) ∧
      ((w.2.1 k).2 = 0 → (w₀.2.1 k).2 = 0) := by
    refine eventually_all.2 fun k => ?_
    have h₁ : Continuous fun w : Param F.crit C.nodes n => (w.2.1 k).2 := by fun_prop
    by_cases ht : (w₀.2.1 k).2 = 0
    · filter_upwards [h₁.norm.continuousAt.eventually_lt_const
        (show ‖(w₀.2.1 k).2‖ < r * r by rw [ht, norm_zero]; positivity)] with w hw
      exact ⟨fun _ => hw, fun _ => ht⟩
    · filter_upwards [h₁.continuousAt.eventually_ne ht] with w hw
      exact ⟨fun h => absurd h ht, fun h => absurd h hw⟩
  filter_upwards [eventually_modelMaps hw₀ hr hr' hε, F.eventually_markMove hw₀ hε,
    eventually_norm_lt_of_lt hw₀, hk] with w ⟨G, h₁, h₂, h₃, h₄, h₅, h₆⟩
      ⟨Φ, k₁, k₂, k₃, k₄, k₅⟩ hw hk
  exact ⟨G, Φ, hw₀, hw, hr, hr', fun k => (hk k).1, fun k => (hk k).2, h₁, h₂, h₃, h₄, h₅, h₆,
    k₁, ⟨k₂, k₃⟩, k₄, k₅⟩

variable (F) in
/-- A model carried to the model of the new parameter. -/
def movePiece (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8)
    (G : Cut F.crit C.nodes → ℂ ≃ₜ ℂ) (p : Cut F.crit C.nodes) (u : ℂ) : F.Carrier w hw :=
  F.piecePatch w hw (pieceSource w p) (modelFlip w p (G p u))

variable (F) in
/-- A point of the models side by side, carried to the new curve. -/
def movePieces {w₀ : Param F.crit C.nodes n} (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8)
    (G : Cut F.crit C.nodes → ℂ ≃ₜ ℂ) (y : F.pieces w₀) : F.Carrier w hw :=
  F.movePiece w hw G (mem_iUnion.1 y.2).choose (y - F.shift (mem_iUnion.1 y.2).choose)

open scoped Classical in
variable (F) in
/-- A point of the core carried to the new curve. -/
def moveCore (w₀ : Param F.crit C.nodes n) (hw₀ : ‖w₀‖ < 1 / 8) (w : Param F.crit C.nodes n)
    (hw : ‖w‖ < 1 / 8) (G : Cut F.crit C.nodes → ℂ ≃ₜ ℂ) (Φ : C.carrier → C.carrier)
    (x : F.core) : F.Carrier w hw :=
  if ∃ s, (x : C.carrier) ∈ F.collar s then F.movePieces w hw G (F.gluingMap w₀ hw₀ x)
  else F.corePatch w hw (Φ x)

variable (F) in
/-- The map of the two curves. -/
def modelMap (w₀ : Param F.crit C.nodes n) (hw₀ : ‖w₀‖ < 1 / 8) (w : Param F.crit C.nodes n)
    (hw : ‖w‖ < 1 / 8) (G : Cut F.crit C.nodes → ℂ ≃ₜ ℂ) (Φ : C.carrier → C.carrier) :
    F.Carrier w₀ hw₀ → F.Carrier w hw :=
  (F.model w₀ hw₀).desc (F.moveCore w₀ hw₀ w hw G Φ) (F.movePieces w hw G)

variable (F) in
/-- What is moved: the complement of the discs of radius `r` at the nodes not smoothed. -/
def movedSet (w₀ : Param F.crit C.nodes n) (hw₀ : ‖w₀‖ < 1 / 8) (r : ℝ) :
    Set (F.Carrier w₀ hw₀) :=
  {y | ∀ p, IsNodeAt w₀ p → y ∉ F.piecePatch w₀ hw₀ p '' ball 0 r}

namespace IsModelMove

variable {w₀ w : Param F.crit C.nodes n} {r ε : ℝ} {G : Cut F.crit C.nodes → ℂ ≃ₜ ℂ}
  {Φ : C.carrier → C.carrier} (hM : F.IsModelMove w₀ w r ε G Φ)
include hM

/-- On a model the map is the map of the model. -/
theorem modelMap_piece {p : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ pieceDom w₀ p) :
    F.modelMap w₀ hM.smallBase w hM.small G Φ (F.piecePatch w₀ hM.smallBase p u) =
      F.movePiece w hM.small G p u := by
  have hc : ∀ x ∈ (F.model w₀ hM.smallBase).U, F.moveCore w₀ hM.smallBase w hM.small G Φ x =
      F.movePieces w hM.small G ((F.model w₀ hM.smallBase).σ x) := fun x hx => if_pos hx
  rw [F.piecePatch_apply w₀ hM.smallBase hu, modelMap]
  refine ((F.model w₀ hM.smallBase).desc_inr hc _).trans ?_
  set y : F.pieces w₀ := ⟨F.shift p + u, shift_add_mem hu⟩
  have hy := (mem_iUnion.1 y.2).choose_spec
  have hp : (mem_iUnion.1 y.2).choose = p :=
    piece_unique hM.smallBase hy (by rwa [add_sub_cancel_left] : (y : ℂ) - F.shift p ∈ _)
  rw [movePieces, hp]
  exact congrArg _ (add_sub_cancel_left _ _)

/-- A point of a collar or of a core disc at a mark is carried to one. -/
theorem core_mem_iff (x : C.carrier) :
    (Φ x ∈ F.core ↔ x ∈ F.core) ∧ ∀ s, (x ∈ F.collar s ∨ Φ x ∈ F.collar s) → Φ x = x := by
  rcases hM.core_fixed x with h | ⟨i, h₁, h₂⟩
  · rw [h]
    exact ⟨Iff.rfl, fun _ _ => rfl⟩
  · obtain ⟨hsub, hd⟩ := F.markDisc_subset i
    exact ⟨iff_of_true (hsub h₂) (hsub h₁), fun s hs => hs.elim
      (fun h => absurd h (disjoint_left.1 (hd s) h₁))
      fun h => absurd h (disjoint_left.1 (hd s) h₂)⟩

/-- A disc at a node is a model. -/
theorem node_mem_pieceDom {p : Cut F.crit C.nodes} (hp : IsNodeAt w₀ p) {u : ℂ}
    (hu : ‖u‖ ≤ r) : u ∈ pieceDom w₀ p ∧ pieceRadius w₀ p u < 1 := by
  obtain ⟨k, b, rfl, ht⟩ := hp
  have h : pieceRadius w₀ (.inr (k, b)) u < 1 := by
    simp only [pieceRadius, ht, zero_div, add_zero]
    have := (Param.norm_node_lt hM.smallBase k).1
    have := hM.radius_le
    linarith [norm_add_le u (w₀.2.1 k).1]
  exact ⟨⟨Or.inl ht, h.trans one_lt_two⟩, h⟩

/-- Outside radius `1` a model is moved. -/
theorem mem_modelDomain {p : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ pieceDom w₀ p)
    (h1 : 1 < pieceRadius w₀ p u) : u ∈ modelDomain w₀ r p := by
  refine ⟨hu, fun hp => ?_⟩
  by_contra h
  exact ((hM.node_mem_pieceDom hp (not_le.1 h).le).2.trans h1).false

/-- A collar is carried by the transition, beyond radius `5 / 4`. -/
theorem movePiece_toPiece {s : Cut F.crit C.nodes} {z : ℂ} (h₁ : 5 / 4 ≤ ‖z‖) (h₂ : ‖z‖ < 2) :
    toPiece w₀ s z ∈ modelDomain w₀ r (pieceSource w₀ s) ∧
      pieceSource w (pieceSource w₀ s) = pieceSource w s ∧
      modelFlip w (pieceSource w₀ s) (G (pieceSource w₀ s) (toPiece w₀ s z)) = toPiece w s z := by
  have hz : 1 < ‖z‖ := by linarith
  have hR := pieceRadius_toPiece hM.smallBase s hz
  have hu := hM.mem_modelDomain (toPiece_mem hM.smallBase s hz h₂) (by rwa [hR])
  obtain ⟨e₁, e₂⟩ := hM.piece_band _ _ hu (by rwa [hR])
  obtain ⟨f₁, f₂⟩ := from_toPiece hM.smallBase s hz
  rw [f₁] at e₁
  rw [f₁, f₂] at e₂
  exact ⟨hu, e₁.symm, e₂⟩

/-- On the core, off the inner halves of the collars, only the marks move. -/
theorem modelMap_core {x : C.carrier} (hx : x ∈ F.core)
    (hs : ∀ s, x ∈ F.collar s → 5 / 4 ≤ ‖F.coord (.inl s) x‖) :
    F.modelMap w₀ hM.smallBase w hM.small G Φ (F.corePatch w₀ hM.smallBase x) =
      F.corePatch w hM.small (Φ x) := by
  by_cases h : ∃ s, x ∈ F.collar s
  · obtain ⟨s, hxs⟩ := h
    obtain ⟨-, h₁, h₂, -⟩ := F.mem_collar hxs
    obtain ⟨hu, e₁, e₂⟩ := hM.movePiece_toPiece (hs s hxs) h₂
    rw [F.corePatch_of_mem_collar w₀ hM.smallBase hxs, hM.modelMap_piece hu.1, movePiece, e₁, e₂,
      (hM.core_mem_iff x).2 s (Or.inl hxs), F.corePatch_of_mem_collar w hM.small hxs]
  · rw [F.corePatch_apply w₀ hM.smallBase hx]
    exact (Manifold.OpenGluing.desc_inl _ _ _ _).trans (if_neg h)

/-- A point of the moved set is in the moved part of a model or in the core outside the collars. -/
theorem exists_of_mem_movedSet {y : F.Carrier w₀ hM.smallBase}
    (hy : y ∈ F.movedSet w₀ hM.smallBase r) :
    (∃ p, ∃ u ∈ modelDomain w₀ r p, F.piecePatch w₀ hM.smallBase p u = y) ∨
      ∃ x ∈ F.core, (∀ s, x ∉ F.collar s) ∧ F.corePatch w₀ hM.smallBase x = y := by
  refine (F.exists_patch w₀ hM.smallBase y).imp_left ?_
  rintro ⟨p, u, hu, rfl⟩
  exact ⟨p, u, ⟨hu, fun hp => not_lt.1 fun h => hy p hp ⟨u, mem_ball_zero_iff.2 h, rfl⟩⟩, rfl⟩

/-- The moved part of a model and the core are moved. -/
theorem mem_movedSet :
    (∀ p, ∀ u ∈ modelDomain w₀ r p,
      F.piecePatch w₀ hM.smallBase p u ∈ F.movedSet w₀ hM.smallBase r) ∧
    ∀ x ∈ F.core, F.corePatch w₀ hM.smallBase x ∈ F.movedSet w₀ hM.smallBase r := by
  refine ⟨fun p u hu q hq => ?_, fun x hx q hq => ?_⟩ <;> rintro ⟨v, hv, e⟩ <;>
    rw [mem_ball_zero_iff] at hv
  · obtain ⟨rfl, rfl⟩ :=
      F.piecePatch_inj w₀ hM.smallBase (hM.node_mem_pieceDom hq hv.le).1 hu.1 e
    exact (hu.2 hq).not_gt hv
  · obtain ⟨s, hs, rfl, rfl⟩ := (F.corePatch_eq_piecePatch_iff w₀ hM.smallBase hx
      (hM.node_mem_pieceDom hq hv.le).1).1 e.symm
    obtain ⟨-, h₁, -, -⟩ := F.mem_collar hs
    have := (hM.node_mem_pieceDom hq hv.le).2
    rw [pieceRadius_toPiece hM.smallBase s h₁] at this
    linarith

/-- The image of the core outside the collars is there, and models do not reach it. -/
theorem movePiece_ne {x : C.carrier} (hx : x ∈ F.core) (hs : ∀ s, x ∉ F.collar s)
    {q : Cut F.crit C.nodes} {v : ℂ} (hv : v ∈ pieceDom w q) :
    F.corePatch w hM.small (Φ x) ≠ F.piecePatch w hM.small q v := by
  intro e
  obtain ⟨s, hs', -, -⟩ := (F.corePatch_eq_piecePatch_iff w hM.small
    ((hM.core_mem_iff x).1.2 hx) hv).1 e
  exact hs s ((hM.core_mem_iff x).2 s (Or.inr hs') ▸ hs')

/-- The map is injective on what is moved. -/
theorem injOn_modelMap :
    InjOn (F.modelMap w₀ hM.smallBase w hM.small G Φ) (F.movedSet w₀ hM.smallBase r) := by
  intro y hy y' hy' e
  rcases hM.exists_of_mem_movedSet hy with ⟨p, u, hu, rfl⟩ | ⟨x, hx, hs, rfl⟩ <;>
    rcases hM.exists_of_mem_movedSet hy' with ⟨p', u', hu', rfl⟩ | ⟨x', hx', hs', rfl⟩
  · rw [hM.modelMap_piece hu.1, hM.modelMap_piece hu'.1] at e
    obtain ⟨e₁, e₂⟩ := F.piecePatch_inj w hM.small (hM.piece_mem p u hu) (hM.piece_mem p' u' hu') e
    obtain ⟨rfl, rfl⟩ := hM.piece_inj p p' u hu u' hu' e₁ e₂
    rfl
  · rw [hM.modelMap_piece hu.1, hM.modelMap_core hx' fun s h => absurd h (hs' s)] at e
    exact absurd e.symm (hM.movePiece_ne hx' hs' (hM.piece_mem p u hu))
  · rw [hM.modelMap_piece hu'.1, hM.modelMap_core hx fun s h => absurd h (hs s)] at e
    exact absurd e (hM.movePiece_ne hx hs (hM.piece_mem p' u' hu'))
  · rw [hM.modelMap_core hx fun s h => absurd h (hs s),
      hM.modelMap_core hx' fun s h => absurd h (hs' s)] at e
    have hΦ : ∀ {z}, z ∈ F.core → Φ z ∈ (F.corePatch w hM.small).source := fun {z} hz => by
      rw [source_corePatch]
      exact (hM.core_mem_iff z).1.2 hz
    obtain rfl := hM.core_bijective.1 ((F.corePatch w hM.small).injOn (hΦ hx) (hΦ hx') e)
    rfl

/-- Only the necks are missed. -/
theorem exists_eq_modelMap (y : F.Carrier w hM.small) :
    (∃ x ∈ F.movedSet w₀ hM.smallBase r, F.modelMap w₀ hM.smallBase w hM.small G Φ x = y) ∨
      ∃ k b v, (w₀.2.1 k).2 = 0 ∧ v ∈ pieceDom w (.inr (k, b)) ∧
        F.piecePatch w hM.small (.inr (k, b)) v = y ∧ ‖v‖ < r ∧
        ((w.2.1 k).2 = 0 ∨ ‖(w.2.1 k).2‖ < r * ‖v‖) := by
  rcases F.exists_patch w hM.small y with ⟨q, v, hv, rfl⟩ | ⟨x', hx', hs, rfl⟩
  · rcases le_or_gt (pieceRadius w q v) (3 / 2) with h | h
    · rcases hM.piece_cover q v hv h with ⟨p, u, hu, rfl, rfl⟩ | ⟨k, b, ht, rfl, h'⟩
      · exact Or.inl ⟨_, hM.mem_movedSet.1 p u hu, hM.modelMap_piece hu.1⟩
      · exact Or.inr ⟨k, b, v, ht, hv, rfl, h'⟩
    · obtain ⟨e₁, e₂, e₃⟩ := to_fromPiece hM.small hv.1 (by linarith)
      have hz : 5 / 4 ≤ ‖fromPiece w q v‖ := by rw [e₃]; linarith
      have hz2 : ‖fromPiece w q v‖ < 2 := e₃.trans_lt hv.2
      obtain ⟨hu, f₁, f₂⟩ := hM.movePiece_toPiece (s := fromSide w q v) hz hz2
      refine Or.inl ⟨_, hM.mem_movedSet.1 _ _ hu, ?_⟩
      rw [hM.modelMap_piece hu.1, movePiece, f₁, f₂, e₁, e₂]
  · obtain ⟨x, rfl⟩ := hM.core_bijective.2 x'
    have hxs : ∀ s, x ∉ F.collar s := fun s h =>
      hs s (by rwa [(hM.core_mem_iff x).2 s (Or.inl h)])
    have hx := (hM.core_mem_iff x).1.1 hx'
    exact Or.inl ⟨_, hM.mem_movedSet.2 x hx, hM.modelMap_core hx fun s h => absurd h (hxs s)⟩

/-- The flip is only made off the centre. -/
theorem flip_ne_zero {p : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ modelDomain w₀ r p) :
    (∀ k, p = .inr (k, true) → (w.2.1 k).2 ≠ 0 → G p u ≠ 0) ∧
      (IsNodeAt w₀ p → r ≤ ‖G p u‖) := by
  have hout : IsNodeAt w₀ p → r ≤ ‖G p u‖ := fun hp => not_lt.1 fun h => by
    have h' := hM.piece_id p hp (G p u) (h.le.trans hM.radius_le)
    rw [(G p).injective h'] at h
    exact (hu.2 hp).not_gt h
  refine ⟨fun k hk ht h0 => ?_, hout⟩
  subst hk
  rcases hu.1.1 with h | ⟨-, h⟩
  · have := hout ⟨k, true, rfl, h⟩
    rw [h0, norm_zero] at this
    exact this.not_gt hM.radius_pos
  · exact Bool.noConfusion h

/-- The map has small dilatation on what is moved. -/
theorem contMDiffAt_hasDilatationLE {y : F.Carrier w₀ hM.smallBase}
    (hy : y ∈ F.movedSet w₀ hM.smallBase r) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (F.modelMap w₀ hM.smallBase w hM.small G Φ) y ∧
      HasDilatationLE (F.modelMap w₀ hM.smallBase w hM.small G Φ) {y} ε := by
  have := F.riemannSurface_carrier w₀ hM.smallBase
  have := F.riemannSurface_carrier w hM.small
  obtain ⟨hP₀, hK₀⟩ := F.mdifferentiableOn_patches w₀ hM.smallBase
  obtain ⟨hP, hK⟩ := F.mdifferentiableOn_patches w hM.small
  rcases hM.exists_of_mem_movedSet hy with ⟨p, u, hu, rfl⟩ | ⟨x, hx, hs, rfl⟩
  · obtain ⟨hG, hdil⟩ := hM.piece_smooth p
    have hne := (hM.flip_ne_zero hu).1
    have hflip : ∃ T : ℂ → ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (modelFlip w p) (G p u) ∧
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) T (modelFlip w p (G p u)) ∧
        T ∘ modelFlip w p =ᶠ[𝓝 (G p u)] id := by
      by_cases hfl : ∃ k, p = .inr (k, true) ∧ (w.2.1 k).2 ≠ 0
      · obtain ⟨k, rfl, ht⟩ := hfl
        have e : modelFlip w (.inr (k, true) : Cut F.crit C.nodes) =
            fun v => (w.2.1 k).2 / v := by
          funext v
          simp [modelFlip, ht]
        have h0 := hne k rfl ht
        rw [e]
        refine ⟨fun v => (w.2.1 k).2 / v, ?_, ?_, ?_⟩
        · exact mdifferentiableAt_iff_differentiableAt.2
            ((differentiableAt_const _).div differentiableAt_id h0)
        · exact mdifferentiableAt_iff_differentiableAt.2
            ((differentiableAt_const _).div differentiableAt_id (div_ne_zero ht h0))
        · filter_upwards [isOpen_ne.mem_nhds h0] with v hv
          exact div_div_cancel₀ ht
      · have e : modelFlip w p = id := funext fun v =>
          modelFlip_of_ne (fun k hk => not_not.1 fun ht => hfl ⟨k, hk, ht⟩) v
        rw [e]
        exact ⟨id, mdifferentiableAt_id, mdifferentiableAt_id, EventuallyEq.rfl⟩
    obtain ⟨T, hT₁, hT₂, hT₃⟩ := hflip
    have hGu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G p) u :=
      hG.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero
    have hFc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (modelFlip w p) (G p u) := by
      refine ((contMDiffAt_iff_contDiffAt).2 ?_)
      by_cases hfl : ∃ k, p = .inr (k, true) ∧ (w.2.1 k).2 ≠ 0
      · obtain ⟨k, rfl, ht⟩ := hfl
        refine ((contDiffAt_const (c := (w.2.1 k).2)).mul 
          (contDiffAt_inv ℝ (hne k rfl ht))).congr_of_eventuallyEq
          (Eventually.of_forall fun v => ?_)
        simp only [modelFlip, ne_eq, ht, not_false_eq_true, and_self, if_true, div_eq_mul_inv]
      · exact contDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun v =>
          modelFlip_of_ne (fun k hk => not_not.1 fun ht => hfl ⟨k, hk, ht⟩) v)
    have hA := HasDilatationLE.comp (k := modelFlip w p) (h := G p) (K := {u}) (δ := 0)
      (hasDilatationLE_of_leftInverse (g := T) le_rfl
        (fun v hv => by rw [image_singleton, mem_singleton_iff] at hv; exact hv ▸ hT₁)
        (fun v hv => by rw [image_singleton, mem_singleton_iff] at hv; exact hv ▸ hT₂)
        fun v hv => by rw [image_singleton, mem_singleton_iff] at hv; exact hv ▸ hT₃)
      (hdil.mono (subset_univ _) le_rfl)
      (fun v hv => by rw [mem_singleton_iff] at hv; exact hv ▸ hGu)
      (fun v hv => by
        rw [mem_singleton_iff] at hv
        exact hv ▸ hFc.mdifferentiableAt one_ne_zero) (by simp)
    refine contMDiffAt_hasDilatationLE_of_coordinates (hP₀ p) (hP (pieceSource w p))
      (A := modelFlip w p ∘ G p) (by rw [source_piecePatch]; exact hu.1)
      (by rw [source_piecePatch]; exact hM.piece_mem p u hu)
      (hFc.comp u hG.contMDiff.contMDiffAt) ?_ (hA.mono Subset.rfl (by simp))
    filter_upwards [(isOpen_pieceDom w₀ p).mem_nhds hu.1] with v hv
    exact hM.modelMap_piece hv
  · refine contMDiffAt_hasDilatationLE_of_coordinates hK₀ hK (A := Φ)
      (by rw [source_corePatch]; exact hx)
      (by rw [source_corePatch]; exact (hM.core_mem_iff x).1.2 hx)
      hM.core_smooth.1.contMDiffAt ?_ (hM.core_smooth.2.mono (subset_univ _) le_rfl)
    have hU : IsOpen (⋃ s : Cut F.crit C.nodes,
        (F.coord (.inl s)).symm '' closedBall 0 (5 / 4))ᶜ :=
      (isClosed_iUnion_of_finite fun s =>
        (F.isCompact_closedDisc _ (by norm_num)).isClosed).isOpen_compl
    have hxU : x ∈ (⋃ s : Cut F.crit C.nodes,
        (F.coord (.inl s)).symm '' closedBall 0 (5 / 4))ᶜ := fun h => by
      obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 h
      rw [mem_closedBall_zero_iff] at hz
      exact hs s (F.symm_mem_collar ((F.symm_mem_core_iff (by linarith)).1 hx rfl)
        (by linarith))
    filter_upwards [hU.mem_nhds hxU, F.core.isOpen.mem_nhds hx] with v hv hvc
    refine hM.modelMap_core hvc fun s hvs => not_lt.1 fun h => hv (mem_iUnion.2
      ⟨s, _, mem_closedBall_zero_iff.2 h.le, (F.mem_collar hvs).2.2.2⟩)

end IsModelMove

end StableMappingClass.Moduli.CoverDiscs
