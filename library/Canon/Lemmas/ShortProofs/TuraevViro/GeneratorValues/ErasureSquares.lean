/-
Erasures in either order and erasures along isomorphisms of decompositions.
-/
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelState
import Canon.Lemmas.StringNet.VertexMoveCells

/-!
# Squares of erasures

Two vertices of valency two with no common edge can be erased in either order, and an
isomorphism of decompositions passes to the decompositions with corresponding cells erased.

## Main definitions

* `CellRelabel.ofDart`: the isomorphism given by a bijection of the darts.

## Main results

* `exists_vertexSquare`: two vertices with no common edge.
* `exists_cellRelabel_vertexErasure`, `exists_cellRelabel_edgeErasure`: isomorphisms passed to
  the erasures.
-/

universe t

noncomputable section

namespace TuraevViro.Excision

open Equiv

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

private theorem sameCycle_apply_iff {α β : Type*} [Finite α] {p : Perm α} {q : Perm β}
    (e : α ≃ β) (h : ∀ x, e (p x) = q (e x)) (x y : α) :
    q.SameCycle (e x) (e y) ↔ p.SameCycle x y := by
  have := Finite.of_equiv α e
  have hn : ∀ n : ℕ, e ((p ^ n) x) = (q ^ n) (e x) := fun n => by
    rw [← Perm.iterate_eq_pow, ← Perm.iterate_eq_pow]
    exact (Function.Semiconj.iterate_right h n).eq x
  refine ⟨fun H => ?_, fun H => ?_⟩ <;> obtain ⟨n, hn'⟩ := H.exists_nat_pow_eq
  · exact ⟨n, by rw [zpow_natCast]; exact e.injective ((hn n).trans hn')⟩
  · exact ⟨n, by rw [zpow_natCast, ← hn, hn']⟩

private def quotientEquiv {X Y Y' : Type*} (f : X → Y) (hf : Function.Surjective f) (g : X → Y')
    (hg : Function.Surjective g) (h : ∀ a b, f a = f b ↔ g a = g b) : Y ≃ Y' :=
  Equiv.ofBijective (fun y => g (Function.surjInv hf y))
    ⟨fun y y' e => by rw [← Function.surjInv_eq hf y, ← Function.surjInv_eq hf y', h]; exact e,
      fun z => by
        obtain ⟨x, rfl⟩ := hg z
        exact ⟨f x, (h _ _).1 (Function.surjInv_eq hf _)⟩⟩

private theorem quotientEquiv_apply {X Y Y' : Type*} {f : X → Y} (hf : Function.Surjective f)
    {g : X → Y'} (hg : Function.Surjective g) (h : ∀ a b, f a = f b ↔ g a = g b) (x : X) :
    quotientEquiv f hf g hg h (f x) = g x :=
  (h _ _).1 (Function.surjInv_eq hf _)

/-- The isomorphism given by a bijection of the darts commuting with the rotation and the
flip. -/
def CellRelabel.ofDart (e : D ≃ D') (hrot : ∀ d, e (M.rot d) = M'.rot (e d))
    (hflip : ∀ d, e (M.flip d) = M'.flip (e d)) : CellRelabel M M' :=
  let hv : ∀ a b, M.vert a = M.vert b ↔ M'.vert (e a) = M'.vert (e b) := fun a b => by
    rw [M.vert_eq_iff, M'.vert_eq_iff, sameCycle_apply_iff e hrot]
  let he : ∀ a b, M.edge a = M.edge b ↔ M'.edge (e a) = M'.edge (e b) := fun a b => by
    rw [M.edge_eq_iff, M'.edge_eq_iff, ← hflip, e.injective.eq_iff, e.injective.eq_iff]
  let hs : ∀ d, e ((M.rot⁻¹ * M.flip) d) = (M'.rot⁻¹ * M'.flip) (e d) := fun d => by
    rw [Perm.mul_apply, Perm.mul_apply, ← hflip, Perm.eq_inv_iff_eq, ← hrot, Perm.inv_def,
      Equiv.apply_symm_apply]
  let hf : ∀ a b, M.face a = M.face b ↔ M'.face (e a) = M'.face (e b) := fun a b => by
    rw [M.face_eq_iff, M'.face_eq_iff, sameCycle_apply_iff e hs]
  { dart := e
    vert := quotientEquiv M.vert M.vert_surjective _ (M'.vert_surjective.comp e.surjective) hv
    edge := quotientEquiv M.edge M.edge_surjective _ (M'.edge_surjective.comp e.surjective) he
    face := quotientEquiv M.face M.face_surjective _ (M'.face_surjective.comp e.surjective) hf
    map_rot := hrot
    map_flip := hflip
    map_vert := fun d => quotientEquiv_apply _ _ hv d
    map_edge := fun d => quotientEquiv_apply _ _ he d
    map_face := fun d => quotientEquiv_apply _ _ hf d }

end TuraevViro.Excision

namespace ShortProofs.TuraevViroExtended

open StringNet
open TuraevViro.Excision (CellRelabel)

variable {D V E F D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D] [Finite D₁] [Finite D₂]
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {κ : D₁ → D} {v : D} {ι : D₂ → D} {d : D}

/-- A vertex of valency two with no edge at an erased one has valency two after the erasure. -/
theorem exists_vertex_off (h : M.IsVertexErasure M₁ κ v) {w : D} (hw : M.rot (M.rot w) = w)
    (hne : M.rot w ≠ w) (hnf : M.rot w ≠ M.flip w) (he₁ : M.edge w ≠ M.edge v)
    (he₂ : M.edge w ≠ M.edge (M.rot v)) (he₃ : M.edge (M.rot w) ≠ M.edge v)
    (he₄ : M.edge (M.rot w) ≠ M.edge (M.rot v)) :
    ∃ w₁, κ w₁ = w ∧ κ (M₁.rot w₁) = M.rot w ∧ κ (M₁.flip w₁) = M.flip w ∧
      κ (M₁.flip (M₁.rot w₁)) = M.flip (M.rot w) ∧ M₁.rot (M₁.rot w₁) = w₁ ∧
      M₁.rot w₁ ≠ w₁ ∧ M₁.rot w₁ ≠ M₁.flip w₁ ∧ isMerged M κ v w₁ = false ∧
      isMerged M κ v (M₁.rot w₁) = false := by
  obtain ⟨w₁, rfl⟩ := h.exists_eq (y := w) (fun e => he₁ (congrArg M.edge e))
    fun e => he₂ (congrArg M.edge e)
  have hnm : ∀ z, M.edge (κ z) ≠ M.edge v → M.edge (κ z) ≠ M.edge (M.rot v) →
      isMerged M κ v z = false ∧ κ (M₁.flip z) = M.flip (κ z) := fun z h₁ h₂ => by
    have h₁' : κ z ≠ M.flip v := fun e => h₁ (by rw [e, M.edge_flip_eq])
    have h₂' : κ z ≠ M.flip (M.rot v) := fun e => h₂ (by rw [e, M.edge_flip_eq])
    refine ⟨?_, h.flip_apply z h₁' h₂'⟩
    rw [Bool.eq_false_iff, Ne, isMerged_eq_true_iff]
    exact fun e => e.elim h₁' h₂'
  have hr := h.rot_apply w₁
  obtain ⟨hm, hf⟩ := hnm w₁ he₁ he₂
  obtain ⟨hm', hf'⟩ := hnm (M₁.rot w₁) (by rw [hr]; exact he₃) (by rw [hr]; exact he₄)
  refine ⟨w₁, rfl, hr, hf, hf'.trans (congrArg M.flip hr), h.injective ?_,
    fun e => hne (by rw [← hr, e]), fun e => hnf (by rw [← hr, e, hf]), hm, hm'⟩
  rw [h.rot_apply, hr, hw]

/-- **Two vertices of valency two with no common edge can be erased in either order.** -/
theorem exists_vertexSquare {ι₁ : D₁ → D} {d₁ : D} {ι₂ : D₂ → D} {d₂ : D}
    (h₁ : M.IsVertexErasure M₁ ι₁ d₁) (h₂ : M.IsVertexErasure M₂ ι₂ d₂)
    (he₁ : M.edge d₂ ≠ M.edge d₁) (he₂ : M.edge d₂ ≠ M.edge (M.rot d₁))
    (he₃ : M.edge (M.rot d₂) ≠ M.edge d₁) (he₄ : M.edge (M.rot d₂) ≠ M.edge (M.rot d₁)) :
    ∃ (P Q G H : Type t) (_ : Finite P) (N : CombinatorialMapB P Q G H)
      (ι₁₂ : P → D₁) (d₁₂ : D₁) (ι₂₁ : P → D₂) (d₂₁ : D₂),
      M₁.IsVertexErasure N ι₁₂ d₁₂ ∧ M₂.IsVertexErasure N ι₂₁ d₂₁ ∧
        (∀ x, ι₁ (ι₁₂ x) = ι₂ (ι₂₁ x)) ∧ ι₂ d₂₁ = d₁ ∧ ι₁ d₁₂ = d₂ ∧
        isMerged M ι₁ d₁ d₁₂ = false ∧ isMerged M ι₁ d₁ (M₁.rot d₁₂) = false := by
  obtain ⟨u, hu, hur, huf, hufr, hu₁, hu₂, hu₃, hum, hum'⟩ :=
    exists_vertex_off h₁ h₂.rot_rot h₂.rot_ne h₂.rot_ne_flip he₁ he₂ he₃ he₄
  obtain ⟨w, hw, hwr, hwf, hwfr, hw₁, hw₂, hw₃, -, -⟩ :=
    exists_vertex_off h₂ h₁.rot_rot h₁.rot_ne h₁.rot_ne_flip he₁.symm he₃.symm he₂.symm he₄.symm
  obtain ⟨P, Q, G, H, _, N, ι₁₂, hN⟩ := M₁.exists_isVertexErasure hu₁ hu₂ hu₃
  have hex : ∀ x, ∃ y, ι₂ y = ι₁ (ι₁₂ x) := fun x => h₂.exists_eq
    (fun e => hN.ne_left x (h₁.injective (e.trans hu.symm)))
    fun e => hN.ne_right x (h₁.injective (e.trans hur.symm))
  choose ι₂₁ hι using hex
  refine ⟨P, Q, G, H, ‹_›, N, ι₁₂, u, ι₂₁, w, hN, ⟨hw₁, hw₂, hw₃, fun x y e => ?_, ?_,
    fun x => ?_, fun x hx hx' => ?_, fun x hx => ?_⟩, fun x => (hι x).symm, hw, hu, hum, hum'⟩
  · exact hN.injective (h₁.injective (by rw [← hι, e, hι]))
  · ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, rfl⟩ (e | e)
      · exact h₁.ne_left (ι₁₂ x) (by rw [← hι, e, hw])
      · exact h₁.ne_right (ι₁₂ x) (by rw [← hι, Set.mem_singleton_iff.1 e, hwr])
    · obtain ⟨z, hz⟩ := h₁.exists_eq (y := ι₂ y)
        (fun e => hy (Or.inl (h₂.injective (e.trans hw.symm))))
        fun e => hy (Or.inr (h₂.injective (e.trans hwr.symm)))
      obtain ⟨x, rfl⟩ := hN.exists_eq (y := z)
        (fun e => h₂.ne_left y (by rw [← hz, e, hu]))
        fun e => h₂.ne_right y (by rw [← hz, e, hur])
      exact ⟨x, h₂.injective (by rw [hι, hz])⟩
  · apply h₂.injective
    rw [hι, hN.rot_apply, h₁.rot_apply, h₂.rot_apply, hι]
  · apply h₂.injective
    have hx₁ : ι₁ (ι₁₂ x) ≠ M.flip d₁ := fun e =>
      hx (h₂.injective (by rw [hι, e, hwf]))
    have hx₂ : ι₁ (ι₁₂ x) ≠ M.flip (M.rot d₁) := fun e =>
      hx' (h₂.injective (by rw [hι, e, hwfr]))
    rw [hι]
    by_cases ha : ι₁₂ x = M₁.flip u
    · rw [hN.flip_apply_flip x ha, hufr, h₂.flip_apply_flip _ (by rw [hι, ha, huf])]
    by_cases hb : ι₁₂ x = M₁.flip (M₁.rot u)
    · rw [hN.flip_apply_flip_rot x hb, huf, h₂.flip_apply_flip_rot _ (by rw [hι, hb, hufr])]
    rw [hN.flip_apply x ha hb, h₁.flip_apply _ hx₁ hx₂, h₂.flip_apply _
      (by rw [hι, ← huf]; exact fun e => ha (h₁.injective e))
      (by rw [hι, ← hufr]; exact fun e => hb (h₁.injective e)), hι]
  · apply h₂.injective
    have hx₁ : ι₁ (ι₁₂ x) = M.flip d₁ := by rw [← hι, hx, hwf]
    have hne : ∀ z, z = d₂ ∨ z = M.rot d₂ → M.flip z ≠ M.flip d₁ := fun z hz e => by
      rcases hz with rfl | rfl
      exacts [he₁ (congrArg M.edge (M.flip.injective e)),
        he₃ (congrArg M.edge (M.flip.injective e))]
    rw [hι, hwfr, hN.flip_apply x
      (fun e => hne _ (Or.inl rfl) (by rw [← hx₁, e, huf]))
      (fun e => hne _ (Or.inr rfl) (by rw [← hx₁, e, hufr])), h₁.flip_apply_flip _ hx₁]

section Relabel

variable {P Q G H P' Q' G' H' : Type t} [Finite P] [Finite P']
  {N : CombinatorialMapB P Q G H} {N' : CombinatorialMapB P' Q' G' H'} {κ' : P' → P}

/-- **An isomorphism passes to the erasures of corresponding vertices.** -/
theorem exists_cellRelabel_vertexErasure (R : CellRelabel M N) (h : M.IsVertexErasure M₁ κ v)
    (h' : N.IsVertexErasure N' κ' (R.dart v)) :
    ∃ R' : CellRelabel M₁ N', ∀ x, R.dart (κ x) = κ' (R'.dart x) := by
  have hr : R.dart (M.rot v) = N.rot (R.dart v) := R.map_rot v
  have hex : ∀ x, ∃ y, κ' y = R.dart (κ x) := fun x => h'.exists_eq
    (fun e => h.ne_left x (R.dart.injective e))
    fun e => h.ne_right x (R.dart.injective (e.trans hr.symm))
  choose φ hφ using hex
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y e => h.injective (R.dart.injective (by rw [← hφ, e, hφ])), fun y => ?_⟩
    obtain ⟨x, hx⟩ := h.exists_eq (y := R.dart.symm (κ' y))
      (fun e => h'.ne_left y (by rw [← e, Equiv.apply_symm_apply]))
      fun e => h'.ne_right y (by rw [← hr, ← e, Equiv.apply_symm_apply])
    exact ⟨x, h'.injective (by rw [hφ, hx, Equiv.apply_symm_apply])⟩
  have hflip : ∀ x, φ (M₁.flip x) = N'.flip (φ x) := fun x => h'.injective (by
    rw [hφ]
    by_cases ha : κ x = M.flip v
    · rw [h.flip_apply_flip x ha, R.map_flip, hr,
        h'.flip_apply_flip _ (by rw [hφ, ha, R.map_flip])]
    by_cases hb : κ x = M.flip (M.rot v)
    · rw [h.flip_apply_flip_rot x hb, R.map_flip,
        h'.flip_apply_flip_rot _ (by rw [hφ, hb, R.map_flip, hr])]
    rw [h.flip_apply x ha hb, R.map_flip, h'.flip_apply _
      (by rw [hφ, ← R.map_flip]; exact fun e => ha (R.dart.injective e))
      (by rw [hφ, ← hr, ← R.map_flip]; exact fun e => hb (R.dart.injective e)), hφ])
  exact ⟨CellRelabel.ofDart (Equiv.ofBijective φ hbij)
    (fun x => h'.injective (show κ' (φ (M₁.rot x)) = κ' (N'.rot (φ x)) by
      rw [hφ, h.rot_apply, R.map_rot, h'.rot_apply, hφ])) hflip, fun x => (hφ x).symm⟩

/-- **An isomorphism passes to the erasures of corresponding edges.** -/
theorem exists_cellRelabel_edgeErasure (R : CellRelabel M N) (h : M.IsEdgeErasure M₂ ι d)
    (h' : N.IsEdgeErasure N' κ' (R.dart d)) :
    ∃ R' : CellRelabel M₂ N', ∀ x, R.dart (ι x) = κ' (R'.dart x) := by
  have hr : R.dart (M.flip d) = N.flip (R.dart d) := R.map_flip d
  have hmem : ∀ z, R.dart z ∈ ({R.dart d, N.flip (R.dart d)} : Set P) ↔
      z ∈ ({d, M.flip d} : Set D) := fun z => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← hr, R.dart.injective.eq_iff]
  have hex : ∀ x, ∃ y, κ' y = R.dart (ι x) := fun x => h'.exists_eq
    (fun e => h.ne_left x (R.dart.injective e))
    fun e => h.ne_right x (R.dart.injective (e.trans hr.symm))
  choose φ hφ using hex
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y e => h.injective (R.dart.injective (by rw [← hφ, e, hφ])), fun y => ?_⟩
    obtain ⟨x, hx⟩ := h.exists_eq (y := R.dart.symm (κ' y))
      (fun e => h'.ne_left y (by rw [← e, Equiv.apply_symm_apply]))
      fun e => h'.ne_right y (by rw [← hr, ← e, Equiv.apply_symm_apply])
    exact ⟨x, h'.injective (by rw [hφ, hx, Equiv.apply_symm_apply])⟩
  have hit : ∀ (z : D) (n : ℕ), R.dart ((⇑M.rot)^[n] z) = (⇑N.rot)^[n] (R.dart z) := fun z n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', R.map_rot, ih]
  have hrot : ∀ x, φ (M₂.rot x) = N'.rot (φ x) := fun x => h'.injective (by
    obtain ⟨n, hn, hlt⟩ := h.rot_apply x
    obtain ⟨m, hm, hlt'⟩ := h'.rot_apply (φ x)
    rw [hφ, hn, hit, hm, hφ]
    rcases lt_trichotomy n m with hnm | rfl | hnm
    · have := hlt' n hnm
      rw [hφ, ← hit, ← hn, hmem] at this
      exact absurd this fun e => e.elim (h.ne_left _) (h.ne_right _)
    · rfl
    · have := hlt m hnm
      rw [← hmem, hit, ← hφ, ← hm] at this
      exact absurd this fun e => e.elim (h'.ne_left _) (h'.ne_right _))
  exact ⟨CellRelabel.ofDart (Equiv.ofBijective φ hbij) hrot
    (fun x => h'.injective (show κ' (φ (M₂.flip x)) = κ' (N'.flip (φ x)) by
      rw [hφ, h.flip_apply, R.map_flip, h'.flip_apply, hφ])), fun x => (hφ x).symm⟩

/-- Two erasures of one vertex are isomorphic over the decomposition. -/
theorem exists_cellRelabel_vertexErasure_refl {κ₂ : D₂ → D} (h : M.IsVertexErasure M₁ κ v)
    (h' : M.IsVertexErasure M₂ κ₂ v) :
    ∃ R : CellRelabel M₁ M₂, ∀ x, κ x = κ₂ (R.dart x) :=
  exists_cellRelabel_vertexErasure
    (CellRelabel.ofDart (M := M) (M' := M) (Equiv.refl D) (fun _ => rfl) fun _ => rfl) h h'

/-- Two erasures of one edge are isomorphic over the decomposition. -/
theorem exists_cellRelabel_edgeErasure_refl {ι₁ : D₁ → D} (h : M.IsEdgeErasure M₁ ι₁ d)
    (h' : M.IsEdgeErasure M₂ ι d) :
    ∃ R : CellRelabel M₁ M₂, ∀ x, ι₁ x = ι (R.dart x) :=
  exists_cellRelabel_edgeErasure
    (CellRelabel.ofDart (M := M) (M' := M) (Equiv.refl D) (fun _ => rfl) fun _ => rfl) h h'

end Relabel

end ShortProofs.TuraevViroExtended
