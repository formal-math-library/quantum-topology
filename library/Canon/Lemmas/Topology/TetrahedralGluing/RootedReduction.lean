/-
Rooted equivalence of gluings without free vertices and 2–3 moves.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.ConeArching
import Canon.Lemmas.Topology.TetrahedralGluing.IteratedArching

/-!
# Removing 1–4 moves

A rooted gluing with a given number of vertices that are no roots is arched as many times.  The
result follows rooted moves: arching at the new point of a 1–4 move undoes the move.  So gluings
all whose vertices are roots, joined by rooted moves, are joined by 2–3 and 3–2 moves.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' ρ τ : Type}

/-- A relabelled gluing has as many vertices. -/
theorem card_vertices_relabel (K : TetrahedralGluing σ) (e : σ ≃ σ') (π : σ → Perm (Fin 4)) :
    Nat.card (K.relabel e π).Vertices = Nat.card K.Vertices :=
  (Nat.card_congr ((K.relabelEndPair e π).subtypeEquiv fun v => by
    rw [tail_relabelEndPair, EmbeddingLike.apply_eq_iff_eq])).symm

open Patch in
/-- A 2–3 move keeps the number of vertices. -/
theorem card_vertices_move (C : Context τ (Fin 2 × Fin 3)) :
    Nat.card (threeBipyramid.assemble C).Vertices = Nat.card (twoBipyramid.assemble C).Vertices :=
  (Nat.card_congr (Equiv.ofBijective
    (fun v : (twoBipyramid.assemble C).Vertices =>
      (⟨bipyramidReplacement.oldClass C v,
        (bipyramidReplacement.transfer_inl_isVertex C v).2 v.2⟩ :
          (threeBipyramid.assemble C).Vertices))
    ⟨fun u v h => Subtype.ext (bipyramidReplacement.oldClass_injective C rfl
        (congrArg Subtype.val h)),
      fun w => by
        obtain ⟨v, hv, hvw⟩ := bipyramidReplacement.exists_oldClass_eq C (by decide +kernel) w w.2
        exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩)).symm

open Patch in
/-- A 1–4 move adds one vertex. -/
theorem card_vertices_cone [Finite τ] (C : Context τ (Fin 4)) :
    Nat.card (coneTetrahedra.assemble C).Vertices =
      Nat.card (tetrahedron.assemble C).Vertices + 1 := by
  rw [← Finite.card_option]
  have hc := (coneReplacement.transfer_inr_isVertex C none).2 rfl
  refine (Nat.card_congr (Equiv.ofBijective
    (fun o : Option (tetrahedron.assemble C).Vertices =>
      o.elim (⟨coneReplacement.transfer C (.inr none), hc⟩ : (coneTetrahedra.assemble C).Vertices)
        fun v => ⟨coneReplacement.oldClass C v, (coneReplacement.transfer_inl_isVertex C v).2 v.2⟩)
    ⟨?_, fun w => ?_⟩)).symm
  · rintro (_ | u) (_ | v) h
    · rfl
    · exact absurd (congrArg Subtype.val h) (coneReplacement.transfer_inr_ne_inl C none v)
    · exact absurd (congrArg Subtype.val h).symm (coneReplacement.transfer_inr_ne_inl C none u)
    · exact congrArg some (Subtype.ext
        (coneReplacement.oldClass_injective C rfl (congrArg Subtype.val h)))
  · obtain ⟨w, hw⟩ := w
    obtain ⟨u | k, rfl⟩ := coneReplacement.transfer_surjective C w
    · exact ⟨some ⟨u, (coneReplacement.transfer_inl_isVertex C u).1 hw⟩, rfl⟩
    · obtain rfl : k = none := by
        have key : ∀ k, IsVertexPair (coneReplacement.extra k) → k = none := by decide +kernel
        exact key k ((coneReplacement.transfer_inr_isVertex C k).1 hw)
      exact ⟨none, rfl⟩

open Patch in
/-- Arching at the new point undoes a 1–4 move. -/
theorem archesTo_cone [Finite τ] [Nonempty τ] {C : Context τ (Fin 4)}
    (hj : (coneTetrahedra.assemble C).IsJoined)
    (hr : (coneTetrahedra.assemble C).HasNoReversedEdge) :
    (coneTetrahedra.assemble C).ArchesTo (tetrahedron.assemble C) := by
  have hw : (coneTetrahedra.assemble C).IsMaterial (coneReplacement.transfer C (.inr none)) :=
    ⟨hr, (coneReplacement.transfer_inr_isVertex C none).2 rfl, isSphericalVertex_coneCentre C⟩
  have hx : (coneTetrahedra.assemble C).StartsAt (coneReplacement.transfer C (.inr none))
      (.inr 0, 0, 1) := by
    refine ⟨rfl, fun h => ?_⟩
    have h1 := (coneTally.label_near (0, 1) (0, 1) rfl).innerPair_eq C
    exact coneReplacement.transfer_inr_ne_inl C none
      ((tetrahedron.assemble C).cornerClass (.inr 0, 1)) (h.symm.trans h1.symm)
  obtain ⟨_, L, hL⟩ := exists_isArching _ hx.not_isVertexPair
  exact ⟨inferInstance, (Sum.inr_injective (α := τ)).nontrivial, hj, _, _, hw, hx, _, L, hL,
    moveEquivalent_arching_oneFour C (exists_isLeft_of_isJoined (isJoined_tetrahedron.assemble hj))
      (by decide) hL⟩

/-- A rooted gluing in one piece, arched once for each vertex that is no root, becomes `L` up to
moves. -/
def ReducesTo (X : Rooted) (L : TetrahedralGluing ρ) : Prop :=
  X.2.1.IsRooted X.2.2 ∧ X.2.1.IsJoined ∧
    ∃ n, Nat.card X.2.1.Vertices = Nat.card X.2.2 + n ∧ ArchedTimes n X.2.1 L

open Patch in
/-- What a rooted gluing reduces to follows each step. -/
theorem RootedStep.reducesTo_iff {X Y : Rooted} (h : RootedStep X Y) {L : TetrahedralGluing ρ} :
    ReducesTo X L ↔ ReducesTo Y L := by
  have hroot := h.isRooted_iff
  cases h with
  | relabel K S e π =>
    simp only [ReducesTo, hroot, isJoined_relabel_iff, card_vertices_relabel,
      Nat.card_image_of_injective (K.relabelEndPair e π).injective]
    exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun n =>
      and_congr_right fun _ => ⟨fun h => h.of_moveEquivalent (.of_isIso (K.isIso_relabel e π)),
        fun h => h.of_moveEquivalent (.of_isIso (K.isIso_relabel e π).symm)⟩
  | move C S =>
    have hm : (twoBipyramid.assemble C).MoveEquivalent (threeBipyramid.assemble C) :=
      .of_move ⟨_, _, _, isMove23_bipyramid C, .refl _, .refl _⟩
    simp only [ReducesTo, hroot, isJoined_assemble_bipyramid_iff, card_vertices_move,
      Nat.card_image_of_injective (bipyramidReplacement.oldClass_injective C rfl)]
    exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun n =>
      and_congr_right fun _ => ⟨fun h => h.of_moveEquivalent hm,
        fun h => h.of_moveEquivalent hm.symm⟩
  | @cone τ _ C S =>
    simp only [ReducesTo, hroot, ← isJoined_assemble_cone_iff,
      Nat.card_image_of_injective (coneReplacement.oldClass_injective C rfl)]
    refine and_congr_right fun hY => and_congr_right fun hj => ?_
    have := hY.finite
    have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 4))
    have hc := archesTo_cone hj hY.noReversedEdge
    rw [card_vertices_cone]
    constructor
    · rintro ⟨n, hn, h⟩
      exact ⟨n + 1, by omega, _, _, hc, h⟩
    · rintro ⟨n, hn, h⟩
      -- the new point is no root
      have hle : Nat.card S ≤ Nat.card (tetrahedron.assemble C).Vertices := by
        have hS : (tetrahedron.assemble C).IsRooted S := hroot.2 hY
        have := hS.finite
        exact Nat.card_le_card_of_injective (fun v : S => (⟨v, hS.isVertex v v.2⟩ :
          (tetrahedron.assemble C).Vertices)) fun u v h => Subtype.ext (by simpa using h)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨σ₁, K₁, h₁, hm⟩ := h
      obtain ⟨_, _, hjY, w, x, hw, hx, _, K₂, hK₂, hK₂'⟩ := hc
      exact ⟨m, by omega, hm.of_moveEquivalent
        ((h₁.moveEquivalent hw hx hK₂).symm.trans hK₂')⟩

/-- Gluings whose vertices are all roots, joined by rooted moves, are joined by 2–3 and 3–2
moves. -/
theorem RootedEquivalent.moveEquivalent {X Y : Rooted} (h : RootedEquivalent X Y)
    (hX : X.2.1.IsRooted X.2.2) (hj : X.2.1.IsJoined)
    (hXS : ∀ v, X.2.1.tail v = v → v ∈ X.2.2) (hYS : ∀ v, Y.2.1.tail v = v → v ∈ Y.2.2) :
    X.2.1.MoveEquivalent Y.2.1 := by
  have card_eq : ∀ Z : Rooted, Z.2.1.IsRooted Z.2.2 → (∀ v, Z.2.1.tail v = v → v ∈ Z.2.2) →
      Nat.card Z.2.1.Vertices = Nat.card Z.2.2 := fun Z hZ hS =>
    Nat.card_congr (Equiv.subtypeEquivRight fun v => ⟨hS v, hZ.isVertex v⟩)
  have key : ∀ {Z W : Rooted}, RootedEquivalent Z W →
      (ReducesTo Z X.2.1 ↔ ReducesTo W X.2.1) := by
    intro Z W hZW
    induction hZW with
    | rel Z W h => exact h.reducesTo_iff
    | refl => rfl
    | symm Z W _ ih => exact ih.symm
    | trans Z W V _ _ ih ih' => exact ih.trans ih'
  obtain ⟨hY, -, n, hn, hL⟩ :=
    (key h).1 ⟨hX, hj, 0, by rw [card_eq X hX hXS, Nat.add_zero], .refl _⟩
  rw [card_eq Y hY hYS] at hn
  obtain rfl : n = 0 := by omega
  exact MoveEquivalent.symm hL

/-- Gluings of several tetrahedra in one piece without reversed edges that rooted moves join,
with all vertices for roots at both ends, are joined by 2–3 and 3–2 moves. -/
theorem moveEquivalent_of_rootedEquivalent [Finite σ] [Nontrivial σ] {K : TetrahedralGluing σ}
    {L : TetrahedralGluing σ'} (hK : K.HasNoReversedEdge) (hj : K.IsJoined)
    (h : RootedEquivalent ⟨σ, K, {v | K.tail v = v}⟩ ⟨σ', L, {v | L.tail v = v}⟩) :
    K.MoveEquivalent L :=
  h.moveEquivalent ⟨‹_›, ‹_›, hK, fun _ hr => hr, fun _ hv hn => absurd hv hn,
    fun c => ⟨_, tail_cornerClass K c, Relation.EqvGen.refl _⟩⟩ hj (fun _ hv => hv) fun _ hv => hv

end TetrahedralGluing
