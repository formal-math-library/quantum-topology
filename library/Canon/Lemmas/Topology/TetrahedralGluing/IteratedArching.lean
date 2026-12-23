/-
Archings done one after the other, along moves.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.AnyArching
import Canon.Lemmas.Topology.TetrahedralGluing.JoinedArching
import Canon.Lemmas.Topology.TetrahedralGluing.RootedMoves

/-!
# Iterated archings

A gluing in one piece is arched a number of times at material vertices.  Since all these arches
give equivalent gluings, what results depends on the gluing up to moves alone, and is carried
along by moves.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' ρ τ : Type} {K : TetrahedralGluing σ} {K' : TetrahedralGluing σ'}

/-- An isomorphic gluing is a relabelled one. -/
theorem IsIso.exists_relabel_eq {L : TetrahedralGluing σ'} (h : K.IsIso L) :
    ∃ e π, K.relabel e π = L := by
  obtain ⟨e, π, h⟩ := h
  refine ⟨e, π, Patch.gluing_ext (fun f => ?_) fun f => ?_⟩ <;>
  · obtain ⟨h1, h2⟩ := h (e.symm f.1, (π (e.symm f.1))⁻¹ f.2)
    simp only [Perm.coe_inv, apply_symm_apply, Prod.mk.eta] at h1 h2
    first | rw [h1] | rw [h2]
    simp [relabel]

/-- An arched gluing of several tetrahedra has several. -/
theorem IsArching.nontrivial {x : σ × Fin 4 × Fin 4} {L : TetrahedralGluing ρ}
    (h : K.IsArching x L) : Nontrivial ρ := by
  obtain ⟨τ, e, π, C, -, -, f, -⟩ := h
  have : Nontrivial (τ ⊕ Fin 3) := (Sum.inr_injective (α := τ)).nontrivial
  exact f.nontrivial

/-- In a gluing in one piece with two vertices a position starts at either. -/
theorem IsJoined.exists_startsAt (hj : K.IsJoined) {w : K.EndPair} (hw : K.tail w = w)
    {c : σ × Fin 4} (hc : K.cornerClass c ≠ w) : ∃ x, K.StartsAt w x := by
  obtain ⟨⟨t, i⟩, rfl⟩ := exists_cornerClass hw
  by_contra hne
  have pure : ∀ s, (∃ i', K.cornerClass (s, i') = K.cornerClass (t, i)) →
      ∀ j, K.cornerClass (s, j) = K.cornerClass (t, i) := fun s ⟨i', hi'⟩ j => by
    by_contra h
    exact hne ⟨(s, i', j), hi', h⟩
  have key : ∀ u v, Relation.EqvGen K.Adjacent u v →
      ((∃ i', K.cornerClass (u, i') = K.cornerClass (t, i)) ↔
        ∃ i', K.cornerClass (v, i') = K.cornerClass (t, i)) := by
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨a, rfl⟩ := h
      constructor
      · intro hu
        obtain ⟨b, hb⟩ := exists_ne a
        exact ⟨K.vertexMap (u, a) b, (K.endPair_map hb.symm hb.symm).trans (pure u hu b)⟩
      · intro hv
        obtain ⟨b, hb⟩ := exists_ne a
        exact ⟨b, (K.endPair_map hb.symm hb.symm).symm.trans (pure _ hv (K.vertexMap (u, a) b))⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact hc (pure c.1 ((key t c.1 (hj t c.1)).1 ⟨i, rfl⟩) c.2)

/-- The gluing has finitely many tetrahedra in one piece, more than one, and a material vertex
where an arch gives, up to moves, the gluing `L`. -/
def ArchesTo (K : TetrahedralGluing σ) (L : TetrahedralGluing ρ) : Prop :=
  Finite σ ∧ Nontrivial σ ∧ K.IsJoined ∧ ∃ w x, K.IsMaterial w ∧ K.StartsAt w x ∧
    ∃ (σ₁ : Type) (K₁ : TetrahedralGluing σ₁), K.IsArching x K₁ ∧ K₁.MoveEquivalent L

/-- All arches at material vertices lead to equivalent gluings. -/
theorem ArchesTo.moveEquivalent {L : TetrahedralGluing ρ} (h : K.ArchesTo L) {w : K.EndPair}
    (hw : K.IsMaterial w) {x : σ × Fin 4 × Fin 4} (hx : K.StartsAt w x)
    {K₁ : TetrahedralGluing σ'} (hK₁ : K.IsArching x K₁) : K₁.MoveEquivalent L := by
  obtain ⟨_, _, hj, w', y, hw', hy, _, K₂, hK₂, hL⟩ := h
  exact (archEquivalent_of_isMaterial hj hw hw' hx hy K₁ K₂ hK₁ hK₂).trans hL

/-- An arch is carried along a relabelling. -/
theorem ArchesTo.relabel {L : TetrahedralGluing ρ} (h : K.ArchesTo L) (e : σ ≃ σ')
    (π : σ → Perm (Fin 4)) : (K.relabel e π).ArchesTo L := by
  obtain ⟨hf, hn, hj, w, x, hw, hx, σ₁, K₁, hK₁, hL⟩ := h
  exact ⟨Finite.of_equiv _ e, e.symm.nontrivial, hj.relabel e π, _, _, hw.relabel e π,
    (K.startsAt_pairMap e π w x).2 hx, σ₁, K₁, hK₁.relabel e π, hL⟩

open Patch in
/-- An arch is carried along a 2–3 move in either direction. -/
theorem archesTo_move_iff (C : Context τ (Fin 2 × Fin 3)) {L : TetrahedralGluing ρ} :
    (twoBipyramid.assemble C).ArchesTo L ↔ (threeBipyramid.assemble C).ArchesTo L := by
  constructor
  · rintro ⟨hf, hn, hj, w, x, hw, hx, σ₁, K₁, hK₁, hL⟩
    have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 2))
    have hx' := (startsAt_carry (Rep := bipyramidReplacement) C rfl w x).2 hx
    obtain ⟨_, K₂, hK₂⟩ := exists_isArching _ hx'.not_isVertexPair
    exact ⟨inferInstance, (Sum.inr_injective (α := τ)).nontrivial,
      isJoined_bipyramid.2.assemble hj, _, _,
      hw.replace C rfl bipyramidTally bipyramidTally_surplus,
      hx', _, K₂, hK₂, (moveEquivalent_arching_carry C hx.not_isVertexPair hK₁ hK₂).symm.trans hL⟩
  · rintro ⟨hf, hn, hj, w, x, hw, hx, σ₁, K₁, hK₁, hL⟩
    have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 3))
    have : Nontrivial (τ ⊕ Fin 2) := (Sum.inr_injective (α := τ)).nontrivial
    have hnew : ∀ k, ¬IsVertexPair (bipyramidReplacement.extra k) := by decide +kernel
    have hj2 := isJoined_bipyramid.1.assemble hj
    obtain ⟨v, hv, rfl⟩ := IsMaterial.exists_replace C rfl bipyramidTally bipyramidTally_surplus
      hnew hw
    obtain ⟨u, hu, hu'⟩ := bipyramidReplacement.exists_oldClass_eq C hnew
      ((threeBipyramid.assemble C).cornerClass (x.1, x.2.2)) rfl
    obtain ⟨c, rfl⟩ := exists_cornerClass hu
    obtain ⟨y, hy⟩ := hj2.exists_startsAt hv.isVertex (c := c) fun h => hx.2 (by rw [← hu', h])
    have hy' := (startsAt_carry (Rep := bipyramidReplacement) C rfl v y).2 hy
    obtain ⟨_, K₂, hK₂⟩ := exists_isArching _ hy.not_isVertexPair
    obtain ⟨_, K₃, hK₃⟩ := exists_isArching _ hy'.not_isVertexPair
    exact ⟨inferInstance, inferInstance, hj2, v, y, hv, hy, _, K₂, hK₂,
      ((moveEquivalent_arching_carry C hy.not_isVertexPair hK₂ hK₃).trans
        (archEquivalent_of_isMaterial hj hw hw hy' hx K₃ K₁ hK₃ hK₁)).trans hL⟩

/-- An arch is carried along isomorphisms. -/
theorem ArchesTo.of_isIso {L : TetrahedralGluing ρ} (h : K.ArchesTo L) (hK : K.IsIso K') :
    K'.ArchesTo L := by
  obtain ⟨e, π, rfl⟩ := hK.exists_relabel_eq
  exact h.relabel e π

/-- An arch is carried along equivalences of gluings. -/
theorem ArchesTo.of_moveEquivalent {L : TetrahedralGluing ρ} (h : K.ArchesTo L)
    (hK : K.MoveEquivalent K') : K'.ArchesTo L := by
  suffices key : ∀ X Y : Σ σ : Type, TetrahedralGluing σ, Relation.ReflTransGen MoveStep X Y →
      X.2.ArchesTo L → Y.2.ArchesTo L from key ⟨σ, K⟩ ⟨σ', K'⟩ hK h
  intro X Y hXY hX
  induction hXY with
  | refl => exact hX
  | @tail A B _ hstep ih =>
    rcases hstep with ⟨τ, K₀, L₀, hm, hA, hB⟩ | ⟨τ, K₀, L₀, hm, hB, hA⟩ | hAB
    · obtain ⟨C, rfl, rfl⟩ := hm.exists_eq_bipyramid
      exact ((archesTo_move_iff C).1 (ih.of_isIso hA)).of_isIso hB.symm
    · obtain ⟨C, rfl, rfl⟩ := hm.exists_eq_bipyramid
      exact ((archesTo_move_iff C).2 (ih.of_isIso hA)).of_isIso hB.symm
    · exact ih.of_isIso hAB

/-- Arched the given number of times at material vertices, the gluing becomes the other up to
moves. -/
def ArchedTimes : ℕ → ∀ {σ : Type}, TetrahedralGluing σ → TetrahedralGluing ρ → Prop
  | 0, _, K, L => K.MoveEquivalent L
  | n + 1, _, K, L => ∃ (σ₁ : Type) (K₁ : TetrahedralGluing σ₁),
      K.ArchesTo K₁ ∧ ArchedTimes n K₁ L

/-- Iterated archings follow equivalences of gluings. -/
theorem ArchedTimes.of_moveEquivalent {L : TetrahedralGluing ρ} :
    ∀ {n : ℕ}, ArchedTimes n K L → K.MoveEquivalent K' → ArchedTimes n K' L
  | 0, h, hK => hK.symm.trans h
  | _ + 1, ⟨σ₁, K₁, h₁, h⟩, hK => ⟨σ₁, K₁, h₁.of_moveEquivalent hK, h⟩

end TetrahedralGluing
