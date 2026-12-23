import Canon.Other.Proofs.FiniteType.JacobiSpace
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Diagram
import Mathlib.Tactic.Abel

/-!
# Connectedness of Jacobi diagrams under the relations

Isomorphism and the moves of AS and IHX keep connectedness, so on the empty skeleton the relations
of a module of connected diagrams are those relations with one, equivalently every, term connected.
-/

namespace Canon.FiniteType

namespace JacobiDiagram

variable {X : Skeleton} {C : Type*} {D D' : JacobiDiagram X C}

/-- A surjection of ends that commutes with the edges and keeps the ends at each vertex in one
component carries a connected diagram to a connected diagram. -/
theorem IsConnected.map (g : D.Ends → D'.Ends) (hg : Function.Surjective g)
    (hmate : ∀ a, g (D.mate a) = D'.mate (g a))
    (hvertex : ∀ w i j, D'.Reach (g (vertexEnd w i)) (g (vertexEnd w j)))
    (h : D.IsConnected) : D'.IsConnected := by
  refine ⟨h.1.map g, fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hg a
  obtain ⟨b, rfl⟩ := hg b
  induction h.2 a b with
  | refl => exact .refl
  | tail _ hbc ih =>
    refine Relation.ReflTransGen.trans ih ?_
    rcases hbc with rfl | ⟨w, i, j, rfl, rfl⟩
    · rw [hmate]
      exact reach_mate _
    · exact hvertex w i j

theorem relabelEnd_surjective (e : D.Iso D') : Function.Surjective
    (relabelEnd e.vertexEquiv e.rotation e.numPoints_eq (fun x ↦ e.pointPerm x) e.legEquiv) := by
  rintro (⟨w, i⟩ | ⟨x, p⟩ | j)
  · exact ⟨vertexEnd (e.vertexEquiv.symm w) (i - e.rotation (e.vertexEquiv.symm w)),
      by simp [relabelEnd]⟩
  · exact ⟨pointEnd x ((e.pointPerm x).symm (Fin.cast (congrFun e.numPoints_eq x).symm p)),
      by simp [relabelEnd]⟩
  · exact ⟨legEnd (e.legEquiv.symm j), by simp [relabelEnd]⟩

theorem Iso.isConnected (e : D.Iso D') (h : D.IsConnected) : D'.IsConnected :=
  h.map _ (relabelEnd_surjective e) e.mate_comm fun w i j ↦
    reach_vertexEnd (D := D') (e.vertexEquiv w) (i + e.rotation w) (j + e.rotation w)

theorem Iso.isConnected_rev (e : D.Iso D') (h : D'.IsConnected) : D.IsConnected := by
  have hbij : Function.Bijective
      (relabelEnd e.vertexEquiv e.rotation e.numPoints_eq (fun x ↦ e.pointPerm x) e.legEquiv) := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨relabelEnd_surjective e, ?_⟩
    simp [Fintype.card_congr e.vertexEquiv, Fintype.card_congr e.legEquiv, e.numPoints_eq]
  let g := (Equiv.ofBijective _ hbij).symm
  refine h.map g g.surjective (fun a ↦ ?_) fun w i j ↦ ?_
  · obtain ⟨a, rfl⟩ := hbij.2 a
    rw [← e.mate_comm]
    simp [g, Equiv.ofBijective_symm_apply_apply]
  · have key : ∀ i, g (vertexEnd w i) =
        vertexEnd (e.vertexEquiv.symm w) (i - e.rotation (e.vertexEquiv.symm w)) := fun i ↦ by
      rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
      simp [relabelEnd]
    rw [key, key]
    exact reach_vertexEnd _ _ _

/-- Rewiring by a permutation of ends which keeps every vertex in one component keeps
connectedness. -/
theorem IsConnected.rewire (g : Equiv.Perm D.Ends)
    (hg : ∀ w i j, (D.rewire g).Reach (g (vertexEnd w i)) (g (vertexEnd w j)))
    (h : D.IsConnected) : (D.rewire g).IsConnected :=
  h.map g g.surjective (fun a ↦ by simp [JacobiDiagram.rewire]) hg

theorem isConnected_flipVertex (w : Fin D.numVertices) (h : D.IsConnected) :
    (D.flipVertex w).IsConnected := by
  refine h.rewire _ fun u i j ↦ ?_
  have key : ∀ i, ∃ i', Equiv.swap (vertexEnd w 1) (vertexEnd w 2) (vertexEnd u i : D.Ends) =
      vertexEnd u i' := fun i ↦ by
    by_cases huw : u = w
    · subst huw
      exact ⟨Equiv.swap 1 2 i, Function.Injective.swap_apply (f := fun i ↦ vertexEnd u i)
        (fun a b h ↦ congrArg Prod.snd (Sum.inl.inj h)) 1 2 i⟩
    · exact ⟨i, Equiv.swap_apply_of_ne_of_ne (by simp [huw]) (by simp [huw])⟩
  obtain ⟨i', hi⟩ := key i
  obtain ⟨j', hj⟩ := key j
  rw [hi, hj]
  exact reach_vertexEnd _ _ _

variable {u w : Fin D.numVertices} {i j : Fin 3}

theorem ihxCycle_apply_left (huw : u ≠ w) :
    D.ihxCycle u i w j (vertexEnd u i) = vertexEnd u i := by
  have : i ≠ i + 1 ∧ i ≠ i + 2 := by revert i; decide
  simp [ihxCycle, Equiv.swap_apply_of_ne_of_ne, huw, this]

theorem ihxCycle_apply_right (huw : u ≠ w) :
    D.ihxCycle u i w j (vertexEnd w j) = vertexEnd w j := by
  have : j ≠ j + 1 := by revert j; decide
  simp [ihxCycle, Equiv.swap_apply_of_ne_of_ne, huw.symm, this]

theorem ihxCycle_vertexEnd (x : Fin D.numVertices) (k : Fin 3) :
    ∃ x' k', D.ihxCycle u i w j (vertexEnd x k) = vertexEnd x' k' ∧
      (x' = x ∨ ((x = u ∨ x = w) ∧ (x' = u ∨ x' = w))) := by
  simp only [ihxCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Sum.inl.injEq, Prod.mk.injEq]
  split_ifs <;> exact ⟨_, _, rfl, by simp_all⟩

theorem mate_rewire_ihxCycle (huw : u ≠ w) (he : D.mate (vertexEnd u i) = vertexEnd w j) :
    (D.rewire (D.ihxCycle u i w j)).mate (vertexEnd u i) = vertexEnd w j := by
  have h := congrArg (D.ihxCycle u i w j) he
  rw [ihxCycle_apply_right huw] at h
  refine Eq.trans ?_ h
  simp only [JacobiDiagram.rewire]
  rw [(Equiv.symm_apply_eq _).2 (ihxCycle_apply_left huw).symm]

theorem isConnected_ihx (huw : u ≠ w) (he : D.mate (vertexEnd u i) = vertexEnd w j)
    (h : D.IsConnected) : (D.rewire (D.ihxCycle u i w j)).IsConnected := by
  refine h.rewire _ fun x k l ↦ ?_
  obtain ⟨x', k', hk, hx'⟩ := ihxCycle_vertexEnd (D := D) (u := u) (w := w) (i := i) (j := j) x k
  obtain ⟨x'', l', hl, hx''⟩ := ihxCycle_vertexEnd (D := D) (u := u) (w := w) (i := i) (j := j) x l
  rw [hk, hl]
  by_cases hxx : x' = x''
  · subst hxx
    exact reach_vertexEnd _ _ _
  · have mid : (D.rewire (D.ihxCycle u i w j)).Reach (vertexEnd u i) (vertexEnd w j) :=
      .single (Or.inl (mate_rewire_ihxCycle huw he))
    have : (x' = u ∨ x' = w) ∧ (x'' = u ∨ x'' = w) := by grind
    rcases this with ⟨rfl | rfl, rfl | rfl⟩
    · exact absurd rfl hxx
    · exact ((reach_vertexEnd _ _ _).trans mid).trans (reach_vertexEnd _ _ _)
    · exact ((reach_vertexEnd _ _ _).trans mid.symm).trans (reach_vertexEnd _ _ _)
    · exact absurd rfl hxx

theorem ihxCycle_pow_three (huw : u ≠ w) :
    D.ihxCycle u i w j * D.ihxCycle u i w j * D.ihxCycle u i w j = 1 := by
  have key : ∀ {α : Type} [DecidableEq α] (a b c : α), a ≠ b → b ≠ c → a ≠ c →
      Equiv.swap a b * Equiv.swap b c * (Equiv.swap a b * Equiv.swap b c) *
        (Equiv.swap a b * Equiv.swap b c) = 1 := by
    intro α _ a b c hab hbc hac
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
    grind
  refine key _ _ _ ?_ ?_ ?_
  · have : i + 1 ≠ i + 2 := by revert i; decide
    simp [this]
  · simp [huw]
  · simp [huw]

theorem rewire_one : D.rewire 1 = D := rfl

theorem flipVertex_flipVertex (v : Fin D.numVertices) : (D.flipVertex v).flipVertex v = D := by
  change D.rewire (Equiv.swap (vertexEnd v 1) (vertexEnd v 2) *
    Equiv.swap (vertexEnd v 1) (vertexEnd v 2)) = D
  rw [Equiv.swap_mul_self, rewire_one]

theorem isConnected_flipVertex_iff (v : Fin D.numVertices) :
    (D.flipVertex v).IsConnected ↔ D.IsConnected :=
  ⟨fun h ↦ flipVertex_flipVertex (D := D) v ▸ isConnected_flipVertex (D := D.flipVertex v) v h,
    isConnected_flipVertex v⟩

theorem isConnected_ihx_iff (huw : u ≠ w) (he : D.mate (vertexEnd u i) = vertexEnd w j) :
    let g := D.ihxCycle u i w j
    ((D.rewire g).IsConnected ↔ D.IsConnected) ∧
      ((D.rewire (g * g)).IsConnected ↔ D.IsConnected) := by
  intro g
  have he₁ : (D.rewire g).mate (vertexEnd u i) = vertexEnd w j := mate_rewire_ihxCycle huw he
  have he₂ : (D.rewire (g * g)).mate (vertexEnd u i) = vertexEnd w j :=
    mate_rewire_ihxCycle (D := D.rewire g) huw he₁
  have h₁ : D.IsConnected → (D.rewire g).IsConnected := isConnected_ihx huw he
  have h₂ : (D.rewire g).IsConnected → (D.rewire (g * g)).IsConnected :=
    isConnected_ihx (D := D.rewire g) huw he₁
  have h₃ : (D.rewire (g * g)).IsConnected → D.IsConnected := fun h ↦ by
    have := isConnected_ihx (D := D.rewire (g * g)) huw he₂ h
    have e : (D.rewire (g * g)).rewire ((D.rewire (g * g)).ihxCycle u i w j) = D := by
      change D.rewire (g * (g * g)) = D
      rw [← mul_assoc, ihxCycle_pow_three huw, rewire_one]
    rwa [e] at this
  tauto

end JacobiDiagram

open JacobiDiagram

variable {R : Type*} [CommRing R] {C : Type*} {M : Type*} [AddCommGroup M] [Module R M]
  {P : JacobiDiagram (Skeleton.circles 0) C → Prop}

/-- A predicate on diagrams without skeleton is stable if isomorphisms, AS and IHX keep it. -/
def IsStablePredicate (P : JacobiDiagram (Skeleton.circles 0) C → Prop) : Prop :=
  (∀ D D', Nonempty (D.Iso D') → (P D ↔ P D')) ∧ (∀ D w, P (D.flipVertex w) ↔ P D) ∧
    ∀ D u i w j, u ≠ w → D.mate (vertexEnd u i) = vertexEnd w j →
      (P (D.rewire (D.ihxCycle u i w j)) ↔ P D) ∧
        (P (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) ↔ P D)

theorem isStablePredicate_connected_bijective :
    IsStablePredicate fun D : JacobiDiagram (Skeleton.circles 0) C ↦
      D.IsConnected ∧ Function.Bijective D.colour := by
  refine ⟨?_, fun D w ↦ and_congr (isConnected_flipVertex_iff w) Iff.rfl, ?_⟩
  · rintro D D' ⟨e⟩
    refine and_congr ⟨e.isConnected, e.isConnected_rev⟩ ?_
    rw [← (funext e.colour_comp : D'.colour ∘ e.legEquiv = D.colour)]
    exact e.legEquiv.bijective.of_comp_iff _
  · exact fun D u i w j huw he ↦ ⟨and_congr (isConnected_ihx_iff huw he).1 Iff.rfl,
      and_congr (isConnected_ihx_iff huw he).2 Iff.rfl⟩

/-- A function of the diagrams satisfying a stable predicate gives zero on every relation if it
respects isomorphisms, AS and IHX. -/
theorem linearCombination_relation_eq_zero (hP : IsStablePredicate P)
    (f : {D // P D} → M)
    (hiso : ∀ D D', ∀ _ : D.1.Iso D'.1, f D = f D')
    (has : ∀ D D', ∀ w, D'.1 = D.1.flipVertex w → f D + f D' = 0)
    (hihx : ∀ D D₁ D₂, ∀ u i w j, u ≠ w → D.1.mate (vertexEnd u i) = vertexEnd w j →
      D₁.1 = D.1.rewire (D.1.ihxCycle u i w j) →
      D₂.1 = D.1.rewire (D.1.ihxCycle u i w j * D.1.ihxCycle u i w j) →
      f D + f D₁ + f D₂ = 0)
    (r : {D // P D} →₀ R) (hr : r.mapDomain Subtype.val ∈ jacobiRelations R) :
    Finsupp.linearCombination R f r = 0 := by
  classical
  let g : JacobiDiagram (Skeleton.circles 0) C → M := fun D ↦ if h : P D then f ⟨D, h⟩ else 0
  have hg : Finsupp.linearCombination R g (r.mapDomain Subtype.val) =
      Finsupp.linearCombination R f r := by
    rw [Finsupp.linearCombination_mapDomain]
    have : g ∘ Subtype.val = f := by
      funext D
      simp [g, D.2]
    rw [this]
  rw [← hg]
  rcases hr with ((⟨D, D', e, h⟩ | ⟨D, w, h⟩) | ⟨D, u, i, w, j, huw, he, h⟩) | ⟨T, x, -⟩ <;>
    try rw [h]
  · by_cases hD : P D
    · simp [g, hD, (hP.1 D D' e).1 hD,
        hiso ⟨D, hD⟩ ⟨D', (hP.1 D D' e).1 hD⟩ e.some]
    · simp [g, hD, mt (hP.1 D D' e).2 hD]
  · by_cases hD : P D
    · simp [g, hD, (hP.2.1 D w).2 hD, has ⟨D, hD⟩ ⟨_, (hP.2.1 D w).2 hD⟩ w rfl]
    · simp [g, hD, mt (hP.2.1 D w).1 hD]
  · obtain ⟨h₁, h₂⟩ := hP.2.2 D u i w j huw he
    by_cases hD : P D
    · simp [g, hD, h₁.2 hD, h₂.2 hD,
        hihx ⟨D, hD⟩ ⟨_, h₁.2 hD⟩ ⟨_, h₂.2 hD⟩ u i w j huw he rfl rfl]
    · simp [g, hD, mt h₁.1 hD, mt h₂.1 hD]
  · exact x.elim Fin.elim0 Fin.elim0

end Canon.FiniteType
