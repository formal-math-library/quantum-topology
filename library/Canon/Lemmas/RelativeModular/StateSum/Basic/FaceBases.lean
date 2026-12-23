/-
Dual bases of the multiplicity spaces of the faces.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ThetaPairing
import Canon.Lemmas.RelativeModular.StateSum.Basic.Numbering
import Canon.Lemmas.RelativeModular.StateSum.Basic.Representatives
import Canon.Lemmas.RelativeModular.StateSum.Basic.ThetaPerfect
import Canon.Lemmas.TuraevViro.EdgeClasses
import Canon.Lemmas.RelativeModular.StateSum.Basic.States

/-!
# Dual bases of the faces exist

For a positive numbering a first edge at one side of a face is matched with one at the other side,
turning one turns the other twice backwards, and the ends seen from the two sides are each other's
flips. As the theta pairing has dual bases and is invariant under turning, the face has dual bases
of symmetrised vectors.

## Main definitions

* `TuraevViro.HTriangulation.matchedTurn`: the first edge on the second side of a face matched
  with one on the first side.
* `TuraevViro.HTriangulation.extendSide`: the symmetrised side vectors with a given value.

## Main results

* `TuraevViro.HTriangulation.nonempty_faceBases`: every state has dual bases at the faces.
-/

open CategoryTheory MonoidalCategory StringDiagram
open scoped Manifold

universe w₁ w v u

noncomputable section

namespace TuraevViro.HTriangulation

open PivotalCategoryB
open TetrahedralLabelling (turn)

/-- The edges opposite to the three edges at the first vertex of an even order. -/
theorem oppositeEdge_apply : ∀ τ : alternatingGroup (Fin 4),
    oppositeEdge (τ.1 0) (τ.1 1) = (τ.1 2, τ.1 3) ∧
      oppositeEdge (τ.1 0) (τ.1 2) = (τ.1 3, τ.1 1) ∧
      oppositeEdge (τ.1 0) (τ.1 3) = (τ.1 1, τ.1 2) := by
  decide +kernel

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}

section Ends

variable {C : Type u} [Category.{v} C]

/-- The end of the coloured edge between two vertices, from the first to the second. -/
def endBetween (c : H.tri.Edge → C) (ε : H.EdgeDirection) (t : H.tri.Tet) (a b : Fin 4)
    (h : a ≠ b) : C × Bool :=
  (c (H.edgeBetween t a b h), ε.forward t a b)

/-- An edge read backwards. -/
theorem flipEnd_endBetween [MonoidalCategory C] [RightRigidCategory C] (c : H.tri.Edge → C)
    (ε : H.EdgeDirection) (t : H.tri.Tet) {a b : Fin 4} (h : a ≠ b) :
    flipEnd (endBetween c ε t a b h) = endBetween c ε t b a h.symm :=
  Prod.ext (congrArg c (show H.edgeBetween t a b h = H.edgeBetween t b a h.symm from
    edgeBetween_comm ..)) (ε.forward_swap t a b h).symm

omit [Category.{v} C] in
/-- Glued edges have the same end. -/
theorem endBetween_perm (c : H.tri.Edge → C) (ε : H.EdgeDirection) (f : H.tri.Face) {a b : Fin 4}
    (ha : a ≠ (H.tri.side (f, false)).2) (hb : b ≠ (H.tri.side (f, false)).2) (h : a ≠ b) :
    endBetween c ε (H.tri.side (f, true)).1 (H.tri.perm f a) (H.tri.perm f b)
        ((H.tri.perm f).injective.ne h) =
      endBetween c ε (H.tri.side (f, false)).1 a b h := by
  refine Prod.ext (congrArg c (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩).symm) (ε.forward_perm f a b ha hb)
  · simp [ha.symm, hb.symm]
  · simp [Finset.image_insert, Finset.image_singleton]

variable [MonoidalCategory C] [RightRigidCategory C] {c : H.tri.Edge → C}
  {ε : H.EdgeDirection} {t : H.tri.Tet} {π : Equiv.Perm (Fin 4)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- An edge of the graph carries the opposite edge of the tetrahedron. -/
theorem labelling_edgeEnd {u w p q : Fin 4} (h : u ≠ w) (hpq : p ≠ q)
    (he : oppositeEdge u w = (p, q)) :
    (H.labelling c ε t π).edgeEnd u w h =
      endBetween c ε t (π p) (π q) (π.injective.ne hpq) := by
  simp only [labelling, endBetween, he]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The three ends at a vertex of the graph. -/
theorem labelling_ends (τ : alternatingGroup (Fin 4)) :
    (H.labelling c ε t π).ends τ =
      [endBetween c ε t (π (τ.1 2)) (π (τ.1 3)) (π.injective.ne (τ.1.injective.ne (by decide))),
        endBetween c ε t (π (τ.1 1)) (π (τ.1 2)) (π.injective.ne (τ.1.injective.ne (by decide))),
        endBetween c ε t (π (τ.1 3)) (π (τ.1 1))
          (π.injective.ne (τ.1.injective.ne (by decide)))] := by
  obtain ⟨h₁, h₂, h₃⟩ := oppositeEdge_apply τ
  rw [TetrahedralLabelling.ends, labelling_edgeEnd _ (τ.1.injective.ne (by decide)) h₁,
    labelling_edgeEnd _ (τ.1.injective.ne (by decide)) h₂,
    labelling_edgeEnd _ (τ.1.injective.ne (by decide)) h₃]

end Ends

section Extend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {π : H.tri.Tet → Equiv.Perm (Fin 4)}
  {c : H.tri.Edge → C} {ε : H.EdgeDirection} {f : H.tri.Face} {s : Bool} {t₀ : H.tri.Tet}
  {τ₀ : alternatingGroup (Fin 4)}

variable (k) in
/-- The symmetrised vectors on a side with the value `φ` at the first edge `τ₀`. -/
def extendSide (h₀ : H.tri.side (f, s) = (t₀, π t₀ (τ₀.1 0)))
    (φ : (H.labelling c ε t₀ (π t₀)).multiplicitySpace τ₀) : H.SideVectors c ε π f s :=
  fun t τ h => by
    obtain rfl : t = t₀ := congrArg Prod.fst (h.symm.trans h₀)
    exact (H.labelling c ε t (π t)).carry (k := k) τ₀ τ
      ((π t).injective (congrArg Prod.snd (h.symm.trans h₀))) φ

variable (h₀ : H.tri.side (f, s) = (t₀, π t₀ (τ₀.1 0)))

theorem isSymmetrizedSide_extendSide (φ : (H.labelling c ε t₀ (π t₀)).multiplicitySpace τ₀) :
    H.IsSymmetrizedSide c ε π (extendSide k h₀ φ) := by
  intro t τ h
  obtain rfl : t = t₀ := congrArg Prod.fst (h.symm.trans h₀)
  exact (H.labelling c ε t (π t)).carry_turn _ _ _ _ φ

/-- Symmetrised vectors on a side are determined by one value. -/
theorem eq_extendSide {x : H.SideVectors c ε π f s} (hx : H.IsSymmetrizedSide c ε π x) :
    x = extendSide k h₀ (x t₀ τ₀ h₀) := by
  have hy := isSymmetrizedSide_extendSide (k := k) h₀ (x t₀ τ₀ h₀)
  funext t τ h
  obtain rfl : t = t₀ := congrArg Prod.fst (h.symm.trans h₀)
  have h0 : extendSide k h₀ (x t τ₀ h₀) t τ₀ h₀ = x t τ₀ h₀ :=
    (H.labelling c ε t (π t)).carry_self τ₀ rfl _
  obtain rfl | rfl | rfl := TetrahedralLabelling.eq_turn_or τ₀ τ
    ((π t).injective (congrArg Prod.snd (h.symm.trans h₀)))
  · exact h0.symm
  · exact (hx t τ₀ h₀).trans ((congrArg _ h0.symm).trans (hy t τ₀ h₀).symm)
  · have h1 : x t (τ₀ * turn) h₀ = extendSide k h₀ (x t τ₀ h₀) t (τ₀ * turn) h₀ :=
      (hx t τ₀ h₀).trans ((congrArg _ h0.symm).trans (hy t τ₀ h₀).symm)
    exact (hx t (τ₀ * turn) h₀).trans ((congrArg _ h1).trans (hy t (τ₀ * turn) h₀).symm)

theorem extendSide_sum {ι : Type*} (i : Finset ι) (a : ι → k)
    (φ : ι → (H.labelling c ε t₀ (π t₀)).multiplicitySpace τ₀) (t : H.tri.Tet)
    (τ : alternatingGroup (Fin 4)) (h : H.tri.side (f, s) = (t, π t (τ.1 0))) :
    extendSide k h₀ (∑ j ∈ i, a j • φ j) t τ h =
      ∑ j ∈ i, a j • extendSide k h₀ (φ j) t τ h := by
  obtain rfl : t = t₀ := congrArg Prod.fst (h.symm.trans h₀)
  simp [extendSide]

end Extend

section Matched

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}

/-- The first edge at the second side of a face matched with `τ` at the first side: through the
gluing the first and the last edge are exchanged. -/
def matchedTurn (hπ : H.tri.IsPositiveNumbering o π) (f : H.tri.Face)
    (τ : alternatingGroup (Fin 4)) : alternatingGroup (Fin 4) :=
  ⟨(π (H.tri.side (f, true)).1)⁻¹ * H.tri.perm f * π (H.tri.side (f, false)).1 * τ.1 *
    Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by
      rw [map_mul, map_mul, IsPositiveNumbering.sign_gluing hπ,
        Equiv.Perm.mem_alternatingGroup.1 τ.2, Equiv.Perm.sign_swap (by decide)]
      rfl)⟩

variable (hπ : H.tri.IsPositiveNumbering o π) (f : H.tri.Face) (τ : alternatingGroup (Fin 4))

/-- The numbering of a matched first edge. -/
theorem apply_matchedTurn (i : Fin 4) :
    π (H.tri.side (f, true)).1 ((matchedTurn hπ f τ).1 i) =
      H.tri.perm f (π (H.tri.side (f, false)).1 (τ.1 (Equiv.swap 1 2 i))) := by
  simp [matchedTurn]

/-- A turn on the first side is two turns on the second. -/
theorem matchedTurn_mul_turn :
    matchedTurn hπ f (τ * turn) = matchedTurn hπ f τ * turn * turn := by
  refine Subtype.ext ?_
  have h : turn.1 * Equiv.swap (1 : Fin 4) 2 = Equiv.swap 1 2 * turn.1 * turn.1 := by decide
  simp only [matchedTurn, Subgroup.coe_mul, mul_assoc] at *
  rw [h]

variable {τ}

/-- The matched first edge is at the second side. -/
theorem side_true_eq (h : H.tri.side (f, false) =
      ((H.tri.side (f, false)).1, π (H.tri.side (f, false)).1 (τ.1 0))) :
    H.tri.side (f, true) = ((H.tri.side (f, true)).1,
      π (H.tri.side (f, true)).1 ((matchedTurn hπ f τ).1 0)) := by
  refine Prod.ext rfl ?_
  rw [apply_matchedTurn, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  exact ((H.tri.perm_apex f).symm).trans (congrArg _ (congrArg Prod.snd h))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Seen from the second side the ends of a face are the flipped ends in the other order. -/
theorem ends_matchedTurn (c : H.tri.Edge → C) (ε : H.EdgeDirection)
    (h : H.tri.side (f, false) =
      ((H.tri.side (f, false)).1, π (H.tri.side (f, false)).1 (τ.1 0))) :
    (H.labelling c ε (H.tri.side (f, true)).1
        (π (H.tri.side (f, true)).1)).ends (matchedTurn hπ f τ) =
      [flipEnd ((H.labelling c ε (H.tri.side (f, false)).1
        (π (H.tri.side (f, false)).1)).edgeEnd (τ.1 0) (τ.1 2)
          (τ.1.injective.ne (by decide))),
        flipEnd ((H.labelling c ε (H.tri.side (f, false)).1
        (π (H.tri.side (f, false)).1)).edgeEnd (τ.1 0) (τ.1 3)
          (τ.1.injective.ne (by decide))),
        flipEnd ((H.labelling c ε (H.tri.side (f, false)).1
        (π (H.tri.side (f, false)).1)).edgeEnd (τ.1 0) (τ.1 1)
          (τ.1.injective.ne (by decide)))] := by
  have hne : ∀ i, i ≠ 0 → π (H.tri.side (f, false)).1 (τ.1 i) ≠ (H.tri.side (f, false)).2 :=
    fun i hi e => hi (τ.1.injective ((π _).injective (e.trans (congrArg Prod.snd h))))
  obtain ⟨h₁, h₂, h₃⟩ := oppositeEdge_apply τ
  rw [labelling_ends, labelling_edgeEnd _ (τ.1.injective.ne (by decide)) h₁,
    labelling_edgeEnd _ (τ.1.injective.ne (by decide)) h₂,
    labelling_edgeEnd _ (τ.1.injective.ne (by decide)) h₃, flipEnd_endBetween,
    flipEnd_endBetween, flipEnd_endBetween]
  simp only [apply_matchedTurn, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 1 by decide) (show (3 : Fin 4) ≠ 2 by decide)]
  rw [endBetween_perm c ε f (hne 1 (by decide)) (hne 3 (by decide))
      ((π _).injective.ne (τ.1.injective.ne (by decide))),
    endBetween_perm c ε f (hne 2 (by decide)) (hne 1 (by decide))
      ((π _).injective.ne (τ.1.injective.ne (by decide))),
    endBetween_perm c ε f (hne 3 (by decide)) (hne 2 (by decide))
      ((π _).injective.ne (τ.1.injective.ne (by decide)))]

end Matched

section States

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k} {Φ : H.Colouring G} {ε : H.EdgeDirection}
  {A : RelativeModular.RepresentativeSystem k 𝒞 X} {c : H.tri.Edge → C}

/-- The colours of a state are generic simple, and the end of an edge has the degree that the
colouring gives to it in the direction of reading. -/
theorem endBetween_mem (hC : RelativeModular.IsAmbidextrousSpherical k 𝒞 X d)
    (hΦ : Φ.IsAdmissible X) (hc : c ∈ H.states Φ ε A) (t : H.tri.Tet) {a b : Fin 4} (h : a ≠ b) :
    RelativeModular.IsGenericSimple k 𝒞 X (endBetween c ε t a b h).1 ∧
      𝒞 (Φ.value t a b) (signedEnd id (endBetween c ε t a b h)) := by
  cases hf : ε.forward t a b
  · have hf' : ε.forward t b a = true := by rw [ε.forward_swap t a b h, hf]; rfl
    obtain ⟨hm, hs⟩ := A.mem _ _ (hc t b a h.symm hf')
    rw [show H.edgeBetween t b a h.symm = H.edgeBetween t a b h from
      edgeBetween_comm ..] at hm hs
    simp only [endBetween, hf, signedEnd, cond_false]
    exact ⟨⟨hs, _, hΦ t b a h.symm, hm⟩, by
      rw [Φ.value_swap t b a]; exact hC.grading.rightDual_mem hm⟩
  · obtain ⟨hm, hs⟩ := A.mem _ _ (hc t a b h hf)
    simp only [endBetween, hf, signedEnd, cond_true]
    exact ⟨⟨hs, _, hΦ t a b h, hm⟩, hm⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}

open RelativeModular in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- The two ends at one vertex of the flipped vertex of a face have a generic tensor product. -/
theorem exists_degree_flipEnds (hC : IsAmbidextrousSpherical k 𝒞 X d) (hΦ : Φ.IsAdmissible X)
    (hc : c ∈ H.states Φ ε A) (t : H.tri.Tet) (σ : Equiv.Perm (Fin 4))
    (τ : alternatingGroup (Fin 4)) :
    ∃ g ∉ X, 𝒞 g
      (signedEnd id (flipEnd ((H.labelling c ε t σ).edgeEnd (τ.1 0) (τ.1 2)
          (τ.1.injective.ne (by decide)))) ⊗
        signedEnd id (flipEnd ((H.labelling c ε t σ).edgeEnd (τ.1 0) (τ.1 3)
          (τ.1.injective.ne (by decide))))) := by
  obtain ⟨-, h₂, h₃⟩ := oppositeEdge_apply τ
  have hne : ∀ i j, i ≠ j → σ (τ.1 i) ≠ σ (τ.1 j) := fun i j h =>
    σ.injective.ne (τ.1.injective.ne h)
  refine ⟨_, hΦ t _ _ (hne 2 3 (by decide)), ?_⟩
  rw [labelling_edgeEnd _ (τ.1.injective.ne (by decide)) h₂,
    labelling_edgeEnd _ (τ.1.injective.ne (by decide)) h₃, flipEnd_endBetween, flipEnd_endBetween,
    Φ.value_add t (σ (τ.1 2)) (σ (τ.1 1)) (σ (τ.1 3)), add_comm]
  exact hC.grading.tensor_mem (endBetween_mem hC hΦ hc t (hne 1 3 (by decide))).2
    (endBetween_mem hC hΦ hc t (hne 2 1 (by decide))).2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
open RelativeModular in
/-- The pairing of symmetrised vectors on two sides does not change when the first edge of one
side is turned and that of the other turned twice. -/
theorem thetaPairing_sideVectors_turn (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hgen : ∀ t a b (h : a ≠ b), IsGenericSimple k 𝒞 X ((H.labelling c ε t (π t)).edgeEnd a b h).1)
    {f : H.tri.Face} {s s' : Bool} {x : H.SideVectors c ε π f s} {y : H.SideVectors c ε π f s'}
    (hx : H.IsSymmetrizedSide c ε π x) (hy : H.IsSymmetrizedSide c ε π y) {t t' : H.tri.Tet}
    {σ μ μ' : alternatingGroup (Fin 4)} (h : H.tri.side (f, s) = (t, π t (σ.1 0)))
    (h' : H.tri.side (f, s') = (t', π t' (μ.1 0))) (e : μ' = μ * turn * turn)
    (h'' : H.tri.side (f, s') = (t', π t' (μ'.1 0)))
    (he : (H.labelling c ε t' (π t')).ends μ =
      [flipEnd ((H.labelling c ε t (π t)).edgeEnd (σ.1 0) (σ.1 2) (σ.1.injective.ne (by decide))),
        flipEnd ((H.labelling c ε t (π t)).edgeEnd (σ.1 0) (σ.1 3) (σ.1.injective.ne (by decide))),
        flipEnd ((H.labelling c ε t (π t)).edgeEnd (σ.1 0) (σ.1 1)
          (σ.1.injective.ne (by decide)))])
    (he' : (H.labelling c ε t' (π t')).ends μ' =
      [flipEnd ((H.labelling c ε t (π t)).edgeEnd ((σ * turn).1 0) ((σ * turn).1 2)
          ((σ * turn).1.injective.ne (by decide))),
        flipEnd ((H.labelling c ε t (π t)).edgeEnd ((σ * turn).1 0) ((σ * turn).1 3)
          ((σ * turn).1.injective.ne (by decide))),
        flipEnd ((H.labelling c ε t (π t)).edgeEnd ((σ * turn).1 0) ((σ * turn).1 1)
          ((σ * turn).1.injective.ne (by decide)))]) :
    thetaPairing k (IsGenericSimple k 𝒞 X) d (x t (σ * turn) h)
        (y t' μ' h'' ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) he')) =
      thetaPairing k (IsGenericSimple k 𝒞 X) d (x t σ h)
        (y t' μ h' ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) he)) := by
  subst e
  rw [hx t σ h, hy t' (μ * turn) h', hy t' μ h',
    ← SpineCalculus.thetaPairing_turnEnds hC.isTrivalentAmbidextrous (hgen _ _ _ _)
      (hgen _ _ _ _) (hgen _ _ _ _) (x t σ h)
      (y t' μ h' ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) he))]
  have key : ∀ {a b c a' b' c' : C × Bool} (z : 𝟙_ C ⟶ rowObj (endRow id [a, b, c]))
      (h : [a, b, c] = [a', b', c']) (h' : [c, a, b] = [c', a', b']),
      turnEnds (turnEnds (z ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) h))) =
        turnEnds (turnEnds z) ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) h') := by
    intro a b c a' b' c' z h h'
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  exact (congrArg (thetaPairing k (IsGenericSimple k 𝒞 X) d (turnEnds (x t σ h)))
    (key (y t' μ h') he he')).symm

open RelativeModular ModifiedTrace in
/-- For a positive numbering every state of an admissible colouring has dual bases at the faces. -/
theorem nonempty_faceBases (hC : IsAmbidextrousSpherical k 𝒞 X d) (hΦ : Φ.IsAdmissible X)
    (hπ : H.tri.IsPositiveNumbering o π) (hc : c ∈ H.states Φ ε A) :
    Nonempty (H.FaceBases k 𝒞 X d c ε π) := by
  classical
  have hgen : ∀ t σ a b (h : a ≠ b),
      IsGenericSimple k 𝒞 X ((H.labelling c ε t σ).edgeEnd a b h).1 := fun t σ a b h =>
    (endBetween_mem hC hΦ hc t (σ.injective.ne
      (show (oppositeEdge a b).1 ≠ (oppositeEdge a b).2 by revert a b; decide))).1
  have hfirst : ∀ f, ∃ τ : alternatingGroup (Fin 4), H.tri.side (f, false) =
      ((H.tri.side (f, false)).1, π (H.tri.side (f, false)).1 (τ.1 0)) := fun f =>
    have ⟨τ, hτ⟩ := (by decide : ∀ a : Fin 4, ∃ τ : alternatingGroup (Fin 4), τ.1 0 = a)
      ((π (H.tri.side (f, false)).1).symm (H.tri.side (f, false)).2)
    ⟨τ, Prod.ext rfl (by simp [hτ])⟩
  choose τ hτ using hfirst
  have hdeg := fun f => exists_degree_flipEnds hC hΦ hc (H.tri.side (f, false)).1
    (π (H.tri.side (f, false)).1) (τ f)
  have hdual := fun f => hC.exists_thetaDualBases (hgen (H.tri.side (f, false)).1
    (π (H.tri.side (f, false)).1) ((τ f).1 0) ((τ f).1 1) ((τ f).1.injective.ne (by decide)))
    (hdeg f).choose_spec.1 (hdeg f).choose_spec.2
  choose n bx bt hd hx ht using hdual
  let bt' := fun f i => bt f i ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
    (ends_matchedTurn hπ f c ε (hτ f)).symm)
  let vec : ∀ f s, Fin (n f) → H.SideVectors c ε π f s := fun f s i =>
    match s with
    | false => extendSide k (hτ f) (bx f i)
    | true => extendSide k (side_true_eq hπ f (hτ f)) (bt' f i)
  have hsym : ∀ f s i, H.IsSymmetrizedSide c ε π (vec f s i) := fun f s i => by
    cases s <;> exact isSymmetrizedSide_extendSide _ _
  refine ⟨⟨n, vec, hsym, fun f s x hsx => ?_, fun f i j t σ h => ?_⟩⟩
  · cases s
    · obtain ⟨a, ha⟩ : ∃ a : Fin (n f) → k, x _ _ (hτ f) = ∑ i, a i • bx f i := ⟨_, hx f _⟩
      refine ⟨a, fun t σ h => ?_⟩
      rw [eq_extendSide (k := k) (hτ f) hsx, ha]
      exact extendSide_sum _ _ _ _ t σ h
    · obtain ⟨a, ha⟩ : ∃ a : Fin (n f) → k,
          x _ _ (side_true_eq hπ f (hτ f)) = ∑ i, a i • bt' f i := by
        refine ⟨fun i => thetaPairing k (IsGenericSimple k 𝒞 X) d (bx f i)
          (x _ _ (side_true_eq hπ f (hτ f)) ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
            (ends_matchedTurn hπ f c ε (hτ f)))), ?_⟩
        refine (cancel_mono (eqToHom (congrArg (fun l => rowObj (endRow id l))
          (ends_matchedTurn hπ f c ε (hτ f))))).1 ((ht f _).trans ?_)
        simp [bt', Preadditive.sum_comp, Linear.smul_comp]
      refine ⟨a, fun t σ h => ?_⟩
      rw [eq_extendSide (k := k) (side_true_eq hπ f (hτ f)) hsx, ha]
      exact extendSide_sum _ _ _ _ t σ h
  · obtain rfl : t = (H.tri.side (f, false)).1 := (congrArg Prod.fst h).symm
    refine ⟨_, matchedTurn hπ f σ, side_true_eq hπ f h, apply_matchedTurn hπ f σ 1,
      apply_matchedTurn hπ f σ 2, ends_matchedTurn hπ f c ε h, ?_⟩
    have base : thetaPairing k (IsGenericSimple k 𝒞 X) d (vec f false i _ (τ f) (hτ f))
        (vec f true j _ _ (side_true_eq hπ f (hτ f)) ≫ eqToHom (congrArg
          (fun l => rowObj (endRow id l)) (ends_matchedTurn hπ f c ε (hτ f)))) =
          if i = j then 1 else 0 := by
      have e₁ : vec f false i _ (τ f) (hτ f) = bx f i :=
        TetrahedralLabelling.carry_self _ _ _ _
      have e₂ : vec f true j _ _ (side_true_eq hπ f (hτ f)) ≫ eqToHom (congrArg
          (fun l => rowObj (endRow id l)) (ends_matchedTurn hπ f c ε (hτ f))) = bt f j := by
        rw [show vec f true j _ _ (side_true_eq hπ f (hτ f)) = bt' f j from
          TetrahedralLabelling.carry_self _ _ _ _]
        simp [bt']
      exact (congrArg₂ (thetaPairing k (IsGenericSimple k 𝒞 X) d) e₁ e₂).trans (hd f i j)
    have step : ∀ σ (h : H.tri.side (f, false) =
        ((H.tri.side (f, false)).1, π (H.tri.side (f, false)).1 (σ.1 0))),
        thetaPairing k (IsGenericSimple k 𝒞 X) d (vec f false i _ (σ * turn) h)
          (vec f true j _ _ (side_true_eq hπ f (τ := σ * turn) h) ≫ eqToHom (congrArg
            (fun l => rowObj (endRow id l)) (ends_matchedTurn hπ f c ε (τ := σ * turn) h))) =
        thetaPairing k (IsGenericSimple k 𝒞 X) d (vec f false i _ σ h)
          (vec f true j _ _ (side_true_eq hπ f h) ≫ eqToHom (congrArg
            (fun l => rowObj (endRow id l)) (ends_matchedTurn hπ f c ε h))) := by
      intro σ h
      exact thetaPairing_sideVectors_turn hC (fun t => hgen t (π t)) (hsym f false i)
        (hsym f true j) h (side_true_eq hπ f h) (matchedTurn_mul_turn hπ f σ)
        (side_true_eq hπ f (τ := σ * turn) h) (ends_matchedTurn hπ f c ε h)
        (ends_matchedTurn hπ f c ε (τ := σ * turn) h)
    obtain e | e | e := TetrahedralLabelling.eq_turn_or (τ f) σ
      ((π _).injective (congrArg Prod.snd (h.symm.trans (hτ f))))
    · subst e; exact base
    · subst e; exact (step (τ f) (hτ f)).trans base
    · subst e; exact ((step (τ f * turn) (hτ f)).trans (step (τ f) (hτ f))).trans base

end States

end TuraevViro.HTriangulation

end
