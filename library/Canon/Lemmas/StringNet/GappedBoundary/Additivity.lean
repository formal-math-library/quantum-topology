/-
Additivity of the coloured loop operators in the colour of one plaquette.
-/
import Canon.Lemmas.StringNet.GappedBoundary.ColourVertex
import Canon.Lemmas.TensorCat.GappedBoundary.CornerEnds
import Canon.Lemmas.TensorCat.RibbonOfSpherical

/-!
# The coloured loop operators are additive in the colour of a plaquette

Let all vertices of a plaquette `p` be active and let a colouring `t` be a retract of `s` that
agrees with it away from `p`. The operator of `t` is that of `s` with an idempotent on every side
of `p`. The idempotent passes round the corners, so it may stand on a single side, where the
operator is linear in it.

* `StringNet.SurfaceLattice.insertionTerm_congr`: a term depends on its vertices only.
* `StringNet.SurfaceLattice.colourOperator_retract`: the operator of a retract.
* `StringNet.SurfaceLattice.sum_colourOperator_of_retracts`: a complete family of retracts.
* `StringNet.SurfaceLattice.colourOperator_eq_sum`: additivity.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary
open BoundaryLattice (endEdgeOf leavesOf cornerSidesOf SidesMeetOf)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

section Vertex

variable {P : Type*} {s : P → C} (ε : ∀ q, s q ⟶ s q)

/-- Two copies of the idempotents on a bulk edge. -/
def edgePair (l r : P) (u : Bool → Bool) (X : C) :
    (bulkEdge (s l) (s r) X ⟶ bulkEdge (s l) (s r) X) ×
      (bulkEdge (s l) (s r) X ⟶ bulkEdge (s l) (s r) X) :=
  (edgeEnd ε l r (u true) (u false) X, edgeEnd ε l r (u true) (u false) X)

/-- Two copies of the idempotent on a boundary edge. -/
def bdryPair (q : P) (u : Bool) (m : M) :
    (s q ⊙ₗ m ⟶ s q ⊙ₗ m) × (s q ⊙ₗ m ⟶ s q ⊙ₗ m) :=
  (pick (ε q) u ⊙ₗₘ 𝟙 m, pick (ε q) u ⊙ₗₘ 𝟙 m)

/-- Only the corners with a chosen end matter at a bulk vertex. -/
theorem bulkSandwich_corner_congr (hε : ∀ q, ε q ≫ ε q = ε q) (split : Bool)
    {lA rA lB rB lC rC : P} (h₁ : lB = lA) (h₂ : rB = lC) (h₃ : rC = rA) (A B D : C)
    {u₀ u₁ u₂ u₀' u₁' u₂' : Bool → Bool}
    (hl : (u₀ true || u₁ true) = (u₀' true || u₁' true))
    (hm : (u₁ false || u₂ true) = (u₁' false || u₂' true))
    (hr : (u₂ false || u₀ false) = (u₂' false || u₀' false)) :
    bulkSandwich k split (edgePair ε lA rA u₀ A) (edgePair ε lB rB u₁ B) (edgePair ε lC rC u₂ D) ∘ₗ
        bulkInsert k split (congrArg s h₁.symm) (congrArg s h₂) (congrArg s h₃) A B D =
      bulkSandwich k split (edgePair ε lA rA u₀' A) (edgePair ε lB rB u₁' B)
          (edgePair ε lC rC u₂' D) ∘ₗ
        bulkInsert k split (congrArg s h₁.symm) (congrArg s h₂) (congrArg s h₃) A B D := by
  cases split
  · refine LinearMap.ext fun (φ : B ⊗ D ⟶ A) => ?_
    exact mergeInsert_corner_congr ε hε h₁ h₂ h₃ φ (by simpa [Bool.or_comm] using hl) hm hr
  · refine LinearMap.ext fun (φ : A ⟶ B ⊗ D) => ?_
    exact splitInsert_corner_congr ε hε h₁ h₂ h₃ φ hl hm hr

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Only the corners with a chosen end matter at a boundary vertex. -/
theorem boundarySandwich_corner_congr (hε : ∀ q, ε q ≫ ε q = ε q) (split : Bool)
    {l r qB qA : P} (e₁ : l = bif split then qB else qA) (e₂ : r = bif split then qA else qB)
    (h₁ : s l = bif split then s qB else s qA) (h₂ : s r = bif split then s qA else s qB)
    (x : C) (m n : M) {u u' : Bool → Bool} {b b' a a' : Bool}
    (hB : (u split || b) = (u' split || b')) (hA : (u (!split) || a) = (u' (!split) || a')) :
    boundarySandwich k split (edgePair ε l r u x) (bdryPair ε qB b m) (bdryPair ε qA a n) ∘ₗ
        boundaryInsert k split h₁ h₂ x m n =
      boundarySandwich k split (edgePair ε l r u' x) (bdryPair ε qB b' m) (bdryPair ε qA a' n) ∘ₗ
        boundaryInsert k split h₁ h₂ x m n := by
  cases split
  · refine LinearMap.ext fun (φ : x ⊙ₗ m ⟶ n) => ?_
    exact inInsert_corner_congr ε hε e₁ e₂ φ hA hB
  · refine LinearMap.ext fun (φ : m ⟶ x ⊙ₗ n) => ?_
    exact outInsert_corner_congr ε hε e₁ e₂ φ hB hA

variable {t : P → C} (f : ∀ q, t q ⟶ s q) (g : ∀ q, s q ⟶ t q)

/-- The morphisms between the edges of a colouring and of a retract. -/
def retractPair (l r : P) (X : C) :
    (bulkEdge (t l) (t r) X ⟶ bulkEdge (s l) (s r) X) ×
      (bulkEdge (s l) (s r) X ⟶ bulkEdge (t l) (t r) X) :=
  (bulkMap (f l) (g r) (𝟙 X), bulkMap (g l) (f r) (𝟙 X))

/-- The morphisms between the boundary edges of a colouring and of a retract. -/
def bdryRetractPair (q : P) (m : M) :
    (t q ⊙ₗ m ⟶ s q ⊙ₗ m) × (s q ⊙ₗ m ⟶ t q ⊙ₗ m) :=
  (f q ⊙ₗₘ 𝟙 m, g q ⊙ₗₘ 𝟙 m)

/-- The insertion of a retract at a bulk vertex. -/
theorem bulkInsert_retract (hfg : ∀ q, f q ≫ g q = 𝟙 (t q)) (split : Bool)
    {lA rA lB rB lC rC : P} (h₁ : lB = lA) (h₂ : rB = lC) (h₃ : rC = rA) (A B D : C) :
    bulkSandwich k split (retractPair f g lA rA A) (retractPair f g lB rB B)
          (retractPair f g lC rC D) ∘ₗ
        bulkInsert k split (congrArg s h₁.symm) (congrArg s h₂) (congrArg s h₃) A B D =
      bulkInsert k split (congrArg t h₁.symm) (congrArg t h₂) (congrArg t h₃) A B D := by
  cases split
  · exact LinearMap.ext fun (φ : B ⊗ D ⟶ A) => mergeInsert_retract f g hfg h₁ h₂ h₃ φ
  · exact LinearMap.ext fun (φ : A ⟶ B ⊗ D) => splitInsert_retract f g hfg h₁ h₂ h₃ φ

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The insertion of a retract at a boundary vertex. -/
theorem boundaryInsert_retract (hfg : ∀ q, f q ≫ g q = 𝟙 (t q)) (split : Bool)
    {l r qB qA : P} (e₁ : l = bif split then qB else qA) (e₂ : r = bif split then qA else qB)
    (h₁ : s l = bif split then s qB else s qA) (h₂ : s r = bif split then s qA else s qB)
    (h₁' : t l = bif split then t qB else t qA) (h₂' : t r = bif split then t qA else t qB)
    (x : C) (m n : M) :
    boundarySandwich k split (retractPair f g l r x) (bdryRetractPair f g qB m)
          (bdryRetractPair f g qA n) ∘ₗ boundaryInsert k split h₁ h₂ x m n =
      boundaryInsert k split h₁' h₂' x m n := by
  cases split
  · exact LinearMap.ext fun (φ : x ⊙ₗ m ⟶ n) => inInsert_retract f g hfg e₁ e₂ φ
  · exact LinearMap.ext fun (φ : m ⟶ x ⊙ₗ n) => outInsert_retract f g hfg e₁ e₂ φ

end Vertex

section Additive

omit [PivotalCategoryB C] in
/-- The map of an edge is additive in the colour on the left. -/
theorem sum_bulkMap_left {J : Type*} [Fintype J] {s s' t t' X X' : C} (f : J → (s ⟶ s'))
    (g : t' ⟶ t) (h : X ⟶ X') : ∑ j, bulkMap (f j) g h = bulkMap (∑ j, f j) g h := by
  simp only [bulkMap, sum_tensor]

omit [PivotalCategoryB C] in
/-- The map of an edge is additive in the colour on the right. -/
theorem sum_bulkMap_right {J : Type*} [Fintype J] {s s' t t' X X' : C} (f : s ⟶ s')
    (g : J → (t' ⟶ t)) (h : X ⟶ X') : ∑ j, bulkMap f (g j) h = bulkMap f (∑ j, g j) h := by
  simp only [bulkMap, rightAdjointMate_sum, tensor_sum]

end Additive

namespace SurfaceLattice

variable {V W E : Type*} {L : SurfaceLattice V W E}

section Congr

variable {act : V → Prop} {actB : W → Prop} {l l' : Labels C M (W := W) (E := E)}
  {I J : L.Insertion k C M l}
  {ι : ∀ e, (l'.1 e).out ⟶ I.obj e} {π : ∀ e, I.obj e ⟶ (l'.1 e).out}
  {κ : ∀ w, (l'.2 w).out ⟶ I.bdryObj w} {ρ : ∀ w, I.bdryObj w ⟶ (l'.2 w).out}
  {ι' : ∀ e, (l'.1 e).out ⟶ J.obj e} {π' : ∀ e, J.obj e ⟶ (l'.1 e).out}
  {κ' : ∀ w, (l'.2 w).out ⟶ J.bdryObj w} {ρ' : ∀ w, J.bdryObj w ⟶ (l'.2 w).out}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [ActionLinear k C M] in
/-- A term only depends on its maps at the active vertices and on its weights at the others. -/
theorem insertionTerm_congr
    (hV : ∀ v, act v →
      bulkSandwich k (L.split v) (ι (L.leg v 0), π (L.leg v 0)) (ι (L.leg v 1), π (L.leg v 1))
          (ι (L.leg v 2), π (L.leg v 2)) ∘ₗ I.bulk v =
        bulkSandwich k (L.split v) (ι' (L.leg v 0), π' (L.leg v 0))
          (ι' (L.leg v 1), π' (L.leg v 1)) (ι' (L.leg v 2), π' (L.leg v 2)) ∘ₗ J.bulk v)
    (hV₀ : ∀ v, ¬act v → ∀ i, I.endWeight l' ι π (.inl (v, i)) = J.endWeight l' ι' π' (.inl (v, i)))
    (hB : ∀ w, actB w →
      boundarySandwich k (L.boundarySplit w) (ι (L.boundaryLeg w), π (L.boundaryLeg w))
          (κ (L.next.symm w), ρ (L.next.symm w)) (κ w, ρ w) ∘ₗ I.bdry w =
        boundarySandwich k (L.boundarySplit w) (ι' (L.boundaryLeg w), π' (L.boundaryLeg w))
          (κ' (L.next.symm w), ρ' (L.next.symm w)) (κ' w, ρ' w) ∘ₗ J.bdry w)
    (hB₀ : ∀ w, ¬actB w → I.endWeight l' ι π (.inr w) = J.endWeight l' ι' π' (.inr w) ∧
      I.bdryEndIn _ _ (κ (L.next.symm w)) = J.bdryEndIn _ _ (κ' (L.next.symm w)) ∧
      I.bdryEndOut _ _ (ρ w) = J.bdryEndOut _ _ (ρ' w)) :
    insertionTerm act actB I l' ι π κ ρ = insertionTerm act actB J l' ι' π' κ' ρ' := by
  classical
  unfold insertionTerm
  congr 1 <;> funext j
  · unfold bulkFactor
    split_ifs with h
    · exact congrArg (_ ∘ₗ ·) ((LinearMap.comp_assoc _ _ _).symm.trans
        ((congrArg (· ∘ₗ _) (hV j h)).trans (LinearMap.comp_assoc _ _ _)))
    · rw [hV₀ j h, hV₀ j h, hV₀ j h]
  · unfold bdryFactor
    split_ifs with h
    · exact congrArg (_ ∘ₗ ·) ((LinearMap.comp_assoc _ _ _).symm.trans
        ((congrArg (· ∘ₗ _) (hB j h)).trans (LinearMap.comp_assoc _ _ _)))
    · obtain ⟨h₁, h₂, h₃⟩ := hB₀ j h
      rw [h₁, h₂, h₃]

end Congr

section Sides

variable (L)

/-- The place of a side at an end of an edge: an end of a bulk edge with a side of the edge, or
an end of a boundary edge. -/
def slotEnd : (V × Fin 3 ⊕ W) × Bool ⊕ W × Bool → Side W E × Bool
  | .inl (x, b) => (.inl (endEdgeOf L.leg L.boundaryLeg x, b), leavesOf L.split L.boundarySplit x)
  | .inr (w, b) => (.inr w, b)

/-- The first (`true`) or second end of a side at a corner, as a place. -/
def cornerSlot : Corner V W × Bool → (V × Fin 3 ⊕ W) × Bool ⊕ W × Bool
  | (.inl (v, i), true) => .inl (.inl (v, ![1, 0, 0] i), ![false, false, true] i)
  | (.inl (v, i), false) => .inl (.inl (v, ![2, 2, 1] i), ![true, false, true] i)
  | (.inr (w, b), true) => .inl (.inr w, b)
  | (.inr (w, b), false) =>
    .inr (if L.boundarySplit w = b then (L.next.symm w, false) else (w, true))

/-- The first (`true`) or second end of a side at a corner, `true` where the edge leaves. -/
def cornerEnd (cb : Corner V W × Bool) : Side W E × Bool :=
  L.slotEnd (L.cornerSlot cb)

omit [MonoidalPreadditive C] in
/-- An end of a side belongs to one corner only. -/
theorem cornerEnd_injective : Function.Injective L.cornerEnd := by
  have hs : Function.Injective L.slotEnd := by
    rintro (⟨x, b⟩ | ⟨w, b⟩) (⟨y, b'⟩ | ⟨w', b'⟩) h <;>
      simp only [slotEnd, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at h
    · obtain ⟨⟨he, rfl⟩, hb⟩ := h
      rw [L.end_unique he hb]
    · rw [h.1, h.2]
  refine hs.comp ?_
  rintro ⟨⟨v, i⟩ | ⟨w, b⟩, x⟩ ⟨⟨v', i'⟩ | ⟨w', b'⟩, x'⟩ h <;>
    cases x <;> cases x' <;> simp only [cornerSlot] at h <;>
    try simp at h
  all_goals try (obtain ⟨⟨rfl, h⟩, h'⟩ := h; fin_cases i <;> fin_cases i' <;> simp_all)
  · cases b <;> cases b' <;> cases hw : L.boundarySplit w <;> cases hw' : L.boundarySplit w' <;>
      simp_all
  · simp_all

/-- The first side at a corner. -/
theorem cornerEnd_true_fst (c : Corner V W) :
    (L.cornerEnd (c, true)).1 = (L.cornerSides c).1 := by
  rcases c with ⟨v, i⟩ | ⟨w, b⟩
  · fin_cases i <;> rfl
  · rfl

/-- The second side at a corner. -/
theorem cornerEnd_false_fst (c : Corner V W) :
    (L.cornerEnd (c, false)).1 = (L.cornerSides c).2 := by
  rcases c with ⟨v, i⟩ | ⟨w, b⟩
  · fin_cases i <;> rfl
  · cases b <;> cases h : L.boundarySplit w <;>
      simp [cornerEnd, cornerSlot, slotEnd, cornerSides, cornerSidesOf, h]

/-- The ends chosen by a set of sides: those where the edges leave. -/
def tailEnds (U : Side W E → Bool) (z : Side W E × Bool) : Bool :=
  z.2 && U z.1

end Sides

variable (k C M L) [IsAlgClosed k] [IsLocallyFinite k C] [IsLocallyFinite k M] {s : L.Plaquette → C}
  (ε : ∀ q, s q ⟶ s q) (l : Labels C M (W := W) (E := E))

/-- The chosen idempotents at one kind of end of the bulk edges. -/
def endMap (a : Side W E × Bool → Bool) (h : Bool) (e : E) :
    bulkEdge (s (L.leftPlaquette e)) (s (L.rightPlaquette e)) (l.1 e).out ⟶
      bulkEdge (s (L.leftPlaquette e)) (s (L.rightPlaquette e)) (l.1 e).out :=
  edgeEnd ε (L.leftPlaquette e) (L.rightPlaquette e) (a (.inl (e, true), h))
    (a (.inl (e, false), h)) _

/-- The chosen idempotents at one kind of end of the boundary edges. -/
def bdryEndMap (a : Side W E × Bool → Bool) (h : Bool) (w : W) :
    s (L.sidePlaquette w) ⊙ₗ (l.2 w).out ⟶ s (L.sidePlaquette w) ⊙ₗ (l.2 w).out :=
  pick (ε (L.sidePlaquette w)) (a (.inr w, h)) ⊙ₗₘ 𝟙 _

variable [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  (act : V → Prop) (actB : W → Prop)

/-- The term of a labelling with the chosen idempotents applied. -/
def endOperator (a : Side W E × Bool → Bool) : Module.End k (L.Space k C M) :=
  sumTerm act actB ((L.colourFamily k C M s).at l)
    (fun e => someResolution k
      (bulkEdge (s (L.leftPlaquette e)) (s (L.rightPlaquette e)) (l.1 e).out))
    (fun w => someResolution k (s (L.sidePlaquette w) ⊙ₗ (l.2 w).out))
    (endMap C M L ε l a false) (endMap C M L ε l a true) (bdryEndMap C M L ε l a false)
    (bdryEndMap C M L ε l a true)

variable {k C M L act actB ε} {p : L.Plaquette} (hact : ∀ v, L.OnPlaquette p v → act v)
  (hactB : ∀ w, L.BoundaryOnPlaquette p w → actB w) (hε : ∀ q, ε q ≫ ε q = ε q)

omit [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W] in
/-- The plaquettes at the legs of a vertex away from `p`. -/
theorem ne_of_not_onPlaquette {v : V} (h : ¬L.OnPlaquette p v) (i : Fin 3) :
    L.leftPlaquette (L.leg v i) ≠ p ∧ L.rightPlaquette (L.leg v i) ≠ p := by
  simp only [onPlaquette_iff, not_or] at h
  fin_cases i
  · exact ⟨h.2.2, h.2.1⟩
  · exact ⟨L.leftPlaquette_leg_one v ▸ h.2.2, h.1⟩
  · exact ⟨L.rightPlaquette_leg_one v ▸ h.1, L.rightPlaquette_leg_two v ▸ h.2.1⟩

omit [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W] in
/-- The plaquettes at the edges of a boundary vertex away from `p`. -/
theorem ne_of_not_boundaryOnPlaquette {w : W} (h : ¬L.BoundaryOnPlaquette p w) :
    L.leftPlaquette (L.boundaryLeg w) ≠ p ∧ L.rightPlaquette (L.boundaryLeg w) ≠ p ∧
      L.sidePlaquette w ≠ p ∧ L.sidePlaquette (L.next.symm w) ≠ p := by
  simp only [boundaryOnPlaquette_iff, not_or] at h
  have h₁ := L.leftPlaquette_boundaryLeg w
  have h₂ := L.rightPlaquette_boundaryLeg w
  cases hs : L.boundarySplit w <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h₁ h₂
  · exact ⟨h.1, h.2, h₁ ▸ h.1, h₂ ▸ h.2⟩
  · exact ⟨h.1, h.2, h₂ ▸ h.2, h₁ ▸ h.1⟩

include hact hactB hε in
/-- Only the corners with a chosen end matter. -/
theorem endOperator_congr (hε₁ : ∀ q, q ≠ p → ε q = 𝟙 (s q)) {a a' : Side W E × Bool → Bool}
    (h : ∀ c, (a (L.cornerEnd (c, true)) || a (L.cornerEnd (c, false))) =
      (a' (L.cornerEnd (c, true)) || a' (L.cornerEnd (c, false)))) :
    endOperator k C M L ε l act actB a = endOperator k C M L ε l act actB a' := by
  have hid : ∀ q b, q ≠ p → pick (ε q) b = 𝟙 (s q) := fun q b hq => by
    cases b <;> simp [hε₁ q hq]
  have hE : ∀ (a : Side W E × Bool → Bool) b e, L.leftPlaquette e ≠ p → L.rightPlaquette e ≠ p →
      endMap C M L ε l a b e = 𝟙 _ := fun a b e h₁ h₂ => by
    simp [endMap, edgeEnd, hid _ _ h₁, hid _ _ h₂, bulkMap_id]
  have hW : ∀ (a : Side W E × Bool → Bool) b w, L.sidePlaquette w ≠ p →
      bdryEndMap C M L ε l a b w = 𝟙 _ := fun a b w h₁ => by
    simp [bdryEndMap, hid _ _ h₁]
  unfold endOperator sumTerm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    insertionTerm_congr (fun v _ => ?_) (fun v hv m => ?_) (fun w _ => ?_) fun w hw => ?_
  · let u (a : Side W E × Bool → Bool) (x : Fin 3) (b : Bool) : Bool :=
      a (.inl (L.leg v x, b), leavesOf L.split L.boundarySplit (.inl (v, x)))
    have key : ∀ a : Side W E × Bool → Bool, ∀ {A B D}
        (r₀ : (A ⟶ _) × (_ ⟶ A)) (r₁ : (B ⟶ _) × (_ ⟶ B)) (r₂ : (D ⟶ _) × (_ ⟶ D)),
        bulkSandwich k (L.split v)
            (r₀.1 ≫ endMap C M L ε l a false (L.leg v 0),
              endMap C M L ε l a true (L.leg v 0) ≫ r₀.2)
            (r₁.1 ≫ endMap C M L ε l a false (L.leg v 1),
              endMap C M L ε l a true (L.leg v 1) ≫ r₁.2)
            (r₂.1 ≫ endMap C M L ε l a false (L.leg v 2),
              endMap C M L ε l a true (L.leg v 2) ≫ r₂.2) =
          bulkSandwich k (L.split v) r₀ r₁ r₂ ∘ₗ bulkSandwich k (L.split v)
            (edgePair ε _ _ (u a 0) _) (edgePair ε _ _ (u a 1) _) (edgePair ε _ _ (u a 2) _) := by
      intro a A B D r₀ r₁ r₂
      rw [bulkSandwich_comp]
      apply bulkSandwich_congr <;>
        cases hs : L.split v <;> simp [pairComp, edgePair, u, endMap, leavesOf, hs]
    refine (congrArg (· ∘ₗ _) (key a (_, _) (_, _) (_, _))).trans
      (Eq.trans ?_ (congrArg (· ∘ₗ _) (key a' (_, _) (_, _) (_, _))).symm)
    refine (LinearMap.comp_assoc _ _ _).trans (Eq.trans ?_ (LinearMap.comp_assoc _ _ _).symm)
    refine congrArg (_ ∘ₗ ·) (bulkSandwich_corner_congr ε hε (L.split v)
      (L.leftPlaquette_leg_one v) (L.rightPlaquette_leg_one v) (L.rightPlaquette_leg_two v)
      _ _ _ ?_ (h (.inl (v, 0))) ?_)
    · exact h (.inl (v, 2))
    · exact ((Bool.or_comm _ _).trans (h (.inl (v, 1)))).trans (Bool.or_comm _ _)
  · obtain ⟨h₁, h₂⟩ := ne_of_not_onPlaquette (fun hp => hv (hact v hp)) m
    simp only [Insertion.endWeight, endEdgeOf, Sum.elim_inl, hE _ _ _ h₁ h₂]
  · let u (a : Side W E × Bool → Bool) (b : Bool) : Bool :=
      a (.inl (L.boundaryLeg w, b), L.boundarySplit w)
    have key : ∀ a : Side W E × Bool → Bool, ∀ {A} {B D : M}
        (r : (A ⟶ _) × (_ ⟶ A)) (r₁ : (B ⟶ _) × (_ ⟶ B)) (r₂ : (D ⟶ _) × (_ ⟶ D)),
        boundarySandwich k (L.boundarySplit w)
            (r.1 ≫ endMap C M L ε l a false (L.boundaryLeg w),
              endMap C M L ε l a true (L.boundaryLeg w) ≫ r.2)
            (r₁.1 ≫ bdryEndMap C M L ε l a false (L.next.symm w),
              bdryEndMap C M L ε l a true (L.next.symm w) ≫ r₁.2)
            (r₂.1 ≫ bdryEndMap C M L ε l a false w, bdryEndMap C M L ε l a true w ≫ r₂.2) =
          boundarySandwich k (L.boundarySplit w) r r₁ r₂ ∘ₗ boundarySandwich k (L.boundarySplit w)
            (edgePair ε _ _ (u a) _) (bdryPair ε _ (a (.inr (L.next.symm w), false)) _)
            (bdryPair ε _ (a (.inr w, true)) _) := by
      intro a A B D r r₁ r₂
      rw [boundarySandwich_comp]
      apply boundarySandwich_congr
      · cases hs : L.boundarySplit w <;> simp [pairComp, edgePair, u, endMap, hs]
      · simp [pairComp, bdryPair, bdryEndMap]
      · simp [pairComp, bdryPair, bdryEndMap]
    refine (congrArg (· ∘ₗ _) (key a (_, _) (_, _) (_, _))).trans
      (Eq.trans ?_ (congrArg (· ∘ₗ _) (key a' (_, _) (_, _) (_, _))).symm)
    refine (LinearMap.comp_assoc _ _ _).trans (Eq.trans ?_ (LinearMap.comp_assoc _ _ _).symm)
    have ht := h (.inr (w, true))
    have hf := h (.inr (w, false))
    refine congrArg (_ ∘ₗ ·) (boundarySandwich_corner_congr ε hε (L.boundarySplit w) ?_ ?_ _ _
      _ _ _ ?_ ?_)
    · rw [L.leftPlaquette_boundaryLeg w]
      cases L.boundarySplit w <;> rfl
    · rw [L.rightPlaquette_boundaryLeg w]
      cases L.boundarySplit w <;> rfl
    all_goals
      cases hs : L.boundarySplit w <;>
        simp [u, cornerEnd, cornerSlot, slotEnd, endEdgeOf, leavesOf, hs] at ht hf ⊢ <;>
        first | exact ht | exact hf
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := ne_of_not_boundaryOnPlaquette fun hp => hw (hactB w hp)
    simp only [Insertion.endWeight, endEdgeOf, Sum.elim_inr, hE _ _ _ h₁ h₂, hW _ _ _ h₃,
      hW _ _ _ h₄, and_self]

include hε in
/-- All chosen ends may be moved to where the edges leave. -/
theorem endOperator_eq_tailEnds (a : Side W E × Bool → Bool) :
    endOperator k C M L ε l act actB a =
      endOperator k C M L ε l act actB (tailEnds fun x => a (x, false) || a (x, true)) := by
  unfold endOperator
  refine (sumTerm_eq_resolved act actB _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (sumTerm_eq_resolved act actB _ _ _ _ _ _ _).symm)
  congr 1 <;> funext e
  · refine (edgeEnd_comp ε hε _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (edgeEnd_comp ε hε _ _ _ _ _ _ _).symm)
    simp [tailEnds, Bool.or_comm]
  · refine (actionHom_comp _ _ _ _).symm.trans (Eq.trans ?_ (actionHom_comp _ _ _ _))
    simp [tailEnds, pick_comp_pick (hε _), Bool.or_comm]

/-- Only the idempotents applied matter. -/
theorem endOperator_eq_of_pick_eq {a a' : Side W E × Bool → Bool}
    (h : ∀ x b, pick (ε (L.plaquetteAt x)) (a (x, b)) = pick (ε (L.plaquetteAt x)) (a' (x, b))) :
    endOperator k C M L ε l act actB a = endOperator k C M L ε l act actB a' := by
  have e₁ : ∀ b, endMap C M L ε l a b = endMap C M L ε l a' b := fun b => funext fun e => by
    have h₁ := h (.inl (e, true)) b
    have h₂ := h (.inl (e, false)) b
    simp only [endMap, edgeEnd, leftPlaquette, rightPlaquette] at h₁ h₂ ⊢
    rw [h₁, h₂]
  have e₂ : ∀ b, bdryEndMap C M L ε l a b = bdryEndMap C M L ε l a' b := fun b => funext fun w => by
    have h₁ := h (.inr w) b
    simp only [bdryEndMap, sidePlaquette] at h₁ ⊢
    rw [h₁]
  rw [endOperator, endOperator, e₁, e₁, e₂, e₂]

include hact hactB hε in
/-- A chosen side may be joined by a side next to it. -/
theorem endOperator_tailEnds_adj [DecidableEq (Side W E)] (hε₁ : ∀ q, q ≠ p → ε q = 𝟙 (s q))
    {x y : Side W E} (hxy : SidesMeetOf L.leg L.boundarySplit L.boundaryLeg L.next x y)
    (U : Side W E → Bool) :
    (U x = true → endOperator k C M L ε l act actB (tailEnds U) =
      endOperator k C M L ε l act actB (tailEnds (Function.update U y true))) ∧
    (U y = true → endOperator k C M L ε l act actB (tailEnds U) =
      endOperator k C M L ε l act actB (tailEnds (Function.update U x true))) := by
  obtain ⟨c, hc⟩ := hxy
  suffices step : ∀ b : Bool, U (L.cornerEnd (c, b)).1 = true →
      endOperator k C M L ε l act actB (tailEnds U) = endOperator k C M L ε l act actB
        (tailEnds (Function.update U (L.cornerEnd (c, !b)).1 true)) by
    have h₁ := L.cornerEnd_true_fst c
    have h₂ := L.cornerEnd_false_fst c
    simp only [cornerSides, hc] at h₁ h₂
    exact ⟨fun h => by simpa [h₂] using step true (by rwa [h₁]),
      fun h => by simpa [h₁] using step false (by rwa [h₂])⟩
  intro b hb
  classical
  let a₁ : Side W E × Bool → Bool := fun z => tailEnds U z || decide (z = L.cornerEnd (c, b))
  let a₂ : Side W E × Bool → Bool := fun z => a₁ z || decide (z = L.cornerEnd (c, !b))
  obtain ⟨z₀, i, hz⟩ : ∃ z₀ i, L.cornerEnd (c, b) = (z₀, i) := ⟨_, _, rfl⟩
  obtain ⟨z₁, i', hz'⟩ : ∃ z₁ i', L.cornerEnd (c, !b) = (z₁, i') := ⟨_, _, rfl⟩
  rw [hz] at hb
  rw [hz']
  have h₁ : endOperator k C M L ε l act actB (tailEnds U) =
      endOperator k C M L ε l act actB a₁ := by
    rw [endOperator_eq_tailEnds l hε a₁]
    congr 1
    funext z
    by_cases hzz : z.1 = z₀ <;> cases i <;> simp_all [a₁, tailEnds, Prod.ext_iff]
  have h₂ : endOperator k C M L ε l act actB a₁ = endOperator k C M L ε l act actB a₂ := by
    refine endOperator_congr l hact hactB hε hε₁ fun c' => ?_
    by_cases hc' : c' = c
    · subst hc'
      cases b <;> simp [a₁, a₂]
    · have hne : ∀ i : Bool, L.cornerEnd (c', i) ≠ L.cornerEnd (c, !b) := fun i h =>
        hc' (congrArg Prod.fst (L.cornerEnd_injective h))
      simp [a₂, hne]
  rw [h₁, h₂, endOperator_eq_tailEnds l hε a₂]
  congr 1
  funext z
  by_cases h₀ : z.1 = z₀ <;> by_cases h₃ : z.1 = z₁ <;>
    cases i <;> cases i' <;> simp_all [a₁, a₂, tailEnds, Prod.ext_iff]

include hact hactB hε in
/-- All sides connected to a chosen side may be chosen. -/
theorem endOperator_tailEnds_eq_of_connected [DecidableEq (Side W E)]
    (hε₁ : ∀ q, q ≠ p → ε q = 𝟙 (s q)) {x : Side W E} (S : Finset (Side W E))
    (hS : ∀ y ∈ S,
      Relation.EqvGen (SidesMeetOf L.leg L.boundarySplit L.boundaryLeg L.next) x y) :
    endOperator k C M L ε l act actB (tailEnds fun y => decide (y = x)) =
      endOperator k C M L ε l act actB (tailEnds fun y => decide (y = x ∨ y ∈ S)) := by
  let Q := fun y z : Side W E => ∀ U : Side W E → Bool,
    (U y = true → endOperator k C M L ε l act actB (tailEnds U) =
      endOperator k C M L ε l act actB (tailEnds (Function.update U z true))) ∧
    (U z = true → endOperator k C M L ε l act actB (tailEnds U) =
      endOperator k C M L ε l act actB (tailEnds (Function.update U y true)))
  have hQ : ∀ {y z : Side W E},
      Relation.EqvGen (SidesMeetOf L.leg L.boundarySplit L.boundaryLeg L.next) y z → Q y z := by
    intro y z hyz
    induction hyz with
    | rel y z h => exact endOperator_tailEnds_adj l hact hactB hε hε₁ h
    | refl y =>
      intro U
      constructor <;> intro hU <;> rw [← hU, Function.update_eq_self]
    | symm y z _ ih => exact fun U => ⟨(ih U).2, (ih U).1⟩
    | trans a b c _ _ ih₁ ih₂ =>
      intro U
      have key : ∀ {e f g : Side W E}, (∀ V : Side W E → Bool, V e = true →
          endOperator k C M L ε l act actB (tailEnds V) =
            endOperator k C M L ε l act actB (tailEnds (Function.update V f true))) →
          (∀ V : Side W E → Bool, V f = true → endOperator k C M L ε l act actB (tailEnds V) =
            endOperator k C M L ε l act actB (tailEnds (Function.update V g true))) →
          U e = true → endOperator k C M L ε l act actB (tailEnds U) =
            endOperator k C M L ε l act actB (tailEnds (Function.update U g true)) := by
        intro e f g hef hfg hU
        rw [hef U hU, hfg _ (Function.update_self ..)]
        have he : Function.update U g true e = true := by
          by_cases h : e = g <;> simp [h, hU]
        rw [hef _ he]
        congr 1
        funext z
        by_cases h₁ : z.1 = f <;> by_cases h₂ : z.1 = g <;>
          simp_all [tailEnds, Function.update_apply]
      exact ⟨key (fun V => (ih₁ V).1) fun V => (ih₂ V).1,
        key (fun V => (ih₂ V).2) fun V => (ih₁ V).2⟩
  induction S using Finset.induction_on with
  | empty => simp
  | insert y S _ ih =>
    rw [ih fun z hz => hS z (Finset.mem_insert_of_mem hz),
      (hQ (hS y (Finset.mem_insert_self y S)) _).1 (by simp)]
    congr 1
    funext z
    by_cases h : z.1 = y <;> simp [tailEnds, h]

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAlgClosed k] in
/-- An endomorphism that varies on one bulk edge adds up. -/
theorem sum_resolved_update {J : Type*} [Fintype J] (I : L.Insertion k C M l) (d : E)
    (θ : J → (I.obj d ⟶ I.obj d)) (hθ : ∑ j, θ j = 𝟙 (I.obj d)) :
    ∑ j, resolved act actB I (Function.update (fun e => 𝟙 (I.obj e)) d (θ j)) (fun _ => 𝟙 _) =
      resolved act actB I (fun _ => 𝟙 _) fun _ => 𝟙 _ := by
  unfold resolved sumTerm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ f : I.obj d ⟶ I.obj d,
      (fun e => Function.update (fun e => 𝟙 (I.obj e)) d f e ≫
        (someResolution k (I.obj e)).π (i e)) =
      Function.update (fun e => (someResolution k (I.obj e)).π (i e)) d
        (f ≫ (someResolution k (I.obj d)).π (i d)) := fun f => funext fun e => by
    rcases eq_or_ne e d with rfl | he
    · simp
    · simp [he]
  simp only [h, Category.id_comp]
  have hlin := isLinearMap_insertionTerm_π act actB I
    (fun e => (someResolution k (I.obj e)).idx (i e),
      fun w => (someResolution k (I.bdryObj w)).idx (j w))
    (fun e => (someResolution k (I.obj e)).ι (i e) ≫ 𝟙 _)
    (fun e => (someResolution k (I.obj e)).π (i e))
    (fun w => (someResolution k (I.bdryObj w)).ι (j w) ≫ 𝟙 _)
    (fun w => (someResolution k (I.bdryObj w)).π (j w)) d
  refine ((map_sum hlin.mk' _ _).symm.trans ?_)
  simp only [← Preadditive.sum_comp, hθ, Category.id_comp, IsLinearMap.mk'_apply,
    Function.update_eq_self]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsSemisimple C] [Fintype E] [Fintype W]
  [DecidableEq E] [DecidableEq W] [ActionLinear k C M] [PivotalCategoryB C] in
open Classical in
/-- The weight where an edge comes in does not change when equal colours are identified. -/
theorem weightIn_eq {a b a' b' : C} (e₁ : a' = a) (e₂ : b' = b) (y x : SimpleClass C)
    (ι : y.out ⟶ bulkEdge a' b' x.out) :
    (if h : a' = 𝟙_ C ∧ b' = 𝟙_ C then
        homScalar k y x ∘ₗ Linear.rightComp k y.out (bulkUnitAt h.1 h.2 x.out).hom
      else 0 : _ →ₗ[k] k) ι =
    (if h : a = 𝟙_ C ∧ b = 𝟙_ C then
        homScalar k y x ∘ₗ Linear.rightComp k y.out (bulkUnitAt h.1 h.2 x.out).hom
      else 0 : _ →ₗ[k] k) (ι ≫ bulkMap (eqToHom e₁) (eqToHom e₂.symm) (𝟙 x.out)) := by
  subst e₁ e₂
  simp [bulkMap_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsSemisimple C] [Fintype E] [Fintype W]
  [DecidableEq E] [DecidableEq W] [ActionLinear k C M] [PivotalCategoryB C] in
open Classical in
/-- The weight where an edge leaves does not change when equal colours are identified. -/
theorem weightOut_eq {a b a' b' : C} (e₁ : a' = a) (e₂ : b' = b) (y x : SimpleClass C)
    (π : bulkEdge a' b' x.out ⟶ y.out) :
    (if h : a' = 𝟙_ C ∧ b' = 𝟙_ C then
        homScalar k x y ∘ₗ Linear.leftComp k y.out (bulkUnitAt h.1 h.2 x.out).inv
      else 0 : _ →ₗ[k] k) π =
    (if h : a = 𝟙_ C ∧ b = 𝟙_ C then
        homScalar k x y ∘ₗ Linear.leftComp k y.out (bulkUnitAt h.1 h.2 x.out).inv
      else 0 : _ →ₗ[k] k) (bulkMap (eqToHom e₁.symm) (eqToHom e₂) (𝟙 x.out) ≫ π) := by
  subst e₁ e₂
  simp [bulkMap_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C] [IsSemisimple C]
  [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W] [RightRigidCategory C]
  [PivotalCategoryB C] [ActionLinear k C M] [Preadditive C] [Linear k C] in
open Classical in
/-- The weight where a boundary edge comes in does not change when equal colours are
identified. -/
theorem bdryWeightIn_eq {a a' : C} (e : a' = a) (m x : SimpleClass M)
    (κ : m.out ⟶ a' ⊙ₗ x.out) :
    (if h : a' = 𝟙_ C then homScalar k m x ∘ₗ Linear.rightComp k m.out (bdryUnitAt h x.out).hom
      else 0 : _ →ₗ[k] k) κ =
    (if h : a = 𝟙_ C then homScalar k m x ∘ₗ Linear.rightComp k m.out (bdryUnitAt h x.out).hom
      else 0 : _ →ₗ[k] k) (κ ≫ (eqToHom e ⊙ₗₘ 𝟙 x.out)) := by
  subst e
  simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C] [IsSemisimple C]
  [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W] [RightRigidCategory C]
  [PivotalCategoryB C] [ActionLinear k C M] [Preadditive C] [Linear k C] in
open Classical in
/-- The weight where a boundary edge leaves does not change when equal colours are identified. -/
theorem bdryWeightOut_eq {a a' : C} (e : a' = a) (m x : SimpleClass M)
    (ρ : a' ⊙ₗ x.out ⟶ m.out) :
    (if h : a' = 𝟙_ C then homScalar k x m ∘ₗ Linear.leftComp k m.out (bdryUnitAt h x.out).inv
      else 0 : _ →ₗ[k] k) ρ =
    (if h : a = 𝟙_ C then homScalar k x m ∘ₗ Linear.leftComp k m.out (bdryUnitAt h x.out).inv
      else 0 : _ →ₗ[k] k) ((eqToHom e.symm ⊙ₗₘ 𝟙 x.out) ≫ ρ) := by
  subst e
  simp

variable {t : L.Plaquette → C} (f : ∀ q, t q ⟶ s q) (g : ∀ q, s q ⟶ t q)
  (hoff : ∀ q, q ≠ p → ∃ h : t q = s q, f q = eqToHom h ∧ g q = eqToHom h.symm)

omit [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W] in
include hoff in
/-- The weights of the ends of bulk edges away from `p` are those of the retract. -/
theorem endWeight_retract {l' : Labels C M (W := W) (E := E)}
    (ι : ∀ e, (l'.1 e).out ⟶ ((L.colourFamily k C M t).at l).obj e)
    (π : ∀ e, ((L.colourFamily k C M t).at l).obj e ⟶ (l'.1 e).out) (x : V × Fin 3 ⊕ W)
    (h₁ : L.leftPlaquette (endEdgeOf L.leg L.boundaryLeg x) ≠ p)
    (h₂ : L.rightPlaquette (endEdgeOf L.leg L.boundaryLeg x) ≠ p) :
    ((L.colourFamily k C M t).at l).endWeight l' ι π x =
      ((L.colourFamily k C M s).at l).endWeight l'
        (fun e => ι e ≫ (retractPair f g (L.leftPlaquette e) (L.rightPlaquette e) (l.1 e).out).1)
        (fun e => (retractPair f g (L.leftPlaquette e) (L.rightPlaquette e) (l.1 e).out).2 ≫ π e)
        x := by
  obtain ⟨eL, hfL, hgL⟩ := hoff _ h₁
  obtain ⟨eR, hfR, hgR⟩ := hoff _ h₂
  unfold Insertion.endWeight
  cases leavesOf L.split L.boundarySplit x
  · have h := weightIn_eq (k := k) eL eR (l'.1 (endEdgeOf L.leg L.boundaryLeg x))
      (l.1 (endEdgeOf L.leg L.boundaryLeg x)) (ι (endEdgeOf L.leg L.boundaryLeg x))
    rw [← hfL, ← hgR] at h
    exact h
  · have h := weightOut_eq (k := k) eL eR (l'.1 (endEdgeOf L.leg L.boundaryLeg x))
      (l.1 (endEdgeOf L.leg L.boundaryLeg x)) (π (endEdgeOf L.leg L.boundaryLeg x))
    rw [← hgL, ← hfR] at h
    exact h

omit [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W] in
include hoff in
/-- The weights where boundary edges away from `p` come in are those of the retract. -/
theorem bdryEndIn_retract (w : W) (m : SimpleClass M)
    (κ : m.out ⟶ ((L.colourFamily k C M t).at l).bdryObj w) (h₁ : L.sidePlaquette w ≠ p) :
    ((L.colourFamily k C M t).at l).bdryEndIn w m κ = ((L.colourFamily k C M s).at l).bdryEndIn w m
      (κ ≫ (bdryRetractPair f g (L.sidePlaquette w) (l.2 w).out).1) := by
  obtain ⟨e, hf, hg⟩ := hoff _ h₁
  have h := bdryWeightIn_eq (k := k) e m (l.2 w) κ
  rw [← hf] at h
  exact h

omit [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W] in
include hoff in
/-- The weights where boundary edges away from `p` leave are those of the retract. -/
theorem bdryEndOut_retract (w : W) (m : SimpleClass M)
    (ρ : ((L.colourFamily k C M t).at l).bdryObj w ⟶ m.out) (h₁ : L.sidePlaquette w ≠ p) :
    ((L.colourFamily k C M t).at l).bdryEndOut w m ρ =
      ((L.colourFamily k C M s).at l).bdryEndOut w m
        ((bdryRetractPair f g (L.sidePlaquette w) (l.2 w).out).2 ≫ ρ) := by
  obtain ⟨e, hf, hg⟩ := hoff _ h₁
  have h := bdryWeightOut_eq (k := k) e m (l.2 w) ρ
  rw [← hg] at h
  exact h

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

include hact hactB hoff in
/-- **The operator of a retract** agreeing with the colouring away from `p` is that of the
colouring with the idempotents on all sides. -/
theorem colourOperator_retract (hfg : ∀ q, f q ≫ g q = 𝟙 (t q)) :
    L.colourOperator k C M t act actB =
      ∑ l, endOperator k C M L (fun q => g q ≫ f q) l act actB (tailEnds fun _ => true) := by
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := sumTerm_eq_resolved act actB ((L.colourFamily k C M s).at l)
    (fun e => someResolution k (((L.colourFamily k C M t).at l).obj e))
    (fun w => someResolution k (((L.colourFamily k C M t).at l).bdryObj w))
    (fun e => (retractPair f g (L.leftPlaquette e) (L.rightPlaquette e) (l.1 e).out).1)
    (fun e => (retractPair f g (L.leftPlaquette e) (L.rightPlaquette e) (l.1 e).out).2)
    (fun w => (bdryRetractPair f g (L.sidePlaquette w) (l.2 w).out).1)
    (fun w => (bdryRetractPair f g (L.sidePlaquette w) (l.2 w).out).2)
  unfold endOperator
  refine Eq.trans ?_ ((h.trans ?_).trans (sumTerm_eq_resolved act actB _ _ _ _ _ _ _).symm)
  · unfold resolved sumTerm
    simp only [Category.comp_id, Category.id_comp]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      insertionTerm_congr (fun v _ => ?_) (fun v hv m => ?_) (fun w _ => ?_) fun w hw => ?_
    · refine Eq.trans (congrArg (_ ∘ₗ ·) (bulkInsert_retract f g hfg (L.split v)
        (L.leftPlaquette_leg_one v) (L.rightPlaquette_leg_one v) (L.rightPlaquette_leg_two v)
        _ _ _).symm) ?_
      refine (LinearMap.comp_assoc _ _ _).symm.trans (congrArg (· ∘ₗ _)
        (bulkSandwich_comp _ _ _ _ _ _ _))
    · obtain ⟨h₁, h₂⟩ := ne_of_not_onPlaquette (fun hp => hv (hact v hp)) m
      exact endWeight_retract (k := k) l f g hoff _ _ (.inl (v, m)) h₁ h₂
    · refine Eq.trans (congrArg (_ ∘ₗ ·) (boundaryInsert_retract f g hfg (L.boundarySplit w)
        (l := L.leftPlaquette (L.boundaryLeg w)) (r := L.rightPlaquette (L.boundaryLeg w))
        (qB := L.sidePlaquette (L.next.symm w)) (qA := L.sidePlaquette w)
        (by rw [L.leftPlaquette_boundaryLeg w]; cases L.boundarySplit w <;> rfl)
        (by rw [L.rightPlaquette_boundaryLeg w]; cases L.boundarySplit w <;> rfl)
        (by rw [L.leftPlaquette_boundaryLeg w]; cases L.boundarySplit w <;> rfl)
        (by rw [L.rightPlaquette_boundaryLeg w]; cases L.boundarySplit w <;> rfl)
        (by rw [L.leftPlaquette_boundaryLeg w]; cases L.boundarySplit w <;> rfl)
        (by rw [L.rightPlaquette_boundaryLeg w]; cases L.boundarySplit w <;> rfl)
        _ _ _).symm) ?_
      refine (LinearMap.comp_assoc _ _ _).symm.trans (congrArg (· ∘ₗ _)
        (boundarySandwich_comp _ _ _ _ _ _ _))
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := ne_of_not_boundaryOnPlaquette fun hp => hw (hactB w hp)
      refine ⟨endWeight_retract (k := k) l f g hoff _ _ (.inr w) h₁ h₂, ?_, ?_⟩
      · exact bdryEndIn_retract (k := k) l f g hoff (L.next.symm w) _ _ h₄
      · exact bdryEndOut_retract (k := k) l f g hoff w _ _ h₃
  · congr 1 <;> funext e <;>
      simp only [endMap, bdryEndMap, tailEnds, edgeEnd, retractPair, bdryRetractPair,
        Bool.false_and, Bool.true_and, pick_false, pick_true, bulkMap_id, actionHom_id,
        id_actionHomLeft]
    · exact (bulkMap_comp _ _ _ _ _ _).trans
        ((congrArg _ (Category.id_comp _)).trans (Category.comp_id _).symm)
    · exact (comp_actionHomLeft _ _ _).symm.trans (Category.comp_id _).symm

include hact hactB in
/-- **A complete family of retracts of the colour of one plaquette.** -/
theorem sum_colourOperator_of_retracts {J : Type*} [Fintype J] (r : J → L.Plaquette → C)
    (F : ∀ j q, r j q ⟶ s q) (G : ∀ j q, s q ⟶ r j q)
    (hfg : ∀ j q, F j q ≫ G j q = 𝟙 (r j q))
    (hoff : ∀ j q, q ≠ p → ∃ h : r j q = s q, F j q = eqToHom h ∧ G j q = eqToHom h.symm)
    (hsum : ∑ j, G j p ≫ F j p = 𝟙 (s p)) :
    ∑ j, L.colourOperator k C M (r j) act actB = L.colourOperator k C M s act actB := by
  classical
  obtain ⟨d, b, hdp⟩ : ∃ d b, L.plaquetteAt (.inl (d, b)) = p := by
    obtain ⟨x₀, rfl⟩ := Quot.mk_surjective p
    rcases x₀ with ⟨d, b⟩ | w
    · exact ⟨d, b, rfl⟩
    · refine ⟨L.boundaryLeg w, !L.boundarySplit w,
        (L.plaquetteAt_cornerSides (.inr (w, !L.boundarySplit w))).trans ?_⟩
      cases h : L.boundarySplit w <;> simp [cornerSides, cornerSidesOf, plaquetteAt, h] <;> rfl
  let x : Side W E := .inl (d, b)
  have hS : ∀ y : Side W E, L.plaquetteAt y = p →
      Relation.EqvGen (SidesMeetOf L.leg L.boundarySplit L.boundaryLeg L.next) x y := fun y hy =>
    Quot.eqvGen_exact (hdp.trans hy.symm)
  have := Fintype.ofFinite (Side W E)
  have hidem : ∀ j q, (G j q ≫ F j q) ≫ G j q ≫ F j q = G j q ≫ F j q := fun j q => by
    simp [reassoc_of% hfg j q]
  have hone : ∀ j q, q ≠ p → G j q ≫ F j q = 𝟙 (s q) := fun j q hq => by
    obtain ⟨h, hF, hG⟩ := hoff j q hq
    simp [hF, hG]
  have key : ∀ j, L.colourOperator k C M (r j) act actB =
      ∑ l, endOperator k C M L (fun q => G j q ≫ F j q) l act actB
        (tailEnds fun y => decide (y = x)) := fun j => by
    rw [colourOperator_retract hact hactB (F j) (G j) (hoff j) (hfg j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [endOperator_tailEnds_eq_of_connected l hact hactB (hidem j) (hone j)
      (Finset.univ.filter fun y => L.plaquetteAt y = p)
      fun y hy => hS y (Finset.mem_filter.1 hy).2]
    exact endOperator_eq_of_pick_eq l fun y h => by
      by_cases hy : L.plaquetteAt y = p
      · simp [tailEnds, hy]
      · have h1 := hone j _ hy
        generalize G j (L.plaquetteAt y) ≫ F j (L.plaquetteAt y) = u at h1 ⊢
        subst h1
        simp [pick]
  simp only [key]
  unfold colourOperator
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  let θ : J → (((L.colourFamily k C M s).at l).obj d ⟶ ((L.colourFamily k C M s).at l).obj d) :=
    fun j => edgeEnd (fun q => G j q ≫ F j q) (L.leftPlaquette d) (L.rightPlaquette d) b (!b) _
  have hθ : ∑ j, θ j = 𝟙 _ := by
    have h : ∀ q, q = p → ∑ j, G j q ≫ F j q = 𝟙 (s q) := by rintro q rfl; exact hsum
    cases b
    · refine (sum_bulkMap_right (𝟙 _) (fun j => G j (L.rightPlaquette d) ≫ F j (L.rightPlaquette d))
        (𝟙 _)).trans ?_
      rw [h (L.rightPlaquette d) hdp]
      exact bulkMap_id _ _ _
    · refine (sum_bulkMap_left (fun j => G j (L.leftPlaquette d) ≫ F j (L.leftPlaquette d)) (𝟙 _)
        (𝟙 _)).trans ?_
      rw [h (L.leftPlaquette d) hdp]
      exact bulkMap_id _ _ _
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    (sum_resolved_update l ((L.colourFamily k C M s).at l) d θ hθ)
  refine (sumTerm_eq_resolved act actB _ _ _ _ _ _ _).trans ?_
  congr 1 <;> funext e
  · refine ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)).trans ?_
    · simp [endMap, tailEnds, edgeEnd, bulkMap_id]
    · rcases eq_or_ne e d with rfl | he
      · rw [Function.update_self]
        cases b <;> simp [endMap, tailEnds, θ, x, edgeEnd] <;> rfl
      · rw [Function.update_of_ne he]
        simp [endMap, tailEnds, x, he, edgeEnd, bulkMap_id]
        rfl
  · simp [bdryEndMap, tailEnds, x]
    exact Category.comp_id _

include hact hactB in
open Classical in
/-- **Additivity in the colour of one plaquette** all of whose vertices are active. -/
theorem colourOperator_eq_sum :
    L.colourOperator k C M s act actB = ∑ a : SimpleClass C,
      Module.finrank k (a.out ⟶ s p) •
        L.colourOperator k C M (Function.update s p a.out) act actB := by
  have : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  let D := (nonempty_decomposition_out k (s p)).some
  refine ((sum_colourOperator_of_retracts hact hactB
    (fun j => Function.update s p (D.idx j).out)
    (fun j q => if h : q = p then eqToHom (by rw [h, Function.update_self]) ≫ D.ι j ≫
      eqToHom (by rw [h]) else eqToHom (Function.update_of_ne h _ _))
    (fun j q => if h : q = p then eqToHom (by rw [h]) ≫ D.π j ≫
      eqToHom (by rw [h, Function.update_self]) else eqToHom (Function.update_of_ne h _ _).symm)
    (fun j q => ?_) (fun j q hq => ?_) ?_).symm).trans
    (D.sum_idx (k := k) SimpleClass.homOrthogonal_out
      (fun a f => ⟨homScalar k a a f, eq_homScalar_smul k f⟩) SimpleClass.id_out_ne_zero
      (fun a => L.colourOperator k C M (Function.update s p a.out) act actB))
  · by_cases hq : q = p
    · subst hq
      simp [reassoc_of% D.ι_π j]
    · simp [hq]
  · exact ⟨Function.update_of_ne hq _ _, by simp [hq], by simp [hq]⟩
  · simp only [dite_true, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    exact D.total

end SurfaceLattice

end StringNet
