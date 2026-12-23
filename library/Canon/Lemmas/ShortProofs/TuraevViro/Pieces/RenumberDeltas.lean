/-
The free legs of a renumbered complex and the bijection of its labellings.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RenumberWeight

/-!
# Free legs and labellings of a renumbered complex

The dual bases of a triangle are orthonormal before and after a renumbering, so the form on a
free leg fixed at one of its states is the indicator of that state.  The labellings of the two
complexes correspond, and so do the dimensions of the labels.

## Main results

* `legForm_legState`, `legForm_legState'`: the indicators.
* `legState'_eq_legState`: a triangle that keeps its order keeps its bases.
* `bijective_mapLabels`: the labellings correspond.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StateSum PreAbstractSimplicialComplex
open ShortProofs.TuraevViroRelative (StateIndex stateIndex stateRank)
open TuraevViro.DiscClosure (State)

namespace ShortProofs.TuraevViroExtended

namespace EdgeIso

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {V : Type*}
  {O' O : EdgeObjects tr V} (φ : EdgeIso O' O)

/-- The pairing is kept by an edge isomorphism. -/
theorem trace_push (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    {x y z : V} (t t' : O'.TriState x y z) :
    tr _ ((φ.push t).1 ≫ (φ.push t').2) = tr _ (t.1 ≫ t'.2) := by
  simp only [push, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
    id_tensorHom_id, Category.id_comp]
  rw [hcyc]
  simp

end EdgeIso

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsAlgClosed k] in
/-- A dual class has the dimension of the class. -/
theorem scalarDim_out_dual (j : SimpleClass C) :
    PivotalCategoryB.scalarDim k (SimpleClass.dual k j).out =
      PivotalCategoryB.scalarDim k j.out := by
  rw [PivotalCategoryB.scalarDim_eq_of_iso k (dualOutIso k j),
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k (‹IsFusion k C›).unit_end]

variable [Fintype (SimpleClass C)]

/-- In every order of the corners the states are orthonormal on the labels of the sides. -/
theorem tr_constState_perm {V : Type*} [LinearOrder V] (χ : V → V → SimpleClass C) {p q r : V}
    (hpq : p < q) (hqr : q < r) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hset : ({x, y, z} : Set V) = {p, q, r})
    (i j : Fin (stateRank k (χ q r) (χ p r) (χ p q))) :
    scalarTraceForm k _ ((constState k χ ⟨_, _, _, i⟩ x y z hxy hxz hyz).1 ≫
        (constState k χ ⟨_, _, _, j⟩ x y z hxy hxz hyz).2) = if i = j then 1 else 0 := by
  let G : ∀ a b c : V, Prop := fun a b c => ∀ (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c) i j,
    scalarTraceForm k _ ((constState k χ ⟨χ q r, χ p r, χ p q, i⟩ a b c h₁ h₂ h₃).1 ≫
      (constState k χ ⟨χ q r, χ p r, χ p q, j⟩ a b c h₁ h₂ h₃).2) = if i = j then 1 else 0
  have hrot : ∀ {a b c}, G a b c → G c a b := fun {a b c} h h₁ h₂ h₃ i j =>
    (tr_rotate_states (scalarTraceForm_cyclic k) (isEquivariant_modelState k χ _)
      (isEquivariant_modelState k χ _) h₃ h₁.symm h₂.symm).trans (h h₃ h₁.symm h₂.symm i j)
  have hrev : ∀ {a b c}, G a b c → G c b a := fun {a b c} h h₁ h₂ h₃ i j => by
    refine (tr_reverse_states (scalarTraceForm_cyclic k) (isEquivariant_modelState k χ _)
      (isEquivariant_modelState k χ _) h₃.symm h₂.symm h₁.symm).trans
      ((h h₃.symm h₂.symm h₁.symm j i).trans ?_)
    simp only [eq_comm]
  have h₀ : G p q r := fun _ _ _ i j => tr_constState k χ hpq hqr i j
  have hx := (Set.ext_iff.1 hset x).1 (by simp)
  have hy := (Set.ext_iff.1 hset y).1 (by simp)
  have hz := (Set.ext_iff.1 hset z).1 (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  refine (?_ : G x y z) hxy hxz hyz i j
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy
    | exact absurd rfl hxz
    | exact absurd rfl hyz
    | exact h₀
    | exact hrot h₀
    | exact hrot (hrot h₀)
    | exact hrev h₀
    | exact hrot (hrev h₀)
    | exact hrot (hrot (hrev h₀))

omit [Fintype (SimpleClass C)] in
/-- Recorded states with equal labels and the same number are equal. -/
theorem exists_stateIndex_equiv {a b c a' b' c' : SimpleClass C} (ha : a = a') (hb : b = b')
    (hc : c = c') :
    ∃ e : Fin (stateRank k a b c) ≃ Fin (stateRank k a' b' c'), ∀ i,
      (⟨a, b, c, i⟩ : StateIndex k C) = ⟨a', b', c', e i⟩ ∧ (e i : ℕ) = i := by
  subst ha hb hc
  exact ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩

variable {m m' : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} (f : Fin m ≃ Fin m')
  (ℓ : L.OrdEdge → SimpleClass C)

/-- The dual bases of a triangle are orthonormal. -/
theorem tr_legState (t : L.OrdTriangle) (i j : State k ℓ t) :
    scalarTraceForm k _ ((legState k ℓ t i).1 ≫ (legState k ℓ t j).2) = if i = j then 1 else 0 := by
  obtain ⟨e, he⟩ := exists_stateIndex_equiv k (edgeLabels_edge k ℓ t.edge0).symm
    (edgeLabels_edge k ℓ t.edge1).symm (edgeLabels_edge k ℓ t.edge2).symm
  rw [legState, legState, show stateIndex k ℓ t i = _ from (he i).1,
    show stateIndex k ℓ t j = _ from (he j).1]
  refine (tr_constState k (edgeLabels k ℓ) t.2.1 t.2.2.1 (e i) (e j)).trans ?_
  by_cases hij : i = j
  · exact (if_pos (congrArg e hij)).trans (if_pos hij).symm
  · exact (if_neg (e.injective.ne hij)).trans (if_neg hij).symm

/-- So are those of the triangle with the new numbers. -/
theorem tr_legState' (t : L.OrdTriangle) (i j : State k (mapLabels k f ℓ) (mapTri f t)) :
    scalarTraceForm k _ ((legState' k f ℓ t i).1 ≫ (legState' k f ℓ t j).2) =
      if i = j then 1 else 0 :=
  ((renumberIso k f (edgeLabels k ℓ)).trace_push (scalarTraceForm_cyclic k) _ _).trans
    (tr_constState_perm k (renumberLabels k f (edgeLabels k ℓ)) (mapTri f t).2.1 (mapTri f t).2.2.1
      _ _ _ (set_mapTri f t).symm i j)

/-- The form on a leg fixed at a state is its indicator. -/
theorem legForm_legState (vec : Prop) (t : L.OrdTriangle) (i j : State k ℓ t) :
    legForm k ℓ vec (legState k ℓ t i) (legState k ℓ t j) = if j = i then 1 else 0 := by
  unfold legForm
  split_ifs with h <;> simp_all [tr_legState, eq_comm]

/-- The form on a leg fixed at a new state is its indicator. -/
theorem legForm_legState' (vec : Prop) (t : L.OrdTriangle)
    (i j : State k (mapLabels k f ℓ) (mapTri f t)) :
    legForm k ℓ vec (legState' k f ℓ t i) (legState' k f ℓ t j) = if j = i then 1 else 0 := by
  unfold legForm
  split_ifs with h <;> simp_all [tr_legState', eq_comm]

omit [Fintype (SimpleClass C)] in
/-- A triangle that keeps its order keeps its recorded states. -/
theorem legState'_eq_legState (t : L.OrdTriangle) (h₁ : f t.1.1 < f t.1.2.1)
    (h₂ : f t.1.2.1 < f t.1.2.2) (j : State k (mapLabels k f ℓ) (mapTri f t))
    (i : State k ℓ t) (hij : (i : ℕ) = j) : legState' k f ℓ t j = legState k ℓ t i := by
  have hl : ∀ {a b : Fin m} (e : L.OrdEdge) (e' : (L.map f).OrdEdge), e'.1 = (f a, f b) →
      e.1 = (a, b) → mapLabels k f ℓ e' = ℓ e := fun {a b} e e' he' he => by
    rw [mapLabels, he', renumberLabels_apply_of_lt k (by
      have := e.2.1; rw [he] at this; exact this), ← edgeLabels_edge k ℓ e, he]
  obtain ⟨p₁, p₂, p₃⟩ := triple_eq_of_set_eq h₁ h₂ (mapTri f t).2.1 (mapTri f t).2.2.1
    (set_mapTri f t)
  have key : stateIndex k (mapLabels k f ℓ) (mapTri f t) j = stateIndex k ℓ t i := by
    have e0 := hl t.edge0 (mapTri f t).edge0 (Prod.ext p₂ p₃) rfl
    have e1 := hl t.edge1 (mapTri f t).edge1 (Prod.ext p₁ p₃) rfl
    have e2 := hl t.edge2 (mapTri f t).edge2 (Prod.ext p₁ p₂) rfl
    obtain ⟨e, he⟩ := exists_stateIndex_equiv k e0 e1 e2
    rw [show stateIndex k (mapLabels k f ℓ) (mapTri f t) j = _ from (he j).1]
    exact congrArg (fun x => (⟨_, _, _, x⟩ : StateIndex k C))
      (Fin.ext ((he j).2.trans hij.symm))
  unfold legState' legState
  rw [renumberedState]
  refine Eq.trans ?_ (push_constState_of_lt k (edgeLabels k ℓ) f _ t.2.1 t.2.2.1 h₁ h₂)
  simp only [key, statesComap]

omit [Fintype (SimpleClass C)] [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] in
/-- **The labellings of the two complexes correspond.** -/
theorem bijective_mapLabels :
    Function.Bijective (mapLabels k f : (L.OrdEdge → SimpleClass C) → _) := by
  classical
  let emap : L.OrdEdge ≃ (L.map f).OrdEdge := ordEdgeEquivMap f.injective.injOn
  let φ : L.OrdEdge → Equiv.Perm (SimpleClass C) := fun e =>
    if f e.1.1 < f e.1.2 then Equiv.refl _ else
      ⟨SimpleClass.dual k, SimpleClass.dual k, SimpleClass.dual_dual k, SimpleClass.dual_dual k⟩
  have h : ∀ ℓ e, mapLabels k f ℓ (emap e) = φ e (ℓ e) := fun ℓ e => by
    have hv : ({(emap e).1.1, (emap e).1.2} : Finset (Fin m')) = {f e.1.1, f e.1.2} :=
      (verts_ordEdgeEquivMap _ e).trans (by simp [OrdEdge.verts])
    have hlt := (emap e).2.1
    have h1 := Finset.ext_iff.1 hv (emap e).1.1
    have h2 := Finset.ext_iff.1 hv (emap e).1.2
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, true_iff] at h1 h2
    show renumberLabels k f (edgeLabels k ℓ) (emap e).1.1 (emap e).1.2 = _
    simp only [φ]
    split_ifs with hf
    · obtain ⟨p₁, p₂⟩ : (emap e).1.1 = f e.1.1 ∧ (emap e).1.2 = f e.1.2 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> first | exact ⟨h1, h2⟩ | order
      rw [p₁, p₂, renumberLabels_apply_of_lt k e.2.1, edgeLabels_edge]
      rfl
    · obtain ⟨p₁, p₂⟩ : (emap e).1.1 = f e.1.2 ∧ (emap e).1.2 = f e.1.1 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> first | exact ⟨h1, h2⟩ | order
      rw [p₁, p₂, renumberLabels_apply_of_gt k e.2.1, edgeLabels_edge]
      rfl
  refine ⟨fun ℓ ℓ' he => funext fun e => (φ e).injective ?_,
    fun ℓ' => ⟨fun e => (φ e).symm (ℓ' (emap e)), funext fun e' => ?_⟩⟩
  · rw [← h, ← h, he]
  · obtain ⟨e, rfl⟩ := emap.surjective e'
    rw [h, Equiv.apply_symm_apply]

end ShortProofs.TuraevViroExtended
