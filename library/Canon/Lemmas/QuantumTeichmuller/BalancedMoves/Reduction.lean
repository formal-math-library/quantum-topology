import Canon.Lemmas.RefinedNotions.VertexOrders.ReorderedValues
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Transfer

/-!
# Triangulations with a common expansion

Let two triangulations be reached from a third one by 3-2 moves, each of which removes an edge, and
by changes of the orders of the vertices.  The third one need not have reachable angles with all
weights `2π`.  If it has some whose weights are `2π` at all edges that one of the two lacks, then
the continued partition values of the two agree up to phases.

## Main definitions

* `OrderedTriangulation.IsReduction`: reached by 3-2 moves.

## Main results

* `OrderedTriangulation.IsServed.of_isReduction`
-/

noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open RefinedNotions.VertexOrders FurtherNotions.KnotTriangulations QuantisationTheory.FiveTwo
open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation TuraevViro
open TuraevViro.GluedTetrahedra (relabelType parameterIndex_image relabelType_bijective)
open scoped Real

namespace RefinedNotions.VertexOrders

theorem sidePerm_inv (p : Equiv.Perm (Fin 4)) (i : Fin 4) :
    sidePerm p⁻¹ (p i) = (sidePerm p i)⁻¹ := by
  revert p i
  decide +kernel

namespace IsReordering

variable {X Y : OrderedTriangulation} {e : X.Tet ≃ Y.Tet} {σ : X.Tet → Equiv.Perm (Fin 4)}
  (h : IsReordering X Y e σ) {a : X.Tet → Fin 3 → ℝ} {a' : Y.Tet → Fin 3 → ℝ}

include h in
/-- A change of the orders can be undone. -/
theorem symm : IsReordering Y X e.symm fun t => (σ (e.symm t))⁻¹ := by
  have hp : ∀ s : Y.Tet × Fin 4, ∃ s' : X.Tet × Fin 4, s = (e s'.1, σ s'.1 s'.2) := fun s =>
    ⟨(e.symm s.1, (σ (e.symm s.1))⁻¹ s.2), by simp⟩
  refine ⟨fun t => ?_, fun s => ?_, fun s => ?_⟩
  · obtain ⟨t, rfl⟩ := e.surjective t
    rw [e.symm_apply_apply, h.sign_eq, Equiv.Perm.sign_inv, ← mul_assoc, Int.units_mul_self,
      one_mul]
  · obtain ⟨s, rfl⟩ := hp s
    rw [h.partner_eq]
    simp
  · obtain ⟨s, rfl⟩ := hp s
    have h1 := h.sidePerm_eq s
    rw [h.partner_eq]
    simp only [e.symm_apply_apply, sidePerm_inv, h1]

/-- The weights of the edges do not depend on the orders. -/
theorem weightForm_edgeEquiv (haa : ∀ t j, a' (e t) (relabelType (σ t) j) = a t j) (d : X.Edge) :
    weightForm Y (h.edgeEquiv d) a' = weightForm X d a := by
  classical
  rw [weightForm_apply, weightForm_apply, ← (e.prodShear fun t => TetEdge.map (σ t)).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : Y.edge (e x.1) (TetEdge.map (σ x.1) x.2) = h.edgeEquiv d ↔ X.edge x.1 x.2 = d :=
    h.edgeEquiv.injective.eq_iff (a := X.edge x.1 x.2)
  have h2 : a' (e x.1) (TetEdge.map (σ x.1) x.2).parameterIndex = a x.1 x.2.parameterIndex := by
    rw [parameterIndex_image (σ x.1) x.2 _ rfl, haa]
  by_cases hx : X.edge x.1 x.2 = d
  · exact (if_pos (h1.2 hx)).trans (h2.trans (if_pos hx).symm)
  · exact (if_neg (h1.not.2 hx)).trans (if_neg hx).symm

variable (e σ) in
/-- The angles for other orders of the vertices. -/
theorem exists_relabel : ∃ S : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] (Y.Tet → Fin 3 → ℝ),
    ∀ a t j, S a (e t) (relabelType (σ t) j) = a t j := by
  let r : ∀ t, Fin 3 ≃ Fin 3 := fun t => Equiv.ofBijective _ (relabelType_bijective (σ t))
  refine ⟨LinearMap.pi fun t => LinearMap.pi fun j =>
    (LinearMap.proj ((r (e.symm t)).symm j) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.proj (e.symm t),
    fun a t j => ?_⟩
  have h1 : (r t).symm (relabelType (σ t) j) = j := (r t).symm_apply_apply j
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, e.symm_apply_apply, h1]

end IsReordering

end RefinedNotions.VertexOrders

namespace QuantumTeichmuller.OrderedTriangulation

/-- The triangulation `X` is reached from `V` by 3-2 moves and changes of the orders of vertices,
and `R w v m` says that the angles `w` of `V` and `v` of `X`, with the sum `m` in each tetrahedron,
are related as by shaped moves. -/
inductive IsReduction (V : OrderedTriangulation) : (X : OrderedTriangulation) →
    ((V.Tet → Fin 3 → ℝ) → (X.Tet → Fin 3 → ℝ) → ℝ → Prop) → Prop
  | refl : IsReduction V V fun w v m => (∀ t, ∑ j, v t j = m) ∧ w = v
  | move {X Y : OrderedTriangulation} {R : (V.Tet → Fin 3 → ℝ) → (X.Tet → Fin 3 → ℝ) → ℝ → Prop}
      {B : X.BoundaryFace ≃ Y.BoundaryFace} (D : ThreeTwoData X Y B) (hD : D.IsAlternating)
      (h : IsReduction V X R) :
      IsReduction V Y fun w v m => (∀ t, ∑ j, v t j = m) ∧ ∃ x, R w x m ∧ D.AreRelated x v m
  | reorder {X Y : OrderedTriangulation} {R : (V.Tet → Fin 3 → ℝ) → (X.Tet → Fin 3 → ℝ) → ℝ → Prop}
      {e : X.Tet ≃ Y.Tet} {σ : X.Tet → Equiv.Perm (Fin 4)} (hσ : IsReordering X Y e σ)
      (h : IsReduction V X R) :
      IsReduction V Y fun w v m => (∀ t, ∑ j, v t j = m) ∧
        ∃ x, R w x m ∧ ∀ t j, v (e t) (relabelType (σ t) j) = x t j

namespace IsReduction

variable {V X : OrderedTriangulation}
  {R : (V.Tet → Fin 3 → ℝ) → (X.Tet → Fin 3 → ℝ) → ℝ → Prop} {w w' : V.Tet → Fin 3 → ℝ}
  {v v' : X.Tet → Fin 3 → ℝ} {m m' : ℝ}

theorem sum_eq (h : V.IsReduction X R) (hR : R w v m) (t : X.Tet) : ∑ j, v t j = m := by
  cases h with
  | refl => exact hR.1 t
  | move => exact hR.1 t
  | reorder => exact hR.1 t

theorem sum_eq_left (h : V.IsReduction X R) (hR : R w v m) (t : V.Tet) : ∑ j, w t j = m := by
  induction h with
  | refl => exact hR.2 ▸ hR.1 t
  | move D hD h ih =>
    obtain ⟨-, x, hx, -⟩ := hR
    exact ih hx
  | reorder hσ h ih =>
    obtain ⟨-, x, hx, -⟩ := hR
    exact ih hx

theorem add_smul (h : V.IsReduction X R) (hR : R w v m) (hR' : R w' v' m') (c : ℝ) :
    R (w + c • w') (v + c • v') (m + c * m') := by
  have sum : ∀ {Y : OrderedTriangulation} {v v' : Y.Tet → Fin 3 → ℝ}, (∀ t, ∑ j, v t j = m) →
      (∀ t, ∑ j, v' t j = m') → ∀ t, ∑ j, (v + c • v') t j = m + c * m' := fun h h' t => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      h, h']
  induction h with
  | refl => exact ⟨sum hR.1 hR'.1, by rw [hR.2, hR'.2]⟩
  | move D hD h ih =>
    obtain ⟨h1, x, h2, h3⟩ := hR
    obtain ⟨h1', x', h2', h3'⟩ := hR'
    exact ⟨sum h1 h1', x + c • x', ih h2 h2', h3.add (h3'.smul c)⟩
  | reorder hσ h ih =>
    obtain ⟨h1, x, h2, h3⟩ := hR
    obtain ⟨h1', x', h2', h3'⟩ := hR'
    refine ⟨sum h1 h1', x + c • x', ih h2 h2', fun t j => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, h3, h3']

theorem isRigid_isClosed_iff (h : V.IsReduction X R) :
    V.IsRigid ∧ V.IsClosed ↔ X.IsRigid ∧ X.IsClosed := by
  induction h with
  | refl => rfl
  | move D hD h ih =>
    rename_i B
    obtain ⟨α, β, hαβ⟩ := D.exists_areRelated
    rw [ih, (hD.isThreeTwoMove hαβ).isRigid_iff]
    exact and_congr_right fun _ => ⟨fun hX s hs => hX _ (B.symm ⟨s, hs⟩).2,
      fun hY s hs => hY _ (B ⟨s, hs⟩).2⟩
  | reorder hσ h ih =>
    rw [ih, hσ.isClosed_iff, and_congr_left fun _ => ⟨hσ.isRigid, hσ.symm.isRigid⟩]

/-- All weights of one side are `2m` if those of the other side are. -/
theorem forall_weightForm_iff (h : V.IsReduction X R) (hR : R w v m) :
    (∀ d, weightForm V d w = 2 * m) ↔ ∀ d, weightForm X d v = 2 * m := by
  induction h with
  | refl => rw [hR.2]
  | move D hD h ih =>
    obtain ⟨-, x, h2, h3⟩ := hR
    rw [ih h2, h3.forall_weightForm_iff]
  | reorder hσ h ih =>
    obtain ⟨-, x, h2, h3⟩ := hR
    rw [ih h2, ← hσ.edgeEquiv.forall_congr_right]
    simp only [hσ.weightForm_edgeEquiv h3]

/-- Two tetrahedra of a 4-simplex number the vertices of their common face alike. -/
theorem succAbove_succAbove_of_glue : ∀ (r r' : Fin 5) (k l : Fin 4), r.succAbove k = r' →
    r'.succAbove l = r → ∀ j : Fin 3,
      r'.succAbove (l.succAbove j) = r.succAbove (k.succAbove j) := by
  decide +kernel

/-- A step round an edge can be undone. -/
theorem edgeStep_symm {X : OrderedTriangulation} {a b} (h : X.EdgeStep a b) :
    X.EdgeStep b a := by
  have hinv : ∀ s, X.partner (X.partner s) = s := by
    first
      | exact X.partner_partner
      | exact X.partner_involutive
      | exact X.involutive_partner
      | (cases X; assumption)
      | (intro s; simp)
      | (intro s; cases X; simp only [*])
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  obtain ⟨i, j, k, h1, h2, h3, h4⟩ := h
  have hb : (b, (X.partner (a, i)).2) = X.partner (a, i) := Prod.ext h2 rfl
  have e : X.partner (b, (X.partner (a, i)).2) = (a, i) := by
    rw [hb, hinv]
  refine ⟨(X.partner (a, i)).2, j, k, ?_, ?_, ?_, ?_⟩
  · intro h'
    exact h1 (hb.symm.trans (h'.symm.trans e))
  · have e1 := congrArg Prod.fst e
    exact e1.symm
  · exact h4
  · have e2 := congrArg (fun s : X.Tet × Fin 4 =>
      ({s.2.succAbove j, s.2.succAbove k} : Finset (Fin 4))) e
    exact h3.trans e2.symm

/-- A step from the edge that a 3-2 move removes stays at this edge. -/
theorem labelThree_of_edgeStep {X Y : OrderedTriangulation}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (D : ThreeTwoData X Y B) {a b} (h : X.EdgeStep a b)
    (ha : D.labelThree a = Sum.inl ({D.p, D.q} : Finset (Fin 5))) :
    D.labelThree b = Sum.inl ({D.p, D.q} : Finset (Fin 5)) := by
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  obtain ⟨i, j, k, -, h2, h3, h4⟩ := h
  obtain ⟨a, rfl⟩ := D.u.surjective a
  unfold ThreeTwoData.labelThree at ha
  rcases a with r | o
  swap
  · simp only [Equiv.symm_apply_apply, Sum.map_inr, reduceCtorEq] at ha
  simp only [Equiv.symm_apply_apply, Sum.map_inl, Sum.inl.injEq] at ha
  have hx : x.1 = ({i.succAbove j, i.succAbove k} : Finset (Fin 4)) := h3
  have hi : i ∉ x.1 := by
    intro hm
    rw [hx] at hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact Fin.succAbove_ne i j h.symm
    · exact Fin.succAbove_ne i k (Finset.mem_singleton.mp h).symm
  have key : ∀ c ∈ ({D.p, D.q} : Finset (Fin 5)), r.1.succAbove i ≠ c := by
    intro c hc he
    obtain ⟨m, hm, hme⟩ := Finset.mem_image.mp ((Finset.ext_iff.mp ha c).mpr hc)
    have hmi : m = i := Fin.succAbove_right_injective (hme.trans he.symm)
    rw [hmi] at hm
    exact hi hm
  obtain ⟨r', hr'⟩ : ∃ r' : {r // r ≠ D.p ∧ r ≠ D.q}, r'.1 = r.1.succAbove i :=
    ⟨⟨r.1.succAbove i, key _ (Finset.mem_insert_self _ _),
      key _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, rfl⟩
  have hne : r.1 ≠ r'.1 := by
    rw [hr']
    exact (Fin.succAbove_ne _ _).symm
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
  have hp := D.glue_three r r' i l hr'.symm hl
  have hc := succAbove_succAbove_of_glue _ _ i l hr'.symm hl
  have hp1 := congrArg Prod.fst hp
  have hb : b = D.u (Sum.inl r') := h2.trans hp1
  have hp2 := congrArg (fun s : X.Tet × Fin 4 =>
    ({s.2.succAbove j, s.2.succAbove k} : Finset (Fin 4))) hp
  have hy : y.1 = ({l.succAbove j, l.succAbove k} : Finset (Fin 4)) := h4.trans hp2
  subst hb
  unfold ThreeTwoData.labelThree
  simp only [Equiv.symm_apply_apply, Sum.map_inl, Sum.inl.injEq]
  refine Eq.trans ?_ ha
  rw [hy, hx, Finset.image_insert, Finset.image_singleton, Finset.image_insert,
    Finset.image_singleton]
  exact congrArg₂ (fun c d => ({c, d} : Finset (Fin 5))) (hc j) (hc k)

/-- A step round an edge keeps to the edge that a 3-2 move removes. -/
theorem labelThree_iff_of_edgeStep {X Y : OrderedTriangulation}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (D : ThreeTwoData X Y B) {a b} (h : X.EdgeStep a b) :
    D.labelThree a = Sum.inl ({D.p, D.q} : Finset (Fin 5)) ↔
      D.labelThree b = Sum.inl ({D.p, D.q} : Finset (Fin 5)) :=
  ⟨labelThree_of_edgeStep D h, labelThree_of_edgeStep D (edgeStep_symm h)⟩

/-- The edges of tetrahedra at the edge that a 3-2 move removes are joined by steps. -/
theorem eqvGen_edgeStep_of_labelThree {X Y : OrderedTriangulation}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (D : ThreeTwoData X Y B) {a b}
    (ha : D.labelThree a = Sum.inl ({D.p, D.q} : Finset (Fin 5)))
    (hb : D.labelThree b = Sum.inl ({D.p, D.q} : Finset (Fin 5))) :
    Relation.EqvGen X.EdgeStep a b := by
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  obtain ⟨a, rfl⟩ := D.u.surjective a
  obtain ⟨b, rfl⟩ := D.u.surjective b
  unfold ThreeTwoData.labelThree at ha hb
  rcases a with r | o
  swap
  · simp only [Equiv.symm_apply_apply, Sum.map_inr, reduceCtorEq] at ha
  rcases b with r' | o
  swap
  · simp only [Equiv.symm_apply_apply, Sum.map_inr, reduceCtorEq] at hb
  simp only [Equiv.symm_apply_apply, Sum.map_inl, Sum.inl.injEq] at ha hb
  by_cases hr : r = r'
  · subst hr
    have hxy : x = y := by
      first
        | exact Subtype.ext (Finset.map_injective _ (ha.trans hb.symm))
        | exact Subtype.ext (Finset.image_injective Fin.succAbove_right_injective
            (ha.trans hb.symm))
    rw [hxy]
    exact Relation.EqvGen.refl _
  · refine Relation.EqvGen.rel _ _ ?_
    have hne : r.1 ≠ r'.1 := fun h => hr (Subtype.ext h)
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne.symm
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
    have hp := D.glue_three r r' i l hi hl
    have hc := succAbove_succAbove_of_glue _ _ i l hi hl
    have hex : ∀ c : Fin 5, c ≠ r.1 → c ≠ r'.1 →
        ∃ j : Fin 3, r.1.succAbove (i.succAbove j) = c := by
      intro c h1 h2
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq h1
      have hm : m ≠ i := fun h => h2 ((congrArg r.1.succAbove h).trans hi)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
      exact ⟨j, rfl⟩
    obtain ⟨j, hj⟩ := hex D.p r.2.1.symm r'.2.1.symm
    obtain ⟨k, hk⟩ := hex D.q r.2.2.symm r'.2.2.symm
    have himg : ∀ (t : Fin 5) (c d : Fin 4), t.succAbove c = D.p → t.succAbove d = D.q →
        ∀ s : Finset (Fin 4), s.image t.succAbove = ({D.p, D.q} : Finset (Fin 5)) →
          s = {c, d} := by
      intro t c d h1 h2 s hs
      have hinj : Function.Injective t.succAbove := Fin.succAbove_right_injective
      refine Finset.image_injective hinj (hs.trans ?_)
      rw [Finset.image_insert, Finset.image_singleton, h1, h2]
    refine ⟨i, j, k, ?_, ?_, ?_, ?_⟩
    · intro h
      have h2 := congrArg Prod.fst (hp.symm.trans h)
      have h' : D.u (Sum.inl r') = D.u (Sum.inl r) := h2
      exact hr (Sum.inl.inj (D.u.injective h')).symm
    · have h := congrArg Prod.fst hp
      exact h.symm
    · exact himg r.1 _ _ hj hk x.1 ha
    · have h := congrArg (fun s : X.Tet × Fin 4 =>
        ({s.2.succAbove j, s.2.succAbove k} : Finset (Fin 4))) hp
      exact (himg r'.1 _ _ ((hc j).trans hj) ((hc k).trans hk) y.1 hb).trans h.symm

/-- The edges of tetrahedra that belong to the edge that a 3-2 move removes. -/
theorem edge_eq_pivot_iff {X Y : OrderedTriangulation}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (D : ThreeTwoData X Y B) (t : X.Tet) (s) :
    X.edge t s = D.pivot ↔ D.labelThree (t, s) = Sum.inl ({D.p, D.q} : Finset (Fin 5)) := by
  obtain ⟨y, hy, hd⟩ : ∃ y, D.labelThree y = Sum.inl ({D.p, D.q} : Finset (Fin 5)) ∧
      D.pivot = X.edge y.1 y.2 := by
    obtain ⟨d, hd⟩ : ∃ d, d = D.pivot := ⟨_, rfl⟩
    unfold ThreeTwoData.pivot at hd
    generalize_proofs hp at hd
    exact ⟨hp.choose, hp.choose_spec, rfl⟩
  rw [hd]
  obtain ⟨t', s'⟩ := y
  have inv : ∀ a b, Relation.EqvGen X.EdgeStep a b →
      (D.labelThree a = Sum.inl ({D.p, D.q} : Finset (Fin 5)) ↔
        D.labelThree b = Sum.inl ({D.p, D.q} : Finset (Fin 5))) := by
    intro a b h
    induction h with
    | rel _ _ h => exact labelThree_iff_of_edgeStep D h
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  constructor
  · intro h
    unfold OrderedTriangulation.edge at h
    exact (inv _ _ (Quot.eqvGen_exact h)).mpr hy
  · intro h
    unfold OrderedTriangulation.edge
    exact Quot.eqvGen_sound (eqvGen_edgeStep_of_labelThree D h hy)

/-- The weight of the edge that a 3-2 move removes. -/
theorem sum_fiveAngle_eq_weightForm {X Y : OrderedTriangulation}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (D : ThreeTwoData X Y B) (w : X.Tet → Fin 3 → ℝ) :
    ∑ r : {r // r ≠ D.p ∧ r ≠ D.q}, fiveAngle r.1 D.p D.q (w (D.u (Sum.inl r))) =
      weightForm X D.pivot w := by
  letI : Fintype D.Rest := Fintype.ofInjective (fun o => D.u (Sum.inr o))
    (D.u.injective.comp Sum.inr_injective)
  have key : ∀ a b c : ℝ, a = b → c = 0 → a = b + c := fun a b c h1 h2 => by
    rw [h1, h2, add_zero]
  unfold weightForm
  simp only [LinearMap.sum_apply]
  rw [Fintype.sum_prod_type, ← D.u.sum_comp, Fintype.sum_sum_type]
  refine key _ _ _ (Finset.sum_congr rfl fun r _ => ?_)
    (Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun s _ => ?_)
  · unfold fiveAngle
    refine Finset.sum_congr rfl fun s _ => ?_
    have h := edge_eq_pivot_iff D (D.u (Sum.inl r)) s
    unfold ThreeTwoData.labelThree at h
    simp only [Equiv.symm_apply_apply, Sum.map_inl, Sum.inl.injEq] at h
    by_cases hs : X.edge (D.u (Sum.inl r)) s = D.pivot
    · rw [if_pos (h.mp hs), if_pos hs] <;> rfl
    · rw [if_neg fun h' => hs (h.mpr h'), if_neg hs] <;> rfl
  · have h := edge_eq_pivot_iff D (D.u (Sum.inr o)) s
    unfold ThreeTwoData.labelThree at h
    simp only [Equiv.symm_apply_apply, Sum.map_inr, reduceCtorEq, iff_false] at h
    rw [if_neg h] <;> rfl

/-- The angles of `V` that belong to angles of `X`. -/
theorem exists_lift (h : V.IsReduction X R) : ∃ T : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] (V.Tet → Fin 3 → ℝ),
    ∀ v m, (∀ t, ∑ j, v t j = m) → R (T v) v m := by
  induction h with
  | refl => exact ⟨LinearMap.id, fun v m hv => ⟨hv, rfl⟩⟩
  | move D hD h ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨S, hS⟩ := D.exists_lift
    exact ⟨T ∘ₗ S, fun v m hv => ⟨hv, S v, hT _ _ (hS v m hv).1, (hS v m hv).2⟩⟩
  | @reorder X Y R e σ hσ h ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ∘ₗ LinearMap.pi fun t => LinearMap.pi fun j =>
      (LinearMap.proj (relabelType (σ t) j) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.proj (e t),
      fun v m hv => ⟨hv, _, hT _ _ fun t => ?_, fun _ _ => rfl⟩⟩
    exact ((relabelType_bijective (σ t)).sum_comp (v (e t))).trans (hv _)

/-- The angles of `X` that belong to angles of `V`. -/
theorem exists_drop (h : V.IsReduction X R) : ∃ S : (V.Tet → Fin 3 → ℝ) →ₗ[ℝ] (X.Tet → Fin 3 → ℝ),
    (∀ w v m, R w v m → S w = v) ∧
      ∀ w m, (∀ t, ∑ j, w t j = m) → (∀ d, weightForm V d w = 2 * m) → R w (S w) m := by
  induction h with
  | refl => exact ⟨LinearMap.id, fun w v m h => h.2, fun w m hw _ => ⟨hw, rfl⟩⟩
  | move D hD h ih =>
    obtain ⟨S, h1, h2⟩ := ih
    obtain ⟨S', hS'⟩ := D.exists_drop
    refine ⟨S' ∘ₗ S, fun w v m hR => ?_, fun w m hw hd => ?_⟩
    · obtain ⟨-, x, h3, h4⟩ := hR
      rw [LinearMap.comp_apply, h1 w x m h3]
      exact ThreeTwoData.AreRelated.unique (hS' x m (h.sum_eq h3) h4.2.1).2.2 h4
    · have h3 := h2 w m hw hd
      have h5 := (h.forall_weightForm_iff h3).1 hd D.pivot
      have h4 := hS' (S w) m (h.sum_eq h3) ((sum_fiveAngle_eq_weightForm D (S w)).trans h5)
      exact ⟨h4.1, _, h3, h4.2.2⟩
  | @reorder X Y R e σ hσ h ih =>
    obtain ⟨S, h1, h2⟩ := ih
    obtain ⟨S', hS'⟩ := IsReordering.exists_relabel e σ
    refine ⟨S' ∘ₗ S, fun w v m hR => ?_, fun w m hw hd => ?_⟩
    · obtain ⟨-, x, h3, h4⟩ := hR
      funext t j
      obtain ⟨t, rfl⟩ := e.surjective t
      obtain ⟨j, rfl⟩ := (relabelType_bijective (σ t)).2 j
      rw [LinearMap.comp_apply, hS', h1 w x m h3, h4]
    · refine ⟨fun t => ?_, _, h2 w m hw hd, hS' _⟩
      obtain ⟨t, rfl⟩ := e.surjective t
      rw [← (relabelType_bijective (σ t)).sum_comp, LinearMap.comp_apply]
      simp only [hS']
      exact h.sum_eq (h2 w m hw hd) t

/-- Reachable angles pass on. -/
theorem isReachable (h : V.IsReduction X R) (hX : X.IsClosed) (hw : V.IsReachable w)
    (hR : R w v π) : X.IsReachable v := by
  induction h with
  | refl => exact hR.2 ▸ hw
  | move D hD h ih =>
    rename_i B
    obtain ⟨h1, x, h2, h3⟩ := hR
    exact (ih (fun s hs => hX _ (B ⟨s, hs⟩).2) h2).of_areRelated hD hX h1 h3
  | reorder hσ h ih =>
    obtain ⟨-, x, h2, h3⟩ := hR
    exact hσ.isReachable (hσ.isClosed_iff.1 hX) h3 (ih (hσ.isClosed_iff.1 hX) h2)

/-- The continued partition values agree up to phases. -/
theorem exists_eq (h : V.IsReduction X R) (hX : X.IsRigid) (hc : X.IsClosed) :
    ∃ κ : (V.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ w v, R w v π → V.IsReachable w →
      ∀ (b : ℂ) (Q : ℝ) (F : (V.Tet → Fin 3 → ℝ) → ℂ) (G : (X.Tet → Fin 3 → ℝ) → ℂ), 0 < Q →
        b + b⁻¹ = (Q : ℂ) → V.IsValueFunction b F → X.IsValueFunction b G →
          F w = exp ((π * Q ^ 2 / 4 * κ w : ℝ) * I) * G v := by
  induction h with
  | refl =>
    refine ⟨0, fun w v hR hw b Q F G hQ hb hF hG => ?_⟩
    rw [LinearMap.zero_apply, mul_zero, ofReal_zero, zero_mul, exp_zero, one_mul, ← hR.2]
    exact hF.eq hG hw
  | move D hD h ih =>
    obtain ⟨hX', hc'⟩ := h.isRigid_isClosed_iff.1
      ((IsReduction.move D hD h).isRigid_isClosed_iff.2 ⟨hX, hc⟩)
    obtain ⟨κ, hκ⟩ := ih hX' hc'
    obtain ⟨S, hS, -⟩ := h.exists_drop
    refine ⟨κ + D.levelDrop ∘ₗ S, fun w v hR hw b Q F G hQ hb hF hG => ?_⟩
    obtain ⟨h1, x, h2, h3⟩ := hR
    have hx := h.isReachable hc' hw h2
    obtain ⟨E, hE, hE'⟩ := exists_valueFunction hX' hc' hQ hb
    rw [hκ w x h2 hw b Q F E hQ hb hF ⟨hE, hE'⟩, IsValueFunction.eq_of_areRelated ⟨hE, hE'⟩ hG hX'
      hc' hQ hb hD hx (hx.of_areRelated hD hc h1 h3) h3, ← mul_assoc, ← exp_add, ← add_mul,
      ← ofReal_add, LinearMap.add_apply, LinearMap.comp_apply, hS w x π h2, mul_add]
  | reorder hσ h ih =>
    have hc' := hσ.isClosed_iff.1 hc
    have hX' := hσ.symm.isRigid hX
    obtain ⟨κ, hκ⟩ := ih hX' hc'
    refine ⟨κ, fun w v hR hw b Q F G hQ hb hF hG => ?_⟩
    obtain ⟨-, x, h2, h3⟩ := hR
    obtain ⟨E, hE, hE'⟩ := exists_valueFunction hX' hc' hQ hb
    rw [hκ w x h2 hw b Q F E hQ hb hF ⟨hE, hE'⟩,
      hσ.value_eq hX' hc' hE hE' hG.1 hG.2 h3 (h.isReachable hc' hw h2)]

variable {Y : OrderedTriangulation} {R' : (V.Tet → Fin 3 → ℝ) → (Y.Tet → Fin 3 → ℝ) → ℝ → Prop}
  {w₀ : V.Tet → Fin 3 → ℝ} {v₀ : X.Tet → Fin 3 → ℝ} {u₀ : Y.Tet → Fin 3 → ℝ}

/-- **Two triangulations with a common expansion** have the same continued partition values up to
phases, if the expansion has reachable angles that belong to angles of both. -/
theorem exists_eq_of_isReachable (h : V.IsReduction X R) (h' : V.IsReduction Y R') (hX : X.IsRigid)
    (hc : X.IsClosed) (hw₀ : V.IsReachable w₀) (h₀ : R w₀ v₀ π) (h₀' : R' w₀ u₀ π) :
    ∃ κ : (V.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ w v u, R w v π → R' w u π → X.IsReachable v →
      Y.IsReachable u → ∀ (b : ℂ) (Q : ℝ) (F : (X.Tet → Fin 3 → ℝ) → ℂ)
        (G : (Y.Tet → Fin 3 → ℝ) → ℂ), 0 < Q → b + b⁻¹ = (Q : ℂ) → X.IsValueFunction b F →
          Y.IsValueFunction b G → F v = exp ((π * Q ^ 2 / 4 * κ w : ℝ) * I) * G u := by
  have hV := h.isRigid_isClosed_iff.2 ⟨hX, hc⟩
  have hY := h'.isRigid_isClosed_iff.1 hV
  obtain ⟨κ, hκ⟩ := h.exists_eq hX hc
  obtain ⟨κ', hκ'⟩ := h'.exists_eq hY.1 hY.2
  refine ⟨κ' - κ, fun w v u hv hu hv' hu' b Q F G hQ hb hF hG => ?_⟩
  have line : ∀ s : ℝ, R (w₀ + s • (w - w₀)) (v₀ + s • (v - v₀)) π ∧
      R' (w₀ + s • (w - w₀)) (u₀ + s • (u - u₀)) π := fun s => by
    have h1 := h.add_smul h₀ (h.add_smul hv h₀ (-1)) s
    have h2 := h'.add_smul h₀' (h'.add_smul hu h₀' (-1)) s
    simp only [neg_smul, one_smul, ← sub_eq_add_neg, neg_mul, one_mul, sub_self, mul_zero,
      add_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hv₀ := h.isReachable hc hw₀ h₀
  have hu₀ := h'.isReachable hY.2 hw₀ h₀'
  have hG' : AnalyticOnNhd ℝ (fun s : ℝ => exp ((π * Q ^ 2 / 4 * (κ' - κ) (w₀ + s • (w - w₀)) : ℝ) *
      I) * G (u₀ + s • (u - u₀))) (Icc 0 1) := fun s hs => by
    have h1 : AnalyticAt ℝ (fun s : ℝ => π * Q ^ 2 / 4 * (κ' - κ) (w₀ + s • (w - w₀))) s := by
      simp only [map_add, map_smul, smul_eq_mul]
      fun_prop
    exact ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
      (((ofRealCLM.analyticAt _).comp h1).mul analyticAt_const)).mul
        (hG.analytic _ _ hu₀ hu' s hs)
  have key := (hF.analytic _ _ hv₀ hv').eqOn_of_preconnected_of_eventuallyEq hG' isPreconnected_Icc
    (left_mem_Icc.2 zero_le_one) ?_ (right_mem_Icc.2 zero_le_one)
  · simpa using key
  filter_upwards [hw₀.eventually (h.sum_eq_left hv)] with s hs
  obtain ⟨E, hE, hE'⟩ := exists_valueFunction hV.1 hV.2 hQ hb
  have h1 := hκ _ _ (line s).1 hs b Q E F hQ hb ⟨hE, hE'⟩ hF
  rw [hκ' _ _ (line s).2 hs b Q E G hQ hb ⟨hE, hE'⟩ hG] at h1
  refine mul_left_cancel₀ (exp_ne_zero ((π * Q ^ 2 / 4 * κ (w₀ + s • (w - w₀)) : ℝ) * I)) ?_
  rw [← h1, ← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, ← mul_add, LinearMap.sub_apply,
    add_sub_cancel]

theorem nonempty_iff (h : V.IsReduction X R) : Nonempty V.Tet ↔ Nonempty X.Tet := by
  induction h with
  | refl => rfl
  | move D hD h ih =>
    exact ih.trans ⟨fun _ => ⟨D.v (.inl ⟨D.p, Or.inl rfl⟩)⟩, fun _ => ⟨D.u (.inl ⟨D.a, D.mem_a⟩)⟩⟩
  | @reorder X Y R e σ hσ h ih => exact ih.trans e.nonempty_congr

end IsReduction

/-- **The partition values of two triangulations with a common expansion** are Laplace transforms of
the same function.  The expansion `V` has reachable angles `w₀` whose weights are `2π` at all edges
that one of the two triangulations lacks, and some angles `w₁` with all weights `2π` belong to
reachable angles of both. -/
theorem IsServed.of_isReduction {V X Y : OrderedTriangulation} {J : ℝ → ℝ → ℂ}
    {R : (V.Tet → Fin 3 → ℝ) → (X.Tet → Fin 3 → ℝ) → ℝ → Prop}
    {R' : (V.Tet → Fin 3 → ℝ) → (Y.Tet → Fin 3 → ℝ) → ℝ → Prop} {w₀ w₁ : V.Tet → Fin 3 → ℝ}
    {v₀ v₁ : X.Tet → Fin 3 → ℝ} {u₀ u₁ : Y.Tet → Fin 3 → ℝ}
    {l : (Y.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ} {P : (Y.Tet × Fin 3 → ℝ) → ℝ} (hs : Y.IsServed J l P)
    (hJ : IsLaplaceKernel J) (hX : X.IsRigid) (hc : X.IsClosed) (h : V.IsReduction X R)
    (h' : V.IsReduction Y R') (hw₀ : V.IsReachable w₀) (h₀ : R w₀ v₀ π) (h₀' : R' w₀ u₀ π)
    (h₁ : R w₁ v₁ π) (h₁' : R' w₁ u₁ π) (hv₁ : X.IsReachable v₁) (hu₁ : Y.IsReachableBalanced u₁) :
    ∃ l P, X.IsServed J l P := by
  obtain ⟨κ, hκ⟩ := h.exists_eq_of_isReachable h' hX hc hw₀ h₀ h₀'
  obtain ⟨T, hT⟩ := h.exists_lift
  obtain ⟨S, -, hS⟩ := h'.exists_drop
  -- the angles of `V` and `Y` that belong to angles of `X`
  let w : (X.Tet → Fin 3 → ℝ) → V.Tet → Fin 3 → ℝ := fun a => w₁ + T (a - v₁)
  let u : (X.Tet → Fin 3 → ℝ) → Y.Tet → Fin 3 → ℝ := fun a => u₁ + S (T (a - v₁))
  have hv₁' : ∀ d, weightForm X d v₁ = 2 * π :=
    (h.forall_weightForm_iff h₁).1 ((h'.forall_weightForm_iff h₁').2 hu₁.2)
  have hwu : ∀ a, (∀ t, ∑ j, a t j = π) → (∀ d, weightForm X d a = 2 * π) →
      R (w a) a π ∧ R' (w a) (u a) π ∧ ∀ d, weightForm Y d (u a) = 2 * π := fun a ha hd => by
    have h2 : R (T (a - v₁)) (a - v₁) 0 := hT _ _ fun t => by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, ha, hv₁.1, sub_self]
    have h3 : R' (T (a - v₁)) (S (T (a - v₁))) 0 := by
      refine hS _ _ (h.sum_eq_left h2) ((h.forall_weightForm_iff h2).2 fun d => ?_)
      rw [map_sub, hd, hv₁', sub_self, mul_zero]
    have h4 := h.add_smul h₁ h2 1
    have h5 := h'.add_smul h₁' h3 1
    simp only [one_smul, add_sub_cancel, mul_zero, add_zero] at h4 h5
    exact ⟨h4, h5, (h'.forall_weightForm_iff h5).1 ((h.forall_weightForm_iff h4).2 hd)⟩
  -- the linear form
  obtain ⟨l', hl'⟩ : ∃ l' : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ a, (∀ t, ∑ j, a t j = π) →
      l' a = l (u a) := by
    rcases isEmpty_or_nonempty X.Tet with hX' | ⟨⟨t⟩⟩
    · have : IsEmpty Y.Tet := not_nonempty_iff.1 fun hY =>
        hX'.false (h.nonempty_iff.1 (h'.nonempty_iff.2 hY)).some
      exact ⟨0, fun a _ => by rw [Subsingleton.elim (u a) 0, map_zero, LinearMap.zero_apply]⟩
    · refine ⟨l ∘ₗ S ∘ₗ T + (l (u₁ - S (T v₁)) / π) •
        ∑ j : Fin 3, (LinearMap.proj j : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.proj t, fun a ha => ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, ha t, smul_eq_mul, u, map_add, map_sub]
      field_simp
      ring
  let P' : (X.Tet × Fin 3 → ℝ) → ℝ := fun x => P (uncurry (u (curry x))) + π / 4 * κ (w (curry x))
  have hP' : HasPolynomialDegree 2 P' := by
    refine (hs.degree.comp fun i => ?_).add ((HasPolynomialDegree.const_mul _ ?_).mono one_le_two)
    · simp only [u, map_sub]
      exact (hasPolynomialDegree_const 1 (u₁ i.1 i.2)).add ((hasPolynomialDegree_angles
        ((LinearMap.proj i.2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
          (LinearMap.proj i.1 : (Y.Tet → Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) ∘ₗ S ∘ₗ T)).sub
            (hasPolynomialDegree_const 1 (S (T v₁) i.1 i.2)))
    · simp only [w, map_add, map_sub]
      exact (hasPolynomialDegree_const 1 (κ w₁)).add ((hasPolynomialDegree_angles (κ ∘ₗ T)).sub
        (hasPolynomialDegree_const 1 (κ (T v₁))))
  refine ⟨l', P', isServed_of_eventually hJ hX hc hP' hv₁ fun a ha => ?_⟩
  have hY := h'.isRigid_isClosed_iff.1 (h.isRigid_isClosed_iff.2 ⟨hX, hc⟩)
  filter_upwards [hv₁.eventually ha.1.1, hu₁.1.eventually (h'.sum_eq (hwu a ha.1.1 ha.2).2.1)]
    with s h1 h2
  set a' := v₁ + s • (a - v₁)
  obtain ⟨h3, h4, h5⟩ := hwu a' h1.1 fun d => by
    simp only [a', map_add, map_smul, map_sub, ha.2, hv₁', sub_self, smul_zero, add_zero]
  have h7 : Y.IsReachable (u a') := by
    simpa only [u, a', add_sub_cancel_left, map_smul] using h2
  have h6 := hs.value (u a') ⟨h7, h5⟩
  refine ⟨(hl' a' h1.1).symm ▸ h6.1, fun b Q F hQ hb hF => ?_⟩
  obtain ⟨G, hG, hG'⟩ := exists_valueFunction hY.1 hY.2 hQ hb
  rw [hκ _ _ _ h3 h4 h1 h7 b Q F G hQ hb hF ⟨hG, hG'⟩, h6.2 b Q G hQ hb ⟨hG, hG'⟩, hl' a' h1.1,
    ← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add]
  congr 5
  simp only [P', curry_uncurry]
  ring

end QuantumTeichmuller.OrderedTriangulation

end
