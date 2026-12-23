/-
The members of the isomorphisms of two vertical vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallMembers
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Marking
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Moves
import Canon.Lemmas.LowDimensionalTopology.Mirror.Centraliser

/-!
# Members at vertical vertices

For two marked vertices modelled on codes, the members of the moves are a list of members: every
isomorphism that keeps parity and ends is marked with shifts, so its data are those of a move with
the twists as parameters, and every value of a member comes from a marked isomorphism.

## Main results

* `LowDimensionalTopology.Fibred.IsVerticalModel.isMemberList`: the list of members.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing LowDimensionalTopology.SeifertBordered DihedralGroup
open Computability.IntegerSystem

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- Over an orientable base the character is trivial. -/
theorem sign_eq_one_of_orientable (hε : ε = true) (x : BorderedGroup ε g n α β) : sign x = 1 := by
  subst hε
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := sign) (ψ := 1) fun a => ?_) x
  rcases a with _ | l | p
  · exact sign_fibre
  · exact sign_of _
  · exact sign_of _

/-- The invariants suffice, for two names of one base. -/
theorem exists_isMarked_of_eq_base {ε' : Bool} {g' r' n' : ℕ} {A : Fin r' → ℕ} {B : Fin r' → ℤ}
    (hb : (ε, g) = (ε', g')) (hε : ε = false → 0 < g) (hα : ∀ i, α i ≠ 0) (σ : Fin n ≃ Fin n')
    (τ : Fin r ≃ Fin r') (s d : ℤˣ) (u : Fin n → ℤˣ) (hu : ε = true → ∀ j, u j = 1)
    (k : Fin n → ℤ) (hA : ∀ i, A (τ i) = α i)
    (hB : ∀ i, (α i : ℤ) ∣ (d : ℤ) * B (τ i) - (s : ℤ) * β i)
    (heuler : ((s : ℤ) : ℚ) * (∑ i, (β i : ℚ) / α i) = ((d : ℤ) : ℚ) * (∑ i, (B i : ℚ) / A i) +
      ∑ j, (((u j : ℤ) * k j : ℤ) : ℚ)) :
    ∃ (φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' A B)
      (y : Fin n → BorderedGroup ε' g' n' A B),
      IsMarked φ σ (fun j => d * u j) k y s ∧ ∀ j, sign (y j) = u j := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hb
  exact exists_isMarked_of_invariants hε hα σ τ s d u hu k hA hB heuler

end LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

/-- Actions in models and actions at ends marked by them are the same. -/
theorem actsBy_iff_model {A : Type} [Group A] {G G' : Type*} [Group G] [Group G'] {H H' : Type}
    [Group H] [Group H'] (f : Matrix (Fin 2) (Fin 2) ℤ → A →* A) {e : H ≃* G} {e' : H' ≃* G'}
    {Ψ : H ≃* H'} {ψ : G ≃* G'} (hΨ : ∀ x, ψ (e x) = e' (Ψ x)) {m : A →* G} {m' : A →* G'}
    {μ : A →* H} {μ' : A →* H'} (hm : IsConjMark m μ e) (hm' : IsConjMark m' μ' e')
    {M : Matrix (Fin 2) (Fin 2) ℤ} :
    GraphSystems.ActsBy f ψ.toMonoidHom m m' M ↔
      GraphSystems.ActsBy f Ψ.toMonoidHom μ μ' M := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hm'
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨e'.symm ((ψ a)⁻¹ * x * b), fun y => e'.injective ?_⟩
    have h := hx y
    simp only [MulEquiv.coe_toMonoidHom, ha, hb, map_mul, map_inv] at h
    simp only [MulEquiv.coe_toMonoidHom, ← hΨ, map_mul, map_inv, MulEquiv.apply_symm_apply]
    calc ψ (e (μ y)) = (ψ a)⁻¹ * (ψ a * ψ (e (μ y)) * (ψ a)⁻¹) * ψ a := by group
      _ = _ := by rw [h]; group
  · rintro ⟨x, hx⟩
    refine ⟨ψ a * e' x * b⁻¹, fun y => ?_⟩
    have h := congrArg e' (hx y)
    simp only [MulEquiv.coe_toMonoidHom, ← hΨ, map_mul, map_inv] at h
    simp only [MulEquiv.coe_toMonoidHom, ha, hb, map_mul, map_inv, h]
    group

namespace VerticalMove

variable {c c' : VerticalCode} {m : VerticalMove}

/-- The value at a torus. -/
theorem value_torusAction (j e : ℕ) (x : List ℤ) :
    value (m.torusAction c' j e).2 x =
      !![bitInt (m.dir j), 0; x.getD j 0, bitInt (m.fibreSign j)] := by
  have h : eval (List.replicate j 0 ++ [1]) x = x.getD j 0 := by
    rw [Computability.IntegerSystem.eval, List.length_append, List.length_replicate,
      List.length_singleton, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
        rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_replicate _ (by simpa using hi),
          zero_mul],
      List.getD_append_right _ _ _ _ (by simp)]
    simp
  have h0 : eval [] x = 0 := by simp [Computability.IntegerSystem.eval]
  simp [torusAction, value, formValue, h, h0]

/-- The value at a pair. -/
theorem value_pairAction (j : ℕ) (l : List ℕ) (i : ℕ) (x : List ℤ) :
    value (m.pairAction c' j l i).2 x =
      signMatrix (bitSign (m.fibreSign j)) (bitSign (m.dir j)) := by
  simp [pairAction, value, constEntries, formValue, Computability.IntegerSystem.eval, signMatrix,
    coe_bitSign]

/-- The action at a circle without a chain is in the family. -/
theorem torusAction_mem {j : Fin c.numCircles} (hc : c.IsValid)
    (hj : ¬ Chained c.full c.len j) :
    m.torusAction c' j (c.endNum j 0) ∈ (m.family c c').2 := by
  refine List.mem_flatMap.2 ⟨j, List.mem_range.2 j.isLt, ?_⟩
  rcases h : c.circle j with p | l
  · simp [circleActions, h, VerticalCode.endNum, circleEnds]
  · exact absurd (VerticalCode.chained_inr hc h) hj

/-- The action at a pair is in the family. -/
theorem pairAction_mem {j : Fin c.numCircles} (hj : c.full j = false) (i : Fin (c.len j)) :
    ∃ l : List ℕ, l.length = c.len j ∧ l.getD i 0 = c.endNum j i ∧
      m.pairAction c' j l i ∈ (m.family c c').2 := by
  rcases h : c.circle j with p | l
  · exact absurd ⟨hj, i.pos⟩ (VerticalCode.not_chained_inl h)
  · have hl : l.length = c.len j := by simp [VerticalCode.len, h, circleLen]
    refine ⟨l, hl, by simp [VerticalCode.endNum, h, circleEnds],
      List.mem_flatMap.2 ⟨j, List.mem_range.2 j.isLt, ?_⟩⟩
    simp only [circleActions, h, Sum.elim_inr]
    exact List.mem_map_of_mem (List.mem_range.2 (by rw [hl]; exact i.isLt))

/-- **The actions of a family**, by circles. -/
theorem mem_family {a : EndAction} (hc : c.IsValid) (h : a ∈ (m.family c c').2) :
    (∃ j : Fin c.numCircles, ¬ Chained c.full c.len j ∧
      a = m.torusAction c' j (c.endNum j 0)) ∨
    ∃ (j : Fin c.numCircles) (i : Fin (c.len j)) (l : List ℕ), c.full j = false ∧
      l.length = c.len j ∧ l.getD i 0 = c.endNum j i ∧ a = m.pairAction c' j l i := by
  obtain ⟨j, hj, ha⟩ := List.mem_flatMap.1 h
  rw [List.mem_range] at hj
  rcases hx : c.circle j with p | l <;>
    simp only [circleActions, hx, Sum.elim_inl, Sum.elim_inr] at ha
  · rw [List.mem_singleton] at ha
    exact Or.inl ⟨⟨j, hj⟩, VerticalCode.not_chained_inl hx,
      by simpa [VerticalCode.endNum, hx, circleEnds] using ha⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    have hl : l.length = c.len ⟨j, hj⟩ := by simp [VerticalCode.len, hx, circleLen]
    exact Or.inr ⟨⟨j, hj⟩, ⟨i, hl ▸ hi⟩, l, (VerticalCode.chained_inr hc hx).1, hl,
      by simp [VerticalCode.endNum, hx, circleEnds], rfl⟩

/-- The ends listed by a family are those of the code, in order. -/
theorem map_family : (m.family c c').2.map (fun a => a.1.1) = c.allEnds := by
  have h : c.2.2 = (List.range c.numCircles).map c.circle :=
    List.ext_getElem (by simp [VerticalCode.numCircles]) fun i hi _ => by
      simp [VerticalCode.circle, List.getElem?_eq_getElem hi]
  conv_rhs => rw [VerticalCode.allEnds, h, List.flatMap_map]
  simp only [family, List.map_flatMap]
  refine congrArg (fun f => List.flatMap f _) (funext fun j => ?_)
  simp only [circleActions, circleEnds]
  rcases c.circle j with p | l
  · rfl
  · refine List.ext_getElem (by simp) fun i hi hi' => ?_
    simp only [Sum.elim_inr, id_eq] at hi'
    simp [pairAction, List.getElem?_eq_getElem hi']

/-- The equation of a family. -/
theorem eval_bits (x : List ℤ) :
    eval ((List.range c.numCircles).map fun j => bitInt (m.bit j)) x =
      ∑ j : Fin c.numCircles, ((bitSign (m.bit j) : ℤˣ) : ℤ) * x.getD j 0 := by
  rw [Computability.IntegerSystem.eval, List.length_map, List.length_range, Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => by simp [coe_bitSign]

/-- The equation of a move says that the Euler numbers balance. -/
theorem euler_iff (hc : c.IsValid) {σ : Fin c.numCircles ≃ Fin c'.numCircles}
    {τ : Fin c.numCones ≃ Fin c'.numCones} (hm : IsMoveData c c' m σ τ)
    (k : Fin c.numCircles → ℤ) :
    ∑ j : Fin c.numCircles, ((bitSign (m.bit j) : ℤˣ) : ℤ) * k j = m.eulerDefect c c' ↔
      (((bitSign m.1.1 : ℤˣ) : ℤ) : ℚ) * (∑ i, (c.invariants i : ℚ) / c.orders i) =
        (((bitSign m.1.2 : ℤˣ) : ℤ) : ℚ) * (∑ i, (c'.invariants i : ℚ) / c'.orders i) +
          ∑ j : Fin c.numCircles, ((((bitSign (m.bit j) : ℤˣ) : ℤ) * k j : ℤ) : ℚ) := by
  have hsum : ((m.eulerDefect c c' : ℤ) : ℚ) =
      (((bitSign m.1.1 : ℤˣ) : ℤ) : ℚ) * (∑ i, (c.invariants i : ℚ) / c.orders i) -
        (((bitSign m.1.2 : ℤˣ) : ℤ) : ℚ) * (∑ i, (c'.invariants i : ℚ) / c'.orders i) := by
    rw [eulerDefect, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
      Finset.sum_range, Int.cast_sum, Finset.mul_sum, Finset.mul_sum,
      ← τ.sum_comp fun i => _ * ((c'.invariants i : ℚ) / c'.orders i), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : ((c.orders i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hc.shape.ne_zero i
    have hd : m.coneDefect c c' i = ((bitSign m.1.1 : ℤˣ) : ℤ) * c.invariants i -
        ((bitSign m.1.2 : ℤˣ) : ℤ) * c'.invariants (τ i) := by
      rw [coneDefect, hm.coneImage, coe_bitSign, coe_bitSign]
      rfl
    rw [show ((c.coneData i).1 : ℤ) = c.orders i from rfl, hd, Int.cast_div
      (by rw [← dvd_neg, neg_sub]; exact hm.dvd i) (by exact_mod_cast hc.shape.ne_zero i),
      hm.orders]
    push_cast
    ring
  constructor <;> intro h
  · rw [← Int.cast_sum, h, hsum]
    ring
  · have h' : ((∑ j : Fin c.numCircles, ((bitSign (m.bit j) : ℤˣ) : ℤ) * k j : ℤ) : ℚ) =
        m.eulerDefect c c' := by
      rw [hsum, Int.cast_sum]
      linarith
    exact_mod_cast h'

end VerticalMove

namespace IsVerticalModel

universe u

variable {G G' : Type u} [Group G] [Group G'] {X : MarkedVertex G} {X' : MarkedVertex G'}
  {c c' : VerticalCode} {e : c.Group ≃* G} {e' : c'.Group ≃* G'}

/-- The mirrors have commutative even centralisers. -/
theorem commute_centraliser (h : IsVerticalModel c X e) {k : ℕ} (hk : k ∈ X.mirrors)
    (a b : ↥(Subgroup.centralizer {X.mirror k} ⊓ X.parity.ker)) : Commute a b := by
  obtain ⟨j, hj⟩ := VerticalCode.mem_allMirrors ((h.mem_mirrors k).1 hk)
  have hf : c.full j = true := by simp [VerticalCode.full, hj]
  have hl := h.valid.shape.full_len j hf
  let i : Fin (c.len j) := ⟨0, by omega⟩
  obtain ⟨x, hx⟩ := isConj_iff.1 (h.mirror j k hj i)
  have key : ∀ w : ↥(Subgroup.centralizer {X.mirror k} ⊓ X.parity.ker),
      ∃ p q : ℤ, e.symm (x⁻¹ * w.1 * x) = vIncl (periph j ^ p * fibre ^ q) := fun w => by
    obtain ⟨hw₁, hw₂⟩ := Subgroup.mem_inf.1 w.2
    have hw₁' : w.1 * (x * e (vMirror ⟨j, i⟩) * x⁻¹) = x * e (vMirror ⟨j, i⟩) * x⁻¹ * w.1 :=
      hx.symm ▸ Subgroup.mem_centralizer_singleton_iff.1 hw₁
    rw [MonoidHom.mem_ker] at hw₂
    obtain ⟨z, hz, hz'⟩ := (MirrorGroup.commute_and_parity_iff
      (H := reflectionSubgroup c.1.1 c.1.2 c.orders c.invariants c.full c.len) (j := ⟨j, i⟩)
      (x := e.symm (x⁻¹ * w.1 * x))).1 ⟨e.injective (by
        rw [map_mul e, map_mul e, e.apply_symm_apply]
        calc x⁻¹ * w.1 * x * e (vMirror ⟨j, i⟩)
            = x⁻¹ * (w.1 * (x * e (vMirror ⟨j, i⟩) * x⁻¹)) * x := by group
          _ = x⁻¹ * (x * e (vMirror ⟨j, i⟩) * x⁻¹ * w.1) * x := by rw [hw₁']
          _ = _ := by group), by
        rw [← h.parity, e.apply_symm_apply, map_mul, map_mul, map_inv, hw₂, mul_one,
          inv_mul_cancel]⟩
    rw [reflectionSubgroup, if_pos hf] at hz
    obtain ⟨p, q, rfl⟩ := mem_peripheralSubgroup.1 hz
    exact ⟨p, q, hz'.symm⟩
  obtain ⟨p, q, ha⟩ := key a
  obtain ⟨p', q', hb⟩ := key b
  have hc : Commute (e.symm (x⁻¹ * a.1 * x)) (e.symm (x⁻¹ * b.1 * x)) := by
    rw [ha, hb]
    refine Commute.map ?_ vIncl
    exact (((Commute.refl _).zpow_zpow _ _).mul_left
      ((commute_periph_fibre j).symm.zpow_zpow _ _)).mul_right
        (((commute_periph_fibre j).zpow_zpow _ _).mul_left ((Commute.refl _).zpow_zpow _ _))
  have hc' := congrArg (fun z => x * e z * x⁻¹) hc.eq
  simp only [map_mul, e.apply_symm_apply] at hc'
  refine Subtype.ext ?_
  show a.1 * b.1 = b.1 * a.1
  calc a.1 * b.1 = x * (x⁻¹ * a.1 * x * (x⁻¹ * b.1 * x)) * x⁻¹ := by group
    _ = _ := by rw [hc']; group

/-- A toral end is that of a circle without a chain. -/
theorem exists_torus (h : IsVerticalModel c X e) {k : ℕ} (hk : k ∈ X.ends) {m : TorusEnd →* G}
    (hm : X.mark k = .inl m) :
    ∃ j, ¬ Chained c.full c.len j ∧ k = c.endNum j 0 ∧ IsConjMark m (verticalTorusEnd j) e := by
  rcases VerticalCode.mem_allEnds h.valid ((h.mem_ends k).1 hk) with ⟨j, hj, rfl⟩ | ⟨j, i, hj, rfl⟩
  · obtain ⟨m', hm', hc⟩ := h.torus j hj
    rw [hm] at hm'
    exact ⟨j, hj, rfl, Sum.inl_injective hm' ▸ hc⟩
  · obtain ⟨m', hm', -⟩ := h.pair j i hj
    simp [hm] at hm'

/-- An annular end is that of a pair. -/
theorem exists_pair (h : IsVerticalModel c X e) {k : ℕ} (hk : k ∈ X.ends) {m : AnnulusEnd →* G}
    (hm : X.mark k = .inr m) :
    ∃ p : Σ j, Fin (c.len j), c.full p.1 = false ∧ k = c.endNum p.1 p.2 ∧
      IsConjMark m (verticalAnnulusEnd p.2.pos (p.2 : ℕ)) e := by
  rcases VerticalCode.mem_allEnds h.valid ((h.mem_ends k).1 hk) with ⟨j, hj, rfl⟩ | ⟨j, i, hj, rfl⟩
  · obtain ⟨m', hm', -⟩ := h.torus j hj
    simp [hm] at hm'
  · obtain ⟨m', hm', hc⟩ := h.pair j i hj
    rw [hm] at hm'
    exact ⟨⟨j, i⟩, hj, rfl, Sum.inr_injective hm' ▸ hc⟩

/-- **The values of a member are realised.** -/
theorem exists_realised (h : IsVerticalModel c X e) (h' : IsVerticalModel c' X' e')
    {m : VerticalMove} (hm : m ∈ verticalMoves c c') {x : List ℤ} {σ : ℕ → ℕ}
    {M : ℕ → Matrix (Fin 2) (Fin 2) ℤ} (hx : Agrees (m.member c c').1 x σ M) :
    ∃ ψ, KeepsParity X X' ψ ∧ InMember X X' (m.member c c') ψ σ M := by
  obtain ⟨hb, hu, σc, τ, hd⟩ := VerticalMove.exists_data hm
  set k : Fin c.numCircles → ℤ := fun j => x.getD j 0
  have hEuler : ∑ j : Fin c.numCircles, ((bitSign (m.bit j) : ℤˣ) : ℤ) * k j =
      m.eulerDefect c c' := by
    rw [← VerticalMove.eval_bits]
    exact hx.1 _ (List.mem_singleton_self _)
  obtain ⟨φ, y, hφ, hy⟩ := exists_isMarked_of_eq_base hb h.valid.shape.crosscap
    h.valid.shape.ne_zero σc τ (bitSign m.1.1) (bitSign m.1.2) (fun j => bitSign (m.bit j))
    (fun hε j => by simp [hu hε j j.isLt, bitSign]) k hd.orders hd.dvd
    ((VerticalMove.euler_iff h.valid hd k).1 hEuler)
  obtain ⟨Ψ, hΨi, hΨr, hΨp⟩ := exists_verticalIso (full := c.full) (full' := c'.full) hφ hd.full
    hd.len fun j => (m.shift j : ℤ)
  set ψ : G ≃* G' := e.symm.trans (Ψ.trans e')
  have hψ : ∀ z, ψ (e z) = e' (Ψ z) := fun z => by simp [ψ]
  have hdir : ∀ j : Fin c.numCircles,
      bitSign m.1.2 * bitSign (m.bit j) = bitSign (m.dir j) := fun j => (bitSign_beq _ _).symm
  have hfs : ∀ j : Fin c.numCircles,
      bitSign m.1.1 * sign (y j) = bitSign (m.fibreSign j) := fun j => by
    rw [hy, VerticalMove.fibreSign, bitSign_beq]
  refine ⟨ψ, fun z => ?_, ⟨x, hx⟩, fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨z, rfl⟩ := e.surjective z
    rw [hψ, h'.parity, h.parity, hΨp]
  · rcases VerticalCode.mem_allEnds h.valid ((h.mem_ends q).1 hq) with
      ⟨j, hj, rfl⟩ | ⟨j, i, hj, rfl⟩
    · obtain ⟨hσ, hM⟩ := hx.2 _ (VerticalMove.torusAction_mem (c' := c') (m := m) h.valid hj)
      rw [VerticalMove.value_torusAction] at hM
      simp only [VerticalMove.torusAction, hd.circleImage] at hσ hM
      have hj' : ¬ Chained c'.full c'.len (σc j) := fun hc => hj
        ⟨by rw [← hd.full, hc.1], by rw [← hd.len]; exact hc.2⟩
      obtain ⟨μ, hμ, hcm⟩ := h.torus j hj
      obtain ⟨μ', hμ', hcm'⟩ := h'.torus _ hj'
      rw [hσ, hM, hμ, hμ']
      refine ⟨(h'.mem_ends _).2 (VerticalCode.endNum_zero_mem h'.valid hj'), ?_,
        (actsBy_iff_model torusMap hψ hcm hcm').2 ⟨vIncl (y j), fun z => ?_⟩⟩
      · rw [Matrix.det_fin_two_of, zero_mul, sub_zero]
        exact (by cases m.dir j <;> simp [bitInt] : IsUnit (bitInt (m.dir j))).mul
          (by cases m.fibreSign j <;> simp [bitInt])
      · have := DFunLike.congr_fun (comp_verticalTorusEnd (Ψ := Ψ.toMonoidHom) hφ hΨi j) z
        simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hdir, hfs,
          coe_bitSign] using this
    · obtain ⟨l, hl, hget, hmem⟩ := VerticalMove.pairAction_mem (c' := c') (m := m) hj i
      obtain ⟨hσ, hM⟩ := hx.2 _ hmem
      rw [VerticalMove.value_pairAction] at hM
      simp only [VerticalMove.pairAction, hd.circleImage, hl, hget] at hσ hM
      have hl' : 0 < c'.len (σc j) := by rw [hd.len]; exact i.pos
      set i' := chainIndex hl' (endShift (bitSign (m.dir j)) (m.shift j) (i : ℕ))
      have himg : m.pairImage (c.len j) j i = (i' : ℕ) := by
        simp only [VerticalMove.pairImage, i', chainIndex, endShift, hd.len]
        cases m.dir j <;> simp [bitSign]
      rw [himg] at hσ
      obtain ⟨μ, hμ, hcm⟩ := h.pair j i hj
      obtain ⟨μ', hμ', hcm'⟩ := h'.pair (σc j) i' ((hd.full j).trans hj)
      rw [hσ, hM, hμ, hμ']
      refine ⟨(h'.mem_ends _).2
        (VerticalCode.endNum_pair_mem h'.valid ((hd.full j).trans hj) i'), ⟨_, _, rfl⟩,
        (actsBy_iff_model annulusMatrixMap hψ hcm hcm').2 ?_⟩
      set S := endShift (bitSign (m.dir j)) (m.shift j) (i : ℕ)
      obtain ⟨w, hw⟩ : (c'.len (σc j) : ℤ) ∣ S - (i' : ℕ) := by
        rw [coe_chainIndex]
        exact Int.dvd_self_sub_emod
      refine ⟨vIncl (y j) * vIncl (periph (σc j) ^ w), fun z => ?_⟩
      have hS : (verticalAnnulusEnd hl' S : _ →* c'.Group) =
          (MulAut.conj (vIncl (periph (σc j) ^ w))).toMonoidHom.comp
            (verticalAnnulusEnd hl' (i' : ℕ)) := by
        rw [← verticalAnnulusEnd_add_length]
        congr 1
        linarith [mul_comm w (c'.len (σc j) : ℤ)]
      have h1 := DFunLike.congr_fun (comp_verticalAnnulusEnd (Ψ := Ψ.toMonoidHom) hφ hΨi i.pos hl'
        (hΨr j i.pos) (i : ℕ)) z
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hdir,
        hfs] at h1
      rw [show endShift (bitSign (m.dir j)) (m.shift j : ℤ) (i : ℕ) = S from rfl, hS] at h1
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h1
      rw [MulEquiv.coe_toMonoidHom, h1, annulusMatrixMap_signMatrix]
      group
  · obtain ⟨j, hj⟩ := VerticalCode.mem_allMirrors ((h.mem_mirrors q).1 hq)
    have hf : c.full j = true := by simp [VerticalCode.full, hj]
    have hf' : c'.full (σc j) = true := (hd.full j).trans hf
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 (show (circleMirror (c'.circle (σc j))).isSome
      from hf')
    have hl := h.valid.shape.full_len j hf
    have hl' : 0 < c'.len (σc j) := by rw [hd.len, hl]; exact one_pos
    refine ⟨q', (h'.mem_mirrors _).2 (VerticalCode.mirror_mem hq'), ?_, ?_⟩
    · refine List.mem_filterMap.2 ⟨j, List.mem_range.2 j.isLt, ?_⟩
      rw [hd.circleImage, hj, hq']
      rfl
    let i : Fin (c.len j) := ⟨0, by omega⟩
    have h1 : IsConj (Ψ (vMirror ⟨j, i⟩))
        (vMirror ⟨σc j, chainIndex hl' ((bitSign m.1.2 * bitSign (m.bit j) : ℤˣ) * ((i : ℕ) : ℤ) +
          m.shift j)⟩) := by
      rw [← chainRefl_natCast i.pos i, hΨr, chainRefl]
      exact IsConj.trans (isConj_iff.2 ⟨_, rfl⟩).symm (isConj_iff.2 ⟨_, rfl⟩).symm
    have hmir := ψ.toMonoidHom.map_isConj (h.mirror j q hj i)
    simp only [MulEquiv.coe_toMonoidHom, hψ] at hmir
    exact hmir.symm.trans ((e'.toMonoidHom.map_isConj h1).trans (h'.mirror _ q' hq' _))

/-- **Every isomorphism that keeps parity and ends is in a member.** -/
theorem exists_inMember (h : IsVerticalModel c X e) (h' : IsVerticalModel c' X' e')
    {ψ : G ≃* G'} {σ : ℕ → ℕ} {M : ℕ → Matrix (Fin 2) (Fin 2) ℤ}
    (hact : ActsOnEnds X X' ψ σ M) :
    ∃ m ∈ verticalMoves c c', InMember X X' (m.member c c') ψ σ M := by
  classical
  set Ψ : c.Group ≃* c'.Group := e.trans (ψ.trans e'.symm)
  have hΨ : ∀ z, ψ (e z) = e' (Ψ z) := fun z => by simp [Ψ]
  have hT : ∀ j, ∃ j', ¬ Chained c.full c.len j → ¬ Chained c'.full c'.len j' ∧
      σ (c.endNum j 0) = c'.endNum j' 0 ∧ IsUnit (M (c.endNum j 0)).det ∧
      GraphSystems.ActsBy torusMap Ψ.toMonoidHom (verticalTorusEnd j) (verticalTorusEnd j')
        (M (c.endNum j 0)) := fun j => by
    by_cases hj : Chained c.full c.len j
    · exact ⟨⟨0, h'.valid.shape.bordered⟩, fun hn => absurd hj hn⟩
    obtain ⟨μ, hμ, hcm⟩ := h.torus j hj
    obtain ⟨hσ, hA⟩ := hact _ ((h.mem_ends _).2 (VerticalCode.endNum_zero_mem h.valid hj))
    rw [hμ] at hA
    rcases hμ' : X'.mark (σ (c.endNum j 0)) with μ' | μ'
    · rw [hμ'] at hA
      obtain ⟨j', hj', he, hcm'⟩ := h'.exists_torus hσ hμ'
      exact ⟨j', fun _ => ⟨hj', he, hA.1, (actsBy_iff_model torusMap hΨ hcm hcm').1 hA.2⟩⟩
    · rw [hμ'] at hA
      exact hA.elim
  obtain ⟨φ₀, e₀, -⟩ := MirrorGroup.exists_mulEquiv_base h.valid.shape.torsionFree
    h'.valid.shape.torsionFree Ψ
  have hC : ∀ p : Σ j, Fin (c.len j), ∃ (p' : Σ j, Fin (c'.len j)) (s d : ℤˣ),
      c.full p.1 = false → c'.full p'.1 = false ∧ σ (c.endNum p.1 p.2) = c'.endNum p'.1 p'.2 ∧
      M (c.endNum p.1 p.2) = signMatrix s d ∧
      GraphSystems.ActsBy annulusMatrixMap Ψ.toMonoidHom (verticalAnnulusEnd p.2.pos (p.2 : ℕ))
        (verticalAnnulusEnd p'.2.pos (p'.2 : ℕ)) (signMatrix s d) := fun ⟨j, i⟩ => by
    by_cases hj : c.full j = false
    · obtain ⟨μ, hμ, hcm⟩ := h.pair j i hj
      obtain ⟨hσ, hA⟩ := hact _ ((h.mem_ends _).2 (VerticalCode.endNum_pair_mem h.valid hj i))
      rw [hμ] at hA
      rcases hμ' : X'.mark (σ (c.endNum j i)) with μ' | μ'
      · rw [hμ'] at hA
        exact hA.elim
      · rw [hμ'] at hA
        obtain ⟨⟨s, d, hsd⟩, hA'⟩ := hA
        obtain ⟨p', hp', he, hcm'⟩ := h'.exists_pair hσ hμ'
        rw [hsd] at hA'
        exact ⟨p', s, d, fun _ => ⟨hp', he, hsd, (actsBy_iff_model _ hΨ hcm hcm').1 hA'⟩⟩
    · exact ⟨e₀ ⟨j, i⟩, 1, 1, fun hf => absurd hf hj⟩
  choose sT hT using hT
  choose TC sC dC hC using hC
  have hK : KeepsEnds Ψ sT (fun j => M (c.endNum j 0)) TC sC dC :=
    ⟨fun j hj => ⟨(hT j hj).1, (hT j hj).2.2⟩,
      fun p hp => ⟨(hC p hp).1, (hC p hp).2.2.2⟩⟩
  obtain ⟨φ, σc, a, k, y, s, t, hmark, hHM, hmir⟩ := hK.exists_marking h.valid.shape h'.valid.shape
  obtain ⟨hε, hg, d, had, ⟨τ, hτ⟩, heul⟩ := hmark.exists_invariants_of_bordered
    h.valid.shape.bordered h.valid.shape.two_le h'.valid.shape.two_le h.valid.shape.crosscap
    h'.valid.shape.crosscap
  have hbase : c.1 = c'.1 := Prod.ext hε hg
  obtain ⟨m, hm, hd, hms, hmd, hmu, hmt⟩ := mk_mem_verticalMoves hbase σc τ s d
    (fun j => sign (y j))
    (fun he j => sign_eq_one_of_orientable (by rw [← hε]; exact he) _)
    (fun j => (t j % (max (c.len j) 1 : ℕ)).toNat)
    (fun j => by
      have h1 := Int.emod_lt_of_pos (t j) (b := (max (c.len j) 1 : ℕ)) (by simp)
      have h2 := Int.emod_nonneg (t j) (b := (max (c.len j) 1 : ℕ)) (by omega)
      omega)
    hHM.full_eq hHM.len_eq (fun i => (hτ i).1) (fun i => (hτ i).2)
  refine ⟨m, hm, ⟨List.ofFn k, fun q hq => ?_, fun q hq => ?_⟩, hact, fun q hq => ?_⟩
  · obtain rfl := List.mem_singleton.1 hq
    rw [VerticalMove.eval_bits]
    refine (VerticalMove.euler_iff h.valid hd _).2 ?_
    rw [hms, hmd, heul]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [hmu, show (List.ofFn k).getD j 0 = k j by simp]
  · have hdir : ∀ j : Fin c.numCircles, bitSign (m.dir j) = a j := fun j => by
      rw [VerticalMove.dir, bitSign_beq, hmd, hmu, ← had j, mul_assoc, Int.units_mul_self, mul_one]
    have hfs : ∀ j : Fin c.numCircles, bitSign (m.fibreSign j) = s * sign (y j) := fun j => by
      rw [VerticalMove.fibreSign, bitSign_beq, hms, hmu]
    rcases VerticalMove.mem_family h.valid hq with ⟨j, hj, rfl⟩ | ⟨j, i, l, hj, hl, hget, rfl⟩
    · obtain ⟨hst, hMT⟩ := hHM.torus j hj
      refine ⟨?_, ?_⟩
      · simp only [VerticalMove.torusAction]
        rw [hd.circleImage, (hT j hj).2.1, hst]
      · rw [VerticalMove.value_torusAction, show (List.ofFn k).getD j 0 = k j by simp,
          ← coe_bitSign, ← coe_bitSign, hdir, hfs]
        exact hMT
    · obtain ⟨hl', hTC, hsC, hdC⟩ := hHM.pair ⟨j, i⟩ hj
      obtain ⟨-, hσ, hM, -⟩ := hC ⟨j, i⟩ hj
      refine ⟨?_, ?_⟩
      · simp only [VerticalMove.pairAction]
        rw [hget, hd.circleImage, hσ, hTC, hl]
        congr 1
        show ((chainIndex hl' (endShift (a j) (t j) (i : ℕ))).1) = _
        simp only [VerticalMove.pairImage, chainIndex]
        rw [show (c.len j : ℤ) = c'.len (σc j) by exact_mod_cast (hHM.len_eq j).symm]
        congr 1
        have ht : (t j : ℤ) % (c'.len (σc j) : ℤ) = (m.shift j : ℤ) % (c'.len (σc j) : ℤ) := by
          have hmax : max (c.len j) 1 = c.len j := max_eq_left i.pos
          have h2 := Int.emod_nonneg (t j) (b := (c.len j : ℤ)) (by have := i.pos; omega)
          rw [hmt, hmax, Int.toNat_of_nonneg h2, hHM.len_eq j, Int.emod_emod]
        rw [← hdir]
        cases m.dir j <;> simp [bitSign, endShift]
        · rw [show (t j - ((i : ℕ) : ℤ) - 1) = t j - ((i : ℕ) + 1) by ring,
            show ((m.shift j : ℤ) - ((i : ℕ) : ℤ) - 1) = (m.shift j : ℤ) - ((i : ℕ) + 1) by ring,
            Int.sub_emod, ht, ← Int.sub_emod]
        · rw [Int.add_emod, ht, ← Int.add_emod]
      · rw [VerticalMove.value_pairAction, hdir, hfs]
        simp only [VerticalMove.pairAction]
        rw [hget, hM, hsC, hdC]
  · obtain ⟨j, hj⟩ := VerticalCode.mem_allMirrors ((h.mem_mirrors q).1 hq)
    have hf : c.full j = true := by simp [VerticalCode.full, hj]
    have hl := h.valid.shape.full_len j hf
    let i : Fin (c.len j) := ⟨0, by omega⟩
    obtain ⟨⟨j', i'⟩, hj', hconj⟩ := hmir ⟨j, i⟩ hf
    obtain rfl : j' = σc j := hj'
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 (show (circleMirror (c'.circle (σc j))).isSome
      from (hHM.full_eq j).trans hf)
    refine ⟨q', (h'.mem_mirrors _).2 (VerticalCode.mirror_mem hq'),
      List.mem_filterMap.2 ⟨j, List.mem_range.2 j.isLt, ?_⟩, ?_⟩
    · rw [hd.circleImage, hj, hq']
      rfl
    have h1 := ψ.toMonoidHom.map_isConj (h.mirror j q hj i)
    simp only [MulEquiv.coe_toMonoidHom, hΨ] at h1
    exact h1.symm.trans ((e'.toMonoidHom.map_isConj hconj).trans (h'.mirror _ q' hq' i'))

/-- **The members of two vertical vertices.** -/
theorem isMemberList (h : IsVerticalModel c X e) (h' : IsVerticalModel c' X' e') :
    IsMemberList X X' (verticalMembers c c') (fun _ _ => True) := by
  have hk : ∀ k ∈ verticalMembers c c', ∃ m ∈ verticalMoves c c', m.member c c' = k :=
    fun k hk => List.mem_map.1 hk
  refine ⟨fun k hk' => ?_, fun k hk' => ?_, fun k hk' q => ?_, fun ψ σ M _ hact => ?_,
    fun i k hik x σ M hx => ?_, fun k hk' x x' σ σ' M M' hx hx' q hq => ?_,
    fun k hk' j j₁ j₂ h₁ h₂ => ?_,
    fun i k _ => Or.inr fun j hj g hg =>
      isEmpty_equiv_surface_of_commute (h.commute_centraliser hj) hg⟩
  · obtain ⟨m, -, rfl⟩ := hk k hk'
    refine ⟨fun q hq => ?_, fun a ha => ?_⟩
    · rw [List.mem_singleton.1 hq]
      simp [VerticalMove.member, VerticalMove.family]
    · rcases VerticalMove.mem_family h.valid ha with ⟨j, -, rfl⟩ | ⟨j, i, l, -, -, -, rfl⟩
      · exact ⟨Nat.zero_le _, Nat.zero_le _, by simp [VerticalMove.torusAction,
          VerticalMove.member, VerticalMove.family], Nat.zero_le _⟩
      · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · obtain ⟨m, -, rfl⟩ := hk k hk'
    exact (VerticalMove.map_family (c := c) (c' := c') (m := m)).symm ▸ h.valid.nodup
  · obtain ⟨m, -, rfl⟩ := hk k hk'
    rw [h.mem_ends, ← VerticalMove.map_family (c' := c') (m := m), List.mem_map]
    rfl
  · obtain ⟨m, hm, hin⟩ := h.exists_inMember h' hact
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_map_of_mem (f := fun m => m.member c c') hm)
    exact ⟨i, _, hi, trivial, hin⟩
  · obtain ⟨m, hm, rfl⟩ := hk k (List.mem_of_getElem? hik)
    obtain ⟨ψ, hψ, hin⟩ := h.exists_realised h' hm hx
    exact ⟨ψ, hψ, trivial, hin⟩
  · obtain ⟨m, -, rfl⟩ := hk k hk'
    rw [h.mem_ends, ← VerticalMove.map_family (c' := c') (m := m), List.mem_map] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    obtain ⟨hσ, hM⟩ := hx.2 a ha
    obtain ⟨hσ', hM'⟩ := hx'.2 a ha
    refine ⟨hσ.trans hσ'.symm, ?_⟩
    rcases VerticalMove.mem_family h.valid ha with ⟨j, hj, rfl⟩ | ⟨j, i, l, -, -, -, rfl⟩
    · rw [VerticalMove.value_torusAction] at hM hM'
      obtain ⟨μ, hμ, -⟩ := h.torus j hj
      refine ⟨by rw [hM, hM', Matrix.det_fin_two_of, Matrix.det_fin_two_of, zero_mul, zero_mul],
        fun hr => ?_⟩
      simp [VerticalMove.torusAction, hμ] at hr
    · rw [VerticalMove.value_pairAction] at hM hM'
      exact ⟨by rw [hM, hM'], fun _ => hM.trans hM'.symm⟩
  · obtain ⟨m, -, rfl⟩ := hk k hk'
    obtain ⟨p₁, hp₁, e₁⟩ := List.mem_filterMap.1 h₁
    obtain ⟨p₂, hp₂, e₂⟩ := List.mem_filterMap.1 h₂
    rw [List.mem_range] at hp₁ hp₂
    obtain ⟨k₁, hk₁, e₁⟩ := Option.map_eq_some_iff.1 e₁
    obtain ⟨k₂, hk₂, e₂⟩ := Option.map_eq_some_iff.1 e₂
    rw [Prod.mk.injEq] at e₁ e₂
    obtain ⟨rfl, rfl⟩ := e₁
    obtain ⟨rfl, rfl⟩ := e₂
    have hp : p₁ = p₂ := by
      by_contra hne
      have hpw := List.pairwise_filterMap.1 h.valid.nodup_mirrors
      rw [List.pairwise_iff_getElem] at hpw
      simp only [VerticalCode.circle, List.getD_eq_getElem _ _ hp₁] at hk₁
      simp only [VerticalCode.circle, List.getD_eq_getElem _ _ hp₂] at hk₂
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hpw _ _ hp₁ hp₂ hlt _ hk₁ _ hk₂ rfl
      · exact hpw _ _ hp₂ hp₁ hlt _ hk₂ _ hk₁ rfl
    rw [hp]

end IsVerticalModel

end LowDimensionalTopology.Fibred
