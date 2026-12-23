import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.EulerFormula
import Canon.Other.Proofs.Lemmas.Knot.GaussMovesLift
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Complexity
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Gauss
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Planar codes among paired points

Paired points that realise the Gauss diagram of a code have intersection form zero exactly when
the code is planar: in both cases every cycle is the difference of a function of the faces.
-/

noncomputable section

open Function Module

namespace Canon

variable {P X : Type} {τ : Equiv.Perm P} {f : X → P} {g : Equiv.Perm X}

/-- A function that is constant through free points is the same at the two ends of a run. -/
lemma IsFirstReturn.apply_symm_next {α : Type*} (h : IsFirstReturn τ f g) {Ψ : P → α}
    (hΨ : ∀ p, τ p ∉ Set.range f → Ψ (τ p) = Ψ p) (x : X) :
    Ψ (τ.symm (f (g x))) = Ψ (f x) := by
  obtain ⟨k, hk, hk', hj⟩ := h.exists_iterate x
  have key : ∀ j < k, Ψ (τ^[j] (f x)) = Ψ (f x) := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hjk
      rw [iterate_succ_apply', hΨ _ fun hh => hj (j + 1) (by omega) hjk
        (by rwa [iterate_succ_apply']), ih (by omega)]
  rw [← hk', ← Nat.sub_add_cancel hk, iterate_succ_apply', Equiv.symm_apply_apply]
  exact key _ (by omega)

/-- Values at placed points continue along the free points after them. -/
lemma exists_continuation {α : Type*} [Nonempty α] (τ : Equiv.Perm P) (hf : Injective f)
    (val : X → α) :
    ∃ Ψ : P → α, (∀ x, Ψ (f x) = val x) ∧ ∀ p, τ p ∉ Set.range f → Ψ (τ p) = Ψ p := by
  classical
  let Ψ : P → α := fun p => if h : ∃ n, τ.symm^[n] p ∈ Set.range f then
    val (Nat.find_spec h).choose else Classical.arbitrary α
  refine ⟨Ψ, fun x => ?_, fun p hp => ?_⟩
  · have h : ∃ n, τ.symm^[n] (f x) ∈ Set.range f := ⟨0, x, rfl⟩
    simp only [Ψ, dif_pos h]
    refine congrArg val (hf ?_)
    rw [(Nat.find_spec h).choose_spec, (Nat.find_eq_zero h).2 ⟨x, rfl⟩]
    rfl
  · by_cases h : ∃ n, τ.symm^[n] p ∈ Set.range f
    · obtain ⟨n, hn⟩ := id h
      have h' : ∃ n, τ.symm^[n] (τ p) ∈ Set.range f :=
        ⟨n + 1, by rwa [iterate_succ_apply, Equiv.symm_apply_apply]⟩
      simp only [Ψ, dif_pos h, dif_pos h']
      refine congrArg val (hf ?_)
      rw [(Nat.find_spec h').choose_spec, (Nat.find_spec h).choose_spec]
      have he : Nat.find h' = Nat.find h + 1 := (Nat.find_eq_iff h').2
        ⟨by rw [iterate_succ_apply, Equiv.symm_apply_apply]; exact Nat.find_spec h, fun m hm => by
          cases m with
          | zero => exact hp
          | succ m =>
            rw [iterate_succ_apply, Equiv.symm_apply_apply]
            exact Nat.find_min h (by omega)⟩
      rw [he, iterate_succ_apply, Equiv.symm_apply_apply]
    · have h' : ¬ ∃ n, τ.symm^[n] (τ p) ∈ Set.range f := by
        rintro ⟨_ | n, hn⟩
        · exact hp hn
        · exact h ⟨n, by rwa [iterate_succ_apply, Equiv.symm_apply_apply] at hn⟩
      simp only [Ψ, dif_neg h, dif_neg h']

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

/-- In a planar code every circulation is the difference of a function of the faces. -/
theorem exists_potential_of_isPlanar (h : D.IsPlanar) {z : Fin D.numCrossings × Fin 4 → ℝ}
    (h₁ : ∀ x, z (D.edge x) = -z x) (h₂ : ∀ c, ∑ s, z (c, s) = 0) :
    ∃ ψ : Fin D.numCrossings × Fin 4 → ℝ,
      (∀ x, ψ (D.turn (D.edge x)) = ψ x) ∧ ∀ x, ψ (D.edge x) - ψ x = z x := by
  have heq : LinearMap.range D.faceDifference = D.circulations := by
    refine Submodule.eq_of_le_of_finrank_eq (fun w ⟨g, hg⟩ => hg ▸ D.faceDifference_mem_circulations g) ?_
    have e₁ := D.finrank_range_faceDifference
    have e₂ := D.finrank_circulations
    simp only [IsPlanar] at h
    omega
  obtain ⟨g, hg⟩ : z ∈ LinearMap.range D.faceDifference :=
    heq ▸ mem_circulations_iff.2 ⟨h₁, h₂⟩
  exact ⟨fun x => g (Quotient.mk'' x),
    fun x => congrArg g (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (Or.inl rfl)))),
    fun x => congrFun hg x⟩

/-- A code is planar when every rational circulation has a potential. -/
theorem isPlanar_of_exists_rat_potential
    (h : ∀ z : Fin D.numCrossings × Fin 4 → ℚ, (∀ x, z (D.edge x) = -z x) →
      (∀ c, ∑ s, z (c, s) = 0) → ∃ ψ : Fin D.numCrossings × Fin 4 → ℚ,
        (∀ x, ψ (D.turn (D.edge x)) = ψ x) ∧ ∀ x, ψ (D.edge x) - ψ x = z x) :
    D.IsPlanar := by
  refine isPlanar_of_exists_potential fun z h₁ h₂ => ?_
  let V := Submodule.span ℚ (Set.range z)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range z)
  let b := Module.finBasis ℚ V
  let w : Fin D.numCrossings × Fin 4 → V := fun x => ⟨z x, Submodule.subset_span ⟨x, rfl⟩⟩
  have hw₁ : ∀ x, w (D.edge x) = -w x := fun x => Subtype.ext (h₁ x)
  have hw₂ : ∀ c, ∑ s, w (c, s) = 0 := fun c => Subtype.ext (by simpa [w] using h₂ c)
  have hex := fun i => h (fun x => b.coord i (w x)) (fun x => by rw [hw₁, map_neg])
    fun c => by rw [← map_sum, hw₂, map_zero]
  choose ψ hψ₁ hψ₂ using hex
  refine ⟨fun x => ((∑ i, ψ i x • b i : V) : ℝ), fun x => by simp only [hψ₁], fun x => ?_⟩
  rw [← Submodule.coe_sub, ← Finset.sum_sub_distrib]
  simp only [← sub_smul, hψ₂, Basis.coord_apply]
  rw [b.sum_repr]

end UnorientedDiagram

namespace PairedPoints

variable {A : PairedPoints P} {D : LinkDiagram} {f : Fin D.numCrossings × Bool → P}

/-- The end at a slot of a realised code. -/
def slotEnd (f : Fin D.numCrossings × Bool → P) (x : Fin D.numCrossings × Fin 4) : P × Bool :=
  (f (D.visitOfSlot x), D.isOutgoing x)

namespace Realises

variable (hA : A.Realises τ D.gaussDiagram f)

include hA

lemma turn_slotEnd (x : Fin D.numCrossings × Fin 4) :
    A.turn (slotEnd f x) = slotEnd f (D.turn x) := by
  obtain ⟨c, s⟩ := x
  have hm : ∀ b, A.mate (f (c, b)) = f (c, !b) := hA.mate_apply c
  have key : ∀ (p : Bool) (s : Fin 4),
      (!(![false, true, false, true] s)) = ![false, true, false, true] (s + 1) ∧
      xor (![false, p, true, !p] s) (p != ![false, true, false, true] s) =
        ![false, p, true, !p] (s + 1) := by decide
  obtain ⟨k₁, k₂⟩ := key (D.isPositive c) s
  refine (if_neg (hA.mate_apply_ne (D.visitOfSlot (c, s)))).trans (Prod.ext ?_ ?_)
  · exact (hm _).trans (congrArg (fun b => f (c, b)) k₁)
  · have hp : ∀ b, A.positive (f (c, b)) = D.isPositive c := hA.positive_apply c
    have ho : ∀ b, A.over (f (c, b)) = b := hA.over_apply c
    show xor _ (A.positive (f (c, _)) != A.over (f (c, _))) = _
    rw [hp, ho]
    exact k₂

/-- A quantity that passes straight through free points is the same seen along an edge of the
code and along the edge of points that leaves its end. -/
lemma apply_edge {α : Type*} (φ : P × Bool → α)
    (hφ : ∀ p, A.mate p = p → ∀ o, φ (p, o) = φ (edgeEnd τ (p, !o)))
    (x : Fin D.numCrossings × Fin 4) :
    φ (slotEnd f (D.edge x)) = φ (edgeEnd τ (slotEnd f x)) := by
  let g : Equiv.Perm (Fin D.numCrossings × Bool) := D.gaussDiagram.next
  have hx := D.eq_slot_of_isOutgoing x
  cases ho : D.isOutgoing x <;> rw [ho] at hx
  · rw [if_neg Bool.false_ne_true] at hx
    obtain ⟨v, hv⟩ := g.surjective (D.visitOfSlot x)
    have he : D.edge x = (v.1, D.outSlot v.1 v.2) :=
      (congrArg D.edge hx).trans (LinkDiagram.edge_of_next hv).2
    rw [he]
    simp only [slotEnd, D.isOutgoing_outSlot, D.visitOfSlot_outSlot, ho, edgeEnd_false, ← hv]
    refine (hA.follows.apply_symm_next (Ψ := fun p => φ (p, true)) (fun p hp => ?_) v).symm
    simpa using hφ (τ p) (hA.mate_of_not_mem hp) true
  · rw [if_pos rfl] at hx
    have he : D.edge x = ((g (D.visitOfSlot x)).1,
        D.inSlot (g (D.visitOfSlot x)).1 (g (D.visitOfSlot x)).2) :=
      (congrArg D.edge hx).trans (LinkDiagram.edge_exit (D := D) (D.visitOfSlot x))
    rw [he]
    simp only [slotEnd, D.isOutgoing_inSlot, D.visitOfSlot_inSlot, ho, edgeEnd_true]
    have := hA.follows.apply_symm_next (Ψ := fun p => φ (τ p, false)) (fun p hp => ?_)
      (D.visitOfSlot x)
    · simp only [Equiv.apply_symm_apply] at this
      exact this
    · simpa using (hφ (τ p) (hA.mate_of_not_mem hp) false).symm

/-- The flow round a crossing is the sum over its four slots. -/
lemma netFlow_eq_sum (c : Fin D.numCrossings) (b : Bool) (z : P →₀ ℚ) :
    A.netFlow τ (f (c, b)) z = ∑ s, outflow τ (slotEnd f (c, s)) z := by
  have hm : A.mate (f (c, b)) = f (c, !b) := hA.mate_apply c b
  rw [netFlow_apply, hm]
  cases b <;> cases hp : D.isPositive c <;>
    simp [Fin.sum_univ_four, slotEnd, LinkDiagram.visitOfSlot, LinkDiagram.isOutgoing, hp] <;> ring

variable [Finite P]

/-- A code whose paired points have intersection form zero is planar. -/
theorem isPlanar (h : A.formRank τ = 0) : D.IsPlanar := by
  refine UnorientedDiagram.isPlanar_of_exists_rat_potential fun z h₁ h₂ => ?_
  obtain ⟨Ψ, hΨ, hfree⟩ := exists_continuation τ hA.follows.injective
    fun v : Fin D.numCrossings × Bool => z (v.1, D.outSlot v.1 v.2)
  let c := Finsupp.equivFunOnFinite.symm Ψ
  have hc' : ∀ p, A.mate p = p → c (τ.symm p) = c p := fun p hp =>
    show Ψ (τ.symm p) = Ψ p by
      have hn : τ (τ.symm p) ∉ Set.range f := by
        rw [Equiv.apply_symm_apply]
        rintro ⟨v, rfl⟩
        exact hA.mate_apply_ne v hp
      simpa using (hfree _ hn).symm
  have hz : ∀ x, outflow τ (slotEnd f x) c = z x := fun x => by
    have hout : ∀ y : Fin D.numCrossings × Fin 4, D.isOutgoing y = true →
        outflow τ (slotEnd f y) c = z y := fun y hy => by
      have hy' := D.eq_slot_of_isOutgoing y
      rw [hy, if_pos rfl] at hy'
      simp only [slotEnd, hy, outflow_true]
      exact (hΨ _).trans (congrArg z hy').symm
    cases ho : D.isOutgoing x
    · have ho' : D.isOutgoing (D.edge x) = true := by
        refine (D.edge_outgoing x).trans ?_
        show (!D.isOutgoing x) = true
        rw [ho]; rfl
      have h₃ := hA.apply_edge (fun s => outflow τ s c) (fun p hp o => by
        cases o <;> simp [hc' p hp]) x
      rw [hout _ ho', outflow_edgeEnd, h₁] at h₃
      exact neg_inj.1 h₃.symm
    · exact hout x ho
  have hc : c ∈ A.cycles τ := (A.mem_cycles τ).2 fun q => by
    by_cases hq : q ∈ Set.range f
    · obtain ⟨⟨a, b⟩, rfl⟩ := hq
      rw [hA.netFlow_eq_sum, Finset.sum_congr rfl fun s _ => hz (a, s)]
      exact h₂ a
    · have hm := hA.mate_of_not_mem hq
      rw [netFlow_apply, hm, hc' q hm]
      ring
  obtain ⟨φ, hφ, hd⟩ := A.exists_facePotential τ ((A.formRank_eq_zero_iff τ).1 h) hc
  have hinv : ∀ u, φ (A.turn u) = φ (edgeEnd τ u) := fun u => by
    have := hφ (edgeEnd τ u)
    rwa [face_apply, edgeEnd_edgeEnd] at this
  have hedge := hA.apply_edge φ fun p hp o => by
    rw [← hinv]; simp [turn, hp]
  refine ⟨fun x => φ (slotEnd f x), fun x => ?_, fun x => ?_⟩
  · show φ (slotEnd f (D.turn (D.edge x))) = _
    rw [← hA.turn_slotEnd, hinv, ← hedge, D.edge_edge]
  · show φ (slotEnd f (D.edge x)) - φ (slotEnd f x) = z x
    rw [hedge, hd, hz]

/-- The paired points of a planar code have intersection form zero. -/
theorem formRank_eq_zero (h : D.IsPlanar) : A.formRank τ = 0 := by
  refine (A.formRank_eq_zero_iff τ).2 fun a ha c hc => ?_
  let z : Fin D.numCrossings × Fin 4 → ℚ := fun x => outflow τ (slotEnd f x) c
  have hfree : ∀ p, A.mate p = p → c (τ.symm p) = c p := fun p hp =>
    A.apply_symm_of_mem_cycles τ hc hp
  have hz₁ : ∀ x, z (D.edge x) = -z x := fun x => by
    rw [← outflow_edgeEnd]
    exact hA.apply_edge (fun s => outflow τ s c) (fun p hp o => by
      cases o <;> simp [hfree p hp]) x
  have hz₂ : ∀ k, ∑ s, z (k, s) = 0 := fun k =>
    (hA.netFlow_eq_sum k true c).symm.trans ((A.mem_cycles τ).1 hc _)
  obtain ⟨ψr, hr₁, hr₂⟩ := UnorientedDiagram.exists_potential_of_isPlanar h
    (z := fun x => (z x : ℝ)) (fun x => by rw [hz₁]; push_cast; rfl)
    fun k => by rw [← Rat.cast_sum, hz₂, Rat.cast_zero]
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  let ψ := fun x => π (ψr x)
  have hψ₁ : ∀ x, ψ (D.turn (D.edge x)) = ψ x := fun x => congrArg π (hr₁ x)
  have hψ₂ : ∀ x, ψ (D.edge x) - ψ x = z x := fun x => by
    rw [← map_sub, hr₂]
    exact LinearMap.congr_fun hπ (z x)
  obtain ⟨Ψ, hΨ, hΨfree⟩ := exists_continuation τ hA.follows.injective
    fun v : Fin D.numCrossings × Bool => ψ (v.1, D.outSlot v.1 v.2)
  let φ : P × Bool → ℚ := fun s => if s.2 then Ψ s.1 else Ψ (τ.symm s.1) + c (τ.symm s.1)
  have hd : ∀ s, φ (edgeEnd τ s) - φ s = outflow τ s c := by
    rintro ⟨q, _ | _⟩ <;> simp [φ]
  have hΨ' : ∀ p, A.mate p = p → Ψ (τ.symm p) = Ψ p := fun p hp => by
    have hn : τ (τ.symm p) ∉ Set.range f := by
      rw [Equiv.apply_symm_apply]
      rintro ⟨v, rfl⟩
      exact hA.mate_apply_ne v hp
    simpa using (hΨfree _ hn).symm
  have hturn : ∀ p, A.mate p = p → ∀ o, φ (p, o) = φ (edgeEnd τ (p, !o)) := fun p hp o => by
    cases o <;> simp [φ, hΨ' p hp, hfree p hp]
  have hout : ∀ x, D.isOutgoing x = true → φ (slotEnd f x) = ψ x := fun x hx => by
    have hx' := D.eq_slot_of_isOutgoing x
    rw [hx, if_pos rfl] at hx'
    simp only [φ, slotEnd, hx, if_true]
    exact (hΨ _).trans (congrArg ψ hx').symm
  have hslot : ∀ x, φ (slotEnd f x) = ψ x := fun x => by
    cases ho : D.isOutgoing x
    · have ho' : D.isOutgoing (D.edge x) = true := by
        refine (D.edge_outgoing x).trans ?_
        show (!D.isOutgoing x) = true
        rw [ho]; rfl
      have h₃ := hA.apply_edge φ hturn x
      have h₄ := hd (slotEnd f x)
      have h₅ := hψ₂ x
      rw [hout _ ho'] at h₃
      simp only [z] at h₅
      linarith
    · exact hout x ho
  have hinv : ∀ u, φ (A.turn u) = φ (edgeEnd τ u) := by
    rintro ⟨q, o⟩
    by_cases hq : q ∈ Set.range f
    · obtain ⟨⟨k, b⟩, rfl⟩ := hq
      obtain ⟨x, hx⟩ : ∃ x, slotEnd f x = (f (k, b), o) := by
        cases o
        · exact ⟨(k, D.inSlot k b), by simp [slotEnd, D.visitOfSlot_inSlot, D.isOutgoing_inSlot]⟩
        · exact ⟨(k, D.outSlot k b), by simp [slotEnd, D.visitOfSlot_outSlot, D.isOutgoing_outSlot]⟩
      rw [← hx, hA.turn_slotEnd, ← hA.apply_edge φ hturn, hslot, hslot]
      simpa [D.edge_edge] using hψ₁ (D.edge x)
    · have hm := hA.mate_of_not_mem hq
      simp only [turn, hm, if_true]
      simpa using hturn q hm (!o)
  exact A.inter_eq_zero_of_facePotential τ hc
    (fun s => by rw [face_apply, hinv, edgeEnd_edgeEnd]) hd ha

end Realises

end PairedPoints

end Canon
