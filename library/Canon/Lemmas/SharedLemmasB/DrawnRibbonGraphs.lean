/-
Trivalent ribbon graphs and trivalent graphs drawn on a space.
-/
import Canon.FockGoncharov.MarkedTrivalentGraph
import Canon.FockGoncharov.RibbonGraph
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.IntervalCases

/-!
# Trivalent ribbon graphs drawn on a space

A trivalent ribbon graph sorts the ends of its edges into vertices and orders the three ends at each
vertex cyclically. A marked trivalent graph is drawn on a space. Without marked points the two are
the same apart from the cyclic orders: the ends at the vertices of a drawn graph can be ordered, and
every finite trivalent ribbon graph can be drawn.

## Main results

* `SharedLemmasB.DrawnRibbonGraphs.exists_trivalentRibbonGraph`: the ends of a drawn graph.
* `SharedLemmasB.DrawnRibbonGraphs.exists_isMarkedTrivalentGraph`: the drawing of a ribbon graph.
-/

universe u

open scoped unitInterval
open FockGoncharov FockGoncharov.IsMarkedTrivalentGraph

namespace SharedLemmasB.DrawnRibbonGraphs

/-- The edge ends at a vertex of a trivalent ribbon graph. -/
theorem sameCycle_iff {E : Type*} (Γ : TrivalentRibbonGraph E) {d d' : E × Bool} :
    Γ.rot.SameCycle d d' ↔ d' = d ∨ d' = Γ.rot d ∨ d' = Γ.rot (Γ.rot d) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    have h3 : Γ.rot ^ (3 : ℤ) = 1 := Equiv.ext Γ.rot_rot_rot
    rw [zpow_eq_zpow_emod n h3]
    have h0 := Int.emod_nonneg n (b := 3) (by norm_num)
    have h1 := Int.emod_lt_of_pos n (b := 3) (by norm_num)
    generalize n % 3 = m at *
    interval_cases m
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    exacts [.refl _ _, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- Three things can be ordered cyclically. -/
theorem exists_perm_of_card {α : Type*} (h : IsEmpty α ∨ Nat.card α = 3) :
    ∃ τ : Equiv.Perm α, (∀ a, τ (τ (τ a)) = a) ∧ (∀ a, τ a ≠ a) ∧
      ∀ a b, b = a ∨ b = τ a ∨ b = τ (τ a) := by
  obtain h | h := h
  · exact ⟨1, isEmptyElim, isEmptyElim, isEmptyElim⟩
  · have : Finite α := Nat.finite_of_card_ne_zero (by omega)
    let e : α ≃ Fin 3 := Finite.equivFinOfCardEq h
    have key : (∀ i : Fin 3, finRotate 3 (finRotate 3 (finRotate 3 i)) = i) ∧
        (∀ i : Fin 3, finRotate 3 i ≠ i) ∧
          ∀ i j : Fin 3, j = i ∨ j = finRotate 3 i ∨ j = finRotate 3 (finRotate 3 i) := by decide
    refine ⟨e.symm.permCongr (finRotate 3), fun a => ?_, fun a ha => ?_, fun a b => ?_⟩
    · rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_symm,
        e.apply_symm_apply, e.apply_symm_apply, key.1, e.symm_apply_apply]
    · exact key.2.1 (e a) (e.symm_apply_eq.1 ha)
    · rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_symm, e.apply_symm_apply,
        e.eq_symm_apply, e.eq_symm_apply, ← e.injective.eq_iff]
      exact key.2.2 (e a) (e b)

/-- **The ends of a drawn graph.** The edges of a marked trivalent graph without marked points are
those of a trivalent ribbon graph with the same vertices. -/
theorem exists_trivalentRibbonGraph {S ι : Type*} [TopologicalSpace S] {V : Finset S}
    {edge : ι → C(I, S)} (h : IsMarkedTrivalentGraph ∅ V edge) :
    ∃ Γ : TrivalentRibbonGraph ι, ∀ d d', Γ.rot.SameCycle d d' ↔
      edgeEnd edge d = edgeEnd edge d' := by
  have hcard (v : S) : IsEmpty {d // edgeEnd edge d = v} ∨
      Nat.card {d // edgeEnd edge d = v} = 3 := by
    refine (isEmpty_or_nonempty _).imp_right ?_
    rintro ⟨d, rfl⟩
    refine (h.2.1 _ (h.1.1 d)).resolve_left fun h1 => ?_
    exact h.2.2.1.le (show edgeEnd edge d ∈ {v | v ∈ V ∧ valence edge v = 1} from ⟨h.1.1 d, h1⟩)
  choose τ h3 hne hall using fun v => exists_perm_of_card (hcard v)
  let rot : Equiv.Perm (ι × Bool) :=
    (Equiv.sigmaFiberEquiv (edgeEnd edge)).permCongr (Equiv.Perm.sigmaCongrRight τ)
  have hrot (v : S) (d : {d // edgeEnd edge d = v}) : rot d.1 = (τ v d).1 := by
    obtain ⟨d, rfl⟩ := d
    rfl
  let Γ : TrivalentRibbonGraph ι := ⟨rot, fun d => by
    rw [hrot _ ⟨d, rfl⟩, hrot, hrot, h3], fun d hd => hne _ ⟨d, rfl⟩ (Subtype.ext (by
      rw [← hrot, hd]))⟩
  refine ⟨Γ, fun d d' => (sameCycle_iff Γ).trans ⟨?_, fun hd => ?_⟩⟩
  · change d' = d ∨ d' = rot d ∨ d' = rot (rot d) → _
    rw [hrot _ ⟨d, rfl⟩, hrot]
    rintro (rfl | rfl | rfl)
    exacts [rfl, (τ _ _).2.symm, (τ _ (τ _ _)).2.symm]
  · change d' = d ∨ d' = rot d ∨ d' = rot (rot d)
    rw [hrot _ ⟨d, rfl⟩, hrot]
    exact (hall _ ⟨d, rfl⟩ ⟨d', hd.symm⟩).imp (congrArg Subtype.val)
      (Or.imp (congrArg Subtype.val) (congrArg Subtype.val))

/-- The point of `E × [0, 1]` at an edge end. -/
def endPoint {E : Type*} (d : E × Bool) : E × I :=
  (d.1, cond d.2 1 0)

/-- Different edge ends are different points. -/
theorem endPoint_injective {E : Type*} : Function.Injective (endPoint (E := E)) := by
  rintro ⟨e, b⟩ ⟨e', b'⟩ h
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
  cases b <;> cases b' <;> simp [endPoint] at h ⊢

/-- The ends at a vertex of a trivalent ribbon graph are one point of the drawing. -/
def glue {E : Type*} (Γ : TrivalentRibbonGraph E) : Setoid (E × I) where
  r p q := p = q ∨ ∃ d d', p = endPoint d ∧ q = endPoint d' ∧ Γ.rot.SameCycle d d'
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := by
        rintro _ _ (rfl | ⟨d, d', rfl, rfl, h⟩)
        exacts [.inl rfl, .inr ⟨d', d, rfl, rfl, h.symm⟩]
      trans := by
        rintro _ _ _ (rfl | ⟨d, d', rfl, rfl, h⟩) (rfl | ⟨e, e', he, rfl, h'⟩)
        · exact .inl rfl
        · exact .inr ⟨e, e', he, rfl, h'⟩
        · exact .inr ⟨d, d', rfl, rfl, h⟩
        · exact .inr ⟨d, e', rfl, rfl, h.trans (endPoint_injective he ▸ h')⟩ }

/-- **The drawing of a ribbon graph.** Every trivalent ribbon graph with finitely many edges can be
drawn on a space that shrinks onto it, as a marked trivalent graph without marked points. -/
theorem exists_isMarkedTrivalentGraph {E : Type u} [Finite E] (Γ : TrivalentRibbonGraph E) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (V : Finset S) (edge : E → C(I, S)),
      IsMarkedTrivalentGraph ∅ V edge ∧ ∀ d d', Γ.rot.SameCycle d d' ↔
        edgeEnd edge d = edgeEnd edge d' := by
  classical
  have := Fintype.ofFinite E
  let : TopologicalSpace E := ⊥
  let S := Quotient (glue Γ)
  let edge (e : E) : C(I, S) :=
    ⟨fun t => Quotient.mk (glue Γ) (e, t), continuous_quot_mk.comp (by fun_prop)⟩
  have hend (d d' : E × Bool) : Γ.rot.SameCycle d d' ↔ edgeEnd edge d = edgeEnd edge d' := by
    refine Iff.trans ⟨fun h => .inr ⟨d, d', rfl, rfl, h⟩, ?_⟩ (Quotient.eq (r := glue Γ)).symm
    rintro (h | ⟨e, e', h, h', h''⟩)
    · exact endPoint_injective h ▸ .refl _ _
    · exact endPoint_injective h ▸ endPoint_injective h' ▸ h''
  have hval (d : E × Bool) : valence edge (edgeEnd edge d) = 3 := by
    have h2 : Γ.rot (Γ.rot d) ≠ d := fun h => Γ.rot_ne d (by rw [← h, Γ.rot_rot_rot, h])
    refine Set.ncard_eq_three.2 ⟨d, Γ.rot d, Γ.rot (Γ.rot d), (Γ.rot_ne d).symm, h2.symm,
      (Γ.rot_ne _).symm, Set.ext fun d' => ?_⟩
    exact eq_comm.trans ((hend d d').symm.trans (sameCycle_iff Γ))
  have hval' {v : S} (hv : v ∈ Finset.univ.image (edgeEnd edge)) : valence edge v = 3 := by
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hv
    exact hval d
  refine ⟨S, inferInstance, Finset.univ.image (edgeEnd edge), edge,
    ⟨⟨fun d => Finset.mem_image_of_mem _ (Finset.mem_univ d), fun e e' s t h0 h1 h => ?_⟩,
      fun v hv => .inr (hval' hv), Set.eq_empty_of_forall_notMem fun v hv => ?_,
      ContinuousMap.id S, fun x => ?_, .refl _⟩, hend⟩
  · obtain h | ⟨d, -, h, -⟩ := Quotient.eq.1 h
    · exact Prod.ext_iff.1 h
    · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 h
      obtain ⟨d, _ | _⟩ := d
      exacts [(h0 rfl).elim, (h1 rfl).elim]
  · have := (hval' hv.1).symm.trans hv.2
    omega
  · obtain ⟨⟨e, t⟩, rfl⟩ := Quotient.exists_rep x
    exact .inr (Set.mem_iUnion.2 ⟨e, t, rfl⟩)

end SharedLemmasB.DrawnRibbonGraphs
