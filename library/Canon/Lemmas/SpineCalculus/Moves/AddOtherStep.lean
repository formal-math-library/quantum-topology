/-
An old mark and the addition of a free vertex.
-/
import Canon.Lemmas.SpineCalculus.Moves.AbsorptionSystem
import Canon.Lemmas.SpineCalculus.Moves.Addition.Add
import Canon.Lemmas.SpineCalculus.Moves.Grow
import Canon.Lemmas.SpineCalculus.Moves.RerouteFlip

/-!
# An old mark beside an added vertex

Let a free vertex be added in a tetrahedron and let another free vertex be marked. If the link can
be rerouted through the old mark, it can be after the addition, as no face disappears, and the two
results differ by the addition in the same tetrahedron. Otherwise a growing move can be chosen
whose two tetrahedra are other ones; it commutes with the addition.

## Main results

* `SpineCalculus.LinkedTriangulation.AddOther.step`: the step from which the induction absorbs an
  old mark in the same way before and after an addition.
-/

noncomputable section

open Finset Equiv Relation TuraevViro QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M]

/-- The new vertex of a flip of one tetrahedron is its barycentre. -/
theorem FlipSite.centre_eq {X : LinkedTriangulation M} {P : Finset (Fin 5)} (s : X.FlipSite P)
    (h : P.card = 1) (p : ↥P) :
    s.centre = point X.tri X.quasiRegular.1 (s.tet p) stdSimplex.barycenter := by
  exact congrArg (fun q => point X.tri X.quasiRegular.1 (s.tet q) stdSimplex.barycenter)
    (Subtype.ext (card_le_one.1 h.le _ s.nonempty.choose_spec _ p.2))

variable [T2Space M]

/-- Rerouting at an old mark commutes with an addition. -/
theorem AddOther.exists_red {Q P : Marked M} (h : AddOther Add Q P) {x : LinkedTriangulation M}
    (hx : Q.Red x) : ∃ P' : Marked M, P.Red P'.base ∧ Add x P' := by
  obtain ⟨P₀, ⟨S, s, ord, hS, ⟨C⟩, hm⟩, hb, hmk⟩ := h
  obtain ⟨X, m, hm'⟩ := P
  obtain ⟨X₀, m₀, hm₀⟩ := P₀
  dsimp only at hb hmk hm C
  subst hb
  obtain ⟨c, hc, rfl⟩ := hx
  have hk : 2 < Sᶜ.card := by rw [card_compl, hS]; decide
  have h₁ := s.toPatch.not_removed hk c.fstEdge
  have h₂ := s.toPatch.not_removed hk c.sndEdge
  obtain ⟨c', hc', heq⟩ := s.exists_reroute_flip ord c h₁ h₂ fun p _ => by
    obtain ⟨d, hd⟩ : ∃ d, d ∉ ({c.fst, c.mid, c.snd} : Finset (Fin 4)) := by
      refine not_forall.1 fun h => ?_
      have h4 := (card_le_card fun d _ => h d : (univ : Finset (Fin 4)).card ≤ _).trans
          card_le_three
      simp at h4
    simp only [mem_insert, mem_singleton, not_or] at hd
    refine ⟨name p (s.order p) d, mem_compl.2 fun hdP =>
      name_ne _ _ d (card_le_one.1 hS.le _ hdP _ p.2), ?_, ?_, ?_⟩ <;>
      exact (name_injective _ _).ne (by tauto)
  have hfree : (C.touch c').reroute.IsFree m₀ :=
    ((C.reroute c').isFree_apply_iff m₀).2
      (heq ▸ ((s.rerouteSite c h₁ h₂).isFree_flip_iff_or_centre ord hS m₀).2 (Or.inr hm))
  refine ⟨⟨_, m₀, hfree⟩, ⟨C.touch c', ?_, rfl⟩,
    ⟨S, s.rerouteSite c h₁ h₂, ord, hS, ⟨heq ▸ C.reroute c'⟩, hm⟩⟩
  show (C.touch c').point = m
  rw [C.point_touch, hc', hc, hmk]
  rfl

omit [T2Space M] in
/-- A mark that cannot be absorbed has a growing move that misses a given tetrahedron. -/
theorem Marked.exists_isGrowPatch_ne [PreconnectedSpace M] (P : Marked M)
    (h : ∀ x, ¬ P.Red x) (t : P.base.tri.Tet) :
    ∃ S : Patch P.base.tri poles, IsGrowPatch P.base.quasiRegular P.mark S ∧ ∀ p, S.tet p ≠ t := by
  obtain ⟨e, he⟩ := P.base.nonempty
  have hend := P.notMem_edgeEnds he
  have ht' := Marked.not_isTouchedAt h he
  by_cases ht : t ∈ vertexStar P.base.quasiRegular P.mark
  · obtain ⟨y, hy, hyt⟩ : ∃ y, IsFrontier P.base.quasiRegular P.mark y ∧ y.1 ≠ t := by
      by_cases ha : ∃ a, IsFrontier P.base.quasiRegular P.mark (t, a)
      · obtain ⟨a, ha⟩ := ha
        obtain ⟨y, hy, hne⟩ := exists_isFrontier_side_ne P.vertexStar_nonempty hend ht' (t, a)
        refine ⟨y, hy, fun he => hne ?_⟩
        obtain ⟨u, b⟩ := y
        obtain rfl : u = t := he
        exact congrArg (Prod.mk u) (hy.side_eq ha)
      · obtain ⟨y, hy, -⟩ := exists_isFrontier_side_ne P.vertexStar_nonempty hend ht' (t, 0)
        refine ⟨y, hy, fun he => ha ⟨y.2, ?_⟩⟩
        rw [← he]
        exact hy
    refine ⟨_, hy.isGrowPatch, fun p hp => ?_⟩
    obtain rfl | rfl := eq_nearPole_or_farPole p
    · exact hyt (by rwa [tet_patchOfSide_nearPole] at hp)
    · exact hy.isGrowPatch.2 (hp ▸ ht)
  · obtain ⟨S, hS, hne⟩ := exists_isGrowPatch_far_ne P.vertexStar_nonempty hend ht' ht
    refine ⟨S, hS, fun p hp => ?_⟩
    obtain rfl | rfl := eq_nearPole_or_farPole p
    · exact ht (hp ▸ hS.1)
    · exact hne hp

/-- A growing move of an old mark commutes with an addition. -/
theorem AddOther.exists_grow [PreconnectedSpace M] {Q P : Marked M} (h : AddOther Add Q P)
    (hn : ∀ x, ¬ Q.Red x) :
    ∃ Q' P' : Marked M, Q.Grow Q' ∧ P.Grow P' ∧ AddOther Add Q' P' := by
  obtain ⟨P₀, ⟨N, s, ord, hN, ⟨C⟩, hm⟩, hb, hmk⟩ := h
  obtain ⟨X, m, hfree⟩ := P
  obtain ⟨X₀, m₀, hfree₀⟩ := P₀
  dsimp only at hb hmk hm C
  subst hb hmk
  obtain ⟨p₀, hp₀⟩ := id s.nonempty
  obtain ⟨S, hS, hne⟩ := Q.exists_isGrowPatch_ne hn (s.tet ⟨p₀, hp₀⟩)
  have hap : s.toPatch.IsApart S := fun p q he =>
    hne q (he.symm.trans (congrArg s.tet (Subtype.ext (card_le_one.1 hN.le _ p.2 p₀ hp₀))))
  let g := growSite hS
  let S' : Patch (s.flip ord).tri poles :=
    Patch.lift ord Q.base.quasiRegular.1 s.nonempty s.nonempty_compl hap
  have hS' : IsGrowPatch (s.flip ord).quasiRegular Q.mark S' :=
    ⟨mem_vertexStar.2 (mem_vertexStar.1 hS.1 :),
      fun h => hS.2 (mem_vertexStar.2 (mem_vertexStar.1 h :))⟩
  let ord' : ↥polesᶜ → Perm (Fin 4) := fun _ => 1
  let t : (g.flip ord').FlipSite N :=
    { toPatch := Patch.lift ord' Q.base.quasiRegular.1 g.nonempty g.nonempty_compl hap.symm
      nonempty := s.nonempty
      nonempty_compl := s.nonempty_compl
      apex_ne := fun h => absurd h (by rw [hN]; decide)
      notMem := fun e _ => Patch.not_removed _ (by rw [card_compl, hN]; decide) e }
  obtain ⟨E⟩ := s.nonempty_carrying_flip_flip g hap ord ord' (growSite hS') t rfl rfl
  have g' : IsGrowPatch X.quasiRegular Q.mark (C.mapPatch S') := hS'.mapPatch C
  obtain ⟨D⟩ := C.nonempty_carrying_flip (growSite hS') (growSite g') rfl ord'
  let P₁ : Marked M := ⟨X, Q.mark, hfree⟩
  refine ⟨Q.grown g ord', P₁.grown (growSite g') ord', Q.grow_grown g ord' hS,
    P₁.grow_grown (growSite g') ord' g',
    ⟨(growSite g').flip ord', m₀,
      ((growSite g').isFree_flip_iff ord' (by decide) (by decide) _).2 hfree₀⟩,
    ⟨N, t, ord, hN, ⟨E.symm.trans D⟩, ?_⟩, rfl, rfl⟩
  exact hm.trans ((s.centre_eq hN ⟨p₀, hp₀⟩).trans (t.centre_eq hN ⟨p₀, hp₀⟩).symm)

/-- An old mark before and after an addition is absorbed with the same addition between the
results, or grows to such a pair. -/
theorem AddOther.step [PreconnectedSpace M]
    (R : LinkedTriangulation M → LinkedTriangulation M → Prop)
    {Q P : Marked M} (h : AddOther Add Q P) :
    (∃ y P', Reaches Marked.Grow Marked.Red Q y ∧
        Reaches Marked.Grow Marked.Red P (P' : Marked M).base ∧ Add y P') ∨
      ∃ Q' P' : Marked M, ReflTransGen Marked.Grow Q Q' ∧
        EqvGen (fun A A' => MarkedMove R A A' ∨ Marked.Grow A A') P P' ∧
          AddOther Add Q' P' ∧ Q'.outside < Q.outside := by
  by_cases hx : ∃ x, Q.Red x
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨P', hP, hA⟩ := h.exists_red hx
    exact Or.inl ⟨x, P', ⟨Q, .refl, hx⟩, ⟨P, .refl, hP⟩, hA⟩
  · obtain ⟨Q', P', hQ, hP, hA⟩ := h.exists_grow (not_exists.1 hx)
    exact Or.inr ⟨Q', P', .single hQ, .rel _ _ (Or.inr hP), hA, hQ.outside_lt⟩

end SpineCalculus.LinkedTriangulation

end
