import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Homology
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Normalise
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.GeneratorTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.IsotopyInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SmallCircles

/-!
# Khovanov spectra under the second Reidemeister move

Where the first new crossing has the `1`- and the second the `0`-smoothing the bigon is a small
circle. The generators with this circle labelled `1` cancel against those of the resolution `11`,
and those with it labelled `x` against those of `00`. The resolution `01` is left, which is the
diagram before the move, suspended once.
-/

noncomputable section

namespace Canon.LinkHomology

open UnorientedDiagram

/-- The small circle of a bigon, by the smoothings at its two corners. -/
def bigonCircle (b : Fin 2 → Bool) : Option (Fin 1) :=
  if b 0 && !b 1 then some 0 else none

theorem bigonCircle_eq_some : ∀ {b : Fin 2 → Bool} {i : Fin 1}, bigonCircle b = some i →
    b 0 = true ∧ b 1 = false := by decide

theorem bigonCircle_update : ∀ (b : Fin 2 → Bool) (i : Fin 1) (j : Fin 2),
    bigonCircle b = some i → bigonCircle (Function.update b j (!b j)) ≠ some i := by decide

namespace ReidemeisterTwoData

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- The two corners of the bigon and the small circle there. -/
def smallCircles : SmallCircles D'.toUnorientedDiagram 2 1 where
  crossing := ![M.crossingA, M.crossingB]
  crossing_injective := by
    simp [Function.Injective, Fin.forall_fin_two, M.crossingA_ne_crossingB,
      M.crossingA_ne_crossingB.symm]
  circle := bigonCircle
  point _ := (0, M.s)
  slots _ := [(0, M.s), (0, M.s + 3), (1, M.t), (1, M.t + 1)]
  point_mem _ := by simp
  edge_mem _ y hy := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨(1, M.t), by simp, M.edge_s⟩
    · exact ⟨(1, M.t + 1), by simp, M.edge_s_add_three⟩
    · exact ⟨(0, M.s), by simp, M.edge_t⟩
    · exact ⟨(0, M.s + 3), by simp, M.edge_t_add_one⟩
  smooth_mem b i hb y hy := by
    have turn : ∀ u : Fin 4, (u : ℕ) % 2 = 0 → smoothingTurn true u = u + 3 ∧
        smoothingTurn true (u + 3) = u ∧ smoothingTurn false u = u + 1 ∧
        smoothingTurn false (u + 1) = u := by decide
    obtain ⟨h₀, h₁⟩ := bigonCircle_eq_some hb
    obtain ⟨a₀, a₁, -, -⟩ := turn M.s M.s_even
    obtain ⟨-, -, b₀, b₁⟩ := turn M.t M.t_even
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl <;> simp [h₀, h₁, a₀, a₁, b₀, b₁]
  connected B i hb y hy := by
    obtain ⟨h₀, h₁⟩ := bigonCircle_eq_some hb
    refine (M.markedCircle_small (of_decide_eq_true h₀) (of_decide_eq_false h₁)).2 ⟨_, rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp [IsInner]
  flip b i j hb _ := bigonCircle_update b i j hb
  convex b b' b'' h h' he hne := by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨h₀, h₁⟩ := bigonCircle_eq_some hi
    obtain ⟨-, h₁''⟩ := bigonCircle_eq_some (he.symm.trans hi)
    have e₁ : b' 1 = false := Bool.eq_false_iff.2 fun e =>
      absurd (Bool.le_iff_imp.1 (h' 1) e) (by simp [h₁''])
    simp [bigonCircle, h₀, h₁, Bool.le_iff_imp.1 (h 0) h₀, e₁]

/-- The key with the small circle labelled `c`. -/
def smallKey (c : KhovanovLabel) : SmallCircleKey 2 := (![true, false], some c)

theorem isPeeling_bigon :
    BurnsideCubeFunctor.IsPeeling M.smallCircles.follows
      (SmallCircles.keys M.smallCircles)
      [(smallKey .one, (![true, true], none), true), ((![false, false], none), smallKey .x, false)]
      {(![false, true], none)} := by
  show BurnsideCubeFunctor.IsPeeling
    (fun k k' : SmallCircleKey 2 => decide ((∀ j, k.1 j ≤ k'.1 j) ∧
      (bigonCircle k.1 = bigonCircle k'.1 → k.2 = k'.2)))
    (Finset.univ.filter fun k => k.2.isSome = (bigonCircle k.1).isSome) _ _
  decide

include M in
/-- The diagrams of a second move in normal form have equivalent Khovanov spectra. -/
theorem haveEquivalentSpectra (hD : D.IsPlanar) (hD' : D'.IsPlanar) (left : Bool) (j : ℤ) :
    HaveEquivalentSpectra left j D' D := by
  classical
  let S := M.smallCircles
  have hpairs : ∀ s ∈ [(smallKey .one, ((![true, true], none) : SmallCircleKey 2), true),
      ((![false, false], none), smallKey .x, false)], S.IsSaddlePair s.1 s.2.1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · refine ⟨1, 0, M.t, (even_slot_eq M.t_even).imp And.left And.left, List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_, rfl, ?_,
        .inr ⟨rfl, rfl, rfl, rfl⟩⟩
      · have h : ∀ s t : Fin 4, ((1, t + 2) : Fin 2 × Fin 4) ∉
            [(0, s), (0, s + 3), (1, t), (1, t + 1)] := by decide
        exact h M.s M.t
      · funext l; fin_cases l <;> rfl
    · refine ⟨0, 0, M.s, (even_slot_eq M.s_even).imp And.left And.left, List.mem_cons_self .., ?_,
        rfl, ?_, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · have h : ∀ s t : Fin 4, ((0, s + 2) : Fin 2 × Fin 4) ∉
            [(0, s), (0, s + 3), (1, t), (1, t + 1)] := by decide
        exact h M.s M.t
      · funext l; fin_cases l <;> rfl
  have hgoal : ∀ g, S.key g ∈ ({(![false, true], none)} : Finset (SmallCircleKey 2)) ↔
      M.crossingA ∉ g.state ∧ M.crossingB ∈ g.state := fun g => by
    rw [Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := congrArg Prod.fst h
      exact ⟨of_decide_eq_false (congrFun h' 0), of_decide_eq_true (congrFun h' 1)⟩
    · have hb : S.bits g.state = ![false, true] := by
        funext l
        fin_cases l
        exacts [decide_eq_false h.1, decide_eq_true h.2]
      exact SmallCircles.key_none hb rfl
  obtain ⟨hp, hn⟩ := M.numCrossings_signs
  refine haveEquivalentSpectra_of_embedded_of_surjective (f := M.old) (E := {M.crossingB})
    (phi := M.identify) (sh := fun _ => 0)
    (P := fun g => M.crossingA ∉ g.state ∧ M.crossingB ∈ g.state) hD' hD left j M.old_injective
    (fun c => by simp [M.old_ne_crossingB]) (fun _ => Or.inl rfl)
    (fun c v => by rw [add_zero]; rfl) M.circlesAgree_identify M.exists_identify_state
    (fun g => ⟨fun hg => ?_, ?_⟩) (by rw [hn, Finset.card_singleton])
    (by rw [hp, Finset.card_singleton]) fun F gen hedge k hk R => ?_
  · obtain ⟨g₀, h⟩ := M.exists_isIdentified_of_resolution g (by simp [resolution, hg.1, hg.2])
    exact ⟨_, h.state_eq⟩
  · rintro ⟨B, hB⟩
    rw [hB]
    exact ⟨M.crossingA_not_mem_liftState B, M.crossingB_mem_liftState B⟩
  · obtain ⟨G, e, R', hG, heq⟩ :=
      S.exists_peeled hedge hD' hk _ _ M.isPeeling_bigon hpairs R
    exact ⟨G, e, R', fun v => (hG v).trans (Set.ext fun x => hgoal _), heq⟩

end ReidemeisterTwoData

/-- A second Reidemeister move keeps the Khovanov spectra in every degree and for either pair. -/
theorem keepsKhovanovSpectra_reidemeisterTwo :
    KeepsKhovanovSpectra LinkDiagram.IsReidemeisterTwo := by
  intro D D' hD hD' h left j
  obtain ⟨E, hE, ⟨M⟩⟩ := exists_reidemeisterTwoData h
  have hEp := hE.toUnoriented.isPlanar_iff.1 hD
  exact (haveEquivalentSpectra_of_isIso hE hD left j).trans hEp
    (M.haveEquivalentSpectra hD' hEp left j)

end Canon.LinkHomology

end
