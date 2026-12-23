import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.Invariance.ReidemeisterOne
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.GeneratorTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.IsotopyInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SmallCircles

/-!
# Khovanov spectra and curls at even slots

A curl at an even slot cuts off a small circle where it has the `0`-smoothing. The generators with
this circle labelled `1` cancel against those with the `1`-smoothing at the curl, and those with
the label `x` are the diagram without the curl.
-/

noncomputable section

namespace Canon

namespace LinkHomology

/-- The small circle of a curl, by its smoothing. -/
def curlCircle (b : Fin 1 → Bool) : Option (Fin 1) :=
  if b 0 then none else some 0

theorem curlCircle_eq_some : ∀ {b : Fin 1 → Bool} {i : Fin 1}, curlCircle b = some i →
    b 0 = false := by decide

theorem curlCircle_update : ∀ (b : Fin 1 → Bool) (i : Fin 1) (j : Fin 1),
    curlCircle b = some i → curlCircle (Function.update b j (!b j)) ≠ some i := by decide

end LinkHomology

namespace UnorientedDiagram.IsSplitKink

open LinkHomology

variable {D D' : UnorientedDiagram} {e : Fin D.numCrossings → Fin D'.numCrossings}
  {a : Fin D'.numCrossings} {s : Fin 4}

/-- The curl and its small circle. -/
def smallCircles (h : D'.IsSplitKink D e a s) : SmallCircles D' 1 1 where
  crossing := ![a]
  crossing_injective := Function.injective_of_subsingleton _
  circle := curlCircle
  point _ := (0, s)
  slots _ := [(0, s), (0, s + 1)]
  point_mem _ := List.mem_cons_self ..
  edge_mem _ y hy := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨(0, s + 1), by simp, h.edge_loop⟩
    · exact ⟨(0, s), by simp, h.edge_loop'⟩
  smooth_mem b i hb y hy := by
    have turn : ∀ u : Fin 4, u = 0 ∨ u = 2 → smoothingTurn false u = u + 1 ∧
        smoothingTurn false (u + 1) = u := by decide
    obtain ⟨t₀, t₁⟩ := turn s h.2.1
    have h₀ := curlCircle_eq_some hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    rcases hy with rfl | rfl <;> simp [h₀, t₀, t₁]
  connected B i _ y hy := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    exacts [rfl, h.circleThrough_loop']
  flip b i j hb _ := curlCircle_update b i j hb
  convex b b' b'' _ h' he hne := by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hne
    have h₂ := curlCircle_eq_some (he.symm.trans hi)
    have h₁ : b' 0 = false := Bool.eq_false_iff.2 fun e =>
      absurd (Bool.le_iff_imp.1 (h' 0) e) (by simp [h₂])
    simp [curlCircle, curlCircle_eq_some hi, h₁]

end UnorientedDiagram.IsSplitKink

namespace LinkHomology

open UnorientedDiagram IsSplitKink

theorem isPeeling_curl {D D' : UnorientedDiagram} {e : Fin D.numCrossings → Fin D'.numCrossings}
    {a : Fin D'.numCrossings} {s : Fin 4} (h : D'.IsSplitKink D e a s) :
    BurnsideCubeFunctor.IsPeeling h.smallCircles.follows
      (Finset.univ.filter fun k => k.2.isSome = (h.smallCircles.circle k.1).isSome)
      [((![false], some .one), (![true], none), true)]
      {(![false], some .x)} := by
  show BurnsideCubeFunctor.IsPeeling
    (fun k k' : SmallCircleKey 1 => decide ((∀ j, k.1 j ≤ k'.1 j) ∧
      (curlCircle k.1 = curlCircle k'.1 → k.2 = k'.2)))
    (Finset.univ.filter fun k => k.2.isSome = (curlCircle k.1).isSome) _ _
  decide

/-- A diagram with the last crossing a curl at an even slot has the Khovanov spectra of the
diagram without it. -/
theorem haveEquivalentSpectra_of_isSplitKink {E D : LinkDiagram}
    {e : Fin D.numCrossings → Fin E.numCrossings} {a : Fin E.numCrossings} {s : Fin 4}
    (h : E.toUnorientedDiagram.IsSplitKink D.toUnorientedDiagram e a s) (hE : E.IsPlanar)
    (hD : D.IsPlanar) (hpos : E.numPositive = D.numPositive + 1)
    (hneg : E.numNegative = D.numNegative) (left : Bool) (j : ℤ) :
    HaveEquivalentSpectra left j E D := by
  classical
  let S := h.smallCircles
  have hpairs : ∀ t ∈ [((![false], some KhovanovLabel.one), ((![true], none) : SmallCircleKey 1),
      true)], S.IsSaddlePair t.1 t.2.1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ rfl
    refine ⟨0, 0, s, h.2.1, List.mem_cons_self .., ?_, rfl, ?_, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · have hh : ∀ u : Fin 4, ((0, u + 2) : Fin 1 × Fin 4) ∉ [(0, u), (0, u + 1)] := by decide
      exact hh s
    · funext l; fin_cases l; rfl
  let P : KhovanovGenerator E.toUnorientedDiagram → Prop := fun g =>
    curlLabel a s g = some .x
  have himage : ∀ {g : KhovanovGenerator E.toUnorientedDiagram}
      {k : KhovanovGenerator D.toUnorientedDiagram},
      P g → KhovanovGenerator.RestrictsTo e a s g k → g.state = k.state.image e := fun hg hr => by
    rw [← h.sdiff_singleton hr, Finset.sdiff_singleton_eq_erase,
      Finset.erase_eq_of_notMem (curlLabel_eq_some.1 hg).1]
  have hrestrict : ∀ {g : KhovanovGenerator E.toUnorientedDiagram}
      {k : KhovanovGenerator D.toUnorientedDiagram},
      g.state = k.state.image e ∪ ∅ → (∀ p, g.label (markedCircle
        (mapPoint e (kinkPoint a s) p) g.state) = k.label (markedCircle p k.state)) →
      KhovanovGenerator.RestrictsTo e a s g k := fun hs hl =>
    (restrictsTo_iff_labels fun c => by simp [hs, h.e_injective.eq_iff]).2 hl
  refine haveEquivalentSpectra_of_embedded (f := e) (E := ∅)
    (phi := mapPoint e (kinkPoint a s)) (sh := fun _ => 0) (P := P) hE hD left j h.e_injective
    (fun _ => Finset.notMem_empty _) (fun _ => Or.inl rfl)
    (fun c v => by rw [add_zero]; rfl) (fun B => ?_) (fun g hg => ?_) (fun k => ?_)
    (fun g k hg hs hl => ?_) (fun g B hg hs q => ?_) ?_ fun F gen hedge k hk R => ?_
  · have hB : ∀ c, c ∈ B ↔ e c ∈ B.image e ∪ ∅ := fun c => by simp [h.e_injective.eq_iff]
    exact h.circlesAgree_mapPoint hB
  · obtain ⟨k, hk, -⟩ := h.exists_unique_restrictsTo g
    exact ⟨k.state, by rw [himage hg hk, Finset.union_empty]⟩
  · obtain ⟨g, ⟨hg, hr⟩, hu⟩ := h.exists_unique_coordinates (k, some .x)
    exact ⟨g, ⟨hg, by rw [himage hg hr, Finset.union_empty], (restrictsTo_iff_labels hr.1).1 hr⟩,
      fun g' ⟨hg', hs, hl⟩ => hu g' ⟨hg', hrestrict hs hl⟩⟩
  · obtain rfl : g = h.lift k (some .x) := (h.exists_unique_coordinates (k, some .x)).unique
      ⟨hg, hrestrict hs hl⟩ (h.lift_spec k (some .x))
    rw [KhovanovGenerator.quantumDegree, KhovanovGenerator.quantumDegree, h.bracketDegree_lift,
      hpos, hneg, Option.elim_some, KhovanovLabel.degree]
    · push_cast
      ring
    · exact nofun
  · have hB : ∀ c, c ∈ B ↔ e c ∈ g.state := fun c => by simp [hs, h.e_injective.eq_iff]
    rcases h.mapCircle_cases hB (markedCircle q g.state) with ⟨-, hq⟩ | ⟨C, hC⟩
    · exact Or.inr (hq ▸ (curlLabel_eq_some.1 hg).2)
    · obtain ⟨p, rfl⟩ := markedCircle_surjective B C
      exact Or.inl ⟨p, by rw [← hC, h.markedCircle_mapPoint hB]⟩
  · rw [hneg, Finset.card_empty, add_zero]
  · obtain ⟨G, emb, R', hG, heq⟩ :=
      S.exists_peeled hedge hE hk _ _ (isPeeling_curl h) hpairs R
    refine ⟨G, emb, R', fun v => (hG v).trans (Set.ext fun x => ?_), heq⟩
    show S.key (gen v x).1 ∈ ({(![false], some .x)} : Finset (SmallCircleKey 1)) ↔
      curlLabel a s (gen v x).1 = some .x
    rw [Finset.mem_singleton, curlLabel_eq_some]
    generalize (gen v x).1 = g
    refine ⟨fun hkey => ?_, fun ⟨ha, hl⟩ => ?_⟩
    · have ha : S.bits g.state = ![false] := congrArg Prod.fst hkey
      refine ⟨of_decide_eq_false (congrFun ha 0), ?_⟩
      have := (SmallCircles.key_some (i := 0) ha rfl (y := (0, s)) (List.mem_cons_self ..))
      rw [hkey] at this
      exact (Option.some.inj (congrArg Prod.snd this)).symm
    · have hb : S.bits g.state = ![false] := funext fun l => by
        fin_cases l
        exact decide_eq_false ha
      rw [SmallCircles.key_some (i := 0) hb rfl (y := (0, s)) (List.mem_cons_self ..)]
      exact congrArg (fun l => (![false], some l)) hl

/-- Taking out a curl at an even slot keeps the Khovanov spectra in every degree and for either
pair. -/
theorem keepsKhovanovSpectra_evenCurlRemoval : KeepsKhovanovSpectra IsEvenCurlRemoval := by
  rintro D D' hD hD' ⟨c, s, e, hk, hs, he, hsign⟩ left j
  obtain ⟨E, a, e', hiso, hE, hk', he', hmono, hlt, -, hpos, hneg⟩ :=
    exists_isKink_last_of_isErasure hD hk he hsign
  have hs' : s = 0 ∨ s = 2 := (ReidemeisterTwoData.even_slot_eq hs).imp And.left And.left
  rw [if_pos hs] at hpos hneg
  exact (haveEquivalentSpectra_of_isIso hiso hD left j).trans hE
    (haveEquivalentSpectra_of_isSplitKink ⟨hk', hs', he', hmono, hlt⟩ hE hD' hpos
      (by omega) left j)

end LinkHomology

end Canon

end
