import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ArcLift

/-!
# Symmetries of crossing coverings

A permutation of the fibre which commutes with the permutations of all sides acts on the covering,
on its cusps and on the cusp pairs of every arc. The cusp pairs of an arc are the values of one
function of the sheet over any of its points.
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S} {A : Type*}
  {w : Fin T.numFaces → Fin 3 → Equiv.Perm A} {g : Equiv.Perm A}
  (hg : ∀ f k, Commute g (w f k))

include hg in
/-- A symmetry of the fibre commutes with the passages between charts. -/
lemma commute_crossingCoord (c : Fin T.numFaces ⊕ Fin T.numEdges) (x : S.carrier) :
    Commute g (T.crossingCoord w c x) := by
  rcases c with f | i
  · exact Commute.one_right g
  · rw [crossingCoord]
    split_ifs
    exacts [hg _ _, Commute.one_right g]

/-- The action of a symmetry of the fibre on cusps. -/
def cuspMap : T.Cusp w → T.Cusp w :=
  Quot.map (Prod.map id g) fun p q ⟨k, l, h₁, h₂, h₃, h₄, h₅⟩ => ⟨k, l, h₁, h₂, h₃, h₄, by
    have hf := DFunLike.congr_fun (hg p.1.1 k).eq p.2
    have hg' := DFunLike.congr_fun (hg q.1.1 l).eq q.2
    simp only [Equiv.Perm.mul_apply] at hf hg'
    simp [Prod.map, ← hf, ← hg', h₅]⟩

variable [TopologicalSpace A] [DiscreteTopology A]

variable (w g) in
/-- The action of a permutation of the fibre on the covering. -/
def deckMap (e : T.CrossingSpace w) : T.CrossingSpace w := ⟨e.1, g e.2⟩

/-- The action on the covering lies over the identity. -/
lemma crossingProj_deckMap (e : T.CrossingSpace w) :
    T.crossingProj w (deckMap w g e) = T.crossingProj w e := rfl

include hg in
/-- A symmetry of the fibre acts in every chart by itself. -/
lemma sheet_deckMap (c : Fin T.numFaces ⊕ Fin T.numEdges) (e : T.CrossingSpace w) :
    T.sheet w c (deckMap w g e) = g (T.sheet w c e) :=
  (DFunLike.congr_fun (((commute_crossingCoord hg c (T.crossingProj w e).1).mul_right
    (commute_crossingCoord hg _ (T.crossingProj w e).1).inv_right).eq) e.2).symm

include hg in
/-- A symmetry of the fibre acts continuously on the covering. -/
lemma continuous_deckMap : Continuous (deckMap (T := T) w g) := by
  refine continuous_iff_continuousAt.2 fun e => ?_
  obtain ⟨c, hc⟩ := T.exists_mem_chartSet (T.crossingProj w e)
  let t := (T.crossingCore w).localTriv c
  have hsrc : ∀ e', T.crossingProj w e' ∈ T.chartSet c → deckMap w g e' ∈ t.source :=
    fun e' h => t.mem_source.2 h
  refine (t.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left
    (mem_of_superset ((T.isCoveringMap_crossingProj w).continuous.continuousAt.preimage_mem_nhds
      ((T.isOpen_chartSet c).mem_nhds hc)) hsrc)).2 ?_
  have hev : (fun e' => (T.crossingProj w e', g (T.sheet w c e'))) =ᶠ[𝓝 e] t ∘ deckMap w g := by
    filter_upwards [(T.isCoveringMap_crossingProj w).continuous.continuousAt.preimage_mem_nhds
      ((T.isOpen_chartSet c).mem_nhds hc)] with e' he'
    exact Prod.ext (t.coe_fst (hsrc e' he')).symm (sheet_deckMap hg c e').symm
  refine ContinuousAt.congr ?_ hev
  refine (T.isCoveringMap_crossingProj w).continuous.continuousAt.prodMk ?_
  exact (continuousAt_const (y := g (T.sheet w c e))).congr
    ((T.eventually_sheet_eq w hc).mono fun e' h => by simp [h])

include hg in
/-- A symmetry of the fibre moves corners to corners. -/
lemma InCorner.deck {δ : ℝ} {e : T.CrossingSpace w} {p : (Fin T.numFaces × Fin 3) × A}
    (h : T.InCorner w δ e p) : T.InCorner w δ (deckMap w g e) (p.1, g p.2) := by
  obtain ⟨z, hz, hn, ⟨hi, ha⟩ | ⟨k, hk, ha⟩⟩ := h
  · exact ⟨z, hz, hn, .inl ⟨hi, (sheet_deckMap hg _ e).trans (congrArg g ha)⟩⟩
  · exact ⟨z, hz, hn, .inr ⟨k, hk, (sheet_deckMap hg _ e).trans
      ((congrArg g ha).trans (DFunLike.congr_fun (hg p.1.1 k).eq p.2))⟩⟩

include hg in
/-- A symmetry of the fibre moves lifts to lifts. -/
lemma LiftJoins.deck {γ : ℝ → S.carrier} {G : ℝ → T.CrossingSpace w} {c c' : T.Cusp w}
    (h : T.LiftJoins w γ G c c') :
    T.LiftJoins w γ (deckMap w g ∘ G) (cuspMap hg c) (cuspMap hg c') := by
  refine ⟨(continuous_deckMap hg).comp_continuousOn h.1, h.2.1, h.2.2.1.mono ?_, h.2.2.2.mono ?_⟩
  all_goals
    rintro s ⟨p, hp, rfl⟩
    exact ⟨_, InCorner.deck hg hp, rfl⟩

/-- The cusp pairs of an arc are invariant under the symmetries of the fibre. -/
theorem map_cuspMap_mem_cuspPairs {a : IdealArc S} {z : Sym2 (T.Cusp w)}
    (hz : z ∈ T.cuspPairs w a) : Sym2.map (cuspMap hg) z ∈ T.cuspPairs w a := by
  obtain ⟨G, c, c', h, rfl⟩ := hz
  exact ⟨_, _, _, h.deck hg, rfl⟩

/-- Two lifts of a path with a common point join the same cusps. -/
lemma LiftJoins.eq_of_apply_eq {γ : ℝ → S.carrier} {G G' : ℝ → T.CrossingSpace w}
    {c c' d d' : T.Cusp w} (h : T.LiftJoins w γ G c c') (h' : T.LiftJoins w γ G' d d') {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (he : G s₀ = G' s₀) :
    EqOn G G' (Ioo 0 1) ∧ c = d ∧ c' = d' := by
  have heq : EqOn G G' (Ioo 0 1) := (T.isCoveringMap_crossingProj w).eqOn_of_comp_eqOn
    isPreconnected_Ioo h.1 h'.1
    (fun s hs => Subtype.ext ((h.2.1 s hs).trans (h'.2.1 s hs).symm)) hs₀ he
  refine ⟨heq, ?_⟩
  refine LiftJoins.unique (G := G) h ⟨h.1, h.2.1, ?_, ?_⟩
  · filter_upwards [h'.2.2.1, Ioo_mem_nhdsGT zero_lt_one] with s hs hs'
    rwa [heq hs']
  · filter_upwards [h'.2.2.2, Ioo_mem_nhdsLT zero_lt_one] with s hs hs'
    rwa [heq hs']

/-- The cusp pairs of an arc form the range of a function of the sheet over one of its points,
which commutes with the symmetries of the fibre. -/
theorem exists_cuspPairs_eq_range (a : IdealArc S) :
    ∃ P : A → Sym2 (T.Cusp w), range P = T.cuspPairs w a ∧
      ∀ (g : Equiv.Perm A) (hg : ∀ f k, Commute g (w f k)) (x : A),
        P (g x) = Sym2.map (cuspMap hg) (P x) := by
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨c, hc⟩ := T.exists_mem_chartSet ⟨a (1 / 2), a.notMem_marked _ hs⟩
  choose G d d' h hG using fun x : A => exists_liftJoins (T := T) (w := w) a hs
    (congrArg Subtype.val (T.crossingProj_sheetPoint w hc x))
  refine ⟨fun x => s(d x, d' x), Subset.antisymm ?_ ?_, fun g hg x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨G x, d x, d' x, h x, rfl⟩
  · rintro _ ⟨G', e, e', h', rfl⟩
    have hp : T.crossingProj w (G' (1 / 2)) = ⟨a (1 / 2), a.notMem_marked _ hs⟩ :=
      Subtype.ext (h'.2.1 _ hs)
    obtain ⟨-, rfl, rfl⟩ := h'.eq_of_apply_eq (h (T.sheet w c (G' (1 / 2)))) hs (by
      rw [hG, ← hp]
      exact (T.sheetPoint_sheet w (hp ▸ hc)).symm)
    exact ⟨_, rfl⟩
  · obtain ⟨-, e₁, e₂⟩ := (h (g x)).eq_of_apply_eq ((h x).deck hg) hs (by
      have hp := T.crossingProj_sheetPoint w hc x
      rw [hG, Function.comp_apply, hG,
        ← T.sheetPoint_sheet w (c := c) (e := deckMap w g _)
            (by rw [crossingProj_deckMap, hp]; exact hc),
        crossingProj_deckMap, hp, sheet_deckMap hg, T.sheet_sheetPoint w hc])
    simp [e₁, e₂]

end Canon.IdealTriangulation

end
