/-
The cylinder over a surface with two discs of its top identified.
-/
import Canon.Lemmas.DecompositionSpace.Quotient
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleDiscs
import Mathlib.Topology.Order.ProjIcc

/-!
# The space of a handle as a quotient

Given the discs of a glueing, the cylinder `[0, 1] × S` with the two closed unit discs at the top
identified by conjugation is a compact Hausdorff space.  The map of the cylinder onto it is
injective below the top, and the coordinates about the arc through the two open discs are open
and injective.

## Main definitions

* `FarTopology.ConformalBlocks.SeamDiscs.Space K`: the quotient.
* `FarTopology.ConformalBlocks.SeamDiscs.place K`: the map of the cylinder, on all heights.
* `FarTopology.ConformalBlocks.SeamDiscs.arc K`: the coordinates about the arc.

## Main results

* `place_eq_iff`, `injOn_arc`, `isOpen_image_arc`, `isOpen_image_place`, `mem_nhds_place`.
-/

open BordismB BordismB.MarkedSurface Function Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks.SeamDiscs

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} (K : SeamDiscs G)

/-- The first disc is injective. -/
theorem injective_P : Injective K.P := K.isGlueingDiscs.1.2.2.1

/-- The second disc is injective. -/
theorem injective_Q : Injective K.Q := K.isGlueingDiscs.2.1.2.2.1

/-- The two discs are disjoint. -/
theorem disjoint_discs : Disjoint (range K.P) (range K.Q) := K.isGlueingDiscs.2.2.1

/-- The first disc is a local diffeomorphism. -/
theorem regular_P (z : ℂ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ K.P z :=
  K.isGlueingDiscs.1.2.1 z

/-- The second disc is a local diffeomorphism. -/
theorem regular_Q (z : ℂ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ K.Q z :=
  K.isGlueingDiscs.2.1.2.1 z

/-- The first disc is continuous. -/
theorem continuous_P : Continuous K.P :=
  continuous_iff_continuousAt.2 fun z => (K.regular_P z).contMDiffAt.continuousAt

/-- The second disc is continuous. -/
theorem continuous_Q : Continuous K.Q :=
  continuous_iff_continuousAt.2 fun z => (K.regular_Q z).contMDiffAt.continuousAt

/-- The first disc is an open embedding. -/
theorem isOpenEmbedding_P : IsOpenEmbedding K.P :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap K.continuous_P K.injective_P
    (IsLocalDiffeomorph.isOpenMap (fun z => K.regular_P z))

/-- The second disc is an open embedding. -/
theorem isOpenEmbedding_Q : IsOpenEmbedding K.Q :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap K.continuous_Q K.injective_Q
    (IsLocalDiffeomorph.isOpenMap (fun z => K.regular_Q z))

/-- A point is not on both discs. -/
theorem P_ne_Q (z w : ℂ) : K.P z ≠ K.Q w := fun h =>
  disjoint_left.1 K.disjoint_discs ⟨z, rfl⟩ ⟨w, h.symm⟩

/-- Two points of the top are identified when they correspond in the closed unit discs. -/
def Pair (x y : S.surface.carrier) : Prop :=
  ∃ z ∈ closedBall (0 : ℂ) 1, x = K.P z ∧ y = K.Q (conj z) ∨ x = K.Q (conj z) ∧ y = K.P z

/-- Corresponding points determine each other. -/
theorem eq_of_pair {x y w : S.surface.carrier} (h : K.Pair x y) (h' : K.Pair y w) : x = w := by
  obtain ⟨z, -, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := h <;> obtain ⟨z', -, ⟨e', rfl⟩ | ⟨e', rfl⟩⟩ := h'
  · exact absurd (e'.symm.trans e) (K.P_ne_Q z' _)
  · rw [e] at e'
    rw [(starRingEnd ℂ).injective (K.injective_Q e')]
  · rw [e] at e'
    rw [K.injective_P e']
  · exact absurd (e.symm.trans e') (K.P_ne_Q z _)

/-- Correspondence is symmetric. -/
theorem pair_symm {x y : S.surface.carrier} (h : K.Pair x y) : K.Pair y x :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.elim (fun e => Or.inr ⟨e.2, e.1⟩)
    fun e => Or.inl ⟨e.2, e.1⟩⟩

/-- The identifications on the cylinder. -/
def setoid : Setoid (Icc (0 : ℝ) 1 × S.surface.carrier) where
  r a b := a = b ∨ (a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1 ∧ K.Pair a.2 b.2
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨ha, hb, h⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, ha, K.pair_symm h⟩
    · rintro a b d (rfl | ⟨ha, hb, h⟩) (rfl | ⟨hb', hd, h'⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb', hd, h'⟩
      · exact Or.inr ⟨ha, hb, h⟩
      · exact Or.inl (Prod.ext (Subtype.ext (ha.trans hd.symm)) (K.eq_of_pair h h'))

/-- The identifications form a closed set. -/
theorem isClosed_setoid :
    IsClosed {a : (Icc (0 : ℝ) 1 × S.surface.carrier) × (Icc (0 : ℝ) 1 × S.surface.carrier) |
      K.setoid a.1 a.2} := by
  let one : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have he : {a : (Icc (0 : ℝ) 1 × S.surface.carrier) × (Icc (0 : ℝ) 1 × S.surface.carrier) |
      K.setoid a.1 a.2} = diagonal _ ∪
        ((fun z => ((one, K.P z), (one, K.Q (conj z)))) '' closedBall 0 1 ∪
          (fun z => ((one, K.Q (conj z)), (one, K.P z))) '' closedBall 0 1) := by
    ext ⟨⟨t, x⟩, ⟨u, y⟩⟩
    constructor
    · rintro (h | ⟨ht, hu, z, hz, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩)
      · exact Or.inl h
      · obtain rfl : t = one := Subtype.ext ht
        obtain rfl : u = one := Subtype.ext hu
        exact Or.inr (Or.inl ⟨z, hz,
          (congrArg₂ (fun u v => ((one, u), (one, v))) hx hy).symm⟩)
      · obtain rfl : t = one := Subtype.ext ht
        obtain rfl : u = one := Subtype.ext hu
        exact Or.inr (Or.inr ⟨z, hz,
          (congrArg₂ (fun u v => ((one, u), (one, v))) hx hy).symm⟩)
    · rintro (h | ⟨z, hz, h⟩ | ⟨z, hz, h⟩)
      · exact Or.inl h
      · simp only [Prod.mk.injEq] at h
        exact Or.inr ⟨h.1.1 ▸ rfl, h.2.1 ▸ rfl, z, hz, Or.inl ⟨h.1.2.symm, h.2.2.symm⟩⟩
      · simp only [Prod.mk.injEq] at h
        exact Or.inr ⟨h.1.1 ▸ rfl, h.2.1 ▸ rfl, z, hz, Or.inr ⟨h.1.2.symm, h.2.2.symm⟩⟩
  rw [he]
  refine isClosed_diagonal.union (IsClosed.union ?_ ?_) <;>
    refine ((isCompact_closedBall _ _).image ?_).isClosed
  · exact (continuous_const.prodMk K.continuous_P).prodMk
      (continuous_const.prodMk (K.continuous_Q.comp Complex.continuous_conj))
  · exact (continuous_const.prodMk (K.continuous_Q.comp Complex.continuous_conj)).prodMk
      (continuous_const.prodMk K.continuous_P)

/-- The space of the handle: the cylinder with the two discs of the top identified. -/
abbrev Space : Type := Quotient K.setoid

instance : T2Space K.Space :=
  DecompositionSpace.t2Space_quotient K.isClosed_setoid

/-- The map of the cylinder onto the space; heights outside `[0, 1]` are brought back to it. -/
def place (t : ℝ) (x : S.surface.carrier) : K.Space :=
  Quotient.mk K.setoid (projIcc 0 1 zero_le_one t, x)

/-- The map of the cylinder is continuous. -/
theorem continuous_place : Continuous (uncurry K.place) :=
  continuous_quotient_mk'.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)

/-- Every point has a height. -/
theorem exists_place_eq (w : K.Space) : ∃ t ∈ Icc (0 : ℝ) 1, ∃ x, K.place t x = w := by
  obtain ⟨⟨t, x⟩, rfl⟩ := Quotient.exists_rep w
  exact ⟨t, t.2, x, by rw [place, projIcc_val]⟩

/-- Which points of the cylinder are identified. -/
theorem place_eq_iff {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (x x' : S.surface.carrier) :
    K.place t x = K.place t' x' ↔ t = t' ∧ x = x' ∨ t = 1 ∧ t' = 1 ∧ K.Pair x x' := by
  rw [place, place, projIcc_of_mem _ ht, projIcc_of_mem _ ht']
  refine (Quotient.eq (r := K.setoid)).trans (or_congr ?_ Iff.rfl)
  simp only [Prod.mk.injEq, Subtype.mk.injEq]

/-- Below the top nothing is identified. -/
theorem eq_of_place_eq {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h1 : t < 1)
    {x x' : S.surface.carrier} (h : K.place t x = K.place t' x') : t = t' ∧ x = x' :=
  ((K.place_eq_iff ht ht' x x').1 h).resolve_right fun h' => h1.ne h'.1

/-- The two discs are identified at the top. -/
theorem place_one_eq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    K.place 1 (K.P z) = K.place 1 (K.Q (conj z)) :=
  (K.place_eq_iff (right_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) _ _).2
    (Or.inr ⟨rfl, rfl, z, hz, Or.inl ⟨rfl, rfl⟩⟩)

/-- A set is a neighbourhood of a point as soon as it is one at all heights over it. -/
theorem mem_nhds_place {t : ℝ} {x : S.surface.carrier} {s : Set K.Space}
    (h : ∀ t' ∈ Icc (0 : ℝ) 1, ∀ x', K.place t' x' = K.place t x →
      ∀ᶠ a in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t', x'), uncurry K.place a ∈ s) :
    s ∈ 𝓝 (K.place t x) := by
  set O := interior (Quotient.mk K.setoid ⁻¹' s)
  have hcl : IsClosed (Quotient.mk K.setoid '' Oᶜ) :=
    DecompositionSpace.isClosedMap_mk K.isClosed_setoid _ isOpen_interior.isClosed_compl
  refine mem_of_superset (hcl.isOpen_compl.mem_nhds ?_) fun w hw => ?_
  · rintro ⟨⟨⟨t', ht'⟩, x'⟩, hO, he⟩
    refine hO (mem_interior_iff_mem_nhds.2 ?_)
    have h' := h t' ht' x' (by rw [place, projIcc_of_mem _ ht']; exact he)
    have hc : Tendsto (fun a : Icc (0 : ℝ) 1 × S.surface.carrier => ((a.1 : ℝ), a.2))
        (𝓝 (⟨t', ht'⟩, x')) (𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t', x')) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd).continuousAt.tendsto, Eventually.of_forall fun a => ⟨a.1.2, trivial⟩⟩
    filter_upwards [hc.eventually h'] with a ha
    rwa [uncurry_apply_pair, place, projIcc_val] at ha
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep w
    have ha : a ∈ O := by_contra fun h => hw ⟨a, h, rfl⟩
    exact (interior_subset ha : a ∈ Quotient.mk K.setoid ⁻¹' s)

/-- Below the top the map of the cylinder takes open sets to open sets. -/
theorem isOpen_image_place {O : Set (ℝ × S.surface.carrier)} (hO : IsOpen O)
    (hsub : O ⊆ Ioo 0 1 ×ˢ univ) : IsOpen (uncurry K.place '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨t, x⟩, hO', rfl⟩
  refine K.mem_nhds_place fun t' ht' x' he => ?_
  obtain ⟨rfl, rfl⟩ := K.eq_of_place_eq (Ioo_subset_Icc_self (hsub hO').1) ht' (hsub hO').1.2
    he.symm
  exact eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hO')) fun a ha =>
    mem_image_of_mem _ ha

/-- The coordinates about the arc. -/
def arc (v : ℝ × ℂ) : K.Space :=
  arcMap K.place K.P K.Q v

/-- The coordinates about the arc below the top. -/
theorem arc_of_le {v : ℝ × ℂ} (h : v.1 ≤ 1) : K.arc v = K.place v.1 (K.P v.2) :=
  if_pos h

/-- The coordinates about the arc past the top. -/
theorem arc_of_gt {v : ℝ × ℂ} (h : 1 < v.1) : K.arc v = K.place (2 - v.1) (K.Q (conj v.2)) :=
  if_neg (not_le.2 h)

/-- On the closed tube the coordinates about the arc are continuous. -/
theorem continuousOn_arc : ContinuousOn K.arc (univ ×ˢ closedBall (0 : ℂ) 1) := by
  have h₁ : Continuous fun v : ℝ × ℂ => K.place v.1 (K.P v.2) :=
    K.continuous_place.comp (continuous_fst.prodMk (K.continuous_P.comp continuous_snd))
  have h₂ : Continuous fun v : ℝ × ℂ => K.place (2 - v.1) (K.Q (conj v.2)) :=
    K.continuous_place.comp ((continuous_const.sub continuous_fst).prodMk
      (K.continuous_Q.comp (Complex.continuous_conj.comp continuous_snd)))
  refine ContinuousOn.if ?_ h₁.continuousOn h₂.continuousOn
  rintro ⟨t, z⟩ ⟨⟨-, hz⟩, hfr⟩
  have ht : t = 1 := frontier_le_subset_eq continuous_fst continuous_const hfr
  subst ht
  rw [show (2 : ℝ) - 1 = 1 by norm_num]
  exact K.place_one_eq hz

/-- In the open tube the coordinates about the arc are injective. -/
theorem injOn_arc : InjOn K.arc (Ioo (0 : ℝ) 2 ×ˢ ball (0 : ℂ) 1) := by
  rintro ⟨t, z⟩ ⟨ht, hz⟩ ⟨u, w⟩ ⟨hu, hw⟩ h
  rcases le_or_gt t 1 with h1 | h1 <;> rcases le_or_gt u 1 with h2 | h2
  · rw [K.arc_of_le h1, K.arc_of_le h2] at h
    rcases (K.place_eq_iff ⟨ht.1.le, h1⟩ ⟨hu.1.le, h2⟩ _ _).1 h with ⟨e, e'⟩ | ⟨-, -, y, -, e⟩
    · exact Prod.ext e (K.injective_P e')
    · rcases e with ⟨-, e⟩ | ⟨e, -⟩
      · exact absurd e (K.P_ne_Q w _)
      · exact absurd e (K.P_ne_Q z _)
  · rw [K.arc_of_le h1, K.arc_of_gt h2] at h
    rcases (K.place_eq_iff ⟨ht.1.le, h1⟩ ⟨by linarith [hu.2], by linarith⟩ _ _).1 h with
      ⟨-, e⟩ | ⟨-, e, -⟩
    · exact absurd e (K.P_ne_Q z _)
    · linarith
  · rw [K.arc_of_gt h1, K.arc_of_le h2] at h
    rcases (K.place_eq_iff ⟨by linarith [ht.2], by linarith⟩ ⟨hu.1.le, h2⟩ _ _).1 h with
      ⟨-, e⟩ | ⟨e, -, -⟩
    · exact absurd e.symm (K.P_ne_Q w _)
    · linarith
  · rw [K.arc_of_gt h1, K.arc_of_gt h2] at h
    obtain ⟨e, e'⟩ := K.eq_of_place_eq ⟨by linarith [ht.2], by linarith⟩
      ⟨by linarith [hu.2], by linarith⟩ (by linarith) h
    exact Prod.ext (by linarith [e]) ((starRingEnd ℂ).injective (K.injective_Q e'))

/-- The coordinates about the arc take open sets of the open tube to open sets. -/
theorem isOpen_image_arc {O : Set (ℝ × ℂ)} (hO : IsOpen O)
    (hsub : O ⊆ Ioo 0 2 ×ˢ ball (0 : ℂ) 1) : IsOpen (K.arc '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨t, z⟩, hO', rfl⟩
  -- near a point over the first disc, and near one over the second
  have hP : ∀ t z, (t, z) ∈ O → ∀ᶠ a in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t, K.P z),
      uncurry K.place a ∈ K.arc '' O := fun t z h => by
    have hmem : Prod.map id K.P '' O ∈ 𝓝 (t, K.P z) :=
      ((IsOpenMap.id.prodMap K.isOpenEmbedding_P.isOpenMap) O hO).mem_nhds ⟨_, h, rfl⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with a ha ha'
    obtain ⟨⟨s, y⟩, hy, rfl⟩ := ha
    exact ⟨(s, y), hy, K.arc_of_le (show (s, y).1 ≤ 1 from ha'.1.2)⟩
  have hQ : ∀ t z, (2 - t, conj z) ∈ O → ∀ᶠ a in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t, K.Q z),
      uncurry K.place a ∈ K.arc '' O := fun t z h => by
    have hopen : IsOpen {b : ℝ × ℂ | (2 - b.1, conj b.2) ∈ O} :=
      hO.preimage ((continuous_const.sub continuous_fst).prodMk
        (Complex.continuous_conj.comp continuous_snd))
    have hmem : Prod.map id K.Q '' {b : ℝ × ℂ | (2 - b.1, conj b.2) ∈ O} ∈ 𝓝 (t, K.Q z) :=
      ((IsOpenMap.id.prodMap K.isOpenEmbedding_Q.isOpenMap) _ hopen).mem_nhds ⟨(t, z), h, rfl⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with a ha ha'
    obtain ⟨⟨s, y⟩, hy, rfl⟩ := ha
    have hs : s ≤ 1 := ha'.1.2
    refine ⟨(2 - s, conj y), hy, ?_⟩
    rcases hs.lt_or_eq with hs' | rfl
    · rw [K.arc_of_gt (show 1 < (2 - s, conj y).1 by show 1 < 2 - s; linarith)]
      simp
    · rw [K.arc_of_le (show ((2 : ℝ) - 1, conj y).1 ≤ 1 by norm_num)]
      show K.place (2 - 1) (K.P (conj y)) = K.place 1 (K.Q y)
      rw [show (2 : ℝ) - 1 = 1 by norm_num, K.place_one_eq (ball_subset_closedBall (hsub hy).2)]
      simp
  obtain ⟨⟨h0, h2⟩, hz⟩ : t ∈ Ioo (0 : ℝ) 2 ∧ z ∈ ball (0 : ℂ) 1 := hsub hO'
  rcases le_or_gt t 1 with h1 | h1
  · rw [K.arc_of_le (show ((t, z) : ℝ × ℂ).1 ≤ 1 from h1)]
    refine K.mem_nhds_place fun t' ht' x' he => ?_
    rcases (K.place_eq_iff ht' ⟨h0.le, h1⟩ _ _).1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, y, -, e⟩
    · exact hP _ _ hO'
    · rcases e with ⟨-, e⟩ | ⟨rfl, e⟩
      · exact absurd e (K.P_ne_Q z _)
      · refine hQ 1 _ ?_
        obtain rfl := K.injective_P e
        norm_num
        exact hO'
  · rw [K.arc_of_gt (show 1 < ((t, z) : ℝ × ℂ).1 from h1)]
    refine K.mem_nhds_place fun t' ht' x' he => ?_
    obtain ⟨e, e'⟩ := K.eq_of_place_eq
      (show (2 - t) ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) ht' (by linarith) he.symm
    subst e e'
    exact hQ _ _ (by simpa using hO')

end FarTopology.ConformalBlocks.SeamDiscs

end
