/-
A linear form on the skein module of tangles which tells apart the two orders of a product of
two arcs that leave one component of the end locus.
-/
import Canon.Skein.TangleRelations
import Canon.Lemmas.Skein.ArcPairing
import Canon.Lemmas.Skein.RelatorFunctional

/-!
# The pairing form on the skein module of tangles, for three components of the end locus

Fix three different connected components `C₁`, `C₂`, `C₃` of the end locus: for tangles with
ends over the boundary of a surface, three boundary edges.  A tangle with exactly four ends, one
over `C₁`, one over `C₂` and two over `C₃`, joins the end over `C₁` to one of the three other
ends.  Its *pairing value* is `1` if this is the higher end over `C₃`, `-1` if it is the lower
end over `C₃`, and `0` if it is the end over `C₂`; the pairing value of every other tangle is
`0`.  This is the pairing value `Skein.StatedTangle.pairingValue` of tangles with ends at three
isolated marked points, with the points replaced by components: the ends may now move along
their components.

The pairing value is invariant under isotopy and unchanged by a trivial loop, and the three
values of a skein triple add up to zero over a ring where `3 = 0`.  Hence over such a ring, at
`A = -1`, it induces a linear form on the skein module of tangles.  On the stack of an arc from
`C₃` to `C₁` above an arc from `C₃` to `C₂` its value is `1`, and on the stack in the other
order it is `-1`: the two products of the classes of the arcs are different, whatever the
labels of the ends.

## Main definitions and statements

* `Skein.StatedTangle.HasFourEndsOver`: a tangle with four ends over three sets.
* `Skein.StatedTangle.edgePairingValue`: the pairing value of a tangle.
* `Skein.StatedTangle.IsotopicB.edgePairingValue_eq`,
  `Skein.StatedTangle.IsSkeinTriple.edgePairingValue_add`,
  `Skein.StatedTangle.IsTrivialLoopUnion.edgePairingValue_eq`: its behaviour under isotopy and
  under the two relations.
* `Skein.TangleSkein.edgePairingFunctional`: the linear form.
* `Skein.StatedTangle.edgePairingValue_stack`: the values on the two stacks of two arcs.
* `Skein.TangleSkein.mk_stack_ne_mk_stack_of_arcs`: the two stacks have different classes.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-! ### Four ends over three sets -/

section FourEnds

variable {T T' : StatedTangle I X L} {C₁ C₂ C₃ : Set S} {e e' : Fin 4 → Set (S × ℝ)}

/-- The stated boundary tangle `T` *has the four ends* `e 0`, `e 1`, `e 2`, `e 3` *over the
sets* `C₁`, `C₂`, `C₃`: its end points form four compact connected non-empty sets, `e 0` over
`C₁`, `e 1` over `C₂`, and `e 2` and `e 3` over `C₃`, every point of `e 2` being higher than
every point of `e 3`. -/
def StatedTangle.HasFourEndsOver (T : StatedTangle I X L) (C₁ C₂ C₃ : Set S)
    (e : Fin 4 → Set (S × ℝ)) : Prop :=
  T.endPoints = ⋃ k, e k ∧ (∀ k, IsCompact (e k) ∧ IsConnected (e k)) ∧
    (∀ k, ∀ y ∈ e k, y.1 ∈ (![C₁, C₂, C₃, C₃] : Fin 4 → Set S) k) ∧
    ∀ y ∈ e 2, ∀ y' ∈ e 3, y'.2 < y.2

/-- Having four given ends over three sets depends only on the end points of a tangle. -/
theorem StatedTangle.hasFourEndsOver_congr (h : T.1.2 = T'.1.2) :
    T.HasFourEndsOver C₁ C₂ C₃ e ↔ T'.HasFourEndsOver C₁ C₂ C₃ e := by
  unfold StatedTangle.HasFourEndsOver StatedTangle.endPoints
  rw [h]

omit [TopologicalSpace S] in
/-- A point lies in two of the sets `C₁`, `C₂`, `C₃`, `C₃`, the first three being pairwise
disjoint, only if they have the same index, or the indices of the two copies of `C₃`. -/
theorem fourSets_eq_cases (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃)
    {k q : Fin 4} {x : S} (hk : x ∈ (![C₁, C₂, C₃, C₃] : Fin 4 → Set S) k)
    (hq : x ∈ (![C₁, C₂, C₃, C₃] : Fin 4 → Set S) q) :
    q = k ∨ (k = 2 ∧ q = 3) ∨ (k = 3 ∧ q = 2) := by
  have d12 := Set.disjoint_left.1 h12
  have d13 := Set.disjoint_left.1 h13
  have d23 := Set.disjoint_left.1 h23
  fin_cases k <;> fin_cases q <;> simp at hk hq ⊢ <;>
    first
      | exact d12 hk hq | exact d12 hq hk | exact d13 hk hq | exact d13 hq hk
      | exact d23 hk hq | exact d23 hq hk

/-- The four ends of a tangle with four ends over three pairwise disjoint sets are pairwise
disjoint. -/
theorem StatedTangle.HasFourEndsOver.pairwise_disjoint (hF : T.HasFourEndsOver C₁ C₂ C₃ e)
    (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃) :
    Pairwise (Function.onFun Disjoint e) := by
  obtain ⟨-, -, hb, hlt⟩ := hF
  intro k k' hkk'
  rw [Function.onFun, Set.disjoint_left]
  intro y hy hy'
  rcases fourSets_eq_cases h12 h13 h23 (hb k y hy) (hb k' y hy') with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hkk' h.symm
  · exact lt_irrefl _ (hlt y hy y hy')
  · exact lt_irrefl _ (hlt y hy' y hy)

variable [T2Space S]

/-- **The four ends are determined by the tangle.** -/
theorem StatedTangle.HasFourEndsOver.unique (hF : T.HasFourEndsOver C₁ C₂ C₃ e)
    (hF' : T.HasFourEndsOver C₁ C₂ C₃ e') (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃)
    (h23 : Disjoint C₂ C₃) : e = e' := by
  obtain ⟨π, hπ⟩ := FinitePieces.exists_equiv (fun k => (hF.2.1 k).2)
    (fun k => (hF.2.1 k).1.isClosed) (hF.pairwise_disjoint h12 h13 h23) (fun k => (hF'.2.1 k).2)
    (fun k => (hF'.2.1 k).1.isClosed) (hF'.pairwise_disjoint h12 h13 h23)
    (hF.1.symm.trans hF'.1)
  have hcases : ∀ k, π k = k ∨ (k = 2 ∧ π k = 3) ∨ (k = 3 ∧ π k = 2) := by
    intro k
    obtain ⟨y, hy⟩ := (hF.2.1 k).2.nonempty
    exact fourSets_eq_cases h12 h13 h23 (hF.2.2.1 k y hy) (hF'.2.2.1 (π k) y (hπ k ▸ hy))
  have h2 : π 2 = 2 := by
    rcases hcases 2 with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · have h3 : π 3 = 2 := by
        rcases hcases 3 with h' | ⟨h', -⟩ | ⟨-, h'⟩
        · exact absurd (π.injective (h'.trans h.symm)) (by decide)
        · exact absurd h' (by decide)
        · exact h'
      obtain ⟨y, hy⟩ := (hF.2.1 2).2.nonempty
      obtain ⟨y', hy'⟩ := (hF.2.1 3).2.nonempty
      have a1 := hF.2.2.2 y hy y' hy'
      have a2 := hF'.2.2.2 y' (h3 ▸ hπ 3 ▸ hy') y (h ▸ hπ 2 ▸ hy)
      exact absurd a1 (not_lt.2 a2.le)
    · exact absurd h (by decide)
  have h3 : π 3 = 3 := by
    rcases hcases 3 with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h (by decide)
    · exact absurd (π.injective (h.trans h2.symm)) (by decide)
  funext k
  rw [hπ k]
  rcases hcases k with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [h]
  · rw [h2]
  · rw [h3]

/-- **The four ends are the ends of every parametrisation.**  For a parametrisation of a tangle
with four ends over three pairwise disjoint sets, the four ends are the ends of its rectangles,
each once. -/
theorem StatedTangle.HasFourEndsOver.exists_ends {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a)
    (hF : T.HasFourEndsOver C₁ C₂ C₃ e) (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃)
    (h23 : Disjoint C₂ C₃) : ∃ ε : Fin 4 ≃ Fin m × Bool, ∀ k, e k = endSegment a (ε k) := by
  refine FinitePieces.exists_equiv (fun k => (hF.2.1 k).2) (fun k => (hF.2.1 k).1.isClosed)
    (hF.pairwise_disjoint h12 h13 h23)
    (fun ε => ⟨⟨_, 0, ⟨by norm_num, by norm_num⟩, rfl⟩, h.isPreconnected_endSegment ε⟩)
    (fun ε => (h.isCompact_endSegment ε).isClosed) ?_ ?_
  · intro ε ε' hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    exact hne (h.eq_of_mem_endSegment hy hy')
  · rw [← hF.1]
    ext p
    rw [StatedTangle.mem_endPoints_iff_of_fst h hB, mem_iUnion]

/-- **Every end is joined to exactly one other end.**  In a tangle with four ends over three
pairwise disjoint sets, the ends joined to the end `e k` by a component of the tangle are `e k`
itself and one other end `e (p k)`; the function `p` exchanges the four ends in pairs. -/
theorem StatedTangle.HasFourEndsOver.exists_partner (hF : T.HasFourEndsOver C₁ C₂ C₃ e)
    (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃) :
    ∃ p : Fin 4 → Fin 4, (∀ k, p k ≠ k) ∧ (∀ k, p (p k) = k) ∧
      ∀ k k', T.EndsJoined (e k) (e k') ↔ k' = k ∨ k' = p k := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  obtain ⟨ε, hε⟩ := hF.exists_ends h hB h12 h13 h23
  refine ⟨fun k => ε.symm ((ε k).1, !(ε k).2), fun k hk => ?_, fun k => ?_, fun k k' => ?_⟩
  · have h' := congrArg (fun z => (ε z).2) hk
    simp at h'
  · simp
  · rw [hε k, hε k', StatedTangle.endsJoined_endSegment_iff h hB]
    constructor
    · intro h1
      by_cases h2 : (ε k').2 = (ε k).2
      · exact Or.inl (ε.injective (Prod.ext h1.symm h2))
      · refine Or.inr ?_
        rw [Equiv.eq_symm_apply]
        refine Prod.ext h1.symm ?_
        cases hb : (ε k').2 <;> cases hb' : (ε k).2 <;> simp_all
    · rintro (rfl | rfl)
      · rfl
      · simp

end FourEnds

/-! ### The pairing value -/

section Value

variable [T2Space S] {T T' : StatedTangle I X L} {C₁ C₂ C₃ : Set S} {e : Fin 4 → Set (S × ℝ)}

open Classical in
variable (C₁ C₂ C₃) in
/-- The *pairing value* of a stated boundary tangle, for three sets `C₁`, `C₂`, `C₃` of points of
the surface.  If the tangle has exactly four ends, one over `C₁`, one over `C₂` and two over
`C₃`, the value is `1` if a component joins the end over `C₁` to the higher end over `C₃`, it is
`-1` if a component joins it to the lower end over `C₃`, and `0` otherwise.  For every other
tangle the value is `0`. -/
def StatedTangle.edgePairingValue (R : Type*) [CommRing R] (T : StatedTangle I X L) : R :=
  if h : ∃ e, T.HasFourEndsOver C₁ C₂ C₃ e then
    if T.EndsJoined (h.choose 0) (h.choose 2) then 1
    else if T.EndsJoined (h.choose 0) (h.choose 3) then -1 else 0
  else 0

omit [T2Space S] in
/-- The pairing value of a tangle which does not have four ends over the three sets is `0`. -/
theorem StatedTangle.edgePairingValue_of_not (R : Type*) [CommRing R]
    (h : ¬∃ e, T.HasFourEndsOver C₁ C₂ C₃ e) : T.edgePairingValue C₁ C₂ C₃ R = 0 :=
  dif_neg h

/-- The pairing value of a tangle with four ends is the value attached to the end joined to the
end over `C₁`. -/
theorem StatedTangle.HasFourEndsOver.exists_partner_edgePairingValue
    (hF : T.HasFourEndsOver C₁ C₂ C₃ e) (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃)
    (h23 : Disjoint C₂ C₃) (R : Type*) [CommRing R] :
    ∃ p : Fin 4 → Fin 4, (∀ k, p k ≠ k) ∧ (∀ k, p (p k) = k) ∧
      (∀ k k', T.EndsJoined (e k) (e k') ↔ k' = k ∨ k' = p k) ∧
      T.edgePairingValue C₁ C₂ C₃ R = pairingSign R (p 0) := by
  classical
  obtain ⟨p, hp1, hp2, hp3⟩ := hF.exists_partner h12 h13 h23
  refine ⟨p, hp1, hp2, hp3, ?_⟩
  have hex : ∃ e, T.HasFourEndsOver C₁ C₂ C₃ e := ⟨e, hF⟩
  have he : hex.choose = e := hex.choose_spec.unique hF h12 h13 h23
  unfold StatedTangle.edgePairingValue pairingSign
  rw [dif_pos hex, he]
  have e2 : T.EndsJoined (e 0) (e 2) ↔ p 0 = 2 := by
    rw [hp3]
    constructor
    · rintro (h | h)
      · exact absurd h (by decide)
      · exact h.symm
    · exact fun h => Or.inr h.symm
  have e3 : T.EndsJoined (e 0) (e 3) ↔ p 0 = 3 := by
    rw [hp3]
    constructor
    · rintro (h | h)
      · exact absurd h (by decide)
      · exact h.symm
    · exact fun h => Or.inr h.symm
  simp only [e2, e3]

/-- The pairing value of a tangle with four ends one of which is joined to the end over `C₁`. -/
theorem StatedTangle.HasFourEndsOver.edgePairingValue_eq (hF : T.HasFourEndsOver C₁ C₂ C₃ e)
    (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃) (R : Type*)
    [CommRing R] {k : Fin 4} (hk : k ≠ 0) (hj : T.EndsJoined (e 0) (e k)) :
    T.edgePairingValue C₁ C₂ C₃ R = pairingSign R k := by
  obtain ⟨p, -, -, hp3, hv⟩ := hF.exists_partner_edgePairingValue h12 h13 h23 R
  rcases (hp3 0 k).1 hj with h | h
  · exact absurd h hk
  · rw [hv, h]

/-! ### Invariance under isotopy -/

/-- **The four ends of a tangle follow a deformation.**  Let `c u`, `a u` be a smooth family of
parametrisations of boundary tangles, and let `C₁`, `C₂`, `C₃` be pairwise disjoint connected
components of the end locus.  If the tangle at the time `u₀` has four ends over these sets, so
has the tangle at the time `u₁`, and the same pairs of ends are joined by components. -/
theorem StatedTangle.HasFourEndsOver.of_deformation {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → S × ℝ} {a : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c u) (a u)) {u₀ u₁ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hT : T.1.1 = bandSystemSet (c u₀) (a u₀)) (hT' : T'.1.1 = bandSystemSet (c u₁) (a u₁))
    (hC₁ : ∀ x ∈ C₁, connectedComponentIn X x = C₁)
    (hC₂ : ∀ x ∈ C₂, connectedComponentIn X x = C₂)
    (hC₃ : ∀ x ∈ C₃, connectedComponentIn X x = C₃) (h12 : Disjoint C₁ C₂)
    (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃) (hF : T.HasFourEndsOver C₁ C₂ C₃ e) :
    ∃ e', T'.HasFourEndsOver C₁ C₂ C₃ e' ∧
      ∀ k k', T.EndsJoined (e k) (e k') ↔ T'.EndsJoined (e' k) (e' k') := by
  obtain ⟨ε, hε⟩ := hF.exists_ends (hpar u₀ hu₀) hT h12 h13 h23
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hX : ∀ k : Fin 4, ∀ x ∈ (![C₁, C₂, C₃, C₃] : Fin 4 → Set S) k,
      connectedComponentIn X x = (![C₁, C₂, C₃, C₃] : Fin 4 → Set S) k := by
    intro k
    fin_cases k
    exacts [hC₁, hC₂, hC₃, hC₃]
  -- the points under the ends stay in their components
  have hbase : ∀ (k : Fin 4) (u : ℝ), u ∈ Icc (0 : ℝ) 1 → ∀ s ∈ Icc (-1 : ℝ) 1,
      (a u (ε k).1 (endParam (ε k).2, s)).1 ∈ (![C₁, C₂, C₃, C₃] : Fin 4 → Set S) k := by
    intro k u hu s hs
    have hcont : ContinuousOn (fun u : ℝ => (a u (ε k).1 (endParam (ε k).2, 0)).1)
        (Icc 0 1) := by
      refine continuous_fst.comp_continuousOn ?_
      exact (hsm.2 (ε k).1).continuousOn.comp
        (f := fun u : ℝ => (u, (endParam (ε k).2, (0 : ℝ)))) (by fun_prop)
        fun u _ => ⟨mem_univ _, endParam_mem_bandRect (ε k).2 h0⟩
    have hpre := isPreconnected_Icc.image _ hcont
    have hsub : (fun u : ℝ => (a u (ε k).1 (endParam (ε k).2, 0)).1) '' Icc 0 1 ⊆ X := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hpar u hu).end_mem (ε k)
    have hstart : (a u₀ (ε k).1 (endParam (ε k).2, 0)).1 ∈
        (![C₁, C₂, C₃, C₃] : Fin 4 → Set S) k :=
      hF.2.2.1 k _ (hε k ▸ ⟨0, h0, rfl⟩)
    have hmem : (a u (ε k).1 (endParam (ε k).2, 0)).1 ∈
        connectedComponentIn X (a u₀ (ε k).1 (endParam (ε k).2, 0)).1 :=
      hpre.subset_connectedComponentIn (mem_image_of_mem _ hu₀) hsub (mem_image_of_mem _ hu)
    rw [hX k _ hstart] at hmem
    rw [((hpar u hu).2.1 (ε k).1 _ (endParam_mem (ε k).2) s hs).2]
    exact hmem
  have hcont : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      ContinuousOn (fun u : ℝ => (a u (ε k).1 (endParam (ε k).2, s)).2) (Icc 0 1) := by
    intro k s hs
    refine continuous_snd.comp_continuousOn ?_
    exact (hsm.2 (ε k).1).continuousOn.comp (f := fun u : ℝ => (u, (endParam (ε k).2, s)))
      (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect (ε k).2 hs⟩
  refine ⟨fun k => endSegment (a u₁) (ε k), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext p
    rw [StatedTangle.mem_endPoints_iff_of_fst (hpar u₁ hu₁) hT', mem_iUnion]
    exact ⟨fun ⟨ε', h⟩ => ⟨ε.symm ε', by rwa [Equiv.apply_symm_apply]⟩, fun ⟨k, h⟩ => ⟨ε k, h⟩⟩
  · intro k
    exact ⟨(hpar u₁ hu₁).isCompact_endSegment (ε k), ⟨_, 0, h0, rfl⟩,
      (hpar u₁ hu₁).isPreconnected_endSegment (ε k)⟩
  · rintro k _ ⟨s, hs, rfl⟩
    exact hbase k u₁ hu₁ s hs
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    have hne : ∀ u ∈ Icc (0 : ℝ) 1, (a u (ε 2).1 (endParam (ε 2).2, s)).2 -
        (a u (ε 3).1 (endParam (ε 3).2, s')).2 ≠ 0 := by
      intro u hu hzero
      have hp := hpar u hu
      have hr := endParam_mem_bandRect (ε 2).2 hs
      have hr' := endParam_mem_bandRect (ε 3).2 hs'
      have hmem : a u (ε 2).1 (endParam (ε 2).2, s) ∈ bandSystemSet (c u) (a u) :=
        Or.inr (mem_iUnion.2 ⟨(ε 2).1, _, hr, rfl⟩)
      have hmem' : a u (ε 3).1 (endParam (ε 3).2, s') ∈ bandSystemSet (c u) (a u) :=
        Or.inr (mem_iUnion.2 ⟨(ε 3).1, _, hr', rfl⟩)
      have hb := (hp.1.2.2.2.2.1 (ε 2).1 _ hr).2 (endParam_mem (ε 2).2)
      have hb' := (hp.1.2.2.2.2.1 (ε 3).1 _ hr').2 (endParam_mem (ε 3).2)
      have hsame : connectedComponentIn X (a u (ε 2).1 (endParam (ε 2).2, s)).1 =
          connectedComponentIn X (a u (ε 3).1 (endParam (ε 3).2, s')).1 :=
        (hC₃ _ (hbase 2 u hu s hs)).trans (hC₃ _ (hbase 3 u hu s' hs')).symm
      have heq := hp.2.2.2 _ hmem _ hmem' hb hb' hsame (sub_eq_zero.1 hzero)
      obtain ⟨hj, hq⟩ := hp.1.2.2.2.1 (ε 2).1 (ε 3).1 _ hr _ hr' heq
      have hee : ε 2 = ε 3 := Prod.ext hj (endParam_injective (congrArg Prod.fst hq))
      exact absurd (ε.injective hee) (by decide)
    have hstart : 0 < (a u₀ (ε 2).1 (endParam (ε 2).2, s)).2 -
        (a u₀ (ε 3).1 (endParam (ε 3).2, s')).2 := by
      rw [sub_pos]
      exact hF.2.2.2 _ (hε 2 ▸ ⟨s, hs, rfl⟩) _ (hε 3 ▸ ⟨s', hs', rfl⟩)
    exact sub_pos.1 (pos_of_continuousOn_of_ne_zero ((hcont 2 s hs).sub (hcont 3 s' hs')) hne
      hu₀ hu₁ hstart)
  · intro k k'
    rw [hε k, hε k', StatedTangle.endsJoined_endSegment_iff (hpar u₀ hu₀) hT,
      StatedTangle.endsJoined_endSegment_iff (hpar u₁ hu₁) hT']

/-- **The pairing value is invariant under isotopy**, when the three sets are pairwise disjoint
connected components of the end locus. -/
theorem StatedTangle.IsotopicB.edgePairingValue_eq (h : T.IsotopicB T')
    (hC₁ : ∀ x ∈ C₁, connectedComponentIn X x = C₁)
    (hC₂ : ∀ x ∈ C₂, connectedComponentIn X x = C₂)
    (hC₃ : ∀ x ∈ C₃, connectedComponentIn X x = C₃) (h12 : Disjoint C₁ C₂)
    (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃) (R : Type*) [CommRing R] :
    T.edgePairingValue C₁ C₂ C₃ R = T'.edgePairingValue C₁ C₂ C₃ R := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hB : T.1.1 = bandSystemSet (c 0) (a 0) := congrArg Prod.fst hT
  have hB' : T'.1.1 = bandSystemSet (c 1) (a 1) := congrArg Prod.fst hT'
  by_cases hF : ∃ e, T.HasFourEndsOver C₁ C₂ C₃ e
  · obtain ⟨e, hF⟩ := hF
    obtain ⟨e', hF', hJ⟩ := hF.of_deformation hsm hpar h0 h1 hB hB' hC₁ hC₂ hC₃ h12 h13 h23
    obtain ⟨p, hp1, -, hp3, hv⟩ := hF.exists_partner_edgePairingValue h12 h13 h23 R
    rw [hv]
    exact (hF'.edgePairingValue_eq h12 h13 h23 R (hp1 0)
      ((hJ 0 (p 0)).1 ((hp3 0 (p 0)).2 (Or.inr rfl)))).symm
  · rw [StatedTangle.edgePairingValue_of_not R hF, StatedTangle.edgePairingValue_of_not R]
    rintro ⟨e', hF'⟩
    obtain ⟨e, hFT, -⟩ := hF'.of_deformation hsm hpar h1 h0 hB' hB hC₁ hC₂ hC₃ h12 h13 h23
    exact hF ⟨e, hFT⟩

/-! ### The two relations -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **A trivial loop does not change the pairing value.** -/
theorem StatedTangle.IsTrivialLoopUnion.edgePairingValue_eq {o : Manifold.Orientation I S}
    (h : StatedTangle.IsTrivialLoopUnion o T T') (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃)
    (h23 : Disjoint C₂ C₃) (R : Type*) [CommRing R] :
    T'.edgePairingValue C₁ C₂ C₃ R = T.edgePairingValue C₁ C₂ C₃ R := by
  obtain ⟨φ, -, -, hset, hends⟩ := h
  by_cases hF : ∃ e, T.HasFourEndsOver C₁ C₂ C₃ e
  · obtain ⟨e, hF⟩ := hF
    have hF' : T'.HasFourEndsOver C₁ C₂ C₃ e := (StatedTangle.hasFourEndsOver_congr hends).2 hF
    obtain ⟨p, hp1, -, hp3, hv⟩ := hF.exists_partner_edgePairingValue h12 h13 h23 R
    rw [hv]
    refine hF'.edgePairingValue_eq h12 h13 h23 R (hp1 0) ?_
    obtain ⟨y, hy, y', hy', hj⟩ := (hp3 0 (p 0)).2 (Or.inr rfl)
    exact ⟨y, hy, y', hy', hj.mono (hset ▸ subset_union_left)⟩
  · rw [StatedTangle.edgePairingValue_of_not R hF, StatedTangle.edgePairingValue_of_not R]
    rintro ⟨e, hF'⟩
    exact hF ⟨e, (StatedTangle.hasFourEndsOver_congr hends).1 hF'⟩

/-- **The pairing values of a skein triple add up to zero**, over a ring where `3 = 0`.  The
three tangles have the same ends.  If they have four ends over the three sets, then either some
component with two ends of the crossing is contained in both smoothings, and the three tangles
join the ends in the same way, so that the sum is three times one value; or the two strands of
the crossing lie on the two components, the three tangles join the ends in the three different
ways, and the three values are `0`, `1` and `-1`. -/
theorem StatedTangle.IsSkeinTriple.edgePairingValue_add {o : Manifold.Orientation I S}
    {Tp T0 Ti : StatedTangle I X L} (h : StatedTangle.IsSkeinTriple o Tp T0 Ti)
    (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃) {R : Type*}
    [CommRing R] (h3 : (3 : R) = 0) :
    Tp.edgePairingValue C₁ C₂ C₃ R + T0.edgePairingValue C₁ C₂ C₃ R +
      Ti.edgePairingValue C₁ C₂ C₃ R = 0 := by
  have ⟨_, _, _, _, _, _, _, _, he0, hei⟩ := h
  by_cases hF : ∃ e, Tp.HasFourEndsOver C₁ C₂ C₃ e
  · obtain ⟨e, hFp⟩ := hF
    have hF0 : T0.HasFourEndsOver C₁ C₂ C₃ e := (StatedTangle.hasFourEndsOver_congr he0).1 hFp
    have hFi : Ti.HasFourEndsOver C₁ C₂ C₃ e := (StatedTangle.hasFourEndsOver_congr hei).1 hFp
    obtain ⟨pp, hpp1, hpp2, hpp3, hvp⟩ := hFp.exists_partner_edgePairingValue h12 h13 h23 R
    obtain ⟨p0, hp01, hp02, hp03, hv0⟩ := hF0.exists_partner_edgePairingValue h12 h13 h23 R
    obtain ⟨pi, hpi1, hpi2, hpi3, hvi⟩ := hFi.exists_partner_edgePairingValue h12 h13 h23 R
    obtain ⟨n, m, c, a, hpar, hB, hcase⟩ := h.exists_param_joined
    obtain ⟨ε, hε⟩ := hFp.exists_ends hpar hB h12 h13 h23
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmid : ∀ ε' : Fin m × Bool, a ε'.1 (endParam ε'.2, 0) ∈ e (ε.symm ε') := by
      intro ε'
      rw [hε, Equiv.apply_symm_apply]
      exact ⟨0, h0, rfl⟩
    -- one joined pair of ends determines the image of an end under the pairing
    have hpart : ∀ {T : StatedTangle I X L} {p : Fin 4 → Fin 4},
        (∀ k k', T.EndsJoined (e k) (e k') ↔ k' = k ∨ k' = p k) →
        ∀ {ε₁ ε₂ : Fin m × Bool}, ε₁ ≠ ε₂ →
        Joined T.1.1 (a ε₁.1 (endParam ε₁.2, 0)) (a ε₂.1 (endParam ε₂.2, 0)) →
        p (ε.symm ε₁) = ε.symm ε₂ := by
      intro T p hp ε₁ ε₂ hne hj
      rcases (hp _ _).1 ⟨_, hmid ε₁, _, hmid ε₂, hj⟩ with h' | h'
      · exact absurd (ε.symm.injective h') hne.symm
      · exact h'.symm
    rcases hcase with ⟨j₁, hN⟩ | ⟨j, j', β, hjj, hD⟩
    · have hm : ∃ j₂ : Fin m, some j₂ ≠ j₁ := by
        have hcard : m = 2 := by
          have := Fintype.card_congr ε
          simp at this
          omega
        subst hcard
        cases j₁ with
        | none => exact ⟨0, Option.some_ne_none 0⟩
        | some j =>
          obtain ⟨j₂, hj₂⟩ := exists_ne j
          exact ⟨j₂, fun h' => hj₂ (Option.some_injective _ h')⟩
      obtain ⟨j₂, hj₂⟩ := hm
      obtain ⟨hsub0, hsubi⟩ := hN j₂ hj₂
      have hJ : ∀ T : StatedTangle I X L, a j₂ '' bandRect ⊆ T.1.1 →
          Joined T.1.1 (a j₂ (endParam false, 0)) (a j₂ (endParam true, 0)) := fun T hT =>
        Joined.of_isPreconnected (hpar.isPreconnected_strip j₂ le_rfl le_rfl) hT
          ⟨_, endParam_mem_bandRect false h0, rfl⟩ ⟨_, endParam_mem_bandRect true h0, rfl⟩
      have hne : ((j₂, false) : Fin m × Bool) ≠ (j₂, true) := by simp
      have e1 := hpart hpp3 hne
        (hJ Tp (by rw [hB]; exact fun y hy => Or.inr (mem_iUnion.2 ⟨j₂, hy⟩)))
      have e2 := hpart hp03 hne (hJ T0 hsub0)
      have e3 := hpart hpi3 hne (hJ Ti hsubi)
      have E0 : pp = p0 := eq_of_involutive_of_apply_eq hpp1 hpp2 hp01 hp02 (e1.trans e2.symm)
      have Ei : pp = pi := eq_of_involutive_of_apply_eq hpp1 hpp2 hpi1 hpi2 (e1.trans e3.symm)
      rw [hvp, hv0, hvi, ← E0, ← Ei]
      linear_combination pairingSign R (pp 0) * h3
    · have hJp : Joined Tp.1.1 (a j (endParam false, 0)) (a j (endParam true, 0)) := by
        rw [hB]
        exact hpar.joined_of_mem_arc ⟨_, endParam_mem_bandRect false h0, rfl⟩
          ⟨_, endParam_mem_bandRect true h0, rfl⟩
      have e1 := hpart hpp3 (ε₁ := (j, false)) (ε₂ := (j, true)) (by simp) hJp
      have e2 := hpart hp03 (ε₁ := (j, false)) (ε₂ := (j', xor false β)) (by simp [hjj])
        (hD false).1
      have e3 := hpart hpi3 (ε₁ := (j, false)) (ε₂ := (j', xor false !β)) (by simp [hjj])
        (hD false).2
      have n12 : ε.symm (j, true) ≠ ε.symm (j', xor false β) := fun h' =>
        hjj (congrArg Prod.fst (ε.symm.injective h'))
      have n13 : ε.symm (j, true) ≠ ε.symm (j', xor false !β) := fun h' =>
        hjj (congrArg Prod.fst (ε.symm.injective h'))
      have n23 : ε.symm (j', xor false β) ≠ ε.symm (j', xor false !β) := fun h' => by
        have := congrArg Prod.snd (ε.symm.injective h')
        simp at this
      have d1 : pp 0 ≠ p0 0 := fun h' =>
        n12 (by rw [← e1, ← e2, eq_of_involutive_of_apply_eq hpp1 hpp2 hp01 hp02 h'])
      have d2 : pp 0 ≠ pi 0 := fun h' =>
        n13 (by rw [← e1, ← e3, eq_of_involutive_of_apply_eq hpp1 hpp2 hpi1 hpi2 h'])
      have d3 : p0 0 ≠ pi 0 := fun h' =>
        n23 (by rw [← e2, ← e3, eq_of_involutive_of_apply_eq hp01 hp02 hpi1 hpi2 h'])
      rw [hvp, hv0, hvi]
      exact pairingSign_add_of_ne R (hpp1 0) (hp01 0) (hpi1 0) d1 d2 d3
  · have hF0 : ¬∃ e, T0.HasFourEndsOver C₁ C₂ C₃ e := fun ⟨e, he⟩ =>
      hF ⟨e, (StatedTangle.hasFourEndsOver_congr he0).2 he⟩
    have hFi : ¬∃ e, Ti.HasFourEndsOver C₁ C₂ C₃ e := fun ⟨e, he⟩ =>
      hF ⟨e, (StatedTangle.hasFourEndsOver_congr hei).2 he⟩
    rw [StatedTangle.edgePairingValue_of_not R hF, StatedTangle.edgePairingValue_of_not R hF0,
      StatedTangle.edgePairingValue_of_not R hFi]
    simp

end Value

/-! ### The linear form -/

section Functional

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] {C₁ C₂ C₃ : Set S}

/-- The pairing value as a function on isotopy classes of stated boundary tangles, for three
pairwise disjoint connected components of the end locus. -/
def StatedTangle.edgePairingWeight (hC₁ : ∀ x ∈ C₁, connectedComponentIn X x = C₁)
    (hC₂ : ∀ x ∈ C₂, connectedComponentIn X x = C₂)
    (hC₃ : ∀ x ∈ C₃, connectedComponentIn X x = C₃) (h12 : Disjoint C₁ C₂)
    (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃) (R : Type*) [CommRing R] :
    StatedTangle.Class I X L → R :=
  Quot.lift (fun T => T.edgePairingValue C₁ C₂ C₃ R) fun _ _ h =>
    h.edgePairingValue_eq hC₁ hC₂ hC₃ h12 h13 h23 R

namespace TangleSkein

variable (o : Manifold.Orientation I S) (hC₁ : ∀ x ∈ C₁, connectedComponentIn X x = C₁)
  (hC₂ : ∀ x ∈ C₂, connectedComponentIn X x = C₂)
  (hC₃ : ∀ x ∈ C₃, connectedComponentIn X x = C₃) (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃)
  (h23 : Disjoint C₂ C₃) {R : Type*} [CommRing R] {A : Rˣ}

include hC₁ hC₂ hC₃ h12 h13 h23 in
/-- Over a ring where `3 = 0`, at `A = -1`, the pairing value kills every generator of the
submodule of skein relations. -/
theorem linearCombination_edgePairingWeight (hA : (A : R) = -1) (h3 : (3 : R) = 0)
    {ρ : StatedTangle.Class I X L →₀ R} (hρ : ρ ∈ tangleSkeinRelators o X L R A) :
    Finsupp.linearCombination R (StatedTangle.edgePairingWeight hC₁ hC₂ hC₃ h12 h13 h23 R) ρ
      = 0 := by
  have hAi : ((A⁻¹ : Rˣ) : R) = -1 := by
    have hAA : A * A = 1 := by
      ext
      rw [Units.val_mul, hA]
      simp
    rw [inv_eq_of_mul_eq_one_left hAA, hA]
  rcases hρ with ⟨Tp, TA, TB, h, rfl⟩ | ⟨T, T', h, rfl⟩
  · refine (RelatorFunctional.linearCombination_triple _ (Quot.mk _ Tp) (Quot.mk _ TA)
      (Quot.mk _ TB) _ _).trans ?_
    rw [hA, hAi]
    have := h.edgePairingValue_add h12 h13 h23 (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) h3
    change Tp.edgePairingValue C₁ C₂ C₃ R - -1 * TA.edgePairingValue C₁ C₂ C₃ R -
      -1 * TB.edgePairingValue C₁ C₂ C₃ R = 0
    linear_combination this
  · refine (linearCombination_single_add_smul _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
    rw [hA, hAi]
    have := h.edgePairingValue_eq h12 h13 h23 (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) R
    change T'.edgePairingValue C₁ C₂ C₃ R +
      (-1 * -1 + -1 * -1) * T.edgePairingValue C₁ C₂ C₃ R = 0
    linear_combination this + T.edgePairingValue C₁ C₂ C₃ R * h3

/-- The pairing form on the skein module of tangles, over a ring where `3 = 0`, at `A = -1`, for
three pairwise disjoint connected components `C₁`, `C₂`, `C₃` of the end locus: it sends the
class of a tangle to its pairing value. -/
def edgePairingFunctional (hA : (A : R) = -1) (h3 : (3 : R) = 0) :
    TangleSkein o X L R A →ₗ[R] R :=
  RelatorFunctional.lift (tangleSkeinRelators o X L R A)
    (StatedTangle.edgePairingWeight hC₁ hC₂ hC₃ h12 h13 h23 R)
    fun _ hρ => linearCombination_edgePairingWeight o hC₁ hC₂ hC₃ h12 h13 h23 hA h3 hρ

/-- The value of the pairing form on the class of a tangle. -/
theorem edgePairingFunctional_mk (hA : (A : R) = -1) (h3 : (3 : R) = 0)
    (T : StatedTangle I X L) :
    edgePairingFunctional o hC₁ hC₂ hC₃ h12 h13 h23 hA h3 (TangleSkein.mk o X L R A T) =
      T.edgePairingValue C₁ C₂ C₃ R := by
  refine (RelatorFunctional.lift_mk_single _ (Quot.mk _ T) 1).trans ?_
  rw [one_mul]
  rfl

end TangleSkein

end Functional

/-! ### The two stacks of two arcs which leave one component -/

section Stack

variable {C₁ C₂ C₃ : Set S}

/-- A tangle whose end points form four compact connected sets, over `C₁`, over `C₂`, and two
over `C₃` with the first above the second, has these four ends. -/
theorem StatedTangle.hasFourEndsOver_of_union {T : StatedTangle I X L}
    {G₀ G₁ G₂ G₃ : Set (S × ℝ)} (hend : T.endPoints = G₀ ∪ G₁ ∪ G₂ ∪ G₃)
    (h₀ : IsCompact G₀ ∧ IsConnected G₀ ∧ ∀ y ∈ G₀, y.1 ∈ C₁)
    (h₁ : IsCompact G₁ ∧ IsConnected G₁ ∧ ∀ y ∈ G₁, y.1 ∈ C₂)
    (h₂ : IsCompact G₂ ∧ IsConnected G₂ ∧ ∀ y ∈ G₂, y.1 ∈ C₃)
    (h₃ : IsCompact G₃ ∧ IsConnected G₃ ∧ ∀ y ∈ G₃, y.1 ∈ C₃)
    (hlt : ∀ y ∈ G₂, ∀ y' ∈ G₃, y'.2 < y.2) :
    T.HasFourEndsOver C₁ C₂ C₃ ![G₀, G₁, G₂, G₃] := by
  refine ⟨?_, ?_, ?_, hlt⟩
  · rw [hend]
    ext p
    constructor
    · rintro (((h | h) | h) | h)
      exacts [mem_iUnion.2 ⟨0, h⟩, mem_iUnion.2 ⟨1, h⟩, mem_iUnion.2 ⟨2, h⟩, mem_iUnion.2 ⟨3, h⟩]
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      fin_cases k
      exacts [Or.inl (Or.inl (Or.inl hk)), Or.inl (Or.inl (Or.inr hk)), Or.inl (Or.inr hk),
        Or.inr hk]
  · intro k
    fin_cases k
    exacts [⟨h₀.1, h₀.2.1⟩, ⟨h₁.1, h₁.2.1⟩, ⟨h₂.1, h₂.2.1⟩, ⟨h₃.1, h₃.2.1⟩]
  · intro k
    fin_cases k
    exacts [h₀.2.2, h₁.2.2, h₂.2.2, h₃.2.2]

variable [T2Space S]

/-- **The pairing values of the two stacks of two arcs which leave one component.**  Let the
tangle `A` have one component with two ends, from `C₃` to `C₁`, and the tangle `B` one component
with two ends, from `C₃` to `C₂`, the three sets being pairwise disjoint.  Then the pairing
value of `A` stacked above `B` is `1`, and the pairing value of `B` stacked above `A` is `-1`:
the end over `C₁` belongs to `A`, and the end of `A` over `C₃` is the higher one in the first
stack and the lower one in the second. -/
theorem StatedTangle.edgePairingValue_stack {A B : StatedTangle I X L} {n n' : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a b : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam I X c (fun _ : Fin 1 => a))
    (hA : A.1.1 = bandSystemSet c (fun _ : Fin 1 => a))
    (hb : IsTangleParam I X c' (fun _ : Fin 1 => b))
    (hB : B.1.1 = bandSystemSet c' (fun _ : Fin 1 => b))
    (ha0 : (a (0, 0)).1 ∈ C₃) (ha1 : (a (1, 0)).1 ∈ C₁) (hb0 : (b (0, 0)).1 ∈ C₃)
    (hb1 : (b (1, 0)).1 ∈ C₂) (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃)
    (h23 : Disjoint C₂ C₃) (R : Type*) [CommRing R] :
    (A.stack B).edgePairingValue C₁ C₂ C₃ R = 1 ∧
      (B.stack A).edgePairingValue C₁ C₂ C₃ R = -1 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hU : Continuous (Prod.map (id : S → S) Height.up) :=
    continuous_id.prodMap Height.contDiff_up.continuous
  have hD : Continuous (Prod.map (id : S → S) Height.down) :=
    continuous_id.prodMap Height.contDiff_down.continuous
  -- the two ends of each arc
  have hends : ∀ {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : ℝ × ℝ → S × ℝ}
      {A : StatedTangle I X L}, IsTangleParam I X c (fun _ : Fin 1 => a) →
      A.1.1 = bandSystemSet c (fun _ : Fin 1 => a) →
      A.endPoints = endSegment (fun _ : Fin 1 => a) (0, false) ∪
        endSegment (fun _ : Fin 1 => a) (0, true) := by
    intro n c a A ha hA
    ext p
    rw [StatedTangle.mem_endPoints_iff_of_fst ha hA]
    constructor
    · rintro ⟨⟨i, β⟩, hp⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      cases β
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (hp | hp)
      · exact ⟨_, hp⟩
      · exact ⟨_, hp⟩
  have hseg : ∀ {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : ℝ × ℝ → S × ℝ},
      IsTangleParam I X c (fun _ : Fin 1 => a) → ∀ (F : S × ℝ → S × ℝ), Continuous F →
      (∀ y, (F y).1 = y.1) → ∀ (β : Bool) (C : Set S), (a (endParam β, 0)).1 ∈ C →
      IsCompact (F '' endSegment (fun _ : Fin 1 => a) (0, β)) ∧
        IsConnected (F '' endSegment (fun _ : Fin 1 => a) (0, β)) ∧
        ∀ y ∈ F '' endSegment (fun _ : Fin 1 => a) (0, β), y.1 ∈ C := by
    intro n c a ha F hF hF1 β C hC
    refine ⟨(ha.isCompact_endSegment (0, β)).image hF, ?_, ?_⟩
    · have hcon : IsConnected (endSegment (fun _ : Fin 1 => a) (0, β)) :=
        ⟨⟨_, 0, h0, rfl⟩, ha.isPreconnected_endSegment (0, β)⟩
      exact hcon.image F hF.continuousOn
    · rintro _ ⟨y, hy, rfl⟩
      rw [hF1, ha.fst_eq_of_mem_endSegment hy]
      exact hC
  -- an arc joins its two ends inside each layer of a stack
  have hjoin : ∀ {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : ℝ × ℝ → S × ℝ}
      {A : StatedTangle I X L}, IsTangleParam I X c (fun _ : Fin 1 => a) →
      A.1.1 = bandSystemSet c (fun _ : Fin 1 => a) → ∀ (F : S × ℝ → S × ℝ), Continuous F →
      ∀ T : StatedTangle I X L, F '' A.1.1 ⊆ T.1.1 →
      T.EndsJoined (F '' endSegment (fun _ : Fin 1 => a) (0, true))
        (F '' endSegment (fun _ : Fin 1 => a) (0, false)) := by
    intro n c a A ha hA F hF T hT
    have m0 : a (endParam false, 0) ∈ endSegment (fun _ : Fin 1 => a) (0, false) :=
      ⟨0, h0, rfl⟩
    have m1 : a (endParam true, 0) ∈ endSegment (fun _ : Fin 1 => a) (0, true) := ⟨0, h0, rfl⟩
    refine ⟨_, mem_image_of_mem F m1, _, mem_image_of_mem F m0, ?_⟩
    refine Joined.of_isPreconnected
      ((ha.isPreconnected_strip 0 le_rfl le_rfl).image F hF.continuousOn) ?_
      (mem_image_of_mem F ⟨_, endParam_mem_bandRect true h0, rfl⟩)
      (mem_image_of_mem F ⟨_, endParam_mem_bandRect false h0, rfl⟩)
    refine (image_mono ?_).trans hT
    rw [hA]
    exact strip_subset_bandSystemSet c _ 0 le_rfl le_rfl
  have hUD : ∀ y ∈ Prod.map (id : S → S) Height.up '' (univ : Set (S × ℝ)),
      ∀ y' ∈ Prod.map (id : S → S) Height.down '' (univ : Set (S × ℝ)), y'.2 < y.2 := by
    rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩
    exact (Height.down_neg y'.2).trans (Height.up_pos y.2)
  have hsubU : ∀ G : Set (S × ℝ), Prod.map (id : S → S) Height.up '' G ⊆
      Prod.map (id : S → S) Height.up '' univ := fun G => image_mono (subset_univ G)
  have hsubD : ∀ G : Set (S × ℝ), Prod.map (id : S → S) Height.down '' G ⊆
      Prod.map (id : S → S) Height.down '' univ := fun G => image_mono (subset_univ G)
  constructor
  · have hF : (A.stack B).HasFourEndsOver C₁ C₂ C₃
        ![Prod.map id Height.up '' endSegment (fun _ : Fin 1 => a) (0, true),
          Prod.map id Height.down '' endSegment (fun _ : Fin 1 => b) (0, true),
          Prod.map id Height.up '' endSegment (fun _ : Fin 1 => a) (0, false),
          Prod.map id Height.down '' endSegment (fun _ : Fin 1 => b) (0, false)] := by
      refine StatedTangle.hasFourEndsOver_of_union ?_ (hseg ha _ hU (fun _ => rfl) true C₁ ha1)
        (hseg hb _ hD (fun _ => rfl) true C₂ hb1) (hseg ha _ hU (fun _ => rfl) false C₃ ha0)
        (hseg hb _ hD (fun _ => rfl) false C₃ hb0)
        (fun y hy y' hy' => hUD y (hsubU _ hy) y' (hsubD _ hy'))
      rw [StatedTangle.endPoints_stack, hends ha hA, hends hb hB, image_union, image_union]
      ext p
      simp only [mem_union]
      tauto
    have hj := hjoin ha hA _ hU (A.stack B) subset_union_left
    rw [hF.edgePairingValue_eq h12 h13 h23 R (k := 2) (by decide) hj]
    simp [pairingSign]
  · have hF : (B.stack A).HasFourEndsOver C₁ C₂ C₃
        ![Prod.map id Height.down '' endSegment (fun _ : Fin 1 => a) (0, true),
          Prod.map id Height.up '' endSegment (fun _ : Fin 1 => b) (0, true),
          Prod.map id Height.up '' endSegment (fun _ : Fin 1 => b) (0, false),
          Prod.map id Height.down '' endSegment (fun _ : Fin 1 => a) (0, false)] := by
      refine StatedTangle.hasFourEndsOver_of_union ?_ (hseg ha _ hD (fun _ => rfl) true C₁ ha1)
        (hseg hb _ hU (fun _ => rfl) true C₂ hb1) (hseg hb _ hU (fun _ => rfl) false C₃ hb0)
        (hseg ha _ hD (fun _ => rfl) false C₃ ha0)
        (fun y hy y' hy' => hUD y (hsubU _ hy) y' (hsubD _ hy'))
      rw [StatedTangle.endPoints_stack, hends ha hA, hends hb hB, image_union, image_union]
      ext p
      simp only [mem_union]
      tauto
    have hj := hjoin ha hA _ hD (B.stack A) subset_union_right
    rw [hF.edgePairingValue_eq h12 h13 h23 R (k := 3) (by decide) hj]
    simp [pairingSign]

/-- **The two stacks of two arcs which leave one component have different classes** in the skein
module of tangles, over a nontrivial ring where `3 = 0`, at `A = -1`.  Here the tangle `K` has
one component with two ends, from `C₃` to `C₁`, and the tangle `K'` one component with two ends,
from `C₃` to `C₂`, for three pairwise disjoint connected components of the end locus. -/
theorem TangleSkein.mk_stack_ne_mk_stack_of_arcs [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) {K K' : StatedTangle I X L} {n n' : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a b : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam I X c (fun _ : Fin 1 => a))
    (hK : K.1.1 = bandSystemSet c (fun _ : Fin 1 => a))
    (hb : IsTangleParam I X c' (fun _ : Fin 1 => b))
    (hK' : K'.1.1 = bandSystemSet c' (fun _ : Fin 1 => b))
    (ha0 : (a (0, 0)).1 ∈ C₃) (ha1 : (a (1, 0)).1 ∈ C₁) (hb0 : (b (0, 0)).1 ∈ C₃)
    (hb1 : (b (1, 0)).1 ∈ C₂) (hC₁ : ∀ x ∈ C₁, connectedComponentIn X x = C₁)
    (hC₂ : ∀ x ∈ C₂, connectedComponentIn X x = C₂)
    (hC₃ : ∀ x ∈ C₃, connectedComponentIn X x = C₃) (h12 : Disjoint C₁ C₂)
    (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃) {R : Type*} [CommRing R] [Nontrivial R]
    {A : Rˣ} (hA : (A : R) = -1) (h3 : (3 : R) = 0) :
    TangleSkein.mk o X L R A (K.stack K') ≠ TangleSkein.mk o X L R A (K'.stack K) := by
  intro h
  have h' := congrArg (TangleSkein.edgePairingFunctional o hC₁ hC₂ hC₃ h12 h13 h23 hA h3) h
  obtain ⟨v1, v2⟩ :=
    StatedTangle.edgePairingValue_stack ha hK hb hK' ha0 ha1 hb0 hb1 h12 h13 h23 R
  rw [TangleSkein.edgePairingFunctional_mk, TangleSkein.edgePairingFunctional_mk, v1, v2] at h'
  have : (1 : R) = 0 := by linear_combination h3 - h'
  exact one_ne_zero this

end Stack

end Skein
