/-
The states of the pieces of a cut closed curve, for the slide across a vertex.
-/
import Canon.Lemmas.Surface.NormalCurve.PartnerBijection
import Canon.Lemmas.Surface.NormalCurve.PartnerCurve
import Canon.Lemmas.Surface.NormalCurve.Track
import Canon.Lemmas.Surface.VertexSlide.Itinerary

/-!
# The states of a cut closed curve

A cut closed curve, a part of a subset `C` of a triangulated surface, enters the face of its
piece `j` through a side, at a point which has a rank among the points of `C` on that side:
this is the *state* of the piece `j` (`Surface.IdealTriangulation.cutState`).  This file
collects what the tracking of a slide across a vertex uses about states.

## Main statements

* `Surface.IsItineraryStep.unique`: the state after a step is determined by the state before.
* `Surface.IdealTriangulation.IsCutStructure.isItineraryStep_cutState`: consecutive pieces of a
  cut curve whose pieces are paired as forced are an itinerary step.
* `Surface.IdealTriangulation.IsCutStructure.stateRev_cutState_succ`: the state of a piece,
  seen from the other side of its edge, is the end of the piece before.
* `Surface.IdealTriangulation.IsCutStructure.apply_eq_of_cutState_eq`: pieces of two cut curves
  with the same state start at the same point.
* `Surface.IdealTriangulation.IsCutCurveOf`: a cut closed curve of a subset, with pieces paired
  as forced.
* `Surface.IdealTriangulation.IsNormalSystem.exists_isCutCurveOf`: every state is the state of
  the first piece of a curve of a cut normal system, run forwards or backwards.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

open IdealRealization

variable {F E : Type*}

/-- The state after an itinerary step is determined by the state before it. -/
theorem IsItineraryStep.unique {side : F → Fin 3 → E} (hs : SideLeTwo side)
    {N : F → Fin 3 → ℕ} {P Q Q' : F × Fin 3 × ℕ} (h : IsItineraryStep side N P Q)
    (h' : IsItineraryStep side N P Q') : Q = Q' := by
  obtain ⟨b, r, hF, hne, hside, hr⟩ := h
  obtain ⟨b', r', hF', hne', hside', hr'⟩ := h'
  obtain ⟨rfl, rfl⟩ := IsForcedPair.unique hF hF'
  have hfk : (Q.1, Q.2.1) = (Q'.1, Q'.2.1) := by
    rcases hs (Q.1, Q.2.1) (P.1, b) (Q'.1, Q'.2.1) hside hside'.symm with h1 | h1 | h1
    · exact absurd h1 hne
    · exact absurd h1.symm hne'
    · exact h1
  obtain ⟨h1, h2⟩ := Prod.mk.inj hfk
  refine Prod.ext h1 (Prod.ext h2 ?_)
  omega

/-- When no side is a boundary side and the numbers `N` agree on the two sides of every edge,
a state seen twice from the other side of its edge is the state itself. -/
theorem stateRev_stateRev {side : F → Fin 3 → E} (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) {N : F → Fin 3 → ℕ}
    (hN : ∀ f k, N (partner side f k).1 (partner side f k).2 = N f k) {P : F × Fin 3 × ℕ}
    (hP : P.2.2 < N P.1 P.2.1) : stateRev side N (stateRev side N P) = P := by
  obtain ⟨f, k, r⟩ := P
  simp only [stateRev] at hP ⊢
  rw [partner_partner hs hb, hN]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  omega

/-- When the numbers `N` agree on the two sides of every edge, a state whose rank is smaller
than the number of points on its side has this property also when seen from the other side
of its edge. -/
theorem stateRev_lt {side : F → Fin 3 → E} {N : F → Fin 3 → ℕ}
    (hN : ∀ f k, N (partner side f k).1 (partner side f k).2 = N f k) {P : F × Fin 3 × ℕ}
    (hP : P.2.2 < N P.1 P.2.1) :
    (stateRev side N P).2.2 < N (stateRev side N P).1 (stateRev side N P).2.1 := by
  simp only [stateRev]
  rw [hN]
  omega

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {lam : IdealTriangulation S F E} {C : Set S}
  {γ γ' : ℝ → S} {m m' : ℕ} {t t' : ℤ → ℝ} {f f' : ℤ → F} {a b a' b' : ℤ → Fin 3}
  {y y' : ℤ → ℝ → Fin 3 → ℝ}

/-- The *state* of the piece `j` of a cut closed curve with respect to the subset `C`: the face
of the piece, the side through which it enters the face, and the rank of its starting point
among the points of `C` on that side. -/
noncomputable def cutState (lam : IdealTriangulation S F E) (C : Set S) (t : ℤ → ℝ) (f : ℤ → F)
    (a : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ) (j : ℤ) : F × Fin 3 × ℕ :=
  (f j, a j, lam.sideRank C (f j) (a j) (y j (t j) (a j + 1)))

/-- The states of a cut closed curve are periodic. -/
theorem IsCutStructure.cutState_add_mul (h : lam.IsCutStructure γ m t f a b y) (j K : ℤ) :
    lam.cutState C t f a y (j + K * m) = lam.cutState C t f a y j := by
  have hy : y (j + K * m) (t (j + K * m)) = y j (t j) := by
    rw [h.t_add_mul, h.y_add_mul]
  simp only [cutState, h.f_add_mul, h.a_add_mul, hy]

/-- The rank of a state of a cut closed curve in `C` is smaller than the number of points of
`C` on its side. -/
theorem IsCutStructure.cutState_lt (h : lam.IsCutStructure γ m t f a b y) (hC : range γ ⊆ C)
    (hfin : ∀ g k, (lam.sideParams C g k).Finite) (j : ℤ) :
    (lam.cutState C t f a y j).2.2 < (lam.sideParams C (f j) (a j)).ncard :=
  sideRank_lt (hfin _ _) ⟨γ (t j), hC (mem_range_self _), h.isSidePoint_start j⟩

/-- Consecutive pieces of a cut closed curve whose pieces are paired as the numbers of points of
`C` force it are an itinerary step of these numbers. -/
theorem IsCutStructure.isItineraryStep_cutState (h : lam.IsCutStructure γ m t f a b y)
    (hC : range γ ⊆ C) (hfin : ∀ g k, (lam.sideParams C g k).Finite)
    (hF : ∀ j, IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
      (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b j)
      (lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1)))) (j : ℤ) :
    IsItineraryStep lam.side (fun g k => (lam.sideParams C g k).ncard)
      (lam.cutState C t f a y j) (lam.cutState C t f a y (j + 1)) :=
  ⟨b j, lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1)), hF j,
    fun e => h.side_ne j e.symm, (h.side_eq j).symm, h.sideRank_start_succ hC hfin j⟩

/-- The state of the piece `j + 1` of a cut closed curve, seen from the other side of its edge,
is the end of the piece `j`: its face, the side through which it leaves, and the rank of its
end point. -/
theorem IsCutStructure.stateRev_cutState_succ (h : lam.IsCutStructure γ m t f a b y)
    (hC : range γ ⊆ C) (hfin : ∀ g k, (lam.sideParams C g k).Finite) (j : ℤ) :
    stateRev lam.side (fun g k => (lam.sideParams C g k).ncard)
        (lam.cutState C t f a y (j + 1)) =
      (f j, b j, lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))) := by
  have hp : (f j, b j) = partner lam.side (f (j + 1)) (a (j + 1)) :=
    eq_partner lam.sideLeTwo (h.side_ne j) (h.side_eq j)
  have hr := h.sideRank_start_succ hC hfin j
  have hN : (lam.sideParams C (f (j + 1)) (a (j + 1))).ncard =
      (lam.sideParams C (f j) (b j)).ncard := by
    rw [ncard_sideParams, ncard_sideParams, h.side_eq j]
  have hrank : (lam.sideParams C (f (j + 1)) (a (j + 1))).ncard - 1 -
      lam.sideRank C (f (j + 1)) (a (j + 1)) (y (j + 1) (t (j + 1)) (a (j + 1) + 1)) =
      lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1)) := by
    omega
  simp only [stateRev, cutState, ← hp, hrank]

/-- Two pieces of cut closed curves in `C` with the same state start at the same point. -/
theorem IsCutStructure.apply_eq_of_cutState_eq (h : lam.IsCutStructure γ m t f a b y)
    (h' : lam.IsCutStructure γ' m' t' f' a' b' y') (hC : range γ ⊆ C) (hC' : range γ' ⊆ C)
    (hfin : ∀ g k, (lam.sideParams C g k).Finite) {j j' : ℤ}
    (hst : lam.cutState C t f a y j = lam.cutState C t' f' a' y' j') :
    γ (t j) = γ' (t' j') := by
  have h1 := h.isSidePoint_start j
  have h2 := h'.isSidePoint_start j'
  have hf : f j = f' j' := congrArg Prod.fst hst
  have ha : a j = a' j' := congrArg (fun P : F × Fin 3 × ℕ => P.2.1) hst
  have hr : lam.sideRank C (f j) (a j) (y j (t j) (a j + 1)) =
      lam.sideRank C (f' j') (a' j') (y' j' (t' j') (a' j' + 1)) :=
    congrArg (fun P : F × Fin 3 × ℕ => P.2.2) hst
  rw [← hf, ← ha] at h2 hr
  have hτ := sideRank_injOn (hfin _ _) ⟨_, hC (mem_range_self _), h1⟩
    ⟨_, hC' (mem_range_self _), h2⟩ hr
  rw [← hτ] at h2
  exact h1.eq h2

/-- A piece of a cut closed curve in `C` which ends on the side and at the rank of the state of
a piece of another one ends where that piece starts. -/
theorem IsCutStructure.apply_eq_of_stop_eq_cutState (h : lam.IsCutStructure γ m t f a b y)
    (h' : lam.IsCutStructure γ' m' t' f' a' b' y') (hC : range γ ⊆ C) (hC' : range γ' ⊆ C)
    (hfin : ∀ g k, (lam.sideParams C g k).Finite) {j j' : ℤ}
    (hst : (f j, b j, lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))) =
      lam.cutState C t' f' a' y' j') :
    γ (t (j + 1)) = γ' (t' j') := by
  have h1 := h.isSidePoint_stop j
  have h2 := h'.isSidePoint_start j'
  have hf : f j = f' j' := congrArg Prod.fst hst
  have ha : b j = a' j' := congrArg (fun P : F × Fin 3 × ℕ => P.2.1) hst
  have hr : lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1)) =
      lam.sideRank C (f' j') (a' j') (y' j' (t' j') (a' j' + 1)) :=
    congrArg (fun P : F × Fin 3 × ℕ => P.2.2) hst
  rw [← hf, ← ha] at h2 hr
  have hτ := sideRank_injOn (hfin _ _) ⟨_, hC (mem_range_self _), h1⟩
    ⟨_, hC' (mem_range_self _), h2⟩ hr
  rw [← hτ] at h2
  exact h1.eq h2

/-- Two pieces of one cut closed curve, injective up to its period, with the same state have
indices which differ by a multiple of the number of pieces. -/
theorem IsCutStructure.exists_eq_add_mul_of_cutState_eq (h : lam.IsCutStructure γ m t f a b y)
    (hC : range γ ⊆ C) (hfin : ∀ g k, (lam.sideParams C g k).Finite)
    (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K) {j j' : ℤ}
    (hst : lam.cutState C t f a y j = lam.cutState C t f a y j') : ∃ K : ℤ, j' = j + K * m :=
  h.exists_eq_add_mul hinj (h.apply_eq_of_cutState_eq h hC hC hfin hst)

/-- The numbers of points of a subset on the two sides of an edge agree. -/
theorem ncard_sideParams_partner (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) (C : Set S)
    (g : F) (k : Fin 3) :
    (lam.sideParams C (partner lam.side g k).1 (partner lam.side g k).2).ncard =
      (lam.sideParams C g k).ncard := by
  rw [ncard_sideParams, ncard_sideParams, (partner_spec (hb g k)).2]

/-- The state `P` is a *state in* the part `A` of the subset `C`: some point of `A` lies on
the side `P.2.1` of the face `P.1`, and its rank among the points of `C` on that side is
`P.2.2`. -/
def IsStateIn (lam : IdealTriangulation S F E) (C A : Set S) (P : F × Fin 3 × ℕ) : Prop :=
  ∃ p ∈ A, ∃ τ, lam.IsSidePoint P.1 P.2.1 τ p ∧ lam.sideRank C P.1 P.2.1 τ = P.2.2

/-- The states of a cut closed curve are states in its range. -/
theorem IsCutStructure.isStateIn_cutState (h : lam.IsCutStructure γ m t f a b y) (C : Set S)
    (j : ℤ) : lam.IsStateIn C (range γ) (lam.cutState C t f a y j) :=
  ⟨γ (t j), mem_range_self _, y j (t j) (a j + 1), h.isSidePoint_start j, rfl⟩

namespace IsStateIn

variable {A A' : Set S} {P : F × Fin 3 × ℕ}

/-- The rank of a state in a part of `C` is smaller than the number of points of `C` on its
side. -/
theorem lt (hA : A ⊆ C) (hfin : ∀ g k, (lam.sideParams C g k).Finite)
    (h : lam.IsStateIn C A P) : P.2.2 < (lam.sideParams C P.1 P.2.1).ncard := by
  obtain ⟨p, hp, τ, hsp, hr⟩ := h
  rw [← hr]
  exact sideRank_lt (hfin _ _) ⟨p, hA hp, hsp⟩

/-- A state in a part of `C`, seen from the other side of its edge, is a state in the same
part. -/
theorem stateRev (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) (hA : A ⊆ C)
    (hfin : ∀ g k, (lam.sideParams C g k).Finite) (h : lam.IsStateIn C A P) :
    lam.IsStateIn C A (stateRev lam.side (fun g k => (lam.sideParams C g k).ncard) P) := by
  obtain ⟨p, hp, τ, hsp, hr⟩ := h
  obtain ⟨hne, hside⟩ := partner_spec (hb P.1 P.2.1)
  have hmem : τ ∈ lam.sideParams C P.1 P.2.1 := ⟨p, hA hp, hsp⟩
  have hrank := sideRank_opposite (C := C) (f' := (partner lam.side P.1 P.2.1).1)
    (l := (partner lam.side P.1 P.2.1).2) (Ne.symm hne) hside.symm (hfin _ _) hmem
  refine ⟨p, hp, 1 - τ, hsp.opposite (f' := (partner lam.side P.1 P.2.1).1)
    (l := (partner lam.side P.1 P.2.1).2) (Ne.symm hne) hside.symm, ?_⟩
  simp only [Surface.stateRev]
  omega

/-- Two parts of `C` with a common state have a common point. -/
theorem inter_nonempty (hA : A ⊆ C) (hA' : A' ⊆ C)
    (hfin : ∀ g k, (lam.sideParams C g k).Finite) (h : lam.IsStateIn C A P)
    (h' : lam.IsStateIn C A' P) : (A ∩ A').Nonempty := by
  obtain ⟨p, hp, τ, hsp, hr⟩ := h
  obtain ⟨p', hp', τ', hsp', hr'⟩ := h'
  have hτ : τ = τ' :=
    sideRank_injOn (hfin _ _) ⟨p, hA hp, hsp⟩ ⟨p', hA' hp', hsp'⟩ (hr.trans hr'.symm)
  subst hτ
  have hpp : p = p' := hsp.eq hsp'
  subst hpp
  exact ⟨p, hp, hp'⟩

end IsStateIn

/-- A state in the range of a cut closed curve is the state of one of its pieces, or that
state seen from the other side of its edge. -/
theorem IsCutStructure.exists_cutState_of_isStateIn (h : lam.IsCutStructure γ m t f a b y)
    (hC : range γ ⊆ C) (hfin : ∀ g k, (lam.sideParams C g k).Finite) {P : F × Fin 3 × ℕ}
    (hP : lam.IsStateIn C (range γ) P) :
    ∃ j, P = lam.cutState C t f a y j ∨
      P = stateRev lam.side (fun g k => (lam.sideParams C g k).ncard)
        (lam.cutState C t f a y j) := by
  obtain ⟨g, k, r⟩ := P
  obtain ⟨p, ⟨s, rfl⟩, τ, hsp, hr⟩ := hP
  simp only at hsp hr
  obtain ⟨j, rfl⟩ := (h.mem_edgeSet_iff s).1
    ⟨_, mem_edgeSet_iff_isSidePoint.2 ⟨_, _, _, rfl, hsp⟩⟩
  have h1 := h.isSidePoint_start j
  refine ⟨j, ?_⟩
  by_cases hfa : (g, k) = (f j, a j)
  · left
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfa
    have hτ := hsp.param_eq h1
    subst hτ
    simp only [cutState, hr]
  · right
    have hside := hsp.side_eq_side h1
    have hpart : (g, k) = partner lam.side (f j) (a j) := eq_partner lam.sideLeTwo hfa hside
    have hτ : τ = 1 - y j (t j) (a j + 1) :=
      hsp.param_eq (h1.opposite (fun e => hfa e.symm) hside.symm)
    have hmem : y j (t j) (a j + 1) ∈ lam.sideParams C (f j) (a j) :=
      ⟨_, hC (mem_range_self _), h1⟩
    have hrk := sideRank_opposite (C := C) (fun e => hfa e.symm) hside.symm (hfin _ _) hmem
    rw [← hτ, hr] at hrk
    have hrank : (lam.sideParams C (f j) (a j)).ncard - 1 -
        lam.sideRank C (f j) (a j) (y j (t j) (a j + 1)) = r := by
      omega
    simp only [Surface.stateRev, cutState, ← hpart, hrank]

/-- The closed curve `γ` is a *cut curve of* the subset `C`: it has the cut structure, lies in
`C`, which has finitely many points on every side of every face, takes the same value at two
parameters only if they differ by an integer, and its pieces are paired as the numbers of points
of `C` on the sides force it.  These are the curves of a cut normal curve system, run forwards
or backwards from any of their cut points. -/
structure IsCutCurveOf (lam : IdealTriangulation S F E) (C : Set S) (γ : ℝ → S) (m : ℕ)
    (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ) : Prop where
  cut : lam.IsCutStructure γ m t f a b y
  subset : range γ ⊆ C
  finite : ∀ g k, (lam.sideParams C g k).Finite
  inj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K
  forced : ∀ j, IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
    (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b j)
    (lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1)))

namespace IsCutCurveOf

/-- Consecutive pieces of a cut curve of `C` are an itinerary step of the numbers of points of
`C` on the sides. -/
theorem step (h : lam.IsCutCurveOf C γ m t f a b y) (j : ℤ) :
    IsItineraryStep lam.side (fun g k => (lam.sideParams C g k).ncard)
      (lam.cutState C t f a y j) (lam.cutState C t f a y (j + 1)) :=
  h.cut.isItineraryStep_cutState h.subset h.finite h.forced j

/-- The rank of a state of a cut curve of `C` is smaller than the number of points of `C` on
its side. -/
theorem cutState_lt (h : lam.IsCutCurveOf C γ m t f a b y) (j : ℤ) :
    (lam.cutState C t f a y j).2.2 <
      (lam.sideParams C (lam.cutState C t f a y j).1 (lam.cutState C t f a y j).2.1).ncard :=
  h.cut.cutState_lt h.subset h.finite j

/-- The state of a piece of a cut curve of `C`, seen from the other side of its edge, is not
the state of a piece of the curve. -/
theorem stateRev_cutState_ne (hb : ∀ f k, ¬ IsBoundarySide lam.side f k)
    (h : lam.IsCutCurveOf C γ m t f a b y) (j j' : ℤ) :
    stateRev lam.side (fun g k => (lam.sideParams C g k).ncard) (lam.cutState C t f a y j') ≠
      lam.cutState C t f a y j := by
  intro heq
  have e : j' - 1 + 1 = j' := by ring
  have h1 := h.cut.stateRev_cutState_succ h.subset h.finite (j' - 1)
  have h1' : stateRev lam.side (fun g k => (lam.sideParams C g k).ncard)
      (lam.cutState C t f a y (j' - 1 + 1)) = lam.cutState C t f a y j := by
    rw [e]
    exact heq
  have h2 := h.cut.apply_eq_of_stop_eq_cutState h.cut h.subset h.subset h.finite
    (j := j' - 1) (j' := j) (h1.symm.trans h1')
  rw [e] at h2
  obtain ⟨K, hK⟩ := h.cut.exists_eq_add_mul h.inj h2
  have h3 : lam.cutState C t f a y j = lam.cutState C t f a y j' := by
    rw [hK, h.cut.cutState_add_mul]
  rw [h3] at heq
  have e1 : (partner lam.side (f j') (a j')).1 = f j' := congrArg Prod.fst heq
  have e2 : (partner lam.side (f j') (a j')).2 = a j' :=
    congrArg (fun P : F × Fin 3 × ℕ => P.2.1) heq
  exact (partner_spec (hb _ _)).1 (Prod.ext e1 e2)

/-- The states of the pieces of a cut curve of `C` are states in its range. -/
theorem isStateIn_cutState (h : lam.IsCutCurveOf C γ m t f a b y) (j : ℤ) :
    lam.IsStateIn C (range γ) (lam.cutState C t f a y j) :=
  h.cut.isStateIn_cutState C j

end IsCutCurveOf

variable [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ} {δ : Fin n → ℝ → S} {M : Fin n → ℕ}
  {T : Fin n → ℤ → ℝ} {G : Fin n → ℤ → F} {A B : Fin n → ℤ → Fin 3}
  {Y : Fin n → ℤ → ℝ → Fin 3 → ℝ}

/-- **Every state is the state of a first piece.**  For a cut normal curve system and a state
whose rank is smaller than the number of points of the system on its side, one of the curves,
run forwards or backwards, is a cut curve of the system whose piece `0` has this state. -/
theorem IsNormalSystem.exists_isCutCurveOf (hn : lam.IsNormalSystem δ)
    (hcs : ∀ i, lam.IsCutStructure (δ i) (M i) (T i) (G i) (A i) (B i) (Y i))
    {P : F × Fin 3 × ℕ} (hP : P.2.2 < (lam.sideParams (⋃ i, range (δ i)) P.1 P.2.1).ncard) :
    ∃ (i : Fin n) (ε : ℝ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      lam.IsCutCurveOf (⋃ i, range (δ i)) (fun s => δ i (ε * s)) (M i) t f a b y ∧
      lam.cutState (⋃ i, range (δ i)) t f a y 0 = P := by
  obtain ⟨g, k, r⟩ := P
  obtain ⟨τ, hτ, hrank⟩ := exists_sideRank_eq (IsNormalSystem.finite_sideParams hcs g k) hP
  have key : ∀ (i : Fin n) (ε : ℝ), (ε = 1 ∨ ε = -1) →
      (range fun s => δ i (ε * s)) ⊆ ⋃ i, range (δ i) := fun i ε hε => by
    rw [range_mul_eq hε]
    exact subset_iUnion (fun i => range (δ i)) i
  obtain ⟨i, j, ⟨hf, ha, hy⟩ | ⟨hf, hb, hy⟩⟩ :=
    IsNormalSystem.exists_piece_of_mem_sideParams hcs hτ
  · obtain ⟨t, f, a, b, y, hcut, hF, h0f, h0a, h0y⟩ := hn.exists_isCutStructure_of_start hcs i j
    refine ⟨i, 1, t, f, a, b, y, Or.inl rfl, ⟨hcut, key i 1 (Or.inl rfl),
      IsNormalSystem.finite_sideParams hcs,
      fun s s' hss => hn.toIsCurveSystem.eq_add_int_of_mul i (Or.inl rfl) s s' hss, hF⟩, ?_⟩
    have e1 : f 0 = g := h0f.trans hf
    have e2 : a 0 = k := h0a.trans ha
    simp only [cutState, e1, e2, h0y, hy, hrank]
  · obtain ⟨t, f, a, b, y, hcut, hF, h0f, h0a, h0y⟩ := hn.exists_isCutStructure_of_stop hcs i j
    refine ⟨i, -1, t, f, a, b, y, Or.inr rfl, ⟨hcut, key i (-1) (Or.inr rfl),
      IsNormalSystem.finite_sideParams hcs,
      fun s s' hss => hn.toIsCurveSystem.eq_add_int_of_mul i (Or.inr rfl) s s' hss, hF⟩, ?_⟩
    have e1 : f 0 = g := h0f.trans hf
    have e2 : a 0 = k := h0a.trans hb
    simp only [cutState, e1, e2, h0y, hy, hrank]

/-- Every curve of a cut normal curve system is a cut curve of the system. -/
theorem IsNormalSystem.isCutCurveOf (hn : lam.IsNormalSystem δ)
    (hcs : ∀ i, lam.IsCutStructure (δ i) (M i) (T i) (G i) (A i) (B i) (Y i)) (i : Fin n) :
    lam.IsCutCurveOf (⋃ i, range (δ i)) (δ i) (M i) (T i) (G i) (A i) (B i) (Y i) :=
  ⟨hcs i, subset_iUnion (fun i => range (δ i)) i, IsNormalSystem.finite_sideParams hcs,
    fun s s' hss => (hn.eq_imp i i s s' hss).2, fun j => (hn.isForcedPair hcs i j).1⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Every state whose rank is smaller than the number of points of a cut normal curve system on
its side is a state in one of the curves. -/
theorem IsNormalSystem.exists_isStateIn
    (hcs : ∀ i, lam.IsCutStructure (δ i) (M i) (T i) (G i) (A i) (B i) (Y i))
    {P : F × Fin 3 × ℕ} (hP : P.2.2 < (lam.sideParams (⋃ i, range (δ i)) P.1 P.2.1).ncard) :
    ∃ i, lam.IsStateIn (⋃ i, range (δ i)) (range (δ i)) P := by
  obtain ⟨τ, ⟨p, hp, hsp⟩, hrank⟩ :=
    exists_sideRank_eq (IsNormalSystem.finite_sideParams hcs P.1 P.2.1) hP
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  exact ⟨i, p, hi, τ, hsp, hrank⟩

/-- A state is a state in at most one curve of a cut normal curve system. -/
theorem IsNormalSystem.eq_of_isStateIn (hn : lam.IsNormalSystem δ)
    (hcs : ∀ i, lam.IsCutStructure (δ i) (M i) (T i) (G i) (A i) (B i) (Y i))
    {P : F × Fin 3 × ℕ} {i i' : Fin n}
    (h : lam.IsStateIn (⋃ i, range (δ i)) (range (δ i)) P)
    (h' : lam.IsStateIn (⋃ i, range (δ i)) (range (δ i')) P) : i = i' := by
  obtain ⟨p, ⟨s, rfl⟩, ⟨s', hs'⟩⟩ := h.inter_nonempty (subset_iUnion (fun i => range (δ i)) i)
    (subset_iUnion (fun i => range (δ i)) i') (IsNormalSystem.finite_sideParams hcs) h'
  exact (hn.eq_imp i' i s' s hs').1.symm

end IdealTriangulation

end Surface
