/-
A monogon makes loops grow more slowly once its puncture is filled in.
-/
import Canon.Lemmas.Surface.FatGraph.BoundaryCycle
import Canon.Lemmas.Surface.FatGraph.Efficient.MonogonTrack
import Canon.Lemmas.Surface.FatGraph.ImageHomotopy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Monogons save length

In a space into which the surface is mapped so that the boundary cycle of a monogon becomes
null-homotopic, the iterates of some edge can be shortened, hence by irreducibility those of
every edge, so loops grow more slowly than the growth of the fat map.

* `Surface.FatGraph.CanShorten`: paths with shorter paths of homotopic image.
* `Surface.FatGraph.FatMap.GluingData.isShortened_of_track`: tracks which can be shortened.
* `Surface.FatGraph.FatMap.GluingData.exists_loopGrowthLE_lt_of_isMonogon`: the strict bound.
-/

noncomputable section

open scoped Classical unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath map)

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-! ### Boundary cycles of the blown up graph -/

/-- The darts of so many steps along a boundary cycle. -/
def cycleSteps (G : FatGraph) (d : G.Dart) (n : ℕ) : List G.Dart :=
  (List.range n).map (G.next^[·] d)

theorem cycleSteps_add (d : G.Dart) (i j : ℕ) :
    G.cycleSteps d (i + j) = G.cycleSteps d i ++ G.cycleSteps (G.next^[i] d) j := by
  simp only [cycleSteps, List.range_add, List.map_append, List.map_map]
  congr 2
  funext k
  simp [← Function.iterate_add_apply, add_comm]

theorem isWalk_cycleSteps (d : G.Dart) (n : ℕ) :
    G.IsWalk d (G.cycleSteps d n) (G.next^[n] d) :=
  isWalk_iterate_next d n

variable {X : Type*} [TopologicalSpace X]

/-- If the boundary cycle of a dart has null-homotopic image, so has every closed path along
it. -/
theorem imageHomotopic_cycleSteps_nil {m : C(G.Space, X)} {d : G.Dart}
    (h : ImageHomotopic m d d (G.cycleWord d) []) {i p : ℕ}
    (hp : G.next^[p] (G.next^[i] d) = G.next^[i] d) :
    ImageHomotopic m (G.next^[i] d) (G.next^[i] d) (G.cycleSteps (G.next^[i] d) p) [] := by
  set x := G.next^[i] d
  have hd : G.next^[p] d = d := (G.next_injective.iterate i) (by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    exact hp)
  obtain ⟨q, hq⟩ : G.cyclePeriod d ∣ p := Function.IsPeriodicPt.minimalPeriod_dvd hd
  have hpow : ∀ q, G.next^[G.cyclePeriod d * q] d = d ∧
      ImageHomotopic m d d (G.cycleSteps d (G.cyclePeriod d * q)) [] := by
    intro q
    induction q with
    | zero => exact ⟨rfl, (isWalk_refl d).imageHomotopic⟩
    | succ q ih =>
      have hP : G.next^[G.cyclePeriod d] d = d := Function.isPeriodicPt_minimalPeriod G.next d
      refine ⟨by rw [Nat.mul_succ, Function.iterate_add_apply, hP, ih.1], ?_⟩
      rw [Nat.mul_succ, cycleSteps_add, ih.1]
      exact ih.2.append h
  rw [hq] at hd ⊢
  -- one turn from `x` on is conjugate to one from `d` on
  have hL := isWalk_cycleSteps d i
  have hx := isWalk_cycleSteps x (G.cyclePeriod d * q)
  rw [← hq, hp, hq] at hx
  have e : G.cycleSteps d i ++ G.cycleSteps x (G.cyclePeriod d * q) =
      G.cycleSteps d (G.cyclePeriod d * q) ++ G.cycleSteps d i := by
    rw [← cycleSteps_add, add_comm, cycleSteps_add, hd]
  have h1 : ImageHomotopic m x x
      (G.revWalk (G.cycleSteps d i) ++ (G.cycleSteps d i ++ G.cycleSteps x (G.cyclePeriod d * q)))
      (G.revWalk (G.cycleSteps d i) ++ ([] ++ G.cycleSteps d i)) := by
    rw [e]
    exact hL.revWalk.imageHomotopic.append ((hpow q).2.append hL.imageHomotopic)
  refine ((hx.imageHomotopic_of_pathEquiv h1.left ?_).trans h1).trans
    (h1.right.imageHomotopic_of_pathEquiv (isWalk_refl x) ?_)
  · rw [← List.append_assoc]
    exact ((pathEquiv_revWalk_self _).append (PathEquiv.refl _)).symm
  · rw [List.nil_append]
    exact pathEquiv_revWalk_self _

theorem blowUp_next_inl (G : FatGraph) (b : G.Dart) :
    ∃ n, G.blowUp.cycleSteps (.inl b) n = .inl b :: G.circleArc 1 (G.τ b) ∧
      G.blowUp.next^[n] (.inl b) = .inl (G.next b) := by
  by_cases hb : G.τ b ∈ G.marked
  · have h1 : G.blowUp.next (.inl b) = .inr (⟨G.τ b, hb⟩, true) := G.blowUp_σ_inl hb
    refine ⟨2, ?_, ?_⟩
    · simp only [cycleSteps, circleArc, dif_pos hb]
      rw [← h1]
      rfl
    · exact (congrArg G.blowUp.next h1).trans rfl
  · refine ⟨1, ?_, dif_neg hb⟩
    rw [circleArc_of_notMem hb]
    rfl

/-- The path of the blown up graph along a segment of a boundary cycle. -/
def segmentWord (G : FatGraph) (c : G.Dart) (n : ℕ) : List G.blowUp.Dart :=
  ((List.range n).map (G.next^[·] c)).flatMap
    fun b => (.inl b : G.blowUp.Dart) :: G.circleArc 1 (G.τ b)

/-- The boundary path over a segment of a boundary cycle. -/
theorem exists_cycleSteps_segment (c : G.Dart) : ∀ n, ∃ p,
    G.blowUp.cycleSteps (.inl c) p = G.segmentWord c n ∧
      G.blowUp.next^[p] (.inl c) = .inl (G.next^[n] c)
  | 0 => ⟨0, rfl, rfl⟩
  | n + 1 => by
    obtain ⟨p, hp, hpn⟩ := exists_cycleSteps_segment c n
    obtain ⟨k, hk, hkn⟩ := G.blowUp_next_inl (G.next^[n] c)
    refine ⟨p + k, ?_, ?_⟩
    · refine (G.blowUp.cycleSteps_add (.inl c) p k).trans ((congrArg₂ (· ++ ·) hp
        ((congrArg (fun z => G.blowUp.cycleSteps z k) hpn).trans hk)).trans ?_)
      rw [segmentWord, segmentWord, List.range_succ, List.map_append, List.flatMap_append]
      simp only [List.map_singleton, List.flatMap_singleton]
    · refine (congrFun (congrArg (Nat.iterate G.blowUp.next) (add_comm p k)) _).trans
        ((Function.iterate_add_apply G.blowUp.next k p _).trans
          ((congrArg _ hpn).trans (hkn.trans ?_)))
      rw [Function.iterate_succ_apply' G.next]

/-- The circle run backwards is a boundary cycle. -/
theorem blowUp_next_inr {v : G.Dart} (hv : v ∈ G.marked) (hv' : G.σ v ∈ G.marked) :
    G.blowUp.next (.inr (⟨G.σ v, hv'⟩, false)) = .inr (⟨v, hv⟩, false) := by
  show (Sum.inr (⟨G.σ⁻¹ (G.σ v), _⟩, false) : G.blowUp.Dart) = _
  simp

theorem iterate_blowUp_next_inr {v : G.Dart} (hv : v ∈ G.marked) : ∀ j,
    G.blowUp.next^[j] (.inr (⟨(G.σ ^ j) v, pow_mem_marked hv j⟩, false)) = .inr (⟨v, hv⟩, false)
  | 0 => rfl
  | j + 1 => by
    refine Eq.trans (congrArg G.blowUp.next^[j] ?_) (iterate_blowUp_next_inr hv j)
    have hx : (⟨(G.σ ^ (j + 1)) v, pow_mem_marked hv (j + 1)⟩ : {d // d ∈ G.marked}) =
        ⟨G.σ ((G.σ ^ j) v), (G.σ_mem_marked _).2 (pow_mem_marked hv j)⟩ :=
      Subtype.ext (by show (G.σ ^ (j + 1)) v = _; rw [pow_succ']; rfl)
    exact (congrArg (fun z => G.blowUp.next (.inr (z, false))) hx).trans
      (blowUp_next_inr (pow_mem_marked hv j) _)

-- darts of blown up graphs are sums only up to the definition of `blowUp`
set_option backward.isDefEq.respectTransparency false in
theorem revWalk_circleArc_succ {a : G.Dart} (ha : a ∈ G.marked) : ∀ k,
    G.blowUp.cycleSteps (.inr (⟨(G.σ ^ k) a, pow_mem_marked ha k⟩, false)) (k + 1) =
      G.blowUp.revWalk (G.circleArc (k + 1) a) := by
  intro k
  induction k generalizing a with
  | zero =>
    simp [cycleSteps, circleArc, ha]
    rfl
  | succ k ih =>
    have hσ := (G.σ_mem_marked a).2 ha
    have hx : (⟨(G.σ ^ (k + 1)) a, pow_mem_marked ha (k + 1)⟩ : {d // d ∈ G.marked}) =
        ⟨(G.σ ^ k) (G.σ a), pow_mem_marked hσ k⟩ :=
      Subtype.ext (by show (G.σ ^ (k + 1)) a = _; rw [pow_succ]; rfl)
    refine (G.blowUp.cycleSteps_add _ (k + 1) 1).trans ?_
    refine (congrArg₂ (· ++ ·)
      ((congrArg (fun z => G.blowUp.cycleSteps (.inr (z, false)) (k + 1)) hx).trans (ih hσ))
      (congrArg (fun z => G.blowUp.cycleSteps z 1) (iterate_blowUp_next_inr ha (k + 1)))).trans ?_
    rw [show G.circleArc (k + 1 + 1) a =
      (Sum.inr (⟨a, ha⟩, true) : G.blowUp.Dart) :: G.circleArc (k + 1) (G.σ a) from dif_pos ha]
    rw [revWalk_cons]
    rfl

/-! ### Paths which can be shortened -/

/-- The length of the edges of the graph along a path of the blown up graph. -/
def unblowLength (w : G.Dart → ℝ) (l : List G.blowUp.Dart) : ℝ :=
  ((unblow l).map w).sum

theorem unblowLength_append (w : G.Dart → ℝ) (l l' : List G.blowUp.Dart) :
    unblowLength w (l ++ l') = unblowLength w l + unblowLength w l' := by
  simp [unblowLength, unblow_append]

set_option backward.isDefEq.respectTransparency false in
theorem unblowLength_singleton (w : G.Dart → ℝ) (a : G.Dart) :
    unblowLength w ([Sum.inl a] : List G.blowUp.Dart) = w a := by
  simp [unblowLength, unblow]

theorem unblowLength_nil (w : G.Dart → ℝ) : unblowLength w ([] : List G.blowUp.Dart) = 0 := rfl

/-- A path of the blown up graph has image homotopic to that of a shorter one. -/
def CanShorten (m : C(G.blowUp.Space, X)) (w : G.Dart → ℝ) (u v : G.blowUp.Dart)
    (l : List G.blowUp.Dart) : Prop :=
  ∃ R, ImageHomotopic m u v l R ∧ unblowLength w R < unblowLength w l

namespace CanShorten

variable {m : C(G.blowUp.Space, X)} {w : G.Dart → ℝ} {u v x : G.blowUp.Dart}
  {l l' k : List G.blowUp.Dart}

theorem congr_ends (h : CanShorten m w u v l) {u' v' : G.blowUp.Dart}
    (hu : G.blowUp.SameVertex u' u) (hv : G.blowUp.SameVertex v v') :
    CanShorten m w u' v' l := by
  obtain ⟨R, hR, hlt⟩ := h
  exact ⟨R, hR.congr_ends hu hv, hlt⟩

theorem append_left (hk : G.blowUp.IsWalk x k u) (h : CanShorten m w u v l) :
    CanShorten m w x v (k ++ l) := by
  obtain ⟨R, hR, hlt⟩ := h
  exact ⟨k ++ R, hk.imageHomotopic.append hR, by
    rw [unblowLength_append, unblowLength_append]; linarith⟩

theorem append_right (h : CanShorten m w u v l) (hk : G.blowUp.IsWalk v k x) :
    CanShorten m w u x (l ++ k) := by
  obtain ⟨R, hR, hlt⟩ := h
  exact ⟨R ++ k, hR.append hk.imageHomotopic, by
    rw [unblowLength_append, unblowLength_append]; linarith⟩

theorem of_pathEquiv (h : CanShorten m w u v l) (hl : G.blowUp.IsWalk u l' v)
    (he : G.blowUp.PathEquiv l' l) (hw : unblowLength w l' = unblowLength w l) :
    CanShorten m w u v l' := by
  obtain ⟨R, hR, hlt⟩ := h
  exact ⟨R, (hl.imageHomotopic_of_pathEquiv hR.left he).trans hR, hw ▸ hlt⟩

theorem revWalk (hw : ∀ d, w (G.τ d) = w d) (h : CanShorten m w u v l) :
    CanShorten m w v u (G.blowUp.revWalk l) := by
  obtain ⟨R, hR, hlt⟩ := h
  have key : ∀ L, unblowLength w (G.blowUp.revWalk L) = unblowLength w L := fun L => by
    rw [unblowLength, unblow_revWalk]
    simp [unblowLength, FatGraph.revWalk, List.map_reverse, List.sum_reverse,
      List.map_map, Function.comp_def, hw]
  exact ⟨_, hR.revWalk, by rw [key, key]; exact hlt⟩

end CanShorten

namespace FatMap

variable {g : FatMap G G} {gb : WalkMap G.blowUp G.blowUp}

theorem sum_map_wordImage (w : G.Dart → ℝ) (l : List G.Dart) :
    ((g.toWalkMap.wordImage l).map w).sum = (l.map (g.stretch w)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [WalkMap.wordImage_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    rfl

namespace GluingData

variable (D : g.GluingData)

theorem unblowLength_wordImage (hgb : gb.word = g.blowUpWord) (l : List G.blowUp.Dart) :
    unblowLength D.w (gb.wordImage l) = g.growth * unblowLength D.w l := by
  rw [unblowLength, g.unblow_wordImage hgb, sum_map_wordImage, unblowLength,
    ← List.sum_map_mul_left]
  exact congrArg (fun f => ((unblow l).map f).sum) (funext D.stretch_w)

theorem unblowLength_iterate (hgb : gb.word = g.blowUpWord) (l : List G.blowUp.Dart) :
    ∀ n, unblowLength D.w (gb.wordImage^[n] l) = g.growth ^ n * unblowLength D.w l
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', D.unblowLength_wordImage hgb, unblowLength_iterate hgb l n,
      pow_succ]
    ring

theorem unblowLength_eq_zero {l : List G.blowUp.Dart} (h : unblow l = []) :
    unblowLength D.w l = 0 := by
  simp [unblowLength, h]

theorem unblowLength_trackWord (T : List (G.Dart × ℕ)) :
    unblowLength D.w (G.trackWord T) = (T.map fun e => D.w (G.τ e.1)).sum := by
  rw [unblowLength, unblow_trackWord, List.map_map]
  rfl

/-- Some image of the dart can be shortened. -/
def IsShortened (gb : WalkMap G.blowUp G.blowUp) (m : C(G.blowUp.Space, X)) (a : G.Dart) : Prop :=
  ∃ K, CanShorten m D.w (gb.base^[K] (.inl a)) (gb.base^[K] (.inl (G.τ a)))
    (gb.wordImage^[K] [.inl a])

variable {D} {m : C(G.blowUp.Space, X)} {F : C(G.blowUp.Space, G.blowUp.Space)} {ψ : C(X, X)}

theorem canShorten_wordImage (hgb : gb.word = g.blowUpWord) (hF : gb.IsSpaceMap F)
    (H : (m.comp F).Homotopic (ψ.comp m)) {u v : G.blowUp.Dart} {l : List G.blowUp.Dart}
    (h : CanShorten m D.w u v l) :
    CanShorten m D.w (gb.base u) (gb.base v) (gb.wordImage l) := by
  obtain ⟨R, hR, hlt⟩ := h
  refine ⟨gb.wordImage R, hR.wordImage hF H, ?_⟩
  rw [D.unblowLength_wordImage hgb, D.unblowLength_wordImage hgb]
  exact mul_lt_mul_of_pos_left hlt (zero_lt_one.trans D.one_lt_growth)

theorem canShorten_iterate (hgb : gb.word = g.blowUpWord) (hF : gb.IsSpaceMap F)
    (H : (m.comp F).Homotopic (ψ.comp m)) {u v : G.blowUp.Dart} {l : List G.blowUp.Dart}
    (h : CanShorten m D.w u v l) :
    ∀ n, CanShorten m D.w (gb.base^[n] u) (gb.base^[n] v) (gb.wordImage^[n] l)
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact canShorten_wordImage hgb hF H (canShorten_iterate hgb hF H h n)

theorem canShorten_iterate_of_le (hgb : gb.word = g.blowUpWord) (hF : gb.IsSpaceMap F)
    (H : (m.comp F).Homotopic (ψ.comp m)) {u v : G.blowUp.Dart} {l : List G.blowUp.Dart}
    {K N : ℕ} (hKN : K ≤ N)
    (h : CanShorten m D.w (gb.base^[K] u) (gb.base^[K] v) (gb.wordImage^[K] l)) :
    CanShorten m D.w (gb.base^[N] u) (gb.base^[N] v) (gb.wordImage^[N] l) := by
  have h' := canShorten_iterate hgb hF H h (N - K)
  rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply, Nat.sub_add_cancel hKN] at h'

theorem IsShortened.symm {a : G.Dart} (h : D.IsShortened gb m a) :
    D.IsShortened gb m (G.τ a) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, ?_⟩
  have hrev : ∀ n, gb.wordImage^[n] (G.blowUp.revWalk [.inl a]) =
      G.blowUp.revWalk (gb.wordImage^[n] [.inl a]) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, WalkMap.wordImage_revWalk,
        Function.iterate_succ_apply']
  rw [G.τ_τ]
  have := hK.revWalk D.isLength_w.2
  rw [← hrev] at this
  exact this

set_option backward.isDefEq.respectTransparency false in
/-- A dart whose image runs over a dart with a shortened image has one too. -/
theorem isShortened_of_mem_word (hgb : gb.word = g.blowUpWord) (hF : gb.IsSpaceMap F)
    (H : (m.comp F).Homotopic (ψ.comp m)) {a e : G.Dart} (he : e ∈ g.word a)
    (h : D.IsShortened gb m e) : D.IsShortened gb m a := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K + 1, ?_⟩
  have hmem : (Sum.inl e : G.blowUp.Dart) ∈ gb.word (.inl a) := by
    have h1 : e ∈ unblow (gb.word (.inl a)) := by
      rw [hgb]
      exact (congrArg (e ∈ ·) (g.unblow_blowUpWord (.inl a))).mpr he
    obtain ⟨z, hz, hze⟩ := List.mem_filterMap.1 h1
    rcases z with d | p
    · obtain rfl : d = e := Option.some.inj hze
      exact hz
    · cases hze
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hmem
  have hw : G.blowUp.IsWalk (gb.base (.inl a)) (L₁ ++ .inl e :: L₂) (gb.base (.inl (G.τ a))) :=
    hL ▸ gb.isWalk (.inl a)
  obtain ⟨x, hx, hse, h2⟩ := isWalk_append.1 hw
  show CanShorten m D.w (gb.base^[K] (gb.base (.inl a))) (gb.base^[K] (gb.base (.inl (G.τ a))))
    (gb.wordImage^[K] (gb.wordImage [.inl a]))
  rw [show gb.wordImage [.inl a] = L₁ ++ ([.inl e] ++ L₂) from
      (List.append_nil (gb.word (.inl a))).trans hL,
    iterate_wordImage_append, iterate_wordImage_append]
  exact ((hK.congr_ends (sameVertex_iterate_base gb hse K) (SameVertex.refl _ _)).append_right
    (h2.imageHomotopic.iterate hF H K).left).append_left (hx.imageHomotopic.iterate hF H K).left

theorem IsShortened.all (hgb : gb.word = g.blowUpWord) (hF : gb.IsSpaceMap F)
    (H : (m.comp F).Homotopic (ψ.comp m)) (hirr : g.IsIrreducible) {a : G.Dart}
    (h : D.IsShortened gb m a) (b : G.Dart) : D.IsShortened gb m b := by
  by_contra hb
  have := hirr {d | ¬ D.IsShortened gb m d} ⟨b, hb⟩
    (fun d hd h' => hd (G.τ_τ d ▸ h'.symm))
    (fun d hd e he h' => hd (isShortened_of_mem_word hgb hF H he h'))
  exact (this.symm ▸ Set.mem_univ a : a ∈ {d | ¬ D.IsShortened gb m d}) h

set_option backward.isDefEq.respectTransparency false in
/-- High images of the path of a chord are tracks between two paths along circles. -/
theorem IsTrack.exists_pathEquiv_iterate (hgb : gb.word = g.blowUpWord)
    (hb : gb.base = g.blowUpBase) {T : List (G.Dart × ℕ)} (hT : D.IsTrack T) (hne : T ≠ [])
    (hne' : ∀ n, g.imageTrack^[n] T ≠ []) : ∀ n, ∃ A B, unblow A = [] ∧ unblow B = [] ∧
      G.blowUp.IsWalk (gb.base^[n] (.inl (G.τ (T.head hne).1))) A
        (.inl (G.τ ((g.imageTrack^[n] T).head (hne' n)).1)) ∧
      G.blowUp.IsWalk (.inl (G.mateDart ((g.imageTrack^[n] T).getLast (hne' n)))) B
        (gb.base^[n] (.inl (G.mateDart (T.getLast hne)))) ∧
      G.blowUp.PathEquiv (gb.wordImage^[n] (G.trackWord T))
        (A ++ G.trackWord (g.imageTrack^[n] T) ++ B)
  | 0 => ⟨[], [], rfl, rfl, isWalk_refl _, isWalk_refl _, PathEquiv.of_eq (by simp)⟩
  | n + 1 => by
    obtain ⟨A, B, hA, hB, hAw, hBw, hAB⟩ := hT.exists_pathEquiv_iterate hgb hb hne hne' n
    set Tn := g.imageTrack^[n] T with hTn
    have hTn' : D.IsTrack Tn := hT.iterate n
    set h₀ := G.τ (Tn.head (hne' n)).1
    set z₀ := G.mateDart (Tn.getLast (hne' n))
    set J₁ := g.junction (g.first (rep G h₀)) (g.first h₀)
    set J₂ := g.junction (g.first z₀) (g.first (rep G z₀))
    have hnext : g.imageTrack^[n + 1] T = g.imageTrack Tn := Function.iterate_succ_apply' _ _ _
    have hh : g.base h₀ = G.τ ((g.imageTrack^[n + 1] T).head (hne' (n + 1))).1 := by
      obtain ⟨e, M, he⟩ := List.exists_cons_of_ne_nil (hne' n)
      have hblock : g.imageBlock e ≠ [] := by simp [imageBlock]
      have := head?_imageBlock (g := g) e _ (List.head?_eq_some_head hblock)
      simp only [h₀, Tn, he, List.head_cons]
      rw [← this]
      congr 2
      simp only [hnext, Tn, he, imageTrack, List.flatMap_cons]
      rw [List.head_append_of_ne_nil hblock]
    have hz : g.base z₀ = G.mateDart ((g.imageTrack^[n + 1] T).getLast (hne' (n + 1))) := by
      have hlast : (g.imageTrack^[n + 1] T).getLast (hne' (n + 1)) =
          g.endImage (Tn.getLast (hne' n)) := by
        have : g.imageTrack Tn = g.imageTrack Tn.dropLast ++
            g.imageBlock (Tn.getLast (hne' n)) := by
          have hne'' : Tn ≠ [] := hne' n
          conv_lhs => rw [← List.dropLast_append_getLast hne'', imageTrack_append]
          simp [imageTrack]
        simp only [hnext, this, imageBlock, ← List.append_assoc, List.getLast_append_singleton]
      rw [hlast, ← g.over_first, ← mate_fst,
        ← (D.endImage_mate _ _ (hTn'.1 _ (List.getLast_mem (hne' n)))).2]
      rfl
    have hwA : G.blowUp.IsWalk (gb.base^[n + 1] (.inl (G.τ (T.head hne).1)))
        (gb.wordImage A ++ J₁) (.inl (G.τ ((g.imageTrack^[n + 1] T).head (hne' (n + 1))).1)) := by
      rw [Function.iterate_succ_apply' gb.base, ← hh, ← g.over_first h₀]
      refine (gb.isWalk_wordImage hAw).append ?_
      rw [hb]
      show G.blowUp.IsWalk (.inl (g.base (rep G h₀))) _ _
      rw [← g.over_first (rep G h₀)]
      exact g.isWalk_junction (g.sameVertex_over (g.sameVertex_first_rep h₀))
    have hwB : G.blowUp.IsWalk (.inl (G.mateDart ((g.imageTrack^[n + 1] T).getLast (hne' (n + 1)))))
        (J₂ ++ gb.wordImage B) (gb.base^[n + 1] (.inl (G.mateDart (T.getLast hne)))) := by
      rw [Function.iterate_succ_apply' gb.base, ← hz, ← g.over_first z₀]
      refine IsWalk.append ?_ (gb.isWalk_wordImage hBw)
      rw [hb]
      show G.blowUp.IsWalk _ _ (.inl (g.base (rep G z₀)))
      rw [← g.over_first (rep G z₀)]
      exact g.isWalk_junction (g.sameVertex_over (g.sameVertex_first (sameVertex_rep z₀).symm))
    refine ⟨_, _, ?_, ?_, hwA, hwB, ?_⟩
    · rw [unblow_append, g.unblow_wordImage hgb, hA, g.unblow_junction]
      rfl
    · rw [unblow_append, g.unblow_wordImage hgb, hB, g.unblow_junction]
      rfl
    · rw [Function.iterate_succ_apply' gb.wordImage]
      refine (gb.pathEquiv_wordImage hAB).trans ?_
      rw [WalkMap.wordImage_append, WalkMap.wordImage_append]
      refine (((PathEquiv.refl _).append (hTn'.pathEquiv_wordImage hgb (hne' n))).append
        (PathEquiv.refl _)).trans (PathEquiv.of_eq ?_)
      rw [hnext]
      simp only [List.append_assoc]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- A track of a high image of a chord which can be shortened shortens its dart. -/
theorem isShortened_of_track (hgb : gb.word = g.blowUpWord) (hb : gb.base = g.blowUpBase)
    (hF : gb.IsSpaceMap F) (H : (m.comp F).Homotopic (ψ.comp m))
    {e : G.Dart × ℕ} (he : 0 < D.x e.1 e.2) {K : ℕ} {s P t : List (G.Dart × ℕ)}
    (hT : s ++ P ++ t = g.imageTrack^[K] [e])
    (h : ∀ u v, G.blowUp.IsWalk u (G.trackWord P) v → CanShorten m D.w u v (G.trackWord P)) :
    D.IsShortened gb m (G.τ e.1) := by
  have hne' : ∀ n, g.imageTrack^[n] [e] ≠ [] := fun n => by
    induction n with
    | zero => exact List.cons_ne_nil _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨e', T, hT⟩ := List.exists_cons_of_ne_nil ih
      simp [hT, imageTrack, imageBlock]
  have h1 : D.IsTrack [e] := isTrack_singleton he
  obtain ⟨A, B, hA, hB, hAw, hBw, hAB⟩ :=
    h1.exists_pathEquiv_iterate hgb hb (List.cons_ne_nil _ _) hne' K
  have hwT := (h1.iterate K).isWalk (hne' K)
  set L := G.trackWord (g.imageTrack^[K] [e]) with hLdef
  have hsplit : L = G.trackWord s ++ G.trackWord P ++ G.trackWord t := by
    rw [hLdef, ← hT, trackWord_append, trackWord_append]
  rw [hsplit] at hwT
  obtain ⟨y, hy, hy2⟩ := isWalk_append.1 hwT
  obtain ⟨z, hz1, hz2⟩ := isWalk_append.1 hy
  have hL := (((h z y hz2).append_left hz1).append_right hy2).append_left hAw |>.append_right hBw
  rw [← hsplit] at hL
  simp only [List.head_cons, List.getLast_singleton] at hL
  -- the path of the chord, and back along its arc
  have hchord := isWalk_chordArc (D.isChordEnd_of_pos he)
  have he1 : G.blowUp.IsWalk (.inl (G.τ e.1)) [.inl (G.τ e.1)] (.inl e.1) := by
    refine (isWalk_singleton (G := G.blowUp) (.inl (G.τ e.1))).congr_end ?_
    show G.blowUp.SameVertex (.inl (G.τ (G.τ e.1))) _
    rw [G.τ_τ]
  have hwe := he1.imageHomotopic.iterate hF H K
  have hback := (hchord.revWalk.imageHomotopic.iterate hF H K).left
  have hword : G.trackWord [e] = [.inl (G.τ e.1)] ++ G.chordArc e := by simp [trackWord]
  refine ⟨K, ?_⟩
  rw [G.τ_τ]
  refine (hL.append_right hback).of_pathEquiv hwe.left ?_ ?_
  · refine PathEquiv.trans ?_ (hAB.append (PathEquiv.refl _))
    rw [hword, iterate_wordImage_append]
    have hc : G.blowUp.PathEquiv (gb.wordImage^[K] (G.chordArc e) ++
        gb.wordImage^[K] (G.blowUp.revWalk (G.chordArc e))) [] := by
      have hnil : ∀ n, G.blowUp.PathEquiv
          (gb.wordImage^[n] (G.chordArc e ++ G.blowUp.revWalk (G.chordArc e))) [] := by
        intro n
        induction n with
        | zero => exact pathEquiv_self_revWalk _
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact gb.pathEquiv_wordImage ih
      rw [← iterate_wordImage_append]
      exact hnil K
    have := (PathEquiv.refl (gb.wordImage^[K] [Sum.inl (G.τ e.1)])).append hc
    rw [List.append_nil, ← List.append_assoc] at this
    exact this.symm
  · simp only [unblowLength_append, D.unblowLength_eq_zero hA, D.unblowLength_eq_zero hB,
      D.unblowLength_iterate hgb, D.unblowLength_eq_zero (show unblow
        (G.blowUp.revWalk (G.chordArc e)) = [] by rw [unblow_revWalk, unblow_chordArc]; rfl),
      hLdef, D.unblowLength_trackWord, D.sum_iterate, unblowLength_singleton]
    simp

theorem exists_iterate_wordImage_circleArc (hgb : gb.word = g.blowUpWord) {a : G.Dart} {k : ℕ}
    (hk : k ≤ G.valence a) : ∀ n, ∃ b q, gb.wordImage^[n] (G.circleArc k a) = G.circleArc q b ∧
      q ≤ G.valence b
  | 0 => ⟨a, k, rfl, hk⟩
  | n + 1 => by
    obtain ⟨b, q, hbq, hq⟩ := exists_iterate_wordImage_circleArc hgb hk n
    rw [Function.iterate_succ_apply', hbq]
    by_cases hb : b ∈ G.marked ∧ 0 < q
    · refine ⟨(g.first b).over, g.arcLen (g.first b) (g.first ((G.σ ^ q) b)), ?_, ?_⟩
      · rw [IsLexComp.wordImage_circleArc hgb hb.1 q hb.2 hq, g.forwardArc_eq]
      · exact g.arcLen_le_valence (g.sameVertex_over (g.sameVertex_first (sameVertex_σ_pow b q)))
    · refine ⟨b, 0, ?_, Nat.zero_le _⟩
      rcases not_and_or.1 hb with hb | hb
      · rw [circleArc_of_notMem hb]
        rfl
      · rw [show q = 0 by omega]
        rfl

set_option backward.isDefEq.respectTransparency false in
/-- The image of a circle dart stays short. -/
theorem length_iterate_inr_le (hgb : gb.word = g.blowUpWord) (p : {d // d ∈ G.marked} × Bool)
    (K : ℕ) : (gb.wordImage^[K] [.inr p]).length ≤ Fintype.card G.Dart := by
  have hval : ∀ b, G.valence b ≤ Fintype.card G.Dart := fun b => by
    rw [← Fintype.card_fin (G.valence b)]
    refine Fintype.card_le_of_injective (fun i : Fin (G.valence b) => (G.σ ^ (i : ℕ)) b) ?_
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact pow_ne_pow h (by have := j.2; simp only [valence] at this; omega) hij
    · exact pow_ne_pow h (by have := i.2; simp only [valence] at this; omega) hij.symm
  have hlen : ∀ q b, (G.circleArc q b).length ≤ q := by
    intro q
    induction q with
    | zero => exact fun b => le_rfl
    | succ q ih =>
      intro b
      rw [circleArc]
      split_ifs
      · simpa using ih _
      · exact Nat.zero_le _
  obtain ⟨⟨d, hd⟩, b⟩ := p
  have h1 : G.circleArc 1 d = [.inr (⟨d, hd⟩, true)] := by simp [circleArc, hd]
  obtain ⟨b', q, hbq, hq⟩ := exists_iterate_wordImage_circleArc hgb (a := d) (k := 1)
    (one_le_valence d) K
  rw [h1] at hbq
  have hlt : (gb.wordImage^[K] [.inr (⟨d, hd⟩, true)]).length ≤ Fintype.card G.Dart := by
    rw [hbq]
    exact ((hlen q b').trans hq).trans (hval b')
  cases b with
  | true => exact hlt
  | false =>
    have hrev : ∀ n, gb.wordImage^[n] [.inr (⟨d, hd⟩, false)] =
        G.blowUp.revWalk (gb.wordImage^[n] [.inr (⟨d, hd⟩, true)]) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, WalkMap.wordImage_revWalk,
          Function.iterate_succ_apply']
    rw [hrev, length_revWalk]
    exact hlt

/-! ### The bound -/

set_option backward.isDefEq.respectTransparency false in
/-- A chord which runs round the puncture of a monogon can be shortened. -/
theorem exists_isShortened (hgb : gb.word = g.blowUpWord) (hb : gb.base = g.blowUpBase)
    (hF : gb.IsSpaceMap F) (H : (m.comp F).Homotopic (ψ.comp m)) {d : G.blowUp.Dart}
    (hd : D.IsMonogon d) (hnull : ImageHomotopic m d d (G.blowUp.cycleWord d) []) :
    ∃ a, D.IsShortened gb m a := by
  have hface : ∀ {e₀ : G.Dart} (i : ℕ), G.blowUp.next^[i] d = .inl e₀ → D.IsMonogonFace e₀ →
      ∃ a, D.IsShortened gb m a := by
    intro e₀ i hi hmono
    obtain ⟨j, hj⟩ := D.exists_cusp e₀
    set c := G.next^[j + 1] e₀
    have hsame : G.SameFace e₀ c := ⟨j + 1, rfl⟩
    obtain ⟨hn, hnc, hmid⟩ := D.segLen_spec c hj
    set n := D.segLen c
    have hper : G.next^[n] c = c := (hmono.1 c hj _ hnc hsame
      ⟨n + (j + 1), Function.iterate_add_apply G.next n (j + 1) e₀⟩).symm
    obtain ⟨e, K, he, r, s, t, hst⟩ := D.exists_hasFace hj hper fun l hl hln => hmono.2 _
      ⟨l + (j + 1), Function.iterate_add_apply G.next l (j + 1) e₀⟩ (hmid l hl hln)
    refine ⟨_, isShortened_of_track hgb hb hF H he hst fun u v huv => ?_⟩
    -- the whole boundary of the face
    set x := G.next c
    obtain ⟨q, hq, hqx⟩ := exists_cycleSteps_segment x (n - 1)
    obtain ⟨k, hk, hkx⟩ := G.blowUp_next_inl c
    obtain ⟨p, -, hp⟩ := exists_cycleSteps_segment e₀ (j + 2)
    have hlast : G.next^[n - 1] x = c := by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
      exact hper
    rw [hlast] at hqx
    have hpx : G.blowUp.next^[p + i] d = .inl x := by
      rw [Function.iterate_add_apply, hi, hp]
      simp only [x, c, ← Function.iterate_succ_apply' G.next]
    have hclosed : G.blowUp.next^[q + k] (.inl x) = .inl x := by
      rw [add_comm, Function.iterate_add_apply, hqx, hkx]
    have hnull' : ImageHomotopic m (.inl x) (.inl x) (G.blowUp.cycleSteps (.inl x) (q + k)) [] := by
      rw [← hpx]
      exact imageHomotopic_cycleSteps_nil hnull (hpx.symm ▸ hclosed)
    rw [cycleSteps_add, hqx, hq, hk] at hnull'
    set M := G.segmentWord x (n - 1) ++ ([Sum.inl c] : List G.blowUp.Dart) with hM
    have hC := (isWalk_circleArc (H := G) 1 (G.τ c))
    have hMC : ImageHomotopic m (.inl x) (.inl x) (M ++ G.circleArc 1 (G.τ c)) [] := by
      simpa [M, List.append_assoc] using hnull'
    have htrack : G.trackWord (G.cornerTrack c (n - 1) ++ [(G.τ c, r)]) =
        M ++ G.chordArc (G.τ c, r) := by
      have hcorner : G.trackWord (G.cornerTrack c (n - 1)) = G.segmentWord x (n - 1) := by
        simp only [trackWord, cornerTrack, boundarySegment, segmentWord, List.flatMap_map, G.τ_τ,
          chordArc, one_le_valence, if_true]
        rfl
      rw [trackWord_append, hcorner]
      simp [trackWord, M, G.τ_τ]
    rw [htrack] at huv ⊢
    -- the face, up to the last corner, is the last corner backwards
    obtain ⟨y, hMy, hy⟩ := isWalk_append.1 huv
    obtain ⟨z, hMz, hz⟩ := isWalk_append.1 hMC.left
    have hxu : G.blowUp.SameVertex u (.inl x) ∧ G.blowUp.SameVertex z y := by
      obtain ⟨b, M', hMb⟩ := List.exists_cons_of_ne_nil (show M ≠ [] by simp [M])
      rw [hMb] at hMy hMz
      refine ⟨hMy.1.trans hMz.1.symm, ?_⟩
      exact hMz.2.sameVertex_end hMy.2
    have hM1 : ImageHomotopic m (.inl x) z M (G.blowUp.revWalk (G.circleArc 1 (G.τ c))) := by
      have h1 := hMC.append hz.revWalk.imageHomotopic
      have h2 := hMz.imageHomotopic_of_pathEquiv h1.left (m := m) (by
        have := ((PathEquiv.refl M).append
          (pathEquiv_self_revWalk (G.circleArc 1 (G.τ c)))).symm
        simpa [List.append_assoc] using this)
      simpa using h2.trans h1
    refine ⟨_, (hM1.congr_ends hxu.1 hxu.2).append hy.imageHomotopic, ?_⟩
    rw [unblowLength_append, unblowLength_append, D.unblowLength_eq_zero (show unblow
      (G.blowUp.revWalk (G.circleArc 1 (G.τ c))) = [] by
        rw [unblow_revWalk, unblow_circleArc]; rfl)]
    have : 0 < unblowLength D.w M := by
      rw [hM, unblowLength_append]
      rw [unblowLength_singleton]
      exact add_pos_of_nonneg_of_pos (List.sum_nonneg fun y hy => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
        exact (D.isLength_w.1 b).le) (D.isLength_w.1 c)
    linarith
  rcases d with e | ⟨⟨u, hu⟩, _ | _⟩
  · exact hface 0 rfl hd
  · obtain ⟨a, hua, ha⟩ := hd
    have ham : a ∈ G.marked := hua.mem_marked.1 hu
    set N := G.valence a
    have hN : (G.σ ^ N) a = a := pow_steps (SameVertex.refl G a)
    obtain ⟨e, K, f, he, hf⟩ := D.exists_followed (e := (a, N)) ha
    obtain ⟨s, t, hst⟩ := hf
    have hef : D.IsTrack [(a, N), f] := IsTrack.of_append_right (T := s)
      (IsTrack.of_append_left (T' := t) (hst ▸ (isTrack_singleton he).iterate K))
    have hfa : G.τ f.1 = a := by
      rw [← (List.isChain_cons_cons.1 hef.2).1, mateDart_of_le le_rfl, hN]
    refine ⟨_, isShortened_of_track hgb hb hF H he hst fun x y hxy => ?_⟩
    obtain ⟨M', hM'⟩ : ∃ k, N = k + 1 := ⟨N - 1, by have := one_le_valence a; omega⟩
    -- the whole circle
    set v : G.blowUp.Dart := .inr (⟨(G.σ ^ M') a, pow_mem_marked ham M'⟩, false) with hv
    have hrev := revWalk_circleArc_succ ham M'
    rw [← hv, ← hM'] at hrev
    obtain ⟨i, hi⟩ : ∃ i, G.blowUp.next^[i] (.inr (⟨u, hu⟩, false)) = v := by
      obtain ⟨i, hi⟩ :=
        ((sameVertex_σ_pow a M').symm.trans hua.symm).exists_nat_pow_eq
      exact ⟨i, by
        have := iterate_blowUp_next_inr (pow_mem_marked ham M') i
        simp only [hi] at this
        exact this⟩
    have hvv : G.blowUp.next^[N] v = v := by
      have := iterate_blowUp_next_inr (pow_mem_marked ham M') N
      have e : (G.σ ^ N) ((G.σ ^ M') a) = (G.σ ^ M') a := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hN]
      simp only [e] at this
      exact this
    have hcirc : ImageHomotopic m v v (G.circleArc N a) [] := by
      have h0 := imageHomotopic_cycleSteps_nil hnull (i := i) (p := N) (by rw [hi]; exact hvv)
      rw [hi, hrev] at h0
      simpa using h0.revWalk
    have hva : G.blowUp.SameVertex (.inl a) v := by
      refine (blowUp_sameVertex_inl_inr ham).trans ?_
      have e : G.blowUp.σ (.inr (⟨a, ham⟩, true)) = v := by
        show (Sum.inr (⟨G.σ⁻¹ a, _⟩, false) : G.blowUp.Dart) = _
        refine congrArg (fun w => (Sum.inr (w, false) : G.blowUp.Dart)) (Subtype.ext ?_)
        refine G.σ.injective ?_
        show G.σ (G.σ⁻¹ a) = _
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
          ← Equiv.Perm.mul_apply, ← pow_succ', ← hM', hN]
      exact e ▸ sameVertex_σ (G := G.blowUp) _
    have htrack : G.trackWord [(a, N), f] =
        (([Sum.inl (G.τ a)] : List G.blowUp.Dart) ++ G.circleArc N a ++
          ([Sum.inl a] : List G.blowUp.Dart)) ++ G.chordArc f := by
      simp [trackWord, chordArc, N, hfa, List.append_assoc]
    rw [htrack] at hxy ⊢
    obtain ⟨z, hMz, hz⟩ := isWalk_append.1 hxy
    obtain ⟨z₂, h12, h3⟩ := isWalk_append.1 hMz
    obtain ⟨z₁, h1, h2⟩ := isWalk_append.1 h12
    have hsing : G.blowUp.SameVertex z₁ (.inl a) := by
      have : G.blowUp.SameVertex (G.blowUp.τ (.inl (G.τ a))) z₁ := h1.2
      rw [show G.blowUp.τ (.inl (G.τ a)) = (Sum.inl a : G.blowUp.Dart) from
        congrArg Sum.inl (G.τ_τ a)] at this
      exact this.symm
    have hloop : ImageHomotopic m z₁ z₂ (G.circleArc N a) [] := by
      refine hcirc.congr_ends (hsing.trans hva) (hva.symm.trans ?_)
      have := isWalk_circleArc (H := G) N a
      rw [hN] at this
      exact this.sameVertex_end (h2.congr_start hsing.symm)
    have h4 := (h1.imageHomotopic.append hloop).append h3.imageHomotopic (m := m)
    have hcancel : G.blowUp.PathEquiv ([Sum.inl (G.τ a)] ++ [] ++ [Sum.inl a]) [] := by
      have := pathEquiv_self_revWalk (G := G.blowUp) [Sum.inl (G.τ a)]
      simp only [revWalk_cons, revWalk_nil, List.nil_append] at this
      rw [show G.blowUp.τ (.inl (G.τ a)) = (Sum.inl a : G.blowUp.Dart) from
        congrArg Sum.inl (G.τ_τ a)] at this
      simpa using this
    have h5 : G.blowUp.IsWalk x [] z := by
      have hred := h4.right.reduce
      rwa [show G.blowUp.reduce ([Sum.inl (G.τ a)] ++ [] ++ [Sum.inl a]) = [] from
        pathEquiv_iff.1 hcancel] at hred
    have h6 : ImageHomotopic m x z ([Sum.inl (G.τ a)] ++ [] ++ [Sum.inl a]) [] :=
      h4.right.imageHomotopic_of_pathEquiv h5 hcancel
    refine ⟨_, (h4.trans h6).append hz.imageHomotopic, ?_⟩
    simp only [unblowLength_append, unblowLength_singleton, unblowLength_nil,
      D.unblowLength_eq_zero (unblow_circleArc _ _)]
    linarith [D.isLength_w.1 a, D.isLength_w.1 (G.τ a)]
  · refine hface 1 ?_ hd
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- **A monogon saves length.** If the surface is mapped onto the fundamental group of a space so
that the boundary cycle of a monogon becomes null-homotopic, and the homeomorphism of an
irreducible fat map with gluing data descends, loops of the space grow more slowly than the
growth. -/
theorem exists_loopGrowthLE_lt_of_isMonogon {S : Type*} [TopologicalSpace S]
    [PathConnectedSpace S] [PathConnectedSpace X] (θ : G.blowUp.Thickening ≃ₜ S) (φ : S ≃ₜ S)
    (hgb : gb.word = g.blowUpWord) (hb : gb.base = g.blowUpBase) (hF : gb.IsSpaceMap F)
    (hH : (((θ : C(_, _)).comp G.blowUp.toThickening).comp F).Homotopic
      (((φ : C(S, S)).comp (θ : C(_, _))).comp G.blowUp.toThickening))
    (D : g.GluingData) (hirr : g.IsIrreducible) (j : C(S, X))
    (hj : ∀ s, Function.Surjective (map j s)) (ψ : X ≃ₜ X) (hψ : ∀ s, ψ (j s) = j (φ s))
    {d : G.blowUp.Dart} (hd : D.IsMonogon d)
    (hnull : (((j.comp (θ : C(_, _))).comp G.blowUp.toThickening).comp
      (isWalk_cycleWord d).toMap).HomotopicRel
        (ContinuousMap.const I (j (θ (G.blowUp.toThickening (Space.mk d 0))))) {0, 1}) :
    ∃ r < g.growth, ψ.LoopGrowthLE r := by
  let e : C(G.blowUp.Space, S) := (θ : C(_, _)).comp G.blowUp.toThickening
  let m : C(G.blowUp.Space, X) := j.comp e
  have H : (m.comp F).Homotopic ((ψ : C(X, X)).comp m) := by
    have h1 := (ContinuousMap.Homotopic.refl j).comp hH
    rwa [show j.comp (((φ : C(S, S)).comp (θ : C(_, _))).comp G.blowUp.toThickening) =
      (ψ : C(X, X)).comp m from ContinuousMap.ext fun z => (hψ _).symm] at h1
  have hnull' : ImageHomotopic m d d (G.blowUp.cycleWord d) [] := by
    refine ⟨isWalk_cycleWord d, isWalk_refl d, ?_⟩
    refine (show ((isWalk_cycleWord d).toPath.map m.continuous).Homotopic
      (Path.refl (m (Space.mk d 0))) from hnull).trans (homotopic_of_forall fun t => ?_)
    simp [IsWalk.toPath_nil]
  obtain ⟨a₀, ha₀⟩ := exists_isShortened hgb hb hF H hd hnull'
  have hall := ha₀.all hgb hF H hirr
  choose Ks hKs using hall
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Fintype.card G.Dart : ℝ) D.one_lt_growth
  set K := max (Finset.univ.sup Ks) N + 1
  have hK : ∀ a, CanShorten m D.w (gb.base^[K] (.inl a)) (gb.base^[K] (.inl (G.τ a)))
      (gb.wordImage^[K] [.inl a]) := fun a =>
    canShorten_iterate_of_le hgb hF H
      ((Finset.le_sup (f := Ks) (Finset.mem_univ a)).trans (by omega)) (hKs a)
  have hcard : (Fintype.card G.Dart : ℝ) < g.growth ^ K :=
    hN.trans_le (pow_le_pow_right₀ D.one_lt_growth.le (by omega))
  choose R hR hlt using hK
  have hlt' : ∀ a, unblowLength D.w (R a) < g.growth ^ K * D.w a := fun a => by
    have := hlt a
    rwa [D.unblowLength_iterate hgb, unblowLength_singleton] at this
  -- circle darts get a small cost
  have hne : (Finset.univ : Finset G.Dart).Nonempty := ⟨a₀, Finset.mem_univ a₀⟩
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ a,
      unblowLength D.w (R a) + ε * (R a).length < g.growth ^ K * D.w a := by
    let gap : G.Dart → ℝ := fun a =>
      (g.growth ^ K * D.w a - unblowLength D.w (R a)) / ((R a).length + 1)
    have hgap : ∀ a, 0 < gap a := fun a => div_pos (sub_pos.2 (hlt' a)) (by positivity)
    obtain ⟨a₁, -, hmin⟩ := Finset.exists_min_image Finset.univ gap hne
    refine ⟨gap a₁, hgap a₁, fun a => ?_⟩
    have h1 : gap a₁ * (R a).length ≤ gap a * (R a).length :=
      mul_le_mul_of_nonneg_right (hmin a (Finset.mem_univ a)) (Nat.cast_nonneg _)
    have h2 : gap a * ((R a).length + 1) = g.growth ^ K * D.w a - unblowLength D.w (R a) :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith [hgap a]
  set cost : G.blowUp.Dart → ℝ := Sum.elim D.w fun _ => ε
  have hsum : ∀ L : List G.blowUp.Dart,
      (L.map cost).sum ≤ unblowLength D.w L + ε * L.length := by
    intro L
    induction L with
    | nil => simp [unblowLength_nil]
    | cons x L ih =>
      rcases x with b | p
      · simp only [cost, List.map_cons, List.sum_cons, Sum.elim_inl, unblowLength, unblow_cons_inl,
          List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
        linarith
      · simp only [cost, List.map_cons, List.sum_cons, Sum.elim_inr, unblowLength, unblow_cons_inr,
          List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
        linarith
  obtain ⟨a₂, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun a => ((R a).map cost).sum / D.w a) hne
  set ρ := max (max (Fintype.card G.Dart : ℝ) 1) (((R a₂).map cost).sum / D.w a₂)
  have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have hρ : ρ < g.growth ^ K := by
    refine max_lt (max_lt hcard (one_lt_pow₀ D.one_lt_growth (by omega))) ?_
    rw [div_lt_iff₀ (D.isLength_w.1 a₂)]
    exact (hsum _).trans_lt (hεle a₂)
  set r := ρ ^ ((K : ℝ)⁻¹)
  have hr : r ^ K = ρ := Real.rpow_inv_natCast_pow (zero_le_one.trans hρ1) (by omega)
  refine ⟨r, lt_of_pow_lt_pow_left₀ K (zero_le_one.trans D.one_lt_growth.le) (hr ▸ hρ), ?_⟩
  obtain ⟨r₀, hr₀, hr₀'⟩ := G.blowUp.exists_retraction
  let Rt : C(S, G.blowUp.Space) := r₀.comp (θ.symm : C(_, _))
  have hRe : ∀ z, Rt (e z) = z := fun z =>
    (congrArg r₀ (θ.symm_apply_apply _)).trans (DFunLike.congr_fun hr₀ z)
  have : PathConnectedSpace G.blowUp.Space := Function.Surjective.pathConnectedSpace
    (fun z => ⟨e z, hRe z⟩) Rt.continuous
  let u : G.blowUp.Dart := .inl a₀
  have hconn : ∀ x, ∃ l, G.blowUp.IsWalk u l x := fun x =>
    let ⟨l, hl, _⟩ := exists_walk_homotopic
      (PathConnectedSpace.somePath (Space.mk u 0) (Space.mk x 0))
    ⟨l, hl⟩
  have hsurj : Function.Surjective (map m (Space.mk u 0)) := by
    have he : Function.Surjective (map e (Space.mk u 0)) := by
      obtain ⟨J⟩ : (ContinuousMap.id S).Homotopic (e.comp Rt) := by
        have h1 : ((θ : C(G.blowUp.Thickening, S)).comp ((G.blowUp.toThickening.comp r₀).comp
            (θ.symm : C(S, G.blowUp.Thickening)))).Homotopic
            ((θ : C(G.blowUp.Thickening, S)).comp ((ContinuousMap.id _).comp
              (θ.symm : C(S, G.blowUp.Thickening)))) :=
          (ContinuousMap.Homotopic.refl _).comp (hr₀'.comp (ContinuousMap.Homotopic.refl _))
        rw [show (θ : C(G.blowUp.Thickening, S)).comp
          ((ContinuousMap.id _).comp (θ.symm : C(S, G.blowUp.Thickening))) =
          ContinuousMap.id S from ContinuousMap.ext θ.apply_symm_apply] at h1
        exact h1.symm
      have key : ∀ z, z = Space.mk u 0 → Function.Surjective (map e z) →
          Function.Surjective (map e (Space.mk u 0)) := by
        rintro z rfl h
        exact h
      refine key (Rt (e (Space.mk u 0))) (hRe _) fun b => ?_
      refine ⟨map Rt _ ((fundamentalGroupMulEquivOfPath
        (J.evalAt (e (Space.mk u 0)))).symm b), ?_⟩
      rw [← FundamentalGroup.map_comp_apply,
        FundamentalGroup.map_eq_mulEquivOfPath_evalAt J, FundamentalGroup.map_id_apply]
      exact MulEquiv.apply_symm_apply _ b
    intro b
    obtain ⟨b', rfl⟩ := hj (e (Space.mk u 0)) b
    obtain ⟨c, rfl⟩ := he b'
    exact ⟨c, FundamentalGroup.map_comp_apply j e _ c⟩
  refine loopGrowthLE_of_cost hF H hconn hsurj (cost := cost) ?_
    (Real.one_le_rpow hρ1 (by positivity)) (K := K) (by omega) fun x => ?_
  · rintro (b | p)
    exacts [D.isLength_w.1 b, hε]
  rcases x with b | p
  · refine ⟨R b, hR b, ?_⟩
    show _ ≤ r ^ K * D.w b
    rw [hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (D.isLength_w.1 b).le)
    rw [← div_le_iff₀ (D.isLength_w.1 b)]
    exact hmax b (Finset.mem_univ b)
  · refine ⟨_, (isWalk_singleton (G := G.blowUp) (.inr p)).imageHomotopic.iterate hF H K, ?_⟩
    have hun : unblowLength D.w (gb.wordImage^[K] [.inr p]) = 0 := by
      rw [D.unblowLength_iterate hgb]
      simp [unblowLength, unblow]
    refine (hsum _).trans ?_
    rw [hun, zero_add, hr, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.2 (length_iterate_inr_le hgb p K)).trans
        ((le_max_left _ _).trans (le_max_left _ _))) hε.le

end GluingData

end FatMap

end FatGraph

end Surface

end
