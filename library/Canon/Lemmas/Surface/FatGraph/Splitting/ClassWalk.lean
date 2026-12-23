/-
A split map carries the paths of its classes to paths of its classes.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpComp
import Canon.Lemmas.Surface.FatGraph.Splitting.ChordImage

/-!
# The classes of a split are invariant

An edge path in the expansion along the classes of an invariant system of chords comes from one of
the blown up graph, whose image collapses, up to backtracks and paths at its two ends, to an edge
path in the expansion again.

* `Surface.FatGraph.Cut.above`: the place of a dart on the blown up graph.
* `Surface.FatGraph.FatMap.classDart`, `Surface.FatGraph.FatMap.classTail`: the dart at which the
  image of a dart starts, and the path to it from the image of its place.
* `Surface.FatGraph.FatMap.IsSplit.exists_liftWalk`: the invariance.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {E : Set (G.Dart × ℕ)}

/-- The place of a dart of the graph with loops on the blown up graph. -/
def Cut.above (C : G.Cut) : C.graph.Dart → G.blowUp.Dart
  | .inl a => .inl a
  | .inr (r, true) => .inl r.1
  | .inr (r, false) => .inl (G.σ r.1)

namespace FatMap

/-- The dart at which the image of a dart starts: at a crossed loop the image of the dart after
it, at another one the loop at the image. -/
def classDart (g : FatMap G G) (C : G.Cut) (E : Set (G.Dart × ℕ)) : C.graph.Dart → C.graph.Dart
  | .inl a => .inl (g.base a)
  | .inr (r, _) =>
    if G.IsCrossedCorner E r.1 then .inl (g.base (G.σ r.1))
    else .inr (⟨(C.exists_mem _ (g.base_mem_marked _
      ((G.σ_mem_marked _).2 (C.mem_marked _ r.2)))).choose, (C.exists_mem _ (g.base_mem_marked _
      ((G.σ_mem_marked _).2 (C.mem_marked _ r.2)))).choose_spec.1⟩, true)

/-- The path from the image of the place of a dart to the start of its image, backwards. -/
def classTail (g : FatMap G G) (C : G.Cut) (E : Set (G.Dart × ℕ)) :
    C.graph.Dart → List C.graph.Dart
  | .inl a => C.collapse.wordImage (g.junction (g.first a) (g.first (rep G a)))
  | .inr (r, true) =>
    (if G.IsCrossedCorner E r.1 then [] else [g.classDart C E (.inr (r, true))]) ++
      C.graph.revWalk (C.collapse.wordImage (g.forwardArc (g.first r.1) (g.first (G.σ r.1))))
  | .inr (_, false) => []

/-- A path of the blown up graph over a given one, with an image lifting to the expansion. -/
def Carries (g : FatMap G G) (C : G.Cut) (E : Set (G.Dart × ℕ)) (X : C.graph.Expansion)
    (gb : WalkMap G.blowUp G.blowUp) (p : C.graph.Dart) (l : List C.graph.Dart)
    (q : C.graph.Dart) : Prop :=
  ∃ P m, G.blowUp.IsWalk (C.above p) P (C.above q) ∧
    C.graph.PathEquiv (C.collapse.wordImage P) l ∧
    X.IsLiftWalk (g.classDart C E p) m (g.classDart C E q) ∧
    C.graph.PathEquiv (C.collapse.wordImage (gb.wordImage P))
      (C.graph.revWalk (g.classTail C E p) ++ m ++ g.classTail C E q)

variable {g : FatMap G G} {C : G.Cut} {X : C.graph.Expansion}
  {gb : WalkMap G.blowUp G.blowUp} {p q r : C.graph.Dart} {l l' : List C.graph.Dart}

/-- A dart lies at the vertex of its place. -/
theorem _root_.Surface.FatGraph.Cut.sameVertex_collapse_above (C : G.Cut) (p : C.graph.Dart) :
    C.graph.SameVertex (C.collapse.base (C.above p)) p := by
  rcases p with a | ⟨r, _ | _⟩
  · exact SameVertex.refl _ _
  · exact C.sameVertex_iff.2 (sameVertex_σ r.1).symm
  · exact C.sameVertex_iff.2 (SameVertex.refl G r.1)

/-- The tail of a dart runs from the start of its image to the image of its place. -/
theorem isWalk_classTail (p : C.graph.Dart) :
    C.graph.IsWalk (g.classDart C E p) (g.classTail C E p)
      (C.collapse.base (g.blowUpBase (C.above p))) := by
  have hstart : ∀ (r : {d // d ∈ C.cuts}) (b : Bool),
      C.graph.SameVertex (g.classDart C E (.inr (r, b))) (.inl (g.base (G.σ r.1))) := fun r b => by
    simp only [classDart]
    split_ifs
    · exact SameVertex.refl _ _
    · exact C.sameVertex_iff.2 (C.exists_mem _ (g.base_mem_marked _
        ((G.σ_mem_marked _).2 (C.mem_marked _ r.2)))).choose_spec.2.symm
  rcases p with a | ⟨r, b⟩
  · have h := g.isWalk_junction (g.sameVertex_over (g.sameVertex_first_rep a)).symm
    rw [g.over_first, g.over_first] at h
    exact C.collapse.isWalk_wordImage h
  · have hm := C.mem_marked r.1 r.2
    cases b
    · show C.graph.SameVertex _ (.inl (g.base (rep G (G.σ r.1))))
      rw [rep_of_mem ((G.σ_mem_marked _).2 hm)]
      exact hstart r false
    · have h := g.isWalk_forwardArc
        (g.sameVertex_over (g.sameVertex_first (sameVertex_σ r.1)))
      rw [g.over_first, g.over_first] at h
      have h' := (C.collapse.isWalk_wordImage h).revWalk.congr_start (hstart r true)
      show C.graph.IsWalk _ _ (.inl (g.base (rep G r.1)))
      rw [rep_of_mem hm]
      simp only [classTail]
      refine IsWalk.append ?_ h'
      by_cases hc : G.IsCrossedCorner E r.1
      · rw [if_pos hc]
        exact SameVertex.refl _ _
      · rw [if_neg hc]
        simp only [classDart, if_neg hc]
        refine (isWalk_singleton _).congr_end (C.sameVertex_iff.2 ?_)
        exact SameVertex.refl G _

theorem Carries.append (h : g.Carries C E X gb p l q) (h' : g.Carries C E X gb q l' r) :
    g.Carries C E X gb p (l ++ l') r := by
  obtain ⟨P, m, hP, hl, hm, he⟩ := h
  obtain ⟨P', m', hP', hl', hm', he'⟩ := h'
  refine ⟨P ++ P', m ++ m', hP.append hP', ?_, hm.append hm', ?_⟩
  · rw [WalkMap.wordImage_append]
    exact hl.append hl'
  rw [WalkMap.wordImage_append, WalkMap.wordImage_append]
  refine (he.append he').trans ?_
  simpa only [List.append_assoc] using pathEquiv_append_revWalk_append
    (C.graph.revWalk (g.classTail C E p) ++ m) (g.classTail C E q)
    (m' ++ g.classTail C E r)

theorem Carries.revWalk (h : g.Carries C E X gb p l q) :
    g.Carries C E X gb q (C.graph.revWalk l) p := by
  obtain ⟨P, m, hP, hl, hm, he⟩ := h
  refine ⟨G.blowUp.revWalk P, C.graph.revWalk m, hP.revWalk, ?_, hm.revWalk, ?_⟩
  · rw [WalkMap.wordImage_revWalk]
    exact hl.revWalk
  · rw [WalkMap.wordImage_revWalk, WalkMap.wordImage_revWalk]
    refine he.revWalk.trans (PathEquiv.of_eq ?_)
    rw [FatGraph.revWalk_append, FatGraph.revWalk_append, revWalk_revWalk, List.append_assoc]

namespace IsSplit

variable (hg : g.IsSplit E) (hC : C.IsGood E)
  (hcov : ∀ c ∈ C.cuts, G.IsCrossedCorner E c → ∀ d, G.SameVertex c d → G.IsOverCorner E d)
  (hX : ∀ a b, X.graph.SameVertex (X.lift a) (X.lift b) ↔ C.Related E a b)
  (hw : gb.word = g.blowUpWord)

include hX

omit hX in
theorem classTail_of_mem {a : G.Dart} (ha : a ∈ G.marked) :
    g.classTail C E (.inl a) = [] := by
  show C.collapse.wordImage (g.junction (g.first a) (g.first (rep G a))) = []
  rw [rep_of_mem ha, junction_self]
  rfl

include hg hC hw

/-- The image of the free arc of a forward chord lifts. -/
theorem isLiftWalk_imageArc {a : G.Dart} {s : ℕ} (ha : a ∈ G.marked) (h : (a, s) ∈ E)
    (hs : s ≤ G.valence a) :
    X.IsLiftWalk (.inl (g.base a))
      (C.collapse.wordImage (gb.wordImage (G.circleArc s a)))
      (.inl (g.base ((G.σ ^ s) a))) := by
  have hE := hg.isChordSystem
  have hk := hg.endImage_mem _ h
  have hv := g.sameVertex_over (g.sameVertex_first (sameVertex_σ_pow a s))
  rw [endImage, g.imageKey_of_le (e := (a, s)) ha hs, mateDart_of_le hs, g.over_first] at hk
  rw [IsLexComp.wordImage_circleArc hw ha s (hE.pos_of_mem h) hs, forwardArc_eq, g.over_first]
  have hle := g.arcLen_le_valence hv
  have hend := g.pow_arcLen hv
  rw [g.over_first] at hle hend
  rw [g.over_first] at hend
  rw [← hend]
  exact hC.isLiftWalk_circleArc hE hX hk (g.base_mem_marked a ha) hle

omit hg hC hw in
theorem carries_refl (p : C.graph.Dart) : g.Carries C E X gb p [] p :=
  ⟨[], [], isWalk_refl _, PathEquiv.refl _, (hX _ _).2 Relation.ReflTransGen.refl, by
    simpa using (pathEquiv_revWalk_self (g.classTail C E p)).symm⟩

theorem carries_inl (a : G.Dart) : g.Carries C E X gb (.inl a) [.inl a] (.inl (G.τ a)) := by
  refine ⟨[.inl a], C.collapse.wordImage (g.innerWord a (g.word a).length),
    isWalk_singleton (G := G.blowUp) (.inl a), PathEquiv.refl _, ?_, PathEquiv.of_eq ?_⟩
  · have hlen := List.length_pos_of_ne_nil (g.word_ne_nil a)
    have h := hg.isLiftWalk_innerWord hC hX ((g.word a).length - 1) (by omega) (d := a)
    rw [Nat.sub_add_cancel hlen] at h
    have e : g.base (G.τ a) = G.τ ((g.word a)[(g.word a).length - 1]) := by
      rw [← g.over_first]
      simp [Strand.over, first, g.word_τ, FatGraph.revWalk]
    rw [← e] at h
    exact h
  · show C.collapse.wordImage (gb.word (.inl a) ++ []) = _
    rw [hw, List.append_nil]
    show C.collapse.wordImage (g.edgeWord a) = _
    rw [edgeWord_eq, WalkMap.wordImage_append, WalkMap.wordImage_append]
    show _ = C.graph.revWalk (C.collapse.wordImage _) ++ _ ++ C.collapse.wordImage _
    rw [← WalkMap.wordImage_revWalk, ← g.revWalk_junction_rep a, revWalk_revWalk]

omit hg hC in
theorem carries_loop (r : {d // d ∈ C.cuts}) :
    g.Carries C E X gb (.inr (r, true)) [.inr (r, true)] (.inr (r, false)) := by
  have hm := C.mem_marked r.1 r.2
  refine ⟨[.inr (⟨r.1, hm⟩, true)],
    if G.IsCrossedCorner E r.1 then [] else [g.classDart C E (.inr (r, true))],
    ⟨blowUp_sameVertex_inl_inr hm, blowUp_sameVertex_inr_inl ⟨r.1, hm⟩⟩,
    PathEquiv.of_eq ?_, ?_, ?_⟩
  · show C.collapse.word (.inr (⟨r.1, hm⟩, true)) ++ [] = _
    rw [C.collapse_inr_of_mem (d := ⟨r.1, hm⟩) r.2, List.append_nil]
  · show X.IsLiftWalk (g.classDart C E (.inr (r, true))) _ (g.classDart C E (.inr (r, true)))
    by_cases hc : G.IsCrossedCorner E r.1
    · rw [if_pos hc]
      exact (hX _ _).2 Relation.ReflTransGen.refl
    · rw [if_neg hc]
      simp only [classDart, if_neg hc]
      exact IsWalk.congr_end (Expansion.isLiftWalk_singleton (X := X) _)
        ((hX _ _).2 (Cut.IsGood.related_loop _ false))
  · show C.graph.PathEquiv (C.collapse.wordImage (gb.word (.inr (⟨r.1, hm⟩, true)) ++ [])) _
    rw [hw, List.append_nil]
    show C.graph.PathEquiv (C.collapse.wordImage (g.forwardArc (g.first r.1) (g.first (G.σ r.1))))
      (C.graph.revWalk (g.classTail C E (.inr (r, true))) ++ _ ++ [])
    simp only [classTail]
    rw [FatGraph.revWalk_append, revWalk_revWalk, List.append_nil, List.append_assoc]
    conv_lhs => rw [← List.append_nil (C.collapse.wordImage _)]
    exact (PathEquiv.refl _).append (pathEquiv_revWalk_self _).symm

omit hw in
theorem carries_chord {a : G.Dart} {s : ℕ} (ha : a ∉ G.marked) (h : (a, s) ∈ E) :
    g.Carries C E X gb (.inl a) [] (.inl (G.mateDart (a, s))) := by
  set b := G.mateDart (a, s) with hb
  have hsv : G.SameVertex a b := sameVertex_mateDart (a, s)
  have hbn : b ∉ G.marked := fun h' => ha (hsv.mem_marked.2 h')
  have hE := hg.isChordSystem
  have hne : g.first a ≠ g.first b := by
    intro e
    have hr := (hE.isChordEnd _ h).2
    rw [keyBound_of_notMem ha] at hr
    have e' := g.first_injective e
    rw [hb, mateDart_of_le hr.le] at e'
    exact pow_ne_pow (i := 0) (hE.pos_of_mem h) (show s < 0 + G.valence a by omega) e'
  have hk := hg.endImage_mem _ h
  rw [endImage, g.imageKey_of_notMem (e := (a, s)) ha] at hk
  have hJ := hg.isLiftWalk_junction hC hX (g.sameVertex_first hsv) (fun hm => ha hm.2) hne hk
  rw [g.over_first, g.over_first] at hJ
  refine ⟨[], _, ?_, PathEquiv.refl _, hJ, ?_⟩
  · obtain ⟨n, -, hn⟩ := hsv.exists_pow_lt
    rw [← hn]
    exact blowUp_sameVertex_inl_pow ha n
  show C.graph.PathEquiv [] (C.graph.revWalk (C.collapse.wordImage _) ++ _ ++
    C.collapse.wordImage _)
  rw [← WalkMap.wordImage_revWalk, ← WalkMap.wordImage_append, ← WalkMap.wordImage_append]
  refine C.collapse.pathEquiv_wordImage (l := []) ?_
  have hJ' := g.junction_trans (g.sameVertex_first hsv) (g.sameVertex_first (sameVertex_rep b).symm)
    (fun hm => ha hm.2)
  rw [← rep_eq_rep hsv ha] at hJ' ⊢
  rw [List.append_assoc]
  exact ((PathEquiv.refl _).append hJ').trans (pathEquiv_revWalk_self _) |>.symm

theorem carries_forward {c : G.Dart} (hc : c ∈ C.cuts) {i j : ℕ} (hi : i < G.valence c)
    (hij : i < j) (hj : j ≤ G.valence c) (h : ((G.σ ^ i) (G.σ c), j - i) ∈ E) :
    g.Carries C E X gb ((C.graph.σ ^ i) (.inl (G.σ c))) []
      ((C.graph.σ ^ j) (.inl (G.σ c))) := by
  have hm : ∀ n, (G.σ ^ n) (G.σ c) ∈ G.marked := fun n =>
    ((sameVertex_σ c).trans (sameVertex_σ_pow _ n)).mem_marked.1 (C.mem_marked c hc)
  have hs : j - i ≤ G.valence ((G.σ ^ i) (G.σ c)) := by
    rw [valence_σ_pow, valence_σ]
    omega
  have hend : ∀ n, (G.σ ^ n) ((G.σ ^ i) (G.σ c)) = (G.σ ^ (n + i)) (G.σ c) := fun n => by
    rw [← Equiv.Perm.mul_apply (G.σ ^ n), ← pow_add]
  have harc := hg.isLiftWalk_imageArc hC hX hw (hm i) h hs
  rw [hend, Nat.sub_add_cancel hij.le] at harc
  rw [C.pow_σ_start hc hi]
  rcases eq_or_lt_of_le hj with rfl | hlt
  · have hcr : G.IsCrossedCorner E c := ⟨i, _, hi, by omega, h, by omega⟩
    rw [C.pow_σ_valence hc]
    rw [show (G.σ ^ G.valence c) (G.σ c) = G.σ c by rw [← valence_σ c, σ_pow_valence]] at harc
    refine ⟨G.circleArc (G.valence c - i - 1) ((G.σ ^ i) (G.σ c)),
      C.collapse.wordImage (gb.wordImage
        (G.circleArc (G.valence c - i) ((G.σ ^ i) (G.σ c)))), ?_, PathEquiv.of_eq ?_, ?_, ?_⟩
    · have hwalk := isWalk_circleArc (G.valence c - i - 1) ((G.σ ^ i) (G.σ c))
      rw [hend, show G.valence c - i - 1 + i = G.valence c - 1 by omega,
        pow_valence_sub_one] at hwalk
      exact hwalk
    · exact C.collapse_circleArc_of_lt hc (by omega)
    · show X.IsLiftWalk _ _ (g.classDart C E (.inr (⟨c, hc⟩, true)))
      simp only [classDart, if_pos hcr]
      exact harc
    · rw [classTail_of_mem (hm i)]
      simp only [classTail, if_pos hcr]
      rw [show C.graph.revWalk [] = [] from rfl, List.nil_append, List.nil_append]
      have e : G.circleArc (G.valence c - i) ((G.σ ^ i) (G.σ c)) =
          G.circleArc (G.valence c - i - 1) ((G.σ ^ i) (G.σ c)) ++ G.circleArc 1 c := by
        conv_lhs => rw [show G.valence c - i = G.valence c - i - 1 + 1 by omega]
        rw [circleArc_add, hend, show G.valence c - i - 1 + i = G.valence c - 1 by omega,
          pow_valence_sub_one]
      have e₁ : gb.wordImage (G.circleArc 1 c) =
          g.forwardArc (g.first c) (g.first (G.σ c)) := by
        rw [circleArc, dif_pos (C.mem_marked c hc)]
        show gb.word (.inr (⟨c, C.mem_marked c hc⟩, true)) ++ [] = _
        rw [hw, List.append_nil]
        rfl
      rw [e, WalkMap.wordImage_append, WalkMap.wordImage_append, e₁, List.append_assoc]
      simpa using ((PathEquiv.refl (C.collapse.wordImage (gb.wordImage
        (G.circleArc (G.valence c - i - 1) ((G.σ ^ i) (G.σ c)))))).append
        (pathEquiv_self_revWalk _)).symm
  · rw [C.pow_σ_start hc hlt]
    refine ⟨G.circleArc (j - i) ((G.σ ^ i) (G.σ c)), _, ?_, PathEquiv.of_eq ?_, harc, ?_⟩
    · have hwalk := isWalk_circleArc (j - i) ((G.σ ^ i) (G.σ c))
      rw [hend, Nat.sub_add_cancel hij.le] at hwalk
      exact hwalk
    · exact C.collapse_circleArc_of_lt hc (by omega)
    · rw [classTail_of_mem (hm i), classTail_of_mem (hm j), show C.graph.revWalk [] = [] from rfl,
        List.nil_append, List.append_nil]

include hcov

theorem carries_round {c : G.Dart} (hc : c ∈ C.cuts) :
    g.Carries C E X gb (.inr (⟨c, hc⟩, true)) [] (.inr (⟨c, hc⟩, false)) := by
  have hm : ∀ n, (G.σ ^ n) (G.σ c) ∈ G.marked := fun n =>
    ((sameVertex_σ c).trans (sameVertex_σ_pow _ n)).mem_marked.1 (C.mem_marked c hc)
  have hσ : G.σ c ∈ G.marked := hm 0
  have hN := valence_pos c
  set F := C.collapse.wordImage (gb.wordImage (G.circleArc (G.valence c) (G.σ c))) with hF
  set A := C.collapse.wordImage (g.forwardArc (g.first c) (g.first (G.σ c))) with hA
  have hFA : F = C.collapse.wordImage
      (gb.wordImage (G.circleArc (G.valence c - 1) (G.σ c))) ++ A := by
    rw [hF, hA, show G.valence c = G.valence c - 1 + 1 by omega, circleArc_add,
      pow_valence_sub_one, WalkMap.wordImage_append, WalkMap.wordImage_append,
      Nat.add_sub_cancel]
    congr 2
    rw [circleArc, dif_pos (C.mem_marked c hc)]
    show gb.word (.inr (⟨c, C.mem_marked c hc⟩, true)) ++ [] = _
    rw [hw, List.append_nil]
    rfl
  have hwalk : G.blowUp.IsWalk (C.above (.inr (⟨c, hc⟩, true)))
      (G.blowUp.revWalk (G.circleArc (G.valence c - 1) (G.σ c)))
      (C.above (.inr (⟨c, hc⟩, false))) := by
    have h := (isWalk_circleArc (G.valence c - 1) (G.σ c)).revWalk
    rw [pow_valence_sub_one] at h
    exact h
  have hnil : C.collapse.wordImage
      (G.blowUp.revWalk (G.circleArc (G.valence c - 1) (G.σ c))) = [] := by
    rw [WalkMap.wordImage_revWalk, show C.collapse.wordImage
      (G.circleArc (G.valence c - 1) (G.σ c)) = [] by
        simpa using C.collapse_circleArc_of_lt hc (i := 0) (k := G.valence c - 1) (by omega)]
    rfl
  by_cases hcr : G.IsCrossedCorner E c
  · refine ⟨_, C.graph.revWalk F, hwalk, PathEquiv.of_eq hnil, ?_, ?_⟩
    · simp only [classDart, if_pos hcr]
      refine Expansion.IsLiftWalk.revWalk ?_
      have h := hC.induction hg.isChordSystem hc (hcov c hc hcr) (Q := fun p =>
        X.IsLiftWalk (.inl (g.base (G.σ c)))
          (C.collapse.wordImage (gb.wordImage (G.circleArc p (G.σ c))))
          (.inl (g.base ((G.σ ^ p) (G.σ c))))) ((hX _ _).2 Relation.ReflTransGen.refl)
        fun p s hps hmem hQ => by
          rw [circleArc_add, WalkMap.wordImage_append, WalkMap.wordImage_append,
            Nat.add_comm p s, pow_add, Equiv.Perm.mul_apply]
          exact hQ.append (hg.isLiftWalk_imageArc hC hX hw (hm p) hmem
            (by rw [valence_σ_pow, valence_σ]; omega))
      rwa [show (G.σ ^ G.valence c) (G.σ c) = G.σ c by rw [← valence_σ c, σ_pow_valence]] at h
    · simp only [classTail, if_pos hcr, List.nil_append, List.append_nil, revWalk_revWalk,
        WalkMap.wordImage_revWalk, hFA]
      rw [FatGraph.revWalk_append, ← List.append_assoc]
      exact ((pathEquiv_self_revWalk A).append (PathEquiv.refl _)).symm
  · refine ⟨_, [], hwalk, PathEquiv.of_eq hnil, ?_, ?_⟩
    · simp only [classDart, if_neg hcr]
      exact (hX _ _).2 Relation.ReflTransGen.refl
    · have hloop : F = [g.classDart C E (.inr (⟨c, hc⟩, true))] := by
        rw [hF, IsLexComp.wordImage_circleArc hw hσ _ hN (valence_σ c).ge, forwardArc_eq,
          ← valence_σ c, σ_pow_valence, g.arcLen_self, g.over_first]
        simp only [classDart, if_neg hcr]
        generalize hz : (C.exists_mem (g.base (G.σ c)) (g.base_mem_marked _ hσ)) = z
        obtain ⟨hz₁, hz₂⟩ := z.choose_spec
        rw [show G.steps (g.base (G.σ c)) (g.base (G.σ c)) = G.valence z.choose from
          (valence_eq_of_sameVertex hz₂).symm]
        exact C.collapse_circle hz₁ hz₂.symm
      simp only [classTail, if_neg hcr, List.append_nil, WalkMap.wordImage_revWalk]
      rw [FatGraph.revWalk_append, ← hloop, hFA, revWalk_revWalk, FatGraph.revWalk_append,
        ← List.append_assoc]
      exact ((pathEquiv_self_revWalk A).append (PathEquiv.refl _)).symm

theorem carries_link {p q : C.graph.Dart} (h : C.Link E p q) :
    g.Carries C E X gb p [] q := by
  rcases h with ⟨a, s, ha, has, rfl, rfl⟩ | ⟨c, hc, i, j, hij, rfl, rfl⟩
  · exact hg.carries_chord hC hX ha has
  rcases hij with ⟨hi, hlt, hj, hmem⟩ | ⟨rfl, rfl⟩ | ⟨hcr, rfl, rfl⟩
  · exact hg.carries_forward hC hX hw hc hi hlt hj hmem
  · rw [C.pow_σ_valence hc, C.pow_σ_valence_succ hc]
    exact hg.carries_round hC hcov hX hw hc
  · rw [C.pow_σ_valence_succ hc]
    refine ⟨[], [], isWalk_refl _, PathEquiv.refl _, ?_, ?_⟩
    · show X.IsLiftWalk (.inl (g.base (G.σ c))) [] (g.classDart C E (.inr (⟨c, hc⟩, false)))
      simp only [classDart, if_pos hcr]
      exact (hX _ _).2 Relation.ReflTransGen.refl
    · show C.graph.PathEquiv _ (C.graph.revWalk (g.classTail C E (.inl (G.σ c))) ++ [] ++ [])
      rw [classTail_of_mem ((G.σ_mem_marked _).2 (C.mem_marked c hc))]
      exact PathEquiv.refl _

theorem carries_related {p q : C.graph.Dart} (h : C.Related E p q) :
    g.Carries C E X gb p [] q := by
  induction h with
  | refl => exact carries_refl hX p
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact ih.append (hg.carries_link hC hcov hX hw hs)
    · exact ih.append (hg.carries_link hC hcov hX hw hs).revWalk

omit hcov in
theorem carries_dart : ∀ p, g.Carries C E X gb p [p] (C.graph.τ p)
  | .inl a => hg.carries_inl hC hX hw a
  | .inr (r, true) => carries_loop hX hw r
  | .inr (r, false) => (carries_loop hX hw r).revWalk

/-- **The classes of a split are invariant.** -/
theorem exists_liftWalk {u v : C.graph.Dart} {l : List C.graph.Dart} (h : X.IsLiftWalk u l v) :
    ∃ P m, G.blowUp.IsWalk (C.above u) P (C.above v) ∧
      C.graph.PathEquiv (C.collapse.wordImage P) l ∧
      X.IsLiftWalk (g.classDart C E u) m (g.classDart C E v) ∧
      C.graph.PathEquiv (C.collapse.wordImage (gb.wordImage P))
        (C.graph.revWalk (g.classTail C E u) ++ m ++ g.classTail C E v) := by
  induction l generalizing u with
  | nil => exact hg.carries_related hC hcov hX hw ((hX _ _).1 h)
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := h
    have hl : X.IsLiftWalk (C.graph.τ a) l v := by
      show X.graph.IsWalk (X.lift (C.graph.τ a)) _ _
      rw [X.lift_τ]
      exact h₂
    exact ((hg.carries_related hC hcov hX hw ((hX _ _).1 h₁)).append
      (hg.carries_dart hC hX hw a)).append (ih hl)

end IsSplit

end FatMap

end FatGraph

end Surface

end
