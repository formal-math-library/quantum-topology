import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleSurgery
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MatchedEdges

/-!
# An edge that merges or splits off a local circle

If two local states match one and the same state of another code, the first with one further
circle, and the first runs inside the second, then the edge between their extensions is, through
relabelling, the saddle that merges the further circle into a curve, or the one that splits it off.
-/

namespace Canon.BarNatan

open ComponentData Sum

variable {A N : Type*} [Fintype A] [DecidableEq A] [DecidableEq N]

/-- A tube between two fibres of a labelling joins them. -/
theorem insertComponent_bridge_labelComponents {L : A → N} {deg : N → ℤ} {a a' : A}
    (h : L a ≠ L a') :
    insertComponent (bridge a a') (labelComponents L deg) =
      labelComponents (fun c => if L c = L a' then L a else L c)
        (Function.update deg (L a) (deg (L a) + deg (L a') - 2)) := by
  have hF : IsSeparated (labelComponents L deg) := fun c => (countP_labelComponents L deg c).le
  refine (labelComponents_eq (fun c => ?_) (fun p hp => ?_) fun c => ?_).symm
  · rw [← hF.amalgamate_cons]
    refine countP_amalgamate ⟨⟨({d | L d = L c} : Finset A), deg (L c), 0⟩, ?_, by simp⟩
    exact Multiset.mem_cons_of_mem (mem_labelComponents.2 ⟨c, rfl⟩)
  · rw [← hF.amalgamate_cons] at hp
    refine nonempty_of_mem_amalgamate (fun q hq => ?_) hp
    rcases Multiset.mem_cons.1 hq with rfl | hq
    exacts [⟨a, by simp [bridge]⟩, nonempty_of_mem_labelComponents hq]
  · have hm : ∀ P : N, Meets (bridge a a') ⟨({d | L d = P} : Finset A), deg P, 0⟩ ↔
        P ∈ ({L a, L a'} : Finset N) := by
      intro P
      simp [meets_iff, bridge, eq_comm]
    rw [insertComponent, Multiset.mem_cons]
    by_cases hc : L c ∈ ({L a, L a'} : Finset N)
    · left
      have hL : (if L c = L a' then L a else L c) = L a := by
        rcases Finset.mem_insert.1 hc with e | e
        · simp [e, h]
        · simp [Finset.mem_singleton.1 e]
      have hf : (Finset.univ.image L).val.filter (fun P => P ∈ ({L a, L a'} : Finset N)) =
          ({L a, L a'} : Finset N).val := by
        rw [← Finset.filter_val]
        congr 1
        ext P
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨And.right, fun hP => ⟨?_, hP⟩⟩
        rcases Finset.mem_insert.1 hP with rfl | hP
        exacts [⟨a, rfl⟩, ⟨a', (Finset.mem_singleton.1 hP).symm⟩]
      rw [labelComponents, Multiset.filter_map]
      simp only [Function.comp_def]
      rw [Multiset.filter_congr fun P _ => hm P, hf]
      show _ = bridge a a' + ∑ P ∈ ({L a, L a'} : Finset N), _
      rw [Finset.sum_pair h]
      refine ComponentData.ext ?_ ?_ ?_
      · ext d
        simp only [bridge, add_boundary, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_univ, true_and, hL]
        by_cases hd : L d = L a'
        · simp [hd]
        · simp only [hd, if_false, or_false]
          exact ⟨.inr, fun h' => h'.elim (fun e => e.elim (congrArg L) fun e => absurd
            (congrArg L e) hd) id⟩
      · simp only [add_degree, bridge, hL, Function.update_self]
        ring
      · simp [bridge]
    · right
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp only [hc.2, if_false, Function.update_of_ne hc.1]
      refine Multiset.mem_filter.2 ⟨mem_labelComponents.2 ⟨c, ComponentData.ext ?_ rfl rfl⟩,
        fun hmeet => ?_⟩
      · ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hd : L d = L a'
        · simp [hd, Ne.symm hc.1, Ne.symm hc.2]
        · simp [hd]
      · obtain ⟨d, hd, hd'⟩ := meets_iff.1 hmeet
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd'
        simp only [bridge, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;> simp [h, Ne.symm hc.1] at hd'

namespace Cobordism

variable {n : ℕ}

/-- The curve of a smoothing through a circle or an end, an arc named by the lesser of its
ends. -/
def curveOf (S : Smoothing n) : S.Circle ⊕ Fin n → S.Circle ⊕ Fin n :=
  Sum.map id fun i => min i (S.arc i)

theorem curveOf_end_eq_iff (S : Smoothing n) {i j : Fin n} :
    curveOf S (inr i) = curveOf S (inr j) ↔ i = j ∨ S.arc i = j := by
  simp only [curveOf, Sum.map_inr, inr.injEq]
  constructor
  · intro h
    rcases min_choice i (S.arc i) with e | e <;> rcases min_choice j (S.arc j) with e' | e' <;>
      rw [e, e'] at h
    exacts [.inl h, .inr (by rw [h, S.arc_arc]), .inr h, .inl (S.arc.injective h)]
  · rintro (rfl | rfl)
    · rfl
    · rw [S.arc_arc, min_comm]

theorem curveOf_map {S T : Smoothing n} (f : S.Circle → T.Circle) (hm : T.matching = S.matching)
    (p : S.Circle ⊕ Fin n) : curveOf T (Sum.map f id p) = Sum.map f id (curveOf S p) := by
  rcases p with c | i
  · rfl
  · simp [curveOf, arc_eq_of_matching hm]

theorem capOff_components (S : Smoothing n) (C : Type) [Fintype C] [DecidableEq C] :
    (capOff S C).components =
      labelComponents (A := Atom (S.addCircles C) S)
        (Sum.elim (Sum.map inl id) (inl ∘ curveOf S) :
          Atom (S.addCircles C) S → (S.Circle ⊕ Fin n) ⊕ C)
        (Sum.elim 0 1) := by
  classical
  refine (labelComponents_eq (fun a => (capOff S C).countP_eq_one a) (fun p hp => ?_)
    fun a => ?_).symm
  · rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    · refine Finset.Nonempty.image ?_ _
      rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq
      exacts [⟨inl c, by simp [cylinder]⟩, ⟨inr (inr c), by simp [curtain]⟩]
    · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq
      exact ⟨inl (inr c), by simp [atomMap]⟩
  · refine Multiset.mem_add.2 ?_
    rcases a with (c | c) | (c | i)
    · refine .inl (Multiset.mem_map.2 ⟨cylinder c, Multiset.mem_add.2
        (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ c))), ComponentData.ext ?_ rfl rfl⟩)
      ext d
      rcases d with (d | d) | (d | d) <;> simp [cylinder, atomMap, curveOf, eq_comm]
    · refine .inr (Multiset.mem_map.2 ⟨⟨{inl c}, 1, 0⟩, Multiset.mem_map_of_mem
        (fun c => (⟨{inl c}, 1, 0⟩ : ComponentData (Atom (Smoothing.ofCircles C) Smoothing.empty)))
        (Finset.mem_univ c), ComponentData.ext ?_ rfl rfl⟩)
      ext d
      rcases d with (d | d) | (d | d) <;> simp [atomMap, curveOf, eq_comm]
    · refine .inl (Multiset.mem_map.2 ⟨cylinder c, Multiset.mem_add.2
        (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ c))), ComponentData.ext ?_ rfl rfl⟩)
      ext d
      rcases d with (d | d) | (d | d) <;> simp [cylinder, atomMap, curveOf, eq_comm]
    · have hlt : min i (S.arc i) < S.arc (min i (S.arc i)) := by
        rcases lt_or_gt_of_ne (S.arc_ne i) with h | h
        · rw [min_eq_right h.le, S.arc_arc]; exact h
        · rw [min_eq_left h.le]; exact h
      refine .inl (Multiset.mem_map.2 ⟨curtain (min i (S.arc i)), Multiset.mem_add.2
        (.inr (Multiset.mem_map_of_mem _ (by simpa using hlt))),
        ComponentData.ext ?_ rfl rfl⟩)
      · ext d
        refine Iff.trans ?_ Finset.mem_filter.symm
        rw [and_iff_right (Finset.mem_univ d)]
        rcases d with (d | d) | (d | d)
        · simp [curtain, atomMap, curveOf]
        · simp [curtain, atomMap, curveOf]
        · simp [curtain, atomMap, curveOf]
        · show _ ↔ (inl (curveOf S (inr d)) : (S.Circle ⊕ Fin n) ⊕ C) = inl (curveOf S (inr i))
          rw [inl.injEq, curveOf_end_eq_iff]
          simp only [curtain, atomMap, ComponentData.map_boundary, Finset.image_insert,
            Finset.image_singleton, Sum.map_inr, id_eq, Finset.mem_insert, Finset.mem_singleton,
            inr.injEq]
          rcases min_choice i (S.arc i) with e | e <;> rw [e]
          · exact ⟨fun h => h.elim .inl fun h => .inr (by rw [h, S.arc_arc]),
              fun h => h.imp id fun h => by rw [← h, S.arc_arc]⟩
          · rw [S.arc_arc]
            exact ⟨fun h => h.elim (fun h => .inr (by rw [h, S.arc_arc])) .inl,
              fun h => h.elim .inr fun h => .inl (by rw [← h, S.arc_arc])⟩

theorem mergeAt_components (S : Smoothing n) (x : S.Circle ⊕ Fin n) :
    (mergeAt S x).components =
      labelComponents (A := Atom (S.addCircles Unit) S)
        (Sum.elim (Sum.elim inl fun _ => curveOf S x) (curveOf S) :
          Atom (S.addCircles Unit) S → S.Circle ⊕ Fin n)
        (fun P => if P = curveOf S x then -1 else 0) := by
  have hx : (Sum.elim (Sum.map inl id) (inl ∘ curveOf S) :
      Atom (S.addCircles Unit) S → (S.Circle ⊕ Fin n) ⊕ Unit)
      (Sum.elim (inl ∘ inl) (inr ∘ inr) x) = inl (curveOf S x) := by
    rcases x with c | i <;> rfl
  show insertComponent _ (capOff S Unit).components = _
  rw [capOff_components, insertComponent_bridge_labelComponents (by rw [hx]; exact inl_ne_inr),
    hx]
  conv_lhs => rw [← Multiset.map_id' (labelComponents _ _)]
  refine (Multiset.map_congr rfl fun p _ =>
    (ComponentData.ext (by simp) rfl rfl : p = p.map id)).trans ?_
  refine map_labelComponents (m := id) Function.bijective_id (fun a c => ?_) fun a => ?_
  · rcases a with (a | a) | a <;> rcases c with (c | c) | c <;> simp [eq_comm]
  · rcases a with (a | a) | a <;> simp [Function.update_apply, eq_comm]
    split_ifs <;> simp_all

end Cobordism

end Canon.BarNatan

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan BarNatan.Cobordism

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {S T : Finset (Fin D.numCrossings)}

theorem sweepClass_comm (S T : Finset (Fin D.numCrossings)) :
    D.sweepClass S T = D.sweepClass T S := by
  funext K
  ext z
  rw [mem_sweepClass, mem_sweepClass, sweepSetoid_comm]

/-- The surface from the second state to the first is the one from the first to the second turned
upside down, with the crossings changed back. -/
theorem sweepComponents_eq_flip (hD : D.IsPlanar) (S T : Finset (Fin D.numCrossings)) :
    sweepComponents hD T S =
      (labelComponents (atomPiece hD S T) (pieceDegree (S \ T))).map
        (ComponentData.map flipAtom) := by
  have hflip : ∀ a : Atom (stateSmoothing hD S) (stateSmoothing hD T),
      atomPiece hD T S (flipAtom a) = atomPiece hD S T a := by
    have hsource : ∀ B B' c, atomPiece hD B B' (inl c) =
        Sum.map (fun K => D.sweepClass B B' K.1) id c := fun _ _ _ => rfl
    have htarget : ∀ B B' c, atomPiece hD B B' (inr (inl c)) =
        Sum.map (fun K => D.sweepClass B B' K.1) id c := fun _ _ _ => rfl
    rintro (c | c | i)
    · exact (htarget T S c).trans ((sweepClass_comm T S ▸ rfl :
        Sum.map (fun K => D.sweepClass T S K.1) id c =
          Sum.map (fun K => D.sweepClass S T K.1) id c).trans (hsource S T c).symm)
    · exact (hsource T S c).trans ((sweepClass_comm T S ▸ rfl :
        Sum.map (fun K => D.sweepClass T S K.1) id c =
          Sum.map (fun K => D.sweepClass S T K.1) id c).trans (htarget S T c).symm)
    · exact congrArg inl (congrFun (sweepClass_comm T S) _)
  refine (sweepComponents_eq_labelComponents hD T S).trans
    (BarNatan.map_labelComponents (m := flipAtom)
      ⟨flipAtom_injective, fun a => ⟨flipAtom a, flipAtom_flipAtom a⟩⟩
      (fun a c => ?_) fun a => ?_).symm
  · rw [hflip, hflip]
  · rw [hflip]

/-- The pieces swept by a state inside another are the curves of the other. -/
theorem atomPiece_eq_iff_curveOf (hD : D.IsPlanar) (h : D.stateSetoid S ≤ D.stateSetoid T)
    (p q : (stateSmoothing hD T).Circle ⊕ Fin b) :
    atomPiece hD S T (inr p) = atomPiece hD S T (inr q) ↔
      curveOf (stateSmoothing hD T) p = curveOf (stateSmoothing hD T) q := by
  have hs : D.sweepSetoid S T = D.stateSetoid T := sup_eq_right.2 h
  have hK : ∀ K : {K // K ∈ D.circleSet T}, ∃ x, K.1 = closureUnder D.edge (D.smoothPartner T) x ∧
      (∀ i, ¬D.stateSetoid T x (inr i)) ∧
      atomPiece hD S T (inr (inl (inl K))) = inl (D.sweepClass S T {x}) := fun K => by
    obtain ⟨x, e, hx⟩ := mem_circleSet_iff.1 K.2
    exact ⟨x, e, hx, congrArg inl
      ((congrArg (D.sweepClass S T) e).trans (sweepClass_closureUnder (.inr rfl) x))⟩
  rcases p with (K | k) | i <;> rcases q with (K' | k') | j
  · obtain ⟨x, e, -, h₁⟩ := hK K
    obtain ⟨x', e', -, h₂⟩ := hK K'
    rw [h₁, h₂, inl.injEq, sweepClass_singleton_eq_iff, hs]
    refine ⟨fun hxx => congrArg (inl ∘ inl) (Subtype.ext ?_), fun hKK => ?_⟩
    · rw [e, e', closure_eq_of_stateSetoid hxx]
    · have hKK' : K.1 = K'.1 := by
        obtain rfl := inl_injective (inl_injective hKK)
        rfl
      rw [← mem_stateClass_iff, ← e, hKK', e', mem_stateClass_iff]
  · exact iff_of_false inl_ne_inr fun e => inl_ne_inr (inl_injective e)
  · obtain ⟨x, -, hx, h₁⟩ := hK K
    rw [h₁, atomPiece_end, inl.injEq, sweepClass_singleton_eq_iff, hs]
    exact iff_of_false (hx j) inl_ne_inr
  · exact iff_of_false inr_ne_inl fun e => inr_ne_inl (inl_injective e)
  · exact ⟨fun e => congrArg (inl ∘ inr) (inr_injective e),
      fun e => congrArg inr (inr_injective (inl_injective e))⟩
  · exact iff_of_false inr_ne_inl inl_ne_inr
  · obtain ⟨x, -, hx, h₁⟩ := hK K'
    rw [h₁, atomPiece_end, inl.injEq, sweepClass_singleton_eq_iff, hs]
    exact iff_of_false (fun e => hx i (Setoid.symm' _ e)) inr_ne_inl
  · exact iff_of_false inl_ne_inr inr_ne_inl
  · rw [atomPiece_end, atomPiece_end, inl.injEq, sweepClass_singleton_eq_iff, hs,
      curveOf_end_eq_iff, stateSmoothing_arc, stateOtherEnd_eq_iff, stateJoins_iff]
    exact ⟨fun h => (em (i = j)).imp id fun hne => ⟨hne, h⟩,
      fun h => h.elim (fun e => e ▸ Setoid.refl' _ _) And.right⟩

namespace LocalMatch

variable {O : Type} [Fintype O] [DecidableEq O] {o : O ↪ Fin D.numCrossings}
  {o' : O ↪ Fin D'.numCrossings} {σ τ : Finset (Fin D.numCrossings)}
  {σ' : Finset (Fin D'.numCrossings)} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
  (M : LocalMatch D D' o o' σ σ' Unit) (M₁ : LocalMatch D D' o o' τ σ' Empty)

/-- The further circle of the first local state and the curve of the crossing `c` become one in
the second, inside which the first runs, and the other local circles correspond. -/
structure IsMerge (c : Fin D.numCrossings) (y : D.Place) : Prop where
  le : D.localSetoid o σ ≤ D.localSetoid o τ
  mem : ∃ K, M.circles (inl K) = inr () ∧ y ∈ K.1
  changed : D.localSetoid o τ y (inl (c, 0))
  circles_le : ∀ z z', M.circles z = inl z' →
    Sum.LiftRel (fun K K₁ => K.1 ⊆ K₁.1) Eq z (M₁.circles.symm (inl z'))

/-- The curve of the matched state through a place. -/
noncomputable def curveAt (B : Finset O) (y : D.Place) :
    (stateSmoothing hD' (D'.joinState o' σ' B)).Circle ⊕ Fin b :=
  Sum.map (M₁.circleEquiv₀ hD hD' B) id (stateAtom hD (D.joinState o τ B) y)

variable {c : Fin D.numCrossings} {y : D.Place}

/-- The pieces between the two extensions are those of the merging saddle. -/
theorem IsMerge.map_labelComponents (h : IsMerge M M₁ c y) (B : Finset O) :
    (labelComponents (atomPiece hD (D.joinState o σ B) (D.joinState o τ B))
        (pieceDegree {c})).map
        (ComponentData.map (atomMap
          (S := (stateSmoothing hD' (D'.joinState o' σ' B)).addCircles Unit)
          (T := stateSmoothing hD' (D'.joinState o' σ' B))
          (M.circleEquiv hD hD' B) (M₁.circleEquiv₀ hD hD' B) id)) =
      (mergeAt (stateSmoothing hD' (D'.joinState o' σ' B))
        (M₁.curveAt hD hD' B y)).components := by
  set S := D.joinState o σ B
  set T := D.joinState o τ B
  set S' := stateSmoothing hD' (D'.joinState o' σ' B)
  rw [mergeAt_components]
  have hle : D.stateSetoid S ≤ D.stateSetoid T :=
    stateSetoid_le_of_generated M.outer B (h.le.trans (localSetoid_le_stateSetoid B))
      fun u v h' => pairSetoid_le_stateSetoid M₁.outer B h'
  let μ : (stateSmoothing hD T).Circle ⊕ Fin b → S'.Circle ⊕ Fin b :=
    Sum.map (M₁.circleEquiv₀ hD hD' B) id
  have hμ : Function.Injective μ :=
    (M₁.circleEquiv₀ hD hD' B).injective.sumMap Function.injective_id
  have hcurve : ∀ p q, atomPiece hD S T (inr p) = atomPiece hD S T (inr q) ↔
      curveOf S' (μ p) = curveOf S' (μ q) := fun p q => by
    rw [atomPiece_eq_iff_curveOf hD hle, curveOf_map _ (M₁.matching_eq hD hD' B),
      curveOf_map _ (M₁.matching_eq hD hD' B), hμ.eq_iff]
  have hK : ∀ (K₁ : {K // K ∈ D.localCircleSet o τ}) (x : D.Place), x ∈ K₁.1 →
      atomPiece hD S T (inr (inl (D.circleMap o τ hD M₁.outer M₁.outerRel_eq B (inr (inl K₁))))) =
        inl (D.sweepClass S T {x}) := by
    rintro ⟨_, hK₁⟩ x hx
    obtain ⟨x₁, rfl, hx₁⟩ := mem_localCircleSet.1 hK₁
    rw [mem_localClass_iff] at hx
    refine congrArg inl (((congrArg (D.sweepClass S T)
      (closureUnder_eq_of_closed M₁.outer B hx₁).symm).trans
        (sweepClass_closureUnder (.inr rfl) x₁)).trans ?_)
    exact sweepClass_singleton_eq_iff.2
      ((le_sup_right : D.stateSetoid T ≤ _) (localSetoid_le_stateSetoid B hx))
  have hrep : ∀ a, ∃ p, atomPiece hD S T a = atomPiece hD S T (inr p) ∧
      (Sum.elim (Sum.elim inl fun _ => curveOf S' (M₁.curveAt hD hD' B y)) (curveOf S') :
        Atom (S'.addCircles Unit) S' → S'.Circle ⊕ Fin b)
        (atomMap (S := S'.addCircles Unit) (T := S') (M.circleEquiv hD hD' B)
          (M₁.circleEquiv₀ hD hD' B) id a) = curveOf S' (μ p) := by
    rintro (s | p)
    · obtain ⟨q, rfl⟩ := (circleMap_bijective hD M.outer M.outerRel_eq B).2 s
      rcases q with ⟨q, hq⟩ | z
      · induction q using Quotient.inductionOn with | _ w => ?_
        refine ⟨inl (D.circleMap o τ hD M₁.outer M₁.outerRel_eq B (inl ⟨_, hq⟩)),
          congrArg inl ((sweepClass_closureUnder (.inl rfl) _).trans
            (sweepClass_closureUnder (.inr rfl) _).symm), ?_⟩
        simp only [atomMap, μ, Sum.map_inl, M.circleEquiv_outer, M₁.circleEquiv₀_outer]
        rfl
      · rcases hz : M.circles z with z' | u
        · refine ⟨inl (D.circleMap o τ hD M₁.outer M₁.outerRel_eq B
            (inr (M₁.circles.symm (inl z')))), ?_, ?_⟩
          · have hr := h.circles_le z z' hz
            generalize M₁.circles.symm (inl z') = z₁ at hr
            cases hr with
            | @inl K K₁ hKK =>
              obtain ⟨x, hKx, hx⟩ := mem_localCircleSet.1 K.2
              rw [hK K₁ x (hKK (hKx ▸ (D.mem_localClass_iff o σ).2 (.refl _)))]
              refine congrArg inl ?_
              show D.sweepClass S T K.1 = _
              rw [hKx, ← closureUnder_eq_of_closed M.outer B hx]
              exact sweepClass_closureUnder (.inl rfl) x
            | inr e => subst e; rfl
          · simp only [atomMap, μ, Sum.map_inl, M.circleEquiv_local, hz, M₁.circleEquiv₀_local,
              Equiv.apply_symm_apply]
            rfl
        · obtain ⟨K, hKu, hy⟩ := h.mem
          obtain rfl : z = inl K := M.circles.injective (hz.trans hKu.symm)
          refine ⟨stateAtom hD T y, ?_, ?_⟩
          · rw [atomPiece_stateAtom_target]
            refine congrArg inl ?_
            show D.sweepClass S T K.1 = _
            obtain ⟨x, hKx, hx⟩ := mem_localCircleSet.1 K.2
            rw [hKx, ← closureUnder_eq_of_closed M.outer B hx]
            refine (sweepClass_closureUnder (.inl rfl) x).trans (sweepClass_singleton_eq_iff.2 ?_)
            rw [hKx, mem_localClass_iff] at hy
            exact (le_sup_left : D.stateSetoid S ≤ _) (localSetoid_le_stateSetoid B hy)
          · simp only [atomMap, Sum.map_inl, M.circleEquiv_local, hz]
            rfl
    · exact ⟨p, rfl, (congrArg _ (Sum.map_inr _ _ p)).trans (Sum.elim_inr _ _ _)⟩
  refine BarNatan.map_labelComponents ((M.circleEquiv hD hD' B).sumCongr
    ((M₁.circleEquiv₀ hD hD' B).sumCongr (Equiv.refl _))).bijective (fun a a' => ?_) fun a => ?_
  · obtain ⟨p, h₁, h₂⟩ := hrep a
    obtain ⟨q, h₃, h₄⟩ := hrep a'
    rw [h₁, h₂, h₃, h₄, hcurve]
  · obtain ⟨p, h₁, h₂⟩ := hrep a
    have hy : inl (D.sweepClass S T {inl (c, 0)}) =
        atomPiece hD S T (inr (stateAtom hD T y)) := by
      rw [atomPiece_stateAtom_target]
      exact congrArg inl (sweepClass_singleton_eq_iff.2 (Setoid.symm' _
        ((le_sup_right : D.stateSetoid T ≤ _) (localSetoid_le_stateSetoid B h.changed))))
    have hiff : atomPiece hD S T (inr p) = inl (D.sweepClass S T {inl (c, 0)}) ↔
        curveOf S' (μ p) = curveOf S' (M₁.curveAt hD hD' B y) := by
      rw [hy, hcurve]
      rfl
    rw [h₁, h₂, if_congr hiff.symm rfl rfl]
    rcases hP : atomPiece hD S T (inr p) with C | k
    · obtain ⟨x, rfl⟩ := exists_eq_sweepClass hD hP
      have hmem : inl (c, 0) ∈ D.sweepClass S T {x} ↔
          (inl (D.sweepClass S T {x}) : Finset D.Place ⊕ Fin D.numFreeCircles) =
            inl (D.sweepClass S T {inl (c, 0)}) := by
        rw [inl.injEq, sweepClass_singleton_eq_iff, mem_sweepClass]
        simp
      simp only [pieceDegree, Sum.elim_inl, Finset.filter_singleton, hmem]
      split_ifs <;> simp
    · simp [pieceDegree]

/-- An edge that merges the further circle. -/
theorem IsMerge.relabel_comp_mergeAt (h : IsMerge M M₁ c y) (hc : τ \ σ = {c}) {B : Finset O}
    (hB : D.joinState o σ B ⋖ D.joinState o τ B) :
    (M.relabel hD hD' B).comp
        (mergeAt (stateSmoothing hD' (D'.joinState o' σ' B)) (M₁.curveAt hD hD' B y)) =
      (stateSaddle hD hB).comp (M₁.relabel₀ hD hD' B) := by
  refine Cobordism.relabel_comp_eq
    (S' := (stateSmoothing hD' (D'.joinState o' σ' B)).addCircles Unit)
    (T' := stateSmoothing hD' (D'.joinState o' σ' B)) (M.circleEquiv hD hD' B)
    (M.matching_eq hD hD' B)
    (M₁.circleEquiv₀ hD hD' B) (M₁.matching_eq hD hD' B) (stateSaddle hD hB) _ ?_
  rw [← h.map_labelComponents hD hD' M M₁ B]
  show _ = (sweepComponents hD _ _).map _
  rw [sweepComponents_eq_labelComponents, joinState_sdiff M.outer M₁.outer, hc]
  simp

/-- An edge that splits off the further circle. -/
theorem IsMerge.relabel_comp_splitAt (h : IsMerge M M₁ c y) (hc : σ \ τ = {c}) {B : Finset O}
    (hB : D.joinState o τ B ⋖ D.joinState o σ B) :
    (M₁.relabel₀ hD hD' B).comp
        (splitAt (stateSmoothing hD' (D'.joinState o' σ' B)) (M₁.curveAt hD hD' B y)) =
      (stateSaddle hD hB).comp (M.relabel hD hD' B) := by
  refine Cobordism.relabel_comp_eq
    (S' := stateSmoothing hD' (D'.joinState o' σ' B))
    (T' := (stateSmoothing hD' (D'.joinState o' σ' B)).addCircles Unit)
    (M₁.circleEquiv₀ hD hD' B) (M₁.matching_eq hD hD' B)
    (M.circleEquiv hD hD' B) (M.matching_eq hD hD' B) (stateSaddle hD hB) _ ?_
  rw [← mergeAt_flip, flip_components, ← h.map_labelComponents hD hD' M M₁ B]
  show _ = (sweepComponents hD _ _).map _
  rw [sweepComponents_eq_flip, joinState_sdiff M₁.outer M.outer, hc, Multiset.map_map,
    Multiset.map_map]
  simp only [Finset.sdiff_self, Finset.map_empty, Finset.empty_union]
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, ComponentData.map_map]
  congr 1
  funext a
  rcases a with a | a | a <;> rfl

end LocalMatch

end Canon.UnorientedVirtualTangleDiagram
