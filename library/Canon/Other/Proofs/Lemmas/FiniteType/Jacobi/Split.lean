import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.ChordWord
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Space

/-!
# Chord diagrams span the closed Jacobi diagrams

An internal vertex next to the skeleton is split into two neighbouring vertices of the skeleton, so
by STU every closed diagram is a combination of diagrams without internal vertices, and these are
the diagrams of chord words.
-/

namespace Canon.FiniteType

namespace JacobiDiagram

variable {X : Skeleton} {C : Type*}

/-- In a diagram without legs some edge runs from an internal vertex to the skeleton, if there is
an internal vertex and no closed component. -/
theorem exists_mate_eq_pointEnd (D : JacobiDiagram X Empty) (h : D.HasNoClosedComponent)
    (hv : 0 < D.numVertices) : ∃ w i x p, D.mate (vertexEnd w i) = pointEnd x p := by
  obtain ⟨b, hb⟩ := h ⟨0, hv⟩
  suffices ∀ {a c : D.Ends}, D.Reach a c → a.isLeft → c.isRight →
      ∃ w i b, D.mate (vertexEnd w i) = .inr b by
    obtain ⟨w, i, ⟨x, p⟩ | j, he⟩ := this hb rfl rfl
    · exact ⟨w, i, x, p, he⟩
    · exact (D.colour j).elim
  intro a c hac
  induction hac with
  | refl => intro h h'; rcases a with a | a <;> simp at h h'
  | @tail p q _ hpq ih =>
    intro hl hr
    rcases p with ⟨w, i⟩ | p
    · rcases q with q | q
      · simp at hr
      · rcases hpq with hm | ⟨_, _, _, -, hq⟩
        · exact ⟨w, i, q, hm⟩
        · simp at hq
    · exact ih hl rfl

variable {D : JacobiDiagram X C} {v : ℕ} (hv : D.numVertices = v + 1) (w : Fin D.numVertices)
  (i : Fin 3) (x : X.Component) (p : Fin (D.numPoints x))

/-- The ends off the edge from the end `i` of `w` to the point `p` of the component `x`. -/
abbrev SplitEnds : Type :=
  {a : D.Ends // a ≠ vertexEnd w i ∧ a ≠ pointEnd x p}

/-- The ends of the diagram in which the vertex `w` is split at the point `p`. -/
def splitEnd : SplitEnds w i x p →
    End v (fun y => if y = x then D.numPoints y + 1 else D.numPoints y) D.numLegs
  | ⟨.inl (u, j), _⟩ =>
    if h : u = w then
      if j = i + 1 then pointEnd x ⟨p + 1, by simp only [if_true]; omega⟩
      else pointEnd x ⟨p, by simp only [if_true]; omega⟩
    else vertexEnd ⟨if u < w then u else u - 1, by
      have := u.2; have := w.2; have := Fin.val_ne_of_ne h
      simp only [Fin.lt_def]
      split_ifs <;> omega⟩ j
  | ⟨.inr (.inl ⟨y, q⟩), _⟩ =>
    pointEnd y ⟨if y = x ∧ (p : ℕ) < q then q + 1 else q, by
      have := q.2
      split_ifs <;> first | omega | (simp_all; try omega)⟩
  | ⟨.inr (.inr l), _⟩ => legEnd l

theorem splitEnd_bijective :
    Function.Bijective (splitEnd hv w i x p) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · have key : ∀ q q' : Σ y, Fin (D.numPoints y), q.1 = q'.1 → (q.2 : ℕ) = q'.2 → q = q' := by
      rintro ⟨y, j⟩ ⟨y', j'⟩ (e : y = y') h
      subst e
      exact congrArg (Sigma.mk y) (Fin.ext h)
    have hp : ∀ y (q : Fin (D.numPoints y)),
        (pointEnd y q : D.Ends) ≠ pointEnd x p → y = x → (q : ℕ) ≠ p := fun y q hne hy hq =>
      hne (congrArg (Sum.inr ∘ Sum.inl) (key ⟨y, q⟩ ⟨x, p⟩ hy hq))
    rintro ⟨(⟨u, j⟩ | ⟨y, q⟩ | l), h₁, h₂⟩ ⟨(⟨u', j'⟩ | ⟨y', q'⟩ | l'), h₁', h₂'⟩ he <;>
      apply Subtype.ext <;> replace he := congrArg endVal he <;>
      simp only [splitEnd] at he
    all_goals (try split_ifs at he)
    all_goals simp [endVal, Fin.ext_iff] at he
    all_goals simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, not_and] at h₁ h₁'
    all_goals (try have hq := hp _ _ h₂)
    all_goals (try have hq' := hp _ _ h₂')
    all_goals first
      | grind
      | (refine congrArg (Sum.inr ∘ Sum.inl) (key ⟨_, _⟩ ⟨_, _⟩ ?_ ?_) <;> grind)
  · have hS : Fintype.card (SplitEnds w i x p) + 2 = Fintype.card D.Ends := by
      have hne : (vertexEnd w i : D.Ends) ≠ pointEnd x p := by simp
      rw [Fintype.card_subtype, ← Finset.card_univ (α := D.Ends),
        ← Finset.card_pair hne, ← Finset.card_union_of_disjoint]
      · congr 1
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, iff_true]
        tauto
      · simp [Finset.disjoint_left]
    have hk : ∑ y, (if y = x then D.numPoints y + 1 else D.numPoints y) =
        ∑ y, D.numPoints y + 1 := by
      rw [show (∑ y, if y = x then D.numPoints y + 1 else D.numPoints y) =
        ∑ y, (D.numPoints y + if y = x then 1 else 0) from
          Finset.sum_congr rfl fun y _ => by split_ifs <;> simp]
      simp [Finset.sum_add_distrib]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin] at hS ⊢
    omega

/-- The edges other than the one from the end `i` of `w` to the point `p`. -/
def splitMate (h : D.mate (vertexEnd w i) = pointEnd x p) (a : SplitEnds w i x p) :
    SplitEnds w i x p :=
  ⟨D.mate a.1, fun e => a.2.2 (by rw [← D.mate_mate a.1, e, h]),
    fun e => a.2.1 (by rw [← D.mate_mate a.1, e, ← h, D.mate_mate])⟩

/-- The diagram in which the internal vertex `w` is split into two points at `p`: the inverse of
merging. -/
def splitPoint (h : D.mate (vertexEnd w i) = pointEnd x p) : JacobiDiagram X C :=
  ofBijection D.colour (splitMate w i x p h)
    (fun a => Subtype.ext (D.mate_mate a.1))
    (fun a e => D.mate_ne a.1 (congrArg Subtype.val e))
    (splitEnd hv w i x p) (splitEnd_bijective hv w i x p)

theorem lt_numPoints_splitPoint (h : D.mate (vertexEnd w i) = pointEnd x p) :
    (p : ℕ) + 1 < (splitPoint hv w i x p h).numPoints x := by
  show _ < if x = x then D.numPoints x + 1 else _
  simp

/-- Merging the two new points gives the diagram back, every point keeping its place. -/
theorem exists_iso_mergePoints_splitPoint (h : D.mate (vertexEnd w i) = pointEnd x p) :
    ∃ e : ((splitPoint hv w i x p h).mergePoints x p
      (lt_numPoints_splitPoint hv w i x p h)).Iso D, e.pointPerm = fun _ => 1 := by
  let T := splitPoint hv w i x p h
  let hp := lt_numPoints_splitPoint hv w i x p h
  let σ : Fin (v + 1) ≃ Fin D.numVertices :=
    (finSuccEquiv' (Fin.last v)).trans
      ((finSuccEquiv' (Fin.cast hv w)).symm.trans (finCongr hv.symm))
  have hσ : σ (Fin.last v) = w := by
    simp [σ, finSuccEquiv'_at, finSuccEquiv'_symm_none]
  have hσ' : ∀ u : Fin v, (σ u.castSucc : ℕ) = if (u : ℕ) < w then (u : ℕ) else u + 1 := by
    intro u
    simp only [σ, Equiv.trans_apply]
    rw [← Fin.succAbove_last, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
    simp [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp
  refine ⟨Iso.ofParamRotate σ (fun u : Fin (v + 1) => if u = Fin.last v then i else 0) ?_
    (Equiv.refl (Fin D.numLegs)) (fun _ => rfl)
    (Sum.map (splitMate w i x p h) Fin.rev)
    (T.mergeEnd x p hp ∘ Sum.map (splitEnd hv w i x p) id)
    ((T.mergeEnd_bijective x p hp).2.comp
      ((splitEnd_bijective hv w i x p).2.sumMap Function.surjective_id))
    (Sum.elim Subtype.val ![vertexEnd w i, pointEnd x p]) ?_ ?_ ?_, rfl⟩
  · funext y
    show (if y = x then (if y = x then D.numPoints y + 1 else D.numPoints y) - 1
      else (if y = x then D.numPoints y + 1 else D.numPoints y)) = D.numPoints y
    split_ifs <;> simp
  · intro e
    refine (T.mate_mergePoints x p hp _).trans (congrArg _ ?_)
    rcases e with a | e
    · exact congrArg Sum.inl (mate_ofBijection ..)
    · rfl
  · rintro (a | e)
    · rfl
    · fin_cases e
      · exact h
      · exact (congrArg D.mate h.symm).trans (D.mate_mate _)
  · intro e
    show relabelEnd σ (fun u : Fin (v + 1) => if u = Fin.last v then i else 0) _
      (fun y => (1 : Equiv.Perm (Fin _))) (Equiv.refl (Fin D.numLegs))
      (T.mergeEnd x p hp (Sum.map (splitEnd hv w i x p) id e)) = _
    have hlast : ∀ j : Fin 3, relabelEnd σ (fun u : Fin (v + 1) => if u = Fin.last v then i else 0)
        (k := fun y => if y = x then T.numPoints y - 1 else T.numPoints y)
        (k' := D.numPoints) (funext fun y => by
          show (if y = x then (if y = x then D.numPoints y + 1 else D.numPoints y) - 1
            else (if y = x then D.numPoints y + 1 else D.numPoints y)) = _
          split_ifs <;> simp)
        (fun y => (1 : Equiv.Perm (Fin _))) (Equiv.refl (Fin D.numLegs))
        (vertexEnd (Fin.last v) j) = vertexEnd w (j + i) := fun j => by
      simp [relabelEnd, hσ]
    rcases e with ⟨(⟨u, j⟩ | ⟨y, q⟩ | l), h₁, h₂⟩ | e
    · by_cases hu : u = w
      · subst hu
        have hj : j = i + 1 ∨ j = i + 2 := by
          have : ∀ i j : Fin 3, j ≠ i → j = i + 1 ∨ j = i + 2 := by decide
          exact this i j fun e => h₁ (by rw [e])
        rcases hj with rfl | rfl
        · have e1 : T.mergeEnd x p hp (.inl (splitEnd hv u i x p ⟨_, h₁, h₂⟩)) =
              vertexEnd (Fin.last v) 1 := by
            simp only [splitEnd, dite_true, if_true]
            exact (dif_neg (by simp)).trans (dif_pos ⟨rfl, rfl⟩)
          refine ((congrArg _ e1).trans (hlast 1)).trans ?_
          rw [add_comm]
          rfl
        · have e1 : T.mergeEnd x p hp (.inl (splitEnd hv u i x p ⟨_, h₁, h₂⟩)) =
              vertexEnd (Fin.last v) 2 := by
            have hne : ∀ i : Fin 3, i + 2 ≠ i + 1 := by decide
            simp only [splitEnd, dite_true, if_neg (hne i)]
            exact dif_pos ⟨rfl, rfl⟩
          refine ((congrArg _ e1).trans (hlast 2)).trans ?_
          rw [add_comm]
          rfl
      · apply endVal_injective
        have := Fin.val_ne_of_ne hu
        refine (congrArg (fun z => endVal (relabelEnd _ _ _ _ _ (T.mergeEnd x p hp (.inl z))))
          (show splitEnd hv w i x p ⟨_, h₁, h₂⟩ = vertexEnd _ j from dif_neg hu)).trans ?_
        refine congrArg Sum.inl (Prod.ext ?_ ?_)
        · refine (hσ' _).trans ?_
          simp only [Fin.lt_def]
          split_ifs <;> omega
        · exact (congrArg (j + ·) (if_neg (Fin.castSucc_ne_last _))).trans (add_zero j)
    · have hq : y = x → (q : ℕ) ≠ p := by
        rintro rfl hq
        exact h₂ (by rw [Fin.ext hq])
      apply endVal_injective
      refine (congrArg (fun z => endVal (relabelEnd _ _ _ _ _ z))
        ((dif_neg ?_).trans (dif_neg ?_))).trans ?_
      · rintro ⟨rfl, h'⟩
        have := hq rfl
        dsimp only at h'
        split_ifs at h' <;> omega
      · rintro ⟨rfl, h'⟩
        have := hq rfl
        dsimp only at h'
        split_ifs at h' <;> simp_all
      · refine congrArg (Sum.inr ∘ Sum.inl) (Prod.ext rfl ?_)
        show (if y = x ∧ (p : ℕ) + 1 < _ then _ else _ : ℕ) = q
        by_cases hy : y = x
        · have := hq hy
          subst hy
          dsimp only
          split_ifs <;> first | omega | (simp_all; try omega)
        · simp [hy]
    · rfl
    · fin_cases e
      · exact (hlast 0).trans (by rw [zero_add]; rfl)
      · apply endVal_injective
        rfl

end JacobiDiagram

namespace FramedChordSpace

open JacobiDiagram JacobiSpace

variable {R : Type*} [CommRing R] {X : Skeleton} {n : ℕ}

/-- A diagram without internal vertices and legs is the diagram of a chord word. -/
theorem cls_mem_range_of_numVertices_eq_zero (D : JacobiDiagram X Empty) (hv : D.numVertices = 0)
    (hd : D.degree = n) :
    cls R D ∈ LinearMap.range (toClosedJacobiSpace R : FramedChordSpace R X n →ₗ[R] _) := by
  have : IsEmpty (Fin D.numVertices) := by rw [hv]; infer_instance
  have hl : D.numLegs = 0 := D.numLegs_eq_zero
  have hm : ∀ q : Σ c, Fin (D.numPoints c), ∃ q', D.mate (.inr (.inl q)) = .inr (.inl q') :=
    fun q => by
    rcases hc : D.mate (.inr (.inl q)) with ⟨u, _⟩ | q' | j
    · exact isEmptyElim u
    · exact ⟨q', rfl⟩
    · exact (D.colour j).elim
  choose π hπ using hm
  have hπ2 : ∀ q, π (π q) = q := fun q => by
    have := D.mate_mate (.inr (.inl q))
    rw [hπ, hπ] at this
    simpa using this
  have hπne : ∀ q, π q ≠ q := fun q e => D.mate_ne (.inr (.inl q)) (by rw [hπ, e])
  let g := Fintype.equivFin (Σ c, Fin (D.numPoints c))
  let S := Finset.univ.filter fun q => g q < g (π q)
  have hcard : S.card = n := by
    have hdisj : Disjoint S (S.image π) := by
      simp only [Finset.disjoint_left, Finset.mem_image, S, Finset.mem_filter]
      rintro q hq ⟨r, hr, rfl⟩
      rw [hπ2] at hq
      exact lt_asymm hq.2 hr.2
    have hcover : S ∪ S.image π = Finset.univ := by
      refine Finset.eq_univ_of_forall fun q => ?_
      rcases lt_or_gt_of_ne (g.injective.ne (hπne q).symm) with h | h
      · exact Finset.mem_union_left _ (by simp [S, h])
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨π q, by simp [S, hπ2, h], hπ2 q⟩)
    have := Finset.card_union_of_disjoint hdisj
    rw [hcover, Finset.card_univ, Finset.card_image_of_injective _
      (Function.LeftInverse.injective hπ2), Fintype.card_sigma] at this
    simp only [Fintype.card_fin] at this
    have h2 := D.two_mul_degree
    omega
  let e : S ≃ Fin n := S.equivFinOfCardEq hcard
  let rep : (Σ c, Fin (D.numPoints c)) → S := fun q =>
    if h : g q < g (π q) then ⟨q, by simp [S, h]⟩ else ⟨π q, by
      have := lt_or_gt_of_ne (g.injective.ne (hπne q).symm)
      simp [S, hπ2]
      tauto⟩
  have hrep : ∀ q, rep (π q) = rep q := fun q => Subtype.ext <| by
    have := lt_or_gt_of_ne (g.injective.ne (hπne q).symm)
    simp only [rep, hπ2]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hrep' : ∀ q r, rep r = q ↔ r = q.1 ∨ r = π q.1 := fun q r => by
    have hq : g q.1 < g (π q.1) := (Finset.mem_filter.1 q.2).2
    constructor
    · rintro rfl
      simp only [rep]
      split_ifs <;> simp [hπ2]
    · rintro (rfl | rfl)
      · exact Subtype.ext (by simp [rep, hq])
      · rw [hrep]
        exact Subtype.ext (by simp [rep, hq])
  let word : X.Component → List (Fin n) := fun c => List.ofFn fun q => e (rep ⟨c, q⟩)
  let w : ChordWord X (Fin n) :=
    { word := word
      count_eq_two := fun a => by
        have hcount : ∀ (k : ℕ) (f : Fin k → Fin n),
            (List.ofFn f).count a = (Finset.univ.filter fun q => f q = a).card := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            intro f
            rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter,
              Fin.sum_univ_succ, add_comm]
            simp
        have hc : ∀ c, (word c).count a =
            (Finset.univ.filter fun q => e (rep ⟨c, q⟩) = a).card := fun c => hcount _ _
        rw [Finset.sum_congr rfl fun c _ => hc c]
        simp only [Finset.card_filter]
        rw [← Fintype.sum_sigma' (fun c q => if e (rep ⟨c, q⟩) = a then 1 else 0),
          ← Finset.card_filter]
        rw [show (Finset.univ.filter fun q : Σ c, Fin (D.numPoints c) => e (rep q) = a) =
          {(e.symm a).1, π (e.symm a).1} by
            ext r
            simp [← Equiv.eq_symm_apply, hrep']]
        exact Finset.card_pair (hπne _).symm }
  have hiso := w.nonempty_iso_toJacobiDiagram D hv
    (funext fun c => (List.length_ofFn).symm) ?_
  · obtain ⟨i⟩ := hiso
    exact ⟨ofDiagram R (ChordDiagram.mk w),
      (toClosedJacobiSpace_mk w).trans (cls_eq_of_iso i).symm⟩
  · rintro (⟨u, j⟩ | q | j)
    · exact isEmptyElim u
    · have hlab : ∀ r : Σ c, Fin (D.numPoints c), ChordWord.valLabel w.word
          (endVal (.inr (.inl r) : D.Ends)) = some (e (rep r)) := fun r => by
        show (word r.1)[(r.2 : ℕ)]? = _
        simp [word]
      rw [hπ, hlab, hlab, hrep]
    · exact (D.colour j).elim

/-- Chord diagrams with `n` chords span the closed diagrams of degree `n`: by STU an internal
vertex next to the skeleton is a difference of two diagrams with fewer internal vertices. -/
theorem cls_mem_range_toClosedJacobiSpace (D : JacobiDiagram X Empty) (hd : D.degree = n) :
    cls R D ∈ LinearMap.range (toClosedJacobiSpace R : FramedChordSpace R X n →ₗ[R] _) := by
  induction hk : D.numVertices using Nat.strong_induction_on generalizing D with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact cls_mem_range_of_numVertices_eq_zero D hk hd
    by_cases h : D.HasNoClosedComponent
    · obtain ⟨w, i, x, p, he⟩ := D.exists_mate_eq_pointEnd h (hk ▸ hpos)
      obtain ⟨v, rfl⟩ : ∃ v, k = v + 1 := ⟨k - 1, by omega⟩
      obtain ⟨e, -⟩ := exists_iso_mergePoints_splitPoint hk w i x p he
      rw [← cls_eq_of_iso e, cls_stu]
      have hdeg : (splitPoint hk w i x p he).degree = n := by
        rw [← hd]
        unfold degree
        show (v + ∑ y, (if y = x then D.numPoints y + 1 else D.numPoints y) + D.numLegs) / 2 = _
        rw [show (∑ y, if y = x then D.numPoints y + 1 else D.numPoints y) =
          ∑ y, (D.numPoints y + if y = x then 1 else 0) from
            Finset.sum_congr rfl fun y _ => by split_ifs <;> simp, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        omega
      exact sub_mem (ih v (Nat.lt_succ_self v) _ hdeg rfl) (ih v (Nat.lt_succ_self v) _ hdeg rfl)
    · rw [cls, classMap, Finsupp.linearCombination_single, one_smul, JacobiModule.classOrZero,
        dif_neg h]
      exact zero_mem _

/-- The image of the chord diagrams with `n` chords is the part of degree `n`. -/
theorem degreePart_le_range_toClosedJacobiSpace :
    JacobiModule.degreePart R (fun D : JacobiDiagram X Empty => D.HasNoClosedComponent) n ≤
      LinearMap.range (toClosedJacobiSpace R : FramedChordSpace R X n →ₗ[R] _) :=
  Submodule.span_le.2 fun _ ⟨D, h, hd, hv⟩ => hv ▸ cls_of (R := R) h ▸
    cls_mem_range_toClosedJacobiSpace D hd

end FramedChordSpace

end Canon.FiniteType
