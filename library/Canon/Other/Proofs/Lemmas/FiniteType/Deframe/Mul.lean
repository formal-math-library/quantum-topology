import Canon.Other.Proofs.Lemmas.FiniteType.Circle.ChordSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Augmentation

/-!
# The deframing respects connected sum

The subdiagrams of a connected sum are the connected sums of subdiagrams of the two summands,
so the sum over subdiagrams that defines the deframing is multiplicative.
-/

noncomputable section

namespace Canon.FiniteType

open DirectSum

variable {R : Type*} [CommRing R] {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β]
  [Fintype β] {i j : ℕ}

/-- The sum `∑_J (-Θ)^(card α - |J|) D_J` for a word on the circle in any names of chords. -/
def deframeSum (R : Type*) [CommRing R] (l : List α) : CircleChordSum R :=
  ∑ J : Finset α,
    (-DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
        (FramedChordSpace.ofDiagram R ChordDiagram.theta)) ^ (Fintype.card α - J.card) *
      DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) J.card
        (ChordWord.classOf R J.card fun _ : Skeleton.circle.Component => subList J l)

/-- The deframed sum depends only on the word up to names and rotation. -/
theorem deframeSum_congr (e : α ≃ β) {l : List α} {l' : List β} (h : l.map e ~r l') :
    deframeSum R l = deframeSum R l' := by
  refine Fintype.sum_equiv e.finsetCongr _ _ fun J => ?_
  have hcard : (e.finsetCongr J).card = J.card := Finset.card_map _
  rw [Fintype.card_congr e, hcard]
  refine congrArg _ (congrArg _ ?_)
  show _ = ChordWord.classOf R J.card fun _ : Skeleton.circle.Component =>
    subList (J.map e.toEmbedding) l'
  let f : {a // a ∈ J} ≃ {a // a ∈ J.map e.toEmbedding} := e.subtypeEquiv fun a => by simp
  refine ChordWord.classOf_congr f fun c => ?_
  have key : ∀ r : List α,
      (subList J r).map f = subList (J.map e.toEmbedding) (r.map e) := by
    intro r
    induction r with
    | nil => rfl
    | cons x r ih =>
      by_cases hx : x ∈ J
      · have hx' : e x ∈ J.map e.toEmbedding := by simpa using hx
        simp [subList_cons_of_mem hx, subList_cons_of_mem hx', ih, f]
      · have hx' : e x ∉ J.map e.toEmbedding := by simpa using hx
        simp [subList_cons_of_notMem hx, subList_cons_of_notMem hx', ih]
  rw [key]
  rcases c with c | c
  · exact isRotated_subList _ h
  · exact c.elim0

/-- The connected sum of two classes of words: the first word follows the second. -/
theorem ChordWord.connectSum_classOf (hi : Fintype.card α = i) (hj : Fintype.card β = j)
    {u : List α} (hu : ∀ a, u.count a = 2) {v : List β} (hv : ∀ b, v.count b = 2) :
    FramedChordSpace.connectSum (ChordWord.classOf R i fun _ : Skeleton.circle.Component => u)
        (ChordWord.classOf R j fun _ : Skeleton.circle.Component => v) =
      ChordWord.classOf R (i + j) fun _ : Skeleton.circle.Component =>
        v.map Sum.inr ++ u.map Sum.inl := by
  let w : ChordWord Skeleton.circle α := ⟨fun _ => u, fun a => by simpa using hu a⟩
  let w' : ChordWord Skeleton.circle β := ⟨fun _ => v, fun b => by simpa using hv b⟩
  rw [show ChordWord.classOf R i (fun _ : Skeleton.circle.Component => u) =
      FramedChordSpace.ofDiagram R (w.diagram hi) from ChordWord.classOf_word w hi,
    show ChordWord.classOf R j (fun _ : Skeleton.circle.Component => v) =
      FramedChordSpace.ofDiagram R (w'.diagram hj) from ChordWord.classOf_word w' hj,
    ChordWord.diagram, ChordWord.diagram,
    FramedChordSpace.connectSum_apply, FramedChordSpace.closeUpEquiv_symm_ofDiagram,
    FramedChordSpace.closeUpEquiv_symm_ofDiagram, ChordDiagram.cutClass_mk,
    ChordDiagram.cutClass_mk, FramedChordSpace.stack_ofDiagram, ChordDiagram.stack_mk,
    ChordWord.diagram, FramedChordSpace.closeUpEquiv_ofDiagram, ChordDiagram.closeUp_mk,
    ← ChordWord.classOf_word_fin]
  refine ChordWord.classOf_congr (((Equiv.sumCongr (Fintype.equivFinOfCardEq hi)
    (Fintype.equivFinOfCardEq hj)).trans (Fintype.equivFinOfCardEq (n := i + j)
        (by simp))).symm) fun c => ?_
  rcases c with c | c
  · refine .of_eq ?_
    simp [ChordWord.closeUp, ChordWord.cutOpen, ChordWord.stack, ChordWord.relabel, w, w',
      List.map_map, Function.comp_def]
  · exact c.elim0

omit [Fintype α] [Fintype β] in
/-- A subdiagram of a connected sum is the product of the subdiagrams of the two summands. -/
theorem lof_subList_disjSum {u : List α} (hu : ∀ a, u.count a = 2) {v : List β}
    (hv : ∀ b, v.count b = 2) (J₁ : Finset α) (J₂ : Finset β) :
    DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) (J₁.disjSum J₂).card
        (ChordWord.classOf R (J₁.disjSum J₂).card fun _ : Skeleton.circle.Component =>
          subList (J₁.disjSum J₂) (v.map Sum.inr ++ u.map Sum.inl)) =
      DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) J₁.card
          (ChordWord.classOf R J₁.card fun _ : Skeleton.circle.Component => subList J₁ u) *
        DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) J₂.card
          (ChordWord.classOf R J₂.card fun _ : Skeleton.circle.Component => subList J₂ v) := by
  let f : {a // a ∈ J₁} ⊕ {b // b ∈ J₂} → {x // x ∈ J₁.disjSum J₂} :=
    Sum.elim (fun a => ⟨.inl a, by simp [a.2]⟩) fun b => ⟨.inr b, by simp [b.2]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;>
        have h' := congrArg Subtype.val h <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h'
      · obtain rfl := Sum.inl_injective h'; rfl
      · exact absurd h' Sum.inl_ne_inr
      · exact absurd h' Sum.inr_ne_inl
      · obtain rfl := Sum.inr_injective h'; rfl
    · rintro ⟨x | x, hx⟩ <;> simp at hx
      exacts [⟨.inl ⟨x, hx⟩, rfl⟩, ⟨.inr ⟨x, hx⟩, rfl⟩]
  have kl : ∀ r : List α, (subList J₁ r).map (f ∘ .inl) =
      subList (J₁.disjSum J₂) (r.map .inl) := by
    intro r
    induction r with
    | nil => rfl
    | cons x r ih =>
      by_cases hx : x ∈ J₁
      · simp only [List.map_cons, subList_cons_of_mem hx,
          subList_cons_of_mem (by simpa using hx : Sum.inl x ∈ J₁.disjSum J₂), ih]
        rfl
      · simp only [subList_cons_of_notMem hx, ih, List.map_cons,
          subList_cons_of_notMem (by simpa using hx : Sum.inl x ∉ J₁.disjSum J₂)]
  have kr : ∀ r : List β, (subList J₂ r).map (f ∘ .inr) =
      subList (J₁.disjSum J₂) (r.map .inr) := by
    intro r
    induction r with
    | nil => rfl
    | cons x r ih =>
      by_cases hx : x ∈ J₂
      · simp only [List.map_cons, subList_cons_of_mem hx,
          subList_cons_of_mem (by simpa using hx : Sum.inr x ∈ J₁.disjSum J₂), ih]
        rfl
      · simp only [subList_cons_of_notMem hx, ih, List.map_cons,
          subList_cons_of_notMem (by simpa using hx : Sum.inr x ∉ J₁.disjSum J₂)]
  have hc : ChordWord.classOf R (J₁.disjSum J₂).card (fun _ : Skeleton.circle.Component =>
        subList (J₁.disjSum J₂) (v.map Sum.inr ++ u.map Sum.inl)) =
      ChordWord.classOf R (J₁.disjSum J₂).card fun _ : Skeleton.circle.Component =>
        (subList J₂ v).map Sum.inr ++ (subList J₁ u).map Sum.inl := by
    refine (ChordWord.classOf_congr (Equiv.ofBijective f hf) fun c => ?_).symm
    rcases c with c | c
    · refine .of_eq ?_
      simp only [subList_append, ← kl, ← kr, List.map_append, List.map_map,
        Equiv.coe_ofBijective]
    · exact c.elim0
  rw [hc, ChordDiagram.lof_classOf_congr (Finset.card_disjSum J₁ J₂),
    ← ChordWord.connectSum_classOf (Fintype.card_coe J₁) (Fintype.card_coe J₂)
      (fun a => by rw [count_subList]; exact hu _) (fun b => by rw [count_subList]; exact hv _)]
  exact (DirectSum.of_mul_of (A := FramedChordSpace R Skeleton.circle) _ _).symm

/-- The deframing sum of a connected sum is the product of those of the summands. -/
theorem deframeSum_append {u : List α} (hu : ∀ a, u.count a = 2) {v : List β}
    (hv : ∀ b, v.count b = 2) :
    deframeSum R ((v.map Sum.inr ++ u.map Sum.inl : List (α ⊕ β))) = deframeSum R u *
        deframeSum R v := by
  rw [deframeSum, deframeSum, deframeSum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Fintype.sum_equiv Finset.sumEquiv.toEquiv _ _ fun J => ?_
  obtain ⟨⟨J₁, J₂⟩, rfl⟩ := Finset.sumEquiv.symm.surjective J
  rw [show Finset.sumEquiv.toEquiv (Finset.sumEquiv.symm (J₁, J₂)) = (J₁, J₂) from
    Finset.sumEquiv.toEquiv.apply_symm_apply _, show Finset.sumEquiv.symm (J₁, J₂) = J₁.disjSum
        J₂ from rfl]
  show _ * DirectSum.lof R ℕ _ _ (ChordWord.classOf R (J₁.disjSum J₂).card _) = _
  have h1 : J₁.card ≤ Fintype.card α := Finset.card_le_univ J₁
  have h2 : J₂.card ≤ Fintype.card β := Finset.card_le_univ J₂
  rw [lof_subList_disjSum hu hv, Fintype.card_sum, Finset.card_disjSum,
    show Fintype.card α + Fintype.card β - (J₁.card + J₂.card) =
      (Fintype.card α - J₁.card) + (Fintype.card β - J₂.card) by omega, pow_add]
  exact mul_mul_mul_comm _ _ _ _

namespace ChordSpace

/-- The deframing of a diagram is the deframed sum of its word. -/
theorem deframe_ofDiagram_eq {n : ℕ} (w : ChordWord Skeleton.circle (Fin n)) :
    DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n (deframe (ofDiagram R (.mk w))) =
      deframeSum R (w.word (.inl 0)) := by
  rw [deframe_ofDiagram, ChordDiagram.deframe_mk]
  obtain ⟨x, hx⟩ := deframeTotal_mem (R := R) w.word
  rw [← hx, DirectSum.component.lof_self, hx, ChordDiagram.deframeTotal, deframeSum,
    Fintype.card_fin]
  refine Finset.sum_congr rfl fun J _ => congrArg _ (congrArg _
    (congrArg _ (funext fun c => ?_)))
  rcases c with c | c
  · rw [Subsingleton.elim c 0]
  · exact c.elim0

/-- The deframing respects connected sum. -/
theorem deframe_connectSum (x : ChordSpace R Skeleton.circle i)
    (y : ChordSpace R Skeleton.circle j) :
    deframe (connectSum x y) = FramedChordSpace.connectSum (deframe x) (deframe y) := by
  suffices h : ∀ (D : ChordDiagram Skeleton.circle i) (E : ChordDiagram Skeleton.circle j),
      deframe (connectSum (ofDiagram R D) (ofDiagram R E)) =
        FramedChordSpace.connectSum (deframe (ofDiagram R D)) (deframe (ofDiagram R E)) by
    have h' : connectSum.compr₂ deframe =
        FramedChordSpace.connectSum.compl₁₂ (deframe (R := R) (n := i)) (deframe (n := j)) :=
      linearMap_ext fun D => linearMap_ext fun E => h D E
    exact LinearMap.congr_fun (LinearMap.congr_fun h' x) y
  intro D E
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  obtain ⟨w', rfl⟩ := ChordDiagram.mk_surjective E
  have hu : ∀ a, (w.word (.inl 0)).count a = 2 := fun a => by simpa using w.count_eq_two a
  have hv : ∀ a, (w'.word (.inl 0)).count a = 2 := fun a => by simpa using w'.count_eq_two a
  have hw : ∀ {k : ℕ} (W : ChordWord Skeleton.circle (Fin k)),
      FramedChordSpace.ofDiagram R (.mk W) =
        ChordWord.classOf R k fun _ : Skeleton.circle.Component => W.word (.inl 0) := fun W => by
    rw [← ChordWord.classOf_word_fin]
    refine congrArg _ (funext fun c => ?_)
    rcases c with c | c
    · rw [Subsingleton.elim c 0]
    · exact c.elim0
  let W : ChordWord Skeleton.circle (Fin i ⊕ Fin j) :=
    ⟨fun _ => (w'.word (.inl 0)).map .inr ++ (w.word (.inl 0)).map .inl, fun a => by
      rcases a with a | a
      · refine (Finset.sum_congr rfl fun c _ => ?_).trans (w.count_eq_two a)
        rw [(count_append_left Sum.inl_injective (fun _ _ => Sum.inr_ne_inl) _ _ _).2]
        rcases c with c | c
        · rw [Subsingleton.elim c 0]
        · exact c.elim0
      · refine (Finset.sum_congr rfl fun c _ => ?_).trans (w'.count_eq_two a)
        rw [(count_append_left Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) _ _ _).1]
        rcases c with c | c
        · rw [Subsingleton.elim c 0]
        · exact c.elim0⟩
  have hcs : connectSum (ofDiagram R (.mk w)) (ofDiagram R (.mk w')) =
      ofDiagram R (W.diagram (by simp)) := by
    rw [← ofFramed_ofDiagram R (.mk w), ← ofFramed_ofDiagram R (.mk w'), connectSum_ofFramed,
      hw w, hw w', ChordWord.connectSum_classOf (Fintype.card_fin i) (Fintype.card_fin j) hu hv]
    exact congrArg _ (ChordWord.classOf_word W (by simp)) |>.trans (ofFramed_ofDiagram R _)
  rw [hcs, ChordWord.diagram]
  refine DirectSum.of_injective (β := FramedChordSpace R Skeleton.circle) (i + j) ?_
  refine Eq.trans ?_ (DirectSum.of_mul_of (A := FramedChordSpace R Skeleton.circle) _ _)
  simp only [← DirectSum.lof_eq_of R, deframe_ofDiagram_eq]
  rw [← deframeSum_append hu hv]
  exact (deframeSum_congr (Fintype.equivFinOfCardEq (by simp)) (List.IsRotated.refl _)).symm

end ChordSpace

/-- Deframing fixes the chord diagram without chords on the circle. -/
theorem deframe_circleOne :
    ChordSpace.deframe (ChordSpace.circleOne : ChordSpace R Skeleton.circle 0) =
      FramedChordSpace.circleOne := by
  rw [ChordSpace.circleOne, FramedChordSpace.circleOne, FramedChordSpace.one, ChordDiagram.empty,
    FramedChordSpace.closeUpEquiv_ofDiagram, ChordDiagram.closeUp_mk,
    ChordSpace.ofFramed_ofDiagram, ChordSpace.deframe_ofDiagram, ChordDiagram.deframe_mk,
    ChordDiagram.deframeTotal, Fintype.sum_eq_single ∅ fun J hJ =>
      absurd (Finset.eq_empty_of_isEmpty J) hJ]
  rw [Finset.card_empty, pow_zero, one_mul, DirectSum.component.lof_self,
    ← ChordWord.classOf_word_fin]
  refine ChordWord.classOf_congr (Equiv.equivOfIsEmpty _ _) fun c => ?_
  rcases c with c | c
  · exact .of_eq rfl
  · exact c.elim0

/-- Deframing a series of unframed diagrams order by order. -/
def UnframedCircleSeries.deframe (x : UnframedCircleSeries R) : CircleChordSeries R :=
  CircleChordSeries.mk fun n => ChordSpace.deframe (UnframedCircleSeries.component R n x)

namespace UnframedCircleSeries

/-- The homogeneous parts of a deframed series. -/
theorem lof_component_deframe (x : UnframedCircleSeries R) (n : ℕ) :
    GradedCompletion.component n x.deframe = DirectSum.lof R ℕ
        (FramedChordSpace R Skeleton.circle) n
      (ChordSpace.deframe (component R n x)) := by
  rw [deframe, ← CircleChordSeries.lof_component, CircleChordSeries.component_mk]

/-- Deframing a product of series gives the product of the deframed series. -/
theorem deframe_mul (x y : UnframedCircleSeries R) :
    (x * y).deframe = x.deframe * y.deframe := by
  refine GradedCompletion.ext fun n => ?_
  rw [lof_component_deframe, GradedCompletion.component_mul]
  simp only [lof_component_deframe, component, LinearMap.comp_apply, GradedCompletion.component_mul,
    map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨a, ha⟩ := GradedCompletion.component_mem p.1 x
  obtain ⟨b, hb⟩ := GradedCompletion.component_mem p.2 y
  obtain rfl : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [← ha, ← hb, DirectSum.component.lof_self, DirectSum.component.lof_self,
    show DirectSum.lof R ℕ (ChordSpace R Skeleton.circle) p.1 a *
      DirectSum.lof R ℕ (ChordSpace R Skeleton.circle) p.2 b =
        DirectSum.lof R ℕ (ChordSpace R Skeleton.circle) (p.1 + p.2)
          (ChordSpace.connectSum a b) from
      DirectSum.of_mul_of (A := ChordSpace R Skeleton.circle) _ _,
    DirectSum.component.lof_self, ChordSpace.deframe_connectSum]
  exact (DirectSum.of_mul_of (A := FramedChordSpace R Skeleton.circle) _ _).symm

/-- Deframing keeps the unit. -/
theorem deframe_one : (1 : UnframedCircleSeries R).deframe = 1 := by
  refine GradedCompletion.ext fun n => ?_
  rw [lof_component_deframe, component, LinearMap.comp_apply, GradedCompletion.component_one,
    GradedCompletion.component_one]
  split_ifs with h
  · subst h
    rw [show (1 : UnframedCircleSum R) = DirectSum.lof R ℕ _ 0 ChordSpace.circleOne from rfl,
      DirectSum.component.lof_self, deframe_circleOne]
    rfl
  · simp

/-- Deframing commutes with positive powers. -/
theorem deframe_pow (x : UnframedCircleSeries R) :
    ∀ {k : ℕ}, 0 < k → (x ^ k).deframe = x.deframe ^ k
  | 1, _ => by rw [pow_one, pow_one]
  | k + 2, _ => by rw [pow_succ, deframe_mul, deframe_pow x k.succ_pos, ← pow_succ]

end UnframedCircleSeries

end Canon.FiniteType
