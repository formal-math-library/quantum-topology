/-
The labelling of a special cube complex by its hyperplanes.
-/
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.Walls
import Canon.Lemmas.Topology.CubeComplex.Development
import Canon.Lemmas.Topology.CubeComplex.FreeQuotient
import Canon.Lemmas.Topology.CubeComplex.Sides

/-!
# The labelling of a special cube complex by its hyperplanes

The crossing graph of a cube complex has the hyperplanes as vertices, two of them adjacent when
they cross. In a special complex each end has a letter, its hyperplane with the sign of its
orientation, and the value in the right-angled Artin group of the crossing graph labels the
complex. An edge path then follows every interchange and cancellation of its word, so that the
group element determines the end of the path and the labelling develops the complex.

The graph is finite when the complex is compact.
-/

universe u

namespace CubeComplex

open SimpleGraph SimpleGraph.RightAngledArtinGroup

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

/-- An oriented edge and the reversed one belong to one hyperplane. -/
theorem sameHyperplane_reverse (a : K.End) : K.SameHyperplane a a.reverse :=
  Or.inr (by rw [End.reverse_reverse]; exact Relation.EqvGen.refl a)

/-- Belonging to one hyperplane is an equivalence. -/
theorem sameHyperplane_equivalence : Equivalence (K.SameHyperplane) where
  refl a := Or.inl (Relation.EqvGen.refl a)
  symm {a b} h := by
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by simpa using (Parallel.reverse h.symm))
  trans {a b c} h h' := by
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h.trans _ _ _ h')
    · exact Or.inr (h.trans _ _ _ h')
    · exact Or.inr (h.trans _ _ _ (Parallel.reverse h'))
    · exact Or.inl (h.trans _ _ _ (End.reverse_reverse c ▸ Parallel.reverse h'))

variable (K) in
/-- The equivalence of ends of one hyperplane. -/
@[reducible] def hyperplaneSetoid : Setoid K.End :=
  ⟨K.SameHyperplane, sameHyperplane_equivalence⟩

variable (K) in
/-- The hyperplanes: the classes of ends of one hyperplane. -/
def Hyperplane : Type u := Quotient K.hyperplaneSetoid

/-- The hyperplane of an end. -/
def hyperplaneOf (a : K.End) : K.Hyperplane := Quotient.mk K.hyperplaneSetoid a

/-- Two ends have one hyperplane exactly when they are dual to the same one. -/
theorem hyperplaneOf_eq_iff {a b : K.End} :
    hyperplaneOf a = hyperplaneOf b ↔ K.SameHyperplane a b :=
  Quotient.eq (r := K.hyperplaneSetoid)

variable (K) in
/-- The crossing graph: two different hyperplanes are adjacent when they cross in a square. -/
def crossingGraph : SimpleGraph K.Hyperplane where
  Adj h k := h ≠ k ∧ ∃ a b, K.Adjacent a b ∧ hyperplaneOf a = h ∧ hyperplaneOf b = k
  symm := ⟨fun _ _ ⟨hne, a, b, hab, ha, hb⟩ => ⟨hne.symm, b, a, hab.symm, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A compact complex has finitely many hyperplanes. -/
theorem finite_hyperplane [CompactSpace X] : Finite K.Hyperplane := by
  have := K.finite_cells_of_compactSpace
  have : Finite (K.cell 1) := Finite.of_injective (fun e => (⟨1, e⟩ : Σ n, K.cell n))
    fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  exact Quotient.finite _

open scoped Classical in
/-- The letter of an end: its hyperplane, and whether it has the orientation of the chosen end
of that hyperplane. -/
noncomputable def endLetter (a : K.End) : K.Hyperplane × Bool :=
  (hyperplaneOf a, decide (K.Parallel a (Quotient.out (hyperplaneOf a))))

/-- The first coordinate of a letter is the hyperplane. -/
@[simp] theorem endLetter_fst (a : K.End) : (endLetter a).1 = hyperplaneOf a := rfl

/-- Ends have one letter exactly when they are parallel. -/
theorem endLetter_eq_iff (h : K.IsSpecial) {a b : K.End} :
    endLetter a = endLetter b ↔ K.Parallel a b := by
  classical
  constructor
  · intro e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    simp only [endLetter, decide_eq_decide] at e₁ e₂
    rcases hyperplaneOf_eq_iff.1 e₁ with hp | hp
    · exact hp
    exfalso
    rw [e₁] at e₂
    have hout : ∀ c : K.End, K.SameHyperplane c (Quotient.out (hyperplaneOf c)) := fun c =>
      hyperplaneOf_eq_iff.1 (Quotient.out_eq _).symm
    rcases hout b with hb | hb
    · exact h.2.1 b (hb.trans _ _ _ ((e₂.2 hb).symm.trans _ _ _ hp))
    · have ha : ¬K.Parallel a (Quotient.out (hyperplaneOf b)) := fun ha =>
        h.2.1 b ((e₂.1 ha).trans _ _ _ (ha.symm.trans _ _ _ hp))
      exact ha (hp.trans _ _ _
        (End.reverse_reverse (Quotient.out (hyperplaneOf b)) ▸ Parallel.reverse hb))
  · intro hp
    have e₁ : hyperplaneOf a = hyperplaneOf b := hyperplaneOf_eq_iff.2 (Or.inl hp)
    refine Prod.ext e₁ ?_
    simp only [endLetter, e₁, decide_eq_decide]
    exact ⟨fun ha => hp.symm.trans _ _ _ ha, fun hb => hp.trans _ _ _ hb⟩

/-- The reversed end has the inverse letter. -/
theorem endLetter_reverse (h : K.IsSpecial) (a : K.End) :
    endLetter a.reverse = letterInv (endLetter a) := by
  classical
  have e : hyperplaneOf a.reverse = hyperplaneOf a :=
    (hyperplaneOf_eq_iff.2 (sameHyperplane_reverse a)).symm
  refine Prod.ext e ?_
  have hne : endLetter a.reverse ≠ endLetter a := fun e' =>
    h.2.1 a ((endLetter_eq_iff h).1 e').symm
  have h₂ : (endLetter a.reverse).2 ≠ (endLetter a).2 := fun e' => hne (Prod.ext e e')
  simpa [letterInv] using Bool.eq_not.2 h₂

/-- Two different ends at one vertex have different letters. -/
theorem eq_of_endLetter_eq (h : K.IsSpecial) {a b : K.End} (ho : a.origin = b.origin)
    (he : endLetter a = endLetter b) : a = b := by
  by_contra hne
  have hp := (endLetter_eq_iff h).1 he
  by_cases hadj : K.Adjacent a b
  · exact h.2.2.1 ⟨a, b, hadj, Or.inl hp⟩
  · exact h.2.2.2.1 ⟨a, b, hne, ho, hp, hadj⟩

/-- Adjacent ends have crossing hyperplanes. -/
theorem crossingGraph_adj_of_adjacent (h : K.IsSpecial) {a b : K.End} (hab : K.Adjacent a b) :
    K.crossingGraph.Adj (hyperplaneOf a) (hyperplaneOf b) :=
  ⟨fun e => h.2.2.1 ⟨a, b, hab, hyperplaneOf_eq_iff.1 e⟩, a, b, hab, rfl, rfl⟩

/-- Two ends at one vertex with crossing hyperplanes are adjacent. -/
theorem adjacent_of_crossingGraph_adj (h : K.IsSpecial) {a b : K.End}
    (ho : a.origin = b.origin) (hadj : K.crossingGraph.Adj (hyperplaneOf a) (hyperplaneOf b)) :
    K.Adjacent a b := by
  by_contra hn
  obtain ⟨hne, a', b', hab, ha, hb⟩ := hadj
  exact h.2.2.2.2 ⟨a, b, a', b', fun hs => hne (hyperplaneOf_eq_iff.2 hs),
    ⟨hab, hyperplaneOf_eq_iff.1 ha.symm, hyperplaneOf_eq_iff.1 hb.symm⟩, ho, hn⟩

/-- The labelling of a special complex in the group of its crossing graph. -/
noncomputable def IsSpecial.labelling (h : K.IsSpecial) :
    K.Labelling K.crossingGraph.RightAngledArtinGroup where
  lab a := letterVal K.crossingGraph (endLetter a)
  lab_reverse a := by rw [endLetter_reverse h, letterVal_letterInv]
  lab_opposite a b hab := by rw [(endLetter_eq_iff h).2 (Relation.EqvGen.rel _ _ hab)]
  lab_commute a b hab := commute_letterVal (crossingGraph_adj_of_adjacent h hab)

/-- The label of an end is the value of its letter. -/
theorem IsSpecial.labelling_lab (h : K.IsSpecial) (a : K.End) :
    h.labelling.lab a = letterVal K.crossingGraph (endLetter a) := rfl

/-! ### Edge paths and their words -/

/-- A list of ends read as an edge path. -/
def IsEdgePath : X → List K.End → X → Prop
  | v, [], w => v = w
  | v, a :: p, w => a.origin = v ∧ IsEdgePath a.reverse.origin p w

/-- An edge path in two parts. -/
theorem isEdgePath_append {v w : X} {p q : List K.End} :
    IsEdgePath v (p ++ q) w ↔ ∃ u, IsEdgePath v p u ∧ IsEdgePath u q w := by
  induction p generalizing v with
  | nil => simp [IsEdgePath]
  | cons a p ih => simp [IsEdgePath, ih, and_assoc]

/-- A reached label is the value of the word of an edge path. -/
theorem IsSpecial.reach_iff (h : K.IsSpecial) {x₀ v : X}
    {g : K.crossingGraph.RightAngledArtinGroup} :
    h.labelling.Reach x₀ v g ↔ ∃ p : List K.End, IsEdgePath x₀ p v ∧
      wordProd K.crossingGraph (p.map endLetter) = g := by
  constructor
  · intro hr
    suffices ∀ q : X × K.crossingGraph.RightAngledArtinGroup,
        Relation.ReflTransGen h.labelling.Step (x₀, 1) q →
          ∃ p : List K.End, IsEdgePath x₀ p q.1 ∧
            wordProd K.crossingGraph (p.map endLetter) = q.2 from this (v, g) hr
    intro q hq
    induction hq with
    | refl => exact ⟨[], rfl, rfl⟩
    | tail _ hs ih =>
      obtain ⟨p, hp, hpg⟩ := ih
      obtain ⟨a, ha, hb, hc⟩ := hs
      exact ⟨p ++ [a], isEdgePath_append.2 ⟨_, hp, ha, hb⟩,
        by simp [hpg, hc, IsSpecial.labelling_lab]⟩
  · rintro ⟨p, hp, rfl⟩
    induction p using List.reverseRecOn generalizing v with
    | nil =>
      obtain rfl : x₀ = v := hp
      simpa using h.labelling.reach_base x₀
    | append_singleton p a ih =>
      obtain ⟨u, hpu, ha, hv⟩ := isEdgePath_append.1 hp
      obtain rfl : a.reverse.origin = v := hv
      simpa [IsSpecial.labelling_lab] using Labelling.Reach.step h.labelling (ih hpu) a ha

/-- An edge path follows every interchange and cancellation of its word. -/
theorem IsEdgePath.exists_of_reduceStep (h : K.IsSpecial) {v w : X} {p : List K.End}
    (hp : IsEdgePath v p w) {t : List (K.Hyperplane × Bool)}
    (hs : ReduceStep K.crossingGraph (p.map endLetter) t) :
    ∃ p' : List K.End, IsEdgePath v p' w ∧ p'.map endLetter = t := by
  generalize hm : p.map endLetter = s at hs
  cases hs with
  | swap l r x y hxy =>
    obtain ⟨p₁, p₂, rfl, rfl, h₂⟩ := List.map_eq_append_iff.1 hm
    obtain ⟨a, p₃, rfl, rfl, h₃⟩ := List.map_eq_cons_iff.1 h₂
    obtain ⟨b, p₄, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h₃
    obtain ⟨u, h₁, ha, hb, hr⟩ := isEdgePath_append.1 hp
    have hadj : K.Adjacent a.reverse b := adjacent_of_crossingGraph_adj h hb.symm (by
      rw [← hyperplaneOf_eq_iff.2 (sameHyperplane_reverse a)]
      exact hxy)
    obtain ⟨a', b', hoa, hob, e₁, e₂, e₃⟩ := hadj.exists_square
    refine ⟨p₁ ++ b' :: a'.reverse :: p₄, isEdgePath_append.2 ⟨u, h₁, ?_, ?_, ?_⟩, ?_⟩
    · rw [e₁, End.reverse_reverse, ha]
    · exact e₃
    · rwa [End.reverse_reverse, e₂]
    · have ea : endLetter a'.reverse = endLetter a := by
        have := (endLetter_eq_iff h).2 (Relation.EqvGen.rel _ _ hoa.reverse)
        rw [End.reverse_reverse] at this
        exact this.symm
      have eb : endLetter b' = endLetter b :=
        ((endLetter_eq_iff h).2 (Relation.EqvGen.rel _ _ hob)).symm
      simp [ea, eb]
  | cancel l r x =>
    obtain ⟨p₁, p₂, rfl, rfl, h₂⟩ := List.map_eq_append_iff.1 hm
    obtain ⟨a, p₃, rfl, rfl, h₃⟩ := List.map_eq_cons_iff.1 h₂
    obtain ⟨b, p₄, rfl, hb', rfl⟩ := List.map_eq_cons_iff.1 h₃
    obtain ⟨u, h₁, ha, hb, hr⟩ := isEdgePath_append.1 hp
    obtain rfl : b = a.reverse := eq_of_endLetter_eq h hb (by rw [endLetter_reverse h, hb'])
    rw [End.reverse_reverse, ha] at hr
    exact ⟨p₁ ++ p₄, isEdgePath_append.2 ⟨u, h₁, hr⟩, by simp⟩

/-- An edge path follows every sequence of interchanges and cancellations. -/
theorem IsEdgePath.exists_of_reflTransGen (h : K.IsSpecial) {v w : X} {p : List K.End}
    (hp : IsEdgePath v p w) {t : List (K.Hyperplane × Bool)}
    (hs : Relation.ReflTransGen (ReduceStep K.crossingGraph) (p.map endLetter) t) :
    ∃ p' : List K.End, IsEdgePath v p' w ∧ p'.map endLetter = t := by
  induction hs with
  | refl => exact ⟨p, hp, rfl⟩
  | tail _ hs ih =>
    obtain ⟨p', hp', rfl⟩ := ih
    exact hp'.exists_of_reduceStep h hs

/-- An edge path can be changed so as to read any reduced word of its value. -/
theorem IsEdgePath.exists_of_reduced (h : K.IsSpecial) {v w : X} {p : List K.End}
    (hp : IsEdgePath v p w) {t : List (K.Hyperplane × Bool)} (ht : Reduced K.crossingGraph t)
    (hv : wordProd K.crossingGraph t = wordProd K.crossingGraph (p.map endLetter)) :
    ∃ p' : List K.End, IsEdgePath v p' w ∧ p'.map endLetter = t := by
  obtain ⟨s, hs₁, hs₂, -, -⟩ := exists_reduceStep (G := K.crossingGraph) (p.map endLetter)
  have hst : Shuffle K.crossingGraph s t :=
    (wordProd_eq_iff_shuffle hs₂ ht).1 ((wordProd_eq_of_reflTransGen hs₁).symm.trans hv.symm)
  exact hp.exists_of_reflTransGen h (hs₁.trans hst.reflTransGen)

/-- Two edge paths from one vertex with one word are equal and have one end. -/
theorem IsEdgePath.unique (h : K.IsSpecial) {v w w' : X} {p q : List K.End}
    (hp : IsEdgePath v p w) (hq : IsEdgePath v q w')
    (he : p.map endLetter = q.map endLetter) : p = q ∧ w = w' := by
  induction p generalizing v q with
  | nil =>
    obtain rfl : q = [] := List.map_eq_nil_iff.1 he.symm
    exact ⟨rfl, hp.symm.trans hq⟩
  | cons a p ih =>
    obtain ⟨b, q, rfl, hb, hq'⟩ := List.map_eq_cons_iff.1 he.symm
    obtain rfl := eq_of_endLetter_eq h (hp.1.trans hq.1.symm) hb.symm
    obtain ⟨rfl, e⟩ := ih hp.2 hq.2 hq'.symm
    exact ⟨rfl, e⟩

/-- A label determines the vertex that is reached. -/
theorem IsSpecial.reach_unique (h : K.IsSpecial) {x₀ v v' : X}
    {g : K.crossingGraph.RightAngledArtinGroup} (hv : h.labelling.Reach x₀ v g)
    (hv' : h.labelling.Reach x₀ v' g) : v = v' := by
  obtain ⟨p, hp, rfl⟩ := h.reach_iff.1 hv
  obtain ⟨q, hq, he⟩ := h.reach_iff.1 hv'
  obtain ⟨t, ht, hte⟩ := exists_reduced_wordProd_eq (wordProd K.crossingGraph (p.map endLetter))
  obtain ⟨p', hp', hp'e⟩ := hp.exists_of_reduced h ht hte
  obtain ⟨q', hq', hq'e⟩ := hq.exists_of_reduced h ht (hte.trans he.symm)
  exact (hp'.unique h hq' (hp'e.trans hq'e.symm)).2

/-- The reached labels are convex in the Cayley graph. -/
theorem IsSpecial.exists_reach_of_between (h : K.IsSpecial) {x₀ v v' : X}
    {g g' m : K.crossingGraph.RightAngledArtinGroup} (hv : h.labelling.Reach x₀ v g)
    (hv' : h.labelling.Reach x₀ v' g') (hm : Between g m g') :
    ∃ u, h.labelling.Reach x₀ u m := by
  obtain ⟨p, hp, hpg⟩ := h.reach_iff.1 hv
  have hr : Relation.ReflTransGen h.labelling.Step (v, g) (v', g') :=
    (h.labelling.reflTransGen_step_symm hv).trans hv'
  have hr' : h.labelling.Reach v v' (g⁻¹ * g') := by
    simpa [Labelling.Reach] using h.labelling.reflTransGen_step_translate g⁻¹ hr
  obtain ⟨q, hq, hqg⟩ := h.reach_iff.1 hr'
  have hb : Between 1 (g⁻¹ * m) (g⁻¹ * g') := by
    have := (between_mul_left_iff g⁻¹).2 hm
    rwa [inv_mul_cancel] at this
  obtain ⟨q', hq', hqe⟩ := hq.exists_of_reduced h hb.reduced_append (by
    rw [hqg, wordProd_append, wordProd_normalWord, wordProd_normalWord]
    simp [mul_assoc])
  obtain ⟨q₁, q₂, rfl, hq₁, -⟩ := List.map_eq_append_iff.1 hqe
  obtain ⟨u, hu, -⟩ := isEdgePath_append.1 hq'
  refine ⟨u, h.reach_iff.2 ⟨p ++ q₁, isEdgePath_append.2 ⟨v, hp, hu⟩, ?_⟩⟩
  rw [List.map_append, wordProd_append, hpg, hq₁, wordProd_normalWord, mul_inv_cancel_left]

/-- An end goes down exactly when the inverse element begins with its letter. -/
theorem length_mul_letterVal_lt_iff {g : K.crossingGraph.RightAngledArtinGroup}
    {x : K.Hyperplane × Bool} :
    length (g * letterVal K.crossingGraph x) < length g ↔ IsFirstLetter g⁻¹ x := by
  have e : (g * letterVal K.crossingGraph x)⁻¹ = (letterVal K.crossingGraph x)⁻¹ * g⁻¹ :=
    mul_inv_rev _ _
  rw [IsFirstLetter, ← e, length_inv, length_inv]

/-- Away from the identity some end goes down. -/
theorem IsSpecial.exists_down (h : K.IsSpecial) {x₀ v : X}
    {g : K.crossingGraph.RightAngledArtinGroup} (hv : h.labelling.Reach x₀ v g) (hg : g ≠ 1) :
    ∃ a : K.End, a.origin = v ∧ length (g * h.labelling.lab a) < length g := by
  obtain ⟨p, hp, rfl⟩ := h.reach_iff.1 hv
  obtain ⟨t, ht, hte⟩ := exists_reduced_wordProd_eq (wordProd K.crossingGraph (p.map endLetter))
  obtain ⟨p', hp', hp'e⟩ := hp.exists_of_reduced h ht hte
  induction p' using List.reverseRecOn with
  | nil =>
    subst hp'e
    exact absurd hte.symm hg
  | append_singleton q a _ =>
    obtain ⟨u, -, ha, hv'⟩ := isEdgePath_append.1 hp'
    refine ⟨a.reverse, hv', ?_⟩
    subst hp'e
    rw [← hte, ht.length_eq, IsSpecial.labelling_lab, endLetter_reverse h]
    have e : wordProd K.crossingGraph ((q ++ [a]).map endLetter) *
        letterVal K.crossingGraph (letterInv (endLetter a)) =
        wordProd K.crossingGraph (q.map endLetter) := by simp
    rw [e]
    refine (length_wordProd_le (q.map endLetter)).trans_lt ?_
    simp

/-- **The labelling of a special complex by its hyperplanes develops the complex.** -/
theorem IsSpecial.isDeveloping (h : K.IsSpecial) [CompactSpace X] (x₀ : X) :
    h.labelling.IsDeveloping x₀ length where
  endpoint_unique _ _ _ := h.reach_unique
  finite_le N :=
    have := finite_hyperplane (K := K)
    (finite_setOf_length_le (G := K.crossingGraph) N).subset fun _ hg => hg.2
  length_ne _ g a _ _ := by
    rcases length_mul_letterVal g (endLetter a) with e | e <;>
      · rw [IsSpecial.labelling_lab]
        omega
  exists_down _ _ := h.exists_down
  down_square v g a b _ ha hb hne hda hdb := by
    simp only [IsSpecial.labelling_lab, length_mul_letterVal_lt_iff] at hda hdb ⊢
    have hl : endLetter a ≠ endLetter b := fun e =>
      hne (eq_of_endLetter_eq h (ha.trans hb.symm) e)
    refine ⟨adjacent_of_crossingGraph_adj h (ha.trans hb.symm) (hda.adj hdb hl), ?_⟩
    rw [mul_inv_rev]
    exact hdb.inv_mul hda hl
  cornerLabel_injective := by
    classical
    let χ : K.Hyperplane → K.crossingGraph.RightAngledArtinGroup →* Multiplicative ℤ := fun k =>
      PresentedGroup.toGroup (f := fun l => Multiplicative.ofAdd (if l = k then (1 : ℤ) else 0))
        (by
          rintro r ⟨i, j, -, rfl⟩
          simp)
    have hχ : ∀ k l, χ k (K.crossingGraph.artinGenerator l) =
        Multiplicative.ofAdd (if l = k then (1 : ℤ) else 0) := fun k l =>
      PresentedGroup.toGroup.of _
    refine h.labelling.cornerLabel_injective_of_characters h.1 (fun a => χ (hyperplaneOf a))
      (fun a => ?_) fun a b hab => ?_
    · rw [IsSpecial.labelling_lab, letterVal, endLetter_fst]
      cases (endLetter a).2 <;> simp [hχ]
    · have hne := (crossingGraph_adj_of_adjacent h hab).1.symm
      rw [IsSpecial.labelling_lab, letterVal, endLetter_fst]
      cases (endLetter b).2 <;> simp [hχ, hne]

end CubeComplex
