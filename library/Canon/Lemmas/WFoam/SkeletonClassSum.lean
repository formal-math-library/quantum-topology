import Canon.Lemmas.WFoam.SkeletonDegreeZero

/-!
# Sums of the coefficients of the arrowless diagrams on a skeleton

The augmentation of arrow diagrams adds the coefficients of the valid diagrams without arrow
ends of a formal combination. Here these coefficients are added skeleton by skeleton: for a
function `cls` on diagrams, `WFoamB.ArrowSpace.classSum K cls c` adds the coefficients of the
valid diagrams without arrow ends on which `cls` takes the value `c`. When `cls` is compatible,
on the valid diagrams without arrow ends, with equality on a skeleton, with the wen relations
and with the operations (`WFoamB.ArrowSpace.IsArrowlessClass`), the combinations on which all
these sums vanish contain the relations of arrow diagrams and are stable under the operations,
so they contain the subspace that is divided out
(`WFoamB.ArrowSpace.ideal_le_classKer`). The class of the skeleton of a diagram, among the
skeleta of w-tangled foams or of orientable w-tangled foams, is such a function; hence for
every skeleton there is a linear functional that vanishes on the subspace divided out, is `1`
on the valid diagrams without arrows on this skeleton and `0` on all other diagrams
(`WFoamB.ArrowSpace.exists_classSum_of_ideal`).
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

section ClassSum

variable (K : Type*) [Field K] {C : Type*}

open Classical in
/-- The sum of the coefficients of the valid diagrams without arrow ends on which the function
`cls` takes the value `c`, as a linear functional on the formal combinations of arrow
diagrams. -/
noncomputable def classSum (cls : Diagram Unit → C) (c : C) : (Diagram Unit →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K fun d => if d.Valid ∧ d.Bare ∧ cls d = c then (1 : K) else 0

open Classical in
/-- The class sum of a multiple of a diagram. -/
theorem classSum_single (cls : Diagram Unit → C) (c : C) (d : Diagram Unit) (a : K) :
    classSum K cls c (Finsupp.single d a) = if d.Valid ∧ d.Bare ∧ cls d = c then a else 0 := by
  unfold classSum
  rw [Finsupp.linearCombination_single]
  split_ifs <;> simp

open Classical in
/-- The class sum of a combination with integer coefficients. -/
theorem classSum_formalSum (cls : Diagram Unit → C) (c : C) (ts : List (ℤ × Diagram Unit)) :
    classSum K cls c (ArrowRel.formalSum K ts) =
      (ts.map fun t => if t.2.Valid ∧ t.2.Bare ∧ cls t.2 = c then (t.1 : K) else 0).sum := by
  induction ts with
  | nil => simp [ArrowRel.formalSum]
  | cons t ts ih =>
    have h1 : ArrowRel.formalSum K (t :: ts) =
        Finsupp.single t.2 (t.1 : K) + ArrowRel.formalSum K ts := by
      simp [ArrowRel.formalSum]
    rw [h1, map_add, ih, classSum_single, List.map_cons, List.sum_cons]

/-- The class sum of a combination none of whose diagrams is without arrow ends. -/
theorem classSum_formalSum_eq_zero (cls : Diagram Unit → C) (c : C)
    (ts : List (ℤ × Diagram Unit)) (h : ∀ t ∈ ts, ¬t.2.Bare) :
    classSum K cls c (ArrowRel.formalSum K ts) = 0 := by
  classical
  rw [classSum_formalSum]
  refine List.sum_eq_zero ?_
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact if_neg fun hh => h t ht hh.2.1

/-- The combinations of arrow diagrams on which every class sum vanishes. -/
noncomputable def classKer (cls : Diagram Unit → C) : Submodule K (Diagram Unit →₀ K) :=
  ⨅ c, LinearMap.ker (classSum K cls c)

/-- A combination lies in the common kernel of the class sums when all of them vanish on
it. -/
theorem mem_classKer {cls : Diagram Unit → C} {x : Diagram Unit →₀ K} :
    x ∈ classKer K cls ↔ ∀ c, classSum K cls c x = 0 := by
  unfold classKer
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]

open Classical in
/-- On a combination all of whose class sums vanish, the sum of the coefficients of the valid
diagrams without arrow ends whose value under `cls` has a given property vanishes. -/
private theorem linearCombination_eq_zero_of_classSum {cls : Diagram Unit → C}
    {x : Diagram Unit →₀ K} (hx : ∀ c, classSum K cls c x = 0) (P : C → Prop) :
    Finsupp.linearCombination K
      (fun d : Diagram Unit => if d.Valid ∧ d.Bare ∧ P (cls d) then (1 : K) else 0) x = 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum,
    ← Finset.sum_fiberwise_of_maps_to (g := cls) (t := x.support.image cls)
      fun d hd => Finset.mem_image_of_mem cls hd]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hP : P c
  · have h := hx c
    rw [classSum, Finsupp.linearCombination_apply, Finsupp.sum] at h
    refine Eq.trans ?_ h
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hc : cls d = c
    · simp [hc, hP]
    · simp [hc]
  · refine Finset.sum_eq_zero fun d hd => ?_
    have hc : cls d = c := (Finset.mem_filter.1 hd).2
    simp [hc, hP]

open Classical in
/-- A linear map that sends every valid diagram without arrow ends to a combination whose class
sums are those of one such diagram, with the value of `cls` changed by `F`, and every other
diagram to a combination without class sums, preserves the vanishing of all class sums. -/
private theorem classSum_map_eq_zero {cls : Diagram Unit → C}
    (L : (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K)) (F : C → C)
    (hL : ∀ d c, classSum K cls c (L (Finsupp.single d 1)) =
      if d.Valid ∧ d.Bare ∧ F (cls d) = c then 1 else 0)
    {x : Diagram Unit →₀ K} (hx : ∀ c, classSum K cls c x = 0) (c : C) :
    classSum K cls c (L x) = 0 := by
  have e : (classSum K cls c).comp L = Finsupp.linearCombination K
      (fun d : Diagram Unit => if d.Valid ∧ d.Bare ∧ F (cls d) = c then (1 : K) else 0) := by
    refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      one_smul]
    exact hL d c
  have h := linearCombination_eq_zero_of_classSum K hx fun c' => F c' = c
  rw [← e] at h
  exact h

/-- A linear map that sends every diagram to a combination without class sums sends every
combination to one. -/
private theorem classSum_map_eq_zero_of_forall {cls : Diagram Unit → C}
    (L : (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K))
    (hL : ∀ d c, classSum K cls c (L (Finsupp.single d 1)) = 0) (x : Diagram Unit →₀ K)
    (c : C) : classSum K cls c (L x) = 0 := by
  have e : (classSum K cls c).comp L = 0 := by
    refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    exact hL d c
  exact LinearMap.congr_fun e x

end ClassSum

/-- Renumbering the arrows of a diagram without arrow ends does not change it. -/
private theorem mapMarks_map_of_bare {d : Diagram Unit} (hb : d.Bare) (f : ℕ → ℕ) :
    d.mapMarks (Mark.map f) = d := by
  obtain ⟨hs, hl⟩ := bare_iff.1 hb
  have hw : ∀ w : List Mark, (∀ x ∈ w, x = Mark.wen) → w.map (Mark.map f) = w := fun w hw =>
    (List.map_congr_left fun x hx => by rw [hw x hx]; rfl).trans (List.map_id w)
  have h1 : (d.strands.map fun s : Strand => (s.1, s.2.1.map (Mark.map f), s.2.2)) =
      d.strands :=
    (List.map_congr_left fun s hs' => by rw [hw _ (hs s hs')]; rfl).trans (List.map_id _)
  have h2 : (d.loops.map fun w : List Mark => w.map (Mark.map f)) = d.loops :=
    (List.map_congr_left fun w hw' => hw w (hl w hw')).trans (List.map_id _)
  unfold mapMarks
  rw [h1, h2]
  rfl

section Stable

variable (K : Type*) [Field K] {C : Type*}

/-- The function `cls` on arrow diagrams is a **class function of the diagrams without arrow
ends**, for skeleta with wens (`o = false`) or without (`o = true`): on valid diagrams without
arrow ends it takes the same value on diagrams that are equal as diagrams on a skeleton and,
when `o` is `false`, on diagrams that differ by a wen relation, and its values on a disjoint
union, on the image under a wiring diagram and on the term of an auxiliary operation are
determined by its values on the given diagrams. -/
structure IsArrowlessClass (o : Bool) (cls : Diagram Unit → C) : Prop where
  /-- Diagrams that are equal as diagrams on a skeleton have the same value. -/
  same : ∀ d d' : Diagram Unit, d.Valid → d'.Valid → d.Bare → Same d d' → cls d' = cls d
  /-- Diagrams that differ by a wen relation have the same value. -/
  wenMoves : o = false → ∀ d d' : Diagram Unit, d.Valid → d'.Valid → d.Bare →
    d' ∈ ArrowRel.wenMoves d → cls d' = cls d
  /-- The value on a disjoint union is determined by the values on the two diagrams. -/
  juxt : ∃ J : C → C → C, ∀ a b : Diagram Unit, a.Valid → a.Bare → b.Valid → b.Bare →
    cls (Diagram.juxt a b) = J (cls a) (cls b)
  /-- The value on the image under a wiring diagram is determined by the value on the
  diagram. -/
  rewire : ∀ {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out),
    ∃ G : C → C, ∀ d : Diagram Unit, d.Valid → d.Bare → cls (Diagram.rewire W d) = G (cls d)
  /-- The value on the term of an auxiliary operation is determined by the value on the
  diagram. -/
  aux : ∀ i : (End ⊕ End ⊕ End) ⊕ Unit, ∃ F : C → C, ∀ d d' : Diagram Unit, d.Valid →
    d.Bare → ArrowOp.aux i d = [(1, d')] → cls d' = F (cls d)

variable {o : Bool} {cls : Diagram Unit → C}

/-- All class sums of a class function of the diagrams without arrow ends vanish on the
relations of arrow diagrams. -/
theorem rel_subset_classKer (h : IsArrowlessClass o cls) : ArrowRel K o ⊆ classKer K cls := by
  classical
  intro r hr
  rw [SetLike.mem_coe, mem_classKer]
  intro c
  rcases hr with (((((⟨d, d', hd, hd', hs, rfl⟩ | ⟨d, a, b, hd, ha, hb, hab, rfl | rfl⟩) |
    ⟨-, d, a, hd, ha, rfl⟩) | ⟨d, v, m, hd, hv, hm, hmw, rfl⟩) |
    ⟨d, k, a, hd, hk, ha, rfl⟩) | ⟨ho, d, d', hd, hd', hw, rfl⟩) | ⟨-, d, d', hd, hw, rfl⟩
  · have hbb : d.Bare ↔ d'.Bare := by
      rcases hs with hs | ⟨σ, rfl⟩
      · rw [hd.bare_iff, hd'.bare_iff, hs.2.2.2.1]
      · exact (bare_mapMarks_map σ d).symm
    rw [map_sub, classSum_single, classSum_single]
    by_cases hb : d.Bare
    · have hc : cls d' = cls d := by
        rcases hs with hs | ⟨σ, rfl⟩
        · exact h.same d d' hd hd' hb hs
        · rw [mapMarks_map_of_bare hb]
      simp only [hd, hd', hb, hbb.1 hb, hc, true_and, sub_self]
    · rw [if_neg fun hh => hb hh.2.1, if_neg fun hh => hb (hbb.2 hh.2.1), sub_self]
  · have hb' := (hd.mem_marks (Finset.mem_range.1 hb)).1
    refine classSum_formalSum_eq_zero K cls c _ fun t ht => ?_
    simp only [ArrowRel.tcTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
    have hne : Mark.over b ≠ Mark.over a := fun h => hab (by cases h; rfl)
    rcases ht with rfl | rfl
    · exact ArrowRel.reattach_not_bare true hb' Sum.inl_ne_inr hne
    · exact ArrowRel.reattach_not_bare false hb' Sum.inl_ne_inr hne
  · have hbm := hd.mem_marks (Finset.mem_range.1 hb)
    refine classSum_formalSum_eq_zero K cls c _ fun t ht => ?_
    simp only [ArrowRel.fourTTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
    have hne1 : Mark.over b ≠ Mark.under a := fun h => by cases h
    have hne2 : Mark.under b ≠ Mark.under a := fun h => hab (by cases h; rfl)
    rcases ht with rfl | rfl | rfl | rfl
    · exact ArrowRel.reattach_not_bare true hbm.1 Sum.inl_ne_inr hne1
    · exact ArrowRel.reattach_not_bare false hbm.1 Sum.inl_ne_inr hne1
    · exact ArrowRel.reattach_not_bare true hbm.2 Sum.inl_ne_inr hne2
    · exact ArrowRel.reattach_not_bare false hbm.2 Sum.inl_ne_inr hne2
  · have ham := hd.mem_marks (Finset.mem_range.1 ha)
    refine classSum_formalSum_eq_zero K cls c _ fun t ht => ?_
    simp only [ArrowRel.riTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
    have hne : Mark.over a ≠ Mark.under a := fun h => by cases h
    rcases ht with rfl | rfl
    · exact ArrowRel.reattach_not_bare true ham.1 Sum.inl_ne_inr hne
    · exact ArrowRel.reattach_not_bare false ham.1 Sum.inl_ne_inr hne
  · refine classSum_formalSum_eq_zero K cls c _ fun t ht => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    intro hbare
    obtain ⟨s, hs, hε⟩ := hd.exists_strand_leg (Finset.mem_range.1 hv) l
    exact hmw (hbare m (mem_marks_insertAt ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, hε⟩))
  · rw [classSum_single, if_neg]
    rintro ⟨-, hbare, -⟩
    obtain ⟨s, hs, hε⟩ := hd.exists_strand_cap (Finset.mem_range.1 hk)
    exact absurd (hbare (Mark.under a)
      (mem_marks_insertAt ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, hε⟩)) Sum.inl_ne_inr
  · have hbb : d.Bare ↔ d'.Bare := by
      rw [hd.bare_iff, hd'.bare_iff, ArrowRel.chords_of_mem_wenMoves hw]
    rw [map_sub, classSum_single, classSum_single]
    by_cases hb : d.Bare
    · have hc : cls d' = cls d := h.wenMoves ho d d' hd hd' hb hw
      simp only [hd, hd', hb, hbb.1 hb, hc, true_and, sub_self]
    · rw [if_neg fun hh => hb hh.2.1, if_neg fun hh => hb (hbb.2 hh.2.1), sub_self]
  · obtain ⟨h1, h2⟩ := ArrowRel.not_bare_of_mem_wenTailMoves hw
    rw [map_add, classSum_single, classSum_single, if_neg fun hh => h1 hh.2.1,
      if_neg fun hh => h2 hh.2.1, add_zero]

/-- The disjoint union of two diagrams, as a combination of arrow diagrams. -/
private theorem juxtLin_single_single (a d : Diagram Unit) :
    juxtLin K (Finsupp.single a 1) (Finsupp.single d 1) =
      ArrowRel.formalSum K (juxtTerms a d) := by
  unfold juxtLin
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply,
    Finsupp.linearCombination_single, one_smul, one_smul]

open Classical in
/-- The class sums of the disjoint union of two diagrams. -/
private theorem classSum_juxtLin_single_single {J : C → C → C}
    (hJ : ∀ a b : Diagram Unit, a.Valid → a.Bare → b.Valid → b.Bare →
      cls (Diagram.juxt a b) = J (cls a) (cls b)) (a d : Diagram Unit) (c : C) :
    classSum K cls c (juxtLin K (Finsupp.single a 1) (Finsupp.single d 1)) =
      if (a.Valid ∧ a.Bare) ∧ d.Valid ∧ d.Bare ∧ J (cls a) (cls d) = c then 1 else 0 := by
  rw [juxtLin_single_single, juxtTerms]
  by_cases hv : a.Valid ∧ d.Valid
  · rw [if_pos hv, classSum_formalSum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Int.cast_one, bare_juxt]
    by_cases hb : a.Bare ∧ d.Bare
    · rw [hJ a d hv.1 hb.1 hv.2 hb.2]
      simp only [hv.1.juxt hv.2, hv.1, hv.2, hb.1, hb.2, and_self, true_and]
    · rw [if_neg fun hh => hb hh.2.1, if_neg fun hh => hb ⟨hh.1.2, hh.2.2.1⟩]
  · rw [if_neg hv, if_neg fun hh => hv ⟨hh.1.1, hh.2.1⟩]
    simp [ArrowRel.formalSum]

/-- The combinations on which all class sums of a class function of the diagrams without arrow
ends vanish are stable under the operations on arrow diagrams. -/
theorem stable_classKer (h : IsArrowlessClass o cls) : Stable K (classKer K cls) := by
  classical
  obtain ⟨J, hJ⟩ := h.juxt
  refine ⟨fun a x hx => ?_, fun a x hx => ?_, fun ins out W x hx => ?_, fun i x hx => ?_⟩
  · rw [mem_classKer] at hx ⊢
    by_cases ha : a.Valid ∧ a.Bare
    · refine classSum_map_eq_zero K (juxtLin K (Finsupp.single a 1)) (J (cls a))
        (fun d c => ?_) hx
      rw [classSum_juxtLin_single_single K hJ]
      simp only [ha, and_self, true_and]
    · refine classSum_map_eq_zero_of_forall K (juxtLin K (Finsupp.single a 1))
        (fun d c => ?_) x
      rw [classSum_juxtLin_single_single K hJ, if_neg fun hh => ha hh.1]
  · rw [mem_classKer] at hx ⊢
    by_cases ha : a.Valid ∧ a.Bare
    · refine classSum_map_eq_zero K ((juxtLin K).flip (Finsupp.single a 1))
        (fun c' => J c' (cls a)) (fun d c => ?_) hx
      rw [LinearMap.flip_apply, classSum_juxtLin_single_single K hJ]
      simp only [ha.1, ha.2, true_and, and_assoc]
    · refine classSum_map_eq_zero_of_forall K ((juxtLin K).flip (Finsupp.single a 1))
        (fun d c => ?_) x
      rw [LinearMap.flip_apply, classSum_juxtLin_single_single K hJ,
        if_neg fun hh => ha ⟨hh.2.1, hh.2.2.1⟩]
  · rw [mem_classKer] at hx ⊢
    obtain ⟨G, hG⟩ := h.rewire W
    refine classSum_map_eq_zero K (rewireLin K W) G (fun d c => ?_) hx
    have h1 : rewireLin K W (Finsupp.single d 1) =
        ArrowRel.formalSum K (guard d [(1, Diagram.rewire W d)]) := by
      unfold rewireLin
      rw [Finsupp.linearCombination_single, one_smul]
    rw [h1]
    unfold guard
    by_cases hd : d.Valid
    · have hall : ∀ t ∈ [((1 : ℤ), Diagram.rewire W d)], t.2.Valid := fun t ht => by
        rw [List.mem_singleton.1 ht]
        exact hd.rewire W
      rw [if_pos hd, if_pos hall, classSum_formalSum]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Int.cast_one, bare_rewire, hd.rewire W, hd, true_and]
      by_cases hb : d.Bare
      · rw [hG d hd hb]
      · rw [if_neg fun hh => hb hh.1, if_neg fun hh => hb hh.1]
    · rw [if_neg hd, if_neg fun hh => hd hh.1]
      simp [ArrowRel.formalSum]
  · rw [mem_classKer] at hx ⊢
    obtain ⟨F, hF⟩ := h.aux i
    refine classSum_map_eq_zero K (auxLin K i) F (fun d c => ?_) hx
    have h1 : auxLin K i (Finsupp.single d 1) =
        ArrowRel.formalSum K (guard d (ArrowOp.aux i d)) := by
      unfold auxLin
      rw [Finsupp.linearCombination_single, one_smul]
    rw [h1]
    unfold guard
    by_cases hd : d.Valid
    · have hall : ∀ t ∈ ArrowOp.aux i d, t.2.Valid := fun t ht =>
        ArrowOp.valid_of_mem_aux hd i ht
      have haug := ArrowOp.aug_aux i d
      rw [if_pos hd, if_pos hall]
      by_cases hb : d.Bare
      · obtain ⟨d', hd'⟩ := haug.2 hb
        have hm : ((1 : ℤ), d') ∈ ArrowOp.aux i d := by
          rw [hd']
          exact List.mem_singleton.2 rfl
        have hb' : d'.Bare := (haug.1 _ hm).2 hb
        have hv' : d'.Valid := hall _ hm
        rw [hd', classSum_formalSum]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Int.cast_one, hF d d' hd hb hd', hd, hb, hb', hv', true_and]
      · rw [if_neg fun hh => hb hh.2.1]
        exact classSum_formalSum_eq_zero K cls c _ fun t ht hbt => hb ((haug.1 t ht).1 hbt)
    · rw [if_neg hd, if_neg fun hh => hd hh.1]
      simp [ArrowRel.formalSum]

/-- The subspace divided out of the combinations of arrow diagrams lies in the common kernel of
the class sums of a class function of the diagrams without arrow ends. -/
theorem ideal_le_classKer (h : IsArrowlessClass o cls) : ideal K o ≤ classKer K cls :=
  sInf_le ⟨rel_subset_classKer K h, stable_classKer K h⟩

/-- The class sum of a class function of the diagrams without arrow ends, at a value `c`,
vanishes on the subspace divided out of the combinations of arrow diagrams, is `1` on the valid
diagrams without arrow ends at which the function takes the value `c`, and is `0` on all other
diagrams. -/
theorem classSum_spec (h : IsArrowlessClass o cls) (c : C) :
    (∀ x ∈ ideal K o, classSum K cls c x = 0) ∧
      ∀ d : Diagram Unit,
        (d.Valid → (∀ m ∈ d.marks, m = Mark.wen) → cls d = c →
          classSum K cls c (Finsupp.single d 1) = 1) ∧
        ((¬d.Valid ∨ (∃ m ∈ d.marks, m ≠ Mark.wen) ∨ ¬cls d = c) →
          classSum K cls c (Finsupp.single d 1) = 0) := by
  classical
  refine ⟨fun x hx => (mem_classKer K).1 (ideal_le_classKer K h hx) c,
    fun d => ⟨fun hd hb hc => ?_, fun hn => ?_⟩⟩
  · rw [classSum_single, if_pos ⟨hd, hb, hc⟩]
  · rw [classSum_single, if_neg]
    rintro ⟨hd, hb, hc⟩
    rcases hn with hn | ⟨m, hm, hmw⟩ | hn
    · exact hn hd
    · exact hmw (hb m hm)
    · exact hn hc

end Stable

section SkeletonClass

variable {κ : Type} (M : Diagram Bool → Diagram Bool → Prop)
  (u : κ → Diagram Bool → Diagram Bool)

/-- The skeleton of a diagram without arrow ends is the diagram with its list of chords
emptied. -/
private theorem skeleton_eq_setChords {d : Diagram Unit} (hb : d.Bare) :
    (d.skeleton : Diagram Bool) = d.setChords [] := by
  rw [skeleton_of_bare hb, reword_id]

/-- The class of the skeleton of an arrow diagram, among the skeleta for a relation `M` and
operations `u`, is a class function of the diagrams without arrow ends, when `M` contains the
equality of valid diagrams on a skeleton and, for skeleta with wens, the wen relations without
crossings between valid diagrams, and every auxiliary operation of the orientable foams acts
on these skeleta. -/
theorem isArrowlessClass_skeleton {o : Bool}
    (hS : ∀ a b : Diagram Bool, a.Valid → b.Valid → Same a b → M a b)
    (hW : o = false → ∀ a b : Diagram Bool, a.Valid → b.Valid →
      (MoveW2 a b ∨ MoveCW a b ∨ MoveTV a b) → M a b)
    (hF : ∀ i : (End ⊕ End ⊕ End) ⊕ Unit, ∃ F : Skeleton M u → Skeleton M u,
      ∀ a : Diagram Bool, a.Valid → (ofoamAux i a).Valid →
        F (Quot.mk _ a) = Quot.mk _ (ofoamAux i a)) :
    IsArrowlessClass o
      fun d : Diagram Unit => (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) where
  same d d' hd hd' hb hs := by
    have hb' : d'.Bare := hd'.bare_iff.2 (hs.2.2.2.1.trans (hd.bare_iff.1 hb))
    have hv : (d.setChords ([] : List Bool)).Valid := skeleton_eq_setChords hb ▸ hd.skeleton
    have hv' : (d'.setChords ([] : List Bool)).Valid :=
      skeleton_eq_setChords hb' ▸ hd'.skeleton
    have hsame : Same (d.setChords ([] : List Bool)) (d'.setChords []) :=
      ⟨hs.1, hs.2.1, hs.2.2.1, rfl, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
    change (Quot.mk _ (d'.skeleton : Diagram Bool) : Skeleton M u) = Quot.mk _ d.skeleton
    rw [skeleton_eq_setChords hb, skeleton_eq_setChords hb']
    exact (Quot.sound (Cong.of _ _ (Or.inl (hS _ _ hv hv' hsame)))).symm
  wenMoves ho d d' hd hd' hb hw := by
    have h0 : d.chords = [] := hd.bare_iff.1 hb
    have hb' : d'.Bare := hd'.bare_iff.2 ((ArrowRel.chords_of_mem_wenMoves hw).trans h0)
    have hv : (d.setChords ([] : List Bool)).Valid := skeleton_eq_setChords hb ▸ hd.skeleton
    have hv' : (d'.setChords ([] : List Bool)).Valid :=
      skeleton_eq_setChords hb' ▸ hd'.skeleton
    have hmove : MoveW2 (d.setChords ([] : List Bool)) (d'.setChords []) ∨
        MoveCW (d.setChords ([] : List Bool)) (d'.setChords []) ∨
        MoveTV (d.setChords ([] : List Bool)) (d'.setChords []) := by
      unfold ArrowRel.wenMoves at hw
      simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_filterMap] at hw
      rcases hw with ((⟨c, hc, -⟩ | rfl) | ⟨k, hk, hk'⟩) | ⟨v, hv, hv'⟩
      · rw [h0] at hc
        simp at hc
      · exact Or.inl rfl
      · split_ifs at hk' with hn
        cases hk'
        exact Or.inr (Or.inl ⟨k, hk, hn, rfl⟩)
      · split_ifs at hv' with hn
        cases hv'
        exact Or.inr (Or.inr ⟨v, hv, hn.1, hn.2.1, hn.2.2, rfl⟩)
    change (Quot.mk _ (d'.skeleton : Diagram Bool) : Skeleton M u) = Quot.mk _ d.skeleton
    rw [skeleton_eq_setChords hb, skeleton_eq_setChords hb']
    exact (Quot.sound (Cong.of _ _ (Or.inl (hW ho _ _ hv hv' hmove)))).symm
  juxt := ⟨Skeleton.juxt, fun _ _ ha _ hb _ => (Skeleton.juxt_mk_skeleton ha hb).symm⟩
  rewire W := ⟨Skeleton.rewire W, fun _ hd hb =>
    (Skeleton.rewire_mk_skeleton W hd (hd.bare_iff.1 hb)).symm⟩
  aux i := by
    obtain ⟨F, hF⟩ := hF i
    refine ⟨F, fun d d' hd hb he => ?_⟩
    obtain ⟨d'', hd'', -, h1, h2⟩ := ArrowOp.aux_of_bare i hd (hd.bare_iff.1 hb)
    have e : d' = d'' := by
      rw [h1] at he
      simpa using he.symm
    subst e
    change (Quot.mk _ (d'.skeleton : Diagram Bool) : Skeleton M u) = F (Quot.mk _ d.skeleton)
    rw [hF d.skeleton hd.skeleton (h2 ▸ hd''.skeleton), h2]

end SkeletonClass

/-- **The sum of the coefficients of the arrowless diagrams on a skeleton**: for every skeleton
`s` of w-tangled foams (`o = false`) or of orientable w-tangled foams (`o = true`) there is a
linear functional on the formal combinations of arrow diagrams that vanishes on the subspace
divided out, takes the value `1` on every valid diagram without arrow ends on the skeleton `s`
and the value `0` on every other diagram. -/
theorem exists_classSum_of_ideal (K : Type*) [Field K] (o : Bool) (s : (foamSig o).Kind) :
    ∃ χ : (Diagram Unit →₀ K) →ₗ[K] K, (∀ x ∈ ideal K o, χ x = 0) ∧
      ∀ d : Diagram Unit,
        (d.Valid → (∀ m ∈ d.marks, m = Mark.wen) → IsOnSkeleton o s d →
          χ (Finsupp.single d 1) = 1) ∧
        ((¬d.Valid ∨ (∃ m ∈ d.marks, m ≠ Mark.wen) ∨ ¬IsOnSkeleton o s d) →
          χ (Finsupp.single d 1) = 0) := by
  cases o with
  | false =>
    have h : IsArrowlessClass false fun d : Diagram Unit =>
        (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton WRel foamAux) := by
      refine isArrowlessClass_skeleton WRel foamAux
        (fun a b ha hb hs => Or.inl ⟨ha, hb, Or.inl hs⟩)
        (fun _ a b ha hb hm => Or.inr ⟨ha, hb, Or.inr hm⟩) ?_
      rintro (j | _)
      · refine ⟨Skeleton.aux j, fun a ha ha' => ?_⟩
        have ha'' : (foamAux j a).Valid := ha'
        change (Quot.mk _ (properOp (foamAux j) a) : Skeleton WRel foamAux) = _
        unfold properOp proper
        rw [if_pos ha, if_pos ha'']
        rfl
      · exact ⟨Quot.map wenjugate fun a b hab =>
          Cong.wenjugate_of (fun a b h => h.imp WRel.wenjugate Forget.wenjugate) hab,
          fun a _ _ => rfl⟩
    exact ⟨_, classSum_spec K h s.1⟩
  | true =>
    have h : IsArrowlessClass true fun d : Diagram Unit =>
        (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton ORel ofoamAux) := by
      refine isArrowlessClass_skeleton ORel ofoamAux
        (fun a b ha hb hs => ⟨ha, hb, Or.inl hs⟩) (fun ho => absurd ho (by decide)) ?_
      intro i
      refine ⟨Skeleton.aux i, fun a ha ha' => ?_⟩
      change (Quot.mk _ (properOp (ofoamAux i) a) : Skeleton ORel ofoamAux) = _
      unfold properOp proper
      rw [if_pos ha, if_pos ha']
    exact ⟨_, classSum_spec K h s.1⟩

end ArrowSpace

end WFoamB
