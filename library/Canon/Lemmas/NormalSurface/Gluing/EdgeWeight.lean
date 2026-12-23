/-
The weight of a surface from its crossing numbers on the classes of oriented edges.
-/
import Canon.Lemmas.NormalSurface.Gluing.EdgeClasses
import Mathlib.Data.Set.Card

/-!
# Weight from crossing numbers

A surface that misses the vertices and meets the edges in finitely many points meets a class of
oriented edges as often as one of its edges.  A point of weight is met twice, once for each
orientation, except the midpoint of an edge glued to itself reversed, which lies in the surface
exactly when that edge is crossed an odd number of times.  Hence twice the weight is the sum over
the classes of the crossing numbers, increased by their parity on the classes that are their own
reverse (`TetrahedralGluing.two_mul_surfaceWeight`).
-/

open Set

namespace TetrahedralGluing

open NormalSurface

/-- A finite set with an involution, mapped so that the fibres are its orbits, counts twice its
image when the fixed points are counted twice. -/
theorem card_add_card_fixed {α β : Type*} [DecidableEq α] [DecidableEq β] (U : Finset α)
    (ι : α → α) (hι : ∀ q ∈ U, ι q ∈ U) (f : α → β)
    (hf : ∀ q ∈ U, ∀ q' ∈ U, f q' = f q ↔ q' = q ∨ q' = ι q) :
    U.card + (U.filter fun q => ι q = q).card = 2 * (U.image f).card := by
  rw [Finset.card_eq_sum_card_image f U,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := U.image f)
      (fun q hq => Finset.mem_image_of_mem f (Finset.mem_filter.1 hq).1),
    ← Finset.sum_add_distrib, Finset.card_eq_sum_ones (U.image f), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
  have hfib : U.filter (fun q' => f q' = f q) = {q, ι q} := by
    ext q'
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => (hf q hq q' h.1).1 h.2, fun h => by
      have hq' : q' ∈ U := by rcases h with rfl | rfl; exacts [hq, hι q hq]
      exact ⟨hq', (hf q hq q' hq').2 h⟩⟩
  rw [Finset.filter_comm, hfib]
  by_cases hfix : ι q = q
  · simp [hfix, Finset.filter_singleton]
  · have hq2 : ι (ι q) ≠ ι q := fun e => by
      have h1 := (hf q hq (ι q) (hι q hq)).2 (Or.inr rfl)
      rcases (hf (ι q) (hι q hq) q hq).1 h1.symm with h | h
      · exact hfix h.symm
      · exact hfix (h.trans e).symm
    simp [Finset.filter_insert, Finset.filter_singleton, hfix, hq2, Ne.symm hfix]

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The coordinates at which a surface meets a class of oriented edges. -/
def classTrace (S : Set g.space) (C : g.EdgeClass) : Set (Ioo (0 : ℝ) 1) :=
  {s | g.classPoint C s ∈ S}

/-- A class is met as often as each of its edges. -/
theorem encard_classTrace {S : Set g.space} (hcorner : ∀ t a, cornerPoint a ∉ g.tetrahedronPart t S)
    (o : OrientedEdge τ) :
    (g.classTrace S (g.edgeClass o)).encard =
      (g.tetrahedronPart o.1.1 S ∩ edgeOf o.1.2.1 o.1.2.2).encard := by
  let f : Ioo (0 : ℝ) 1 → stdSimplex ℝ (Fin 4) := fun s =>
    edgePoint o.1.2.1 o.1.2.2 s s.2.1.le s.2.2.le
  have hfa : ∀ s, (f s : Fin 4 → ℝ) o.1.2.1 = s := fun s => edgePoint_apply_left o.2 _ _ _
  have himage : g.tetrahedronPart o.1.1 S ∩ edgeOf o.1.2.1 o.1.2.2 =
      f '' g.classTrace S (g.edgeClass o) := by
    ext y
    constructor
    · rintro ⟨hy, hye⟩
      have heq := eq_edgePoint_of_mem o.2 hye
      have h0 : (y : Fin 4 → ℝ) o.1.2.1 ≠ 0 := fun h => hcorner o.1.1 o.1.2.2 <| by
        rwa [← (eq_cornerPoint_iff o.1.2.2 y).2 fun i hi => ?_]
        rcases eq_or_ne i o.1.2.1 with rfl | hia
        exacts [h, hye i hia hi]
      have h1 : (y : Fin 4 → ℝ) o.1.2.1 ≠ 1 := fun h => hcorner o.1.1 o.1.2.1 <| by
        rwa [← (eq_cornerPoint_iff o.1.2.1 y).2 fun i hi => ?_]
        rcases eq_or_ne i o.1.2.2 with rfl | hib
        · rw [coord_right_of_mem_edgeOf o.2 hye, h, sub_self]
        · exact hye i hi hib
      refine ⟨⟨(y : Fin 4 → ℝ) o.1.2.1, lt_of_le_of_ne (coord_nonneg y _) (Ne.symm h0),
        lt_of_le_of_ne (coord_le_one y _) h1⟩, ?_, heq.symm⟩
      change Quot.mk g.Glued ⟨o.1.1, f _⟩ ∈ S
      simp only [f, ← heq]
      exact hy
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hs, edgePoint_mem _ _ (s : ℝ) s.2.1.le s.2.2.le⟩
  rw [himage, Function.Injective.encard_image]
  exact fun s s' e => Subtype.ext (by rw [← hfa s, e, hfa s'])

/-- Twice the weight of a surface is the sum over the classes of oriented edges of the crossing
numbers, with the parity added on the classes that are their own reverse. -/
theorem two_mul_surfaceWeight [Fintype g.EdgeClass] [DecidableEq g.EdgeClass] {S : Set g.space}
    (hcorner : ∀ t a, cornerPoint a ∉ g.tetrahedronPart t S) (m : g.EdgeClass → ℕ)
    (hm : ∀ o : OrientedEdge τ,
      (g.tetrahedronPart o.1.1 S ∩ edgeOf o.1.2.1 o.1.2.2).encard = m (g.edgeClass o)) :
    2 * g.surfaceWeight S =
      ((∑ C, (m C + if g.reverseClass C = C then m C % 2 else 0) : ℕ) : ℕ∞) := by
  classical
  have hslice : ∀ C, (g.classTrace S C).encard = m C := fun C => by
    obtain ⟨o, rfl⟩ := g.exists_edgeClass C
    rw [g.encard_classTrace hcorner, hm]
  have hfin : ∀ C, (g.classTrace S C).Finite := fun C => finite_of_encard_eq_coe (hslice C)
  let T (C : g.EdgeClass) : Finset (Ioo (0 : ℝ) 1) := (hfin C).toFinset
  have hT : ∀ C, (T C).card = m C := fun C => by
    have := (hfin C).encard_eq_coe_toFinset_card.symm.trans (hslice C)
    exact_mod_cast this
  let U : Finset (g.EdgeClass × Ioo (0 : ℝ) 1) :=
    Finset.univ.biUnion fun C => (T C).image (Prod.mk C)
  have hU : ∀ q, q ∈ U ↔ g.classPoint q.1 q.2 ∈ S := fun q => by
    simp only [U, T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Set.Finite.mem_toFinset, classTrace]
    exact ⟨fun ⟨C, s, hs, e⟩ => e ▸ hs, fun h => ⟨q.1, q.2, h, rfl⟩⟩
  let inv : g.EdgeClass × Ioo (0 : ℝ) 1 → g.EdgeClass × Ioo (0 : ℝ) 1 := fun q =>
    (g.reverseClass q.1, opposite q.2)
  have hinv : ∀ q ∈ U, inv q ∈ U := fun q hq => by
    rw [hU] at hq ⊢
    rwa [classPoint_reverse]
  have hfib : ∀ q ∈ U, ∀ q' ∈ U,
      g.classPoint q'.1 q'.2 = g.classPoint q.1 q.2 ↔ q' = q ∨ q' = inv q := by
    intro q _ q' _
    constructor
    · intro h
      have h' : q' ∈ g.edgeAddresses (g.classPoint q.1 q.2) := by
        rw [← h, g.edgeAddresses_classPoint]
        exact Or.inl rfl
      rw [g.edgeAddresses_classPoint] at h'
      exact h'
    · rintro (rfl | rfl)
      · rfl
      · exact g.classPoint_reverse _ _
  have himage : S ∩ (⋃ (t : τ) (F : Finset (Fin 4)) (_ : F.card = 2), g.simplexSet t F) =
      ↑(U.image fun q => g.classPoint q.1 q.2) := by
    ext z
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_inter_iff, mem_iUnion,
      simplexSet]
    constructor
    · rintro ⟨hz, t, F, hF, y, hy, rfl⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hF
      have hye : y ∈ edgeOf a b := fun i hia hib => hy i (by simp [hia, hib])
      have hmem : y ∈ g.tetrahedronPart t S ∩ edgeOf a b := ⟨hz, hye⟩
      have h0 : (y : Fin 4 → ℝ) a ≠ 0 := fun h => hcorner t b <| by
        rwa [← (eq_cornerPoint_iff b y).2 fun i hi => ?_]
        rcases eq_or_ne i a with rfl | hia
        exacts [h, hye i hia hi]
      have h1 : (y : Fin 4 → ℝ) a ≠ 1 := fun h => hcorner t a <| by
        rwa [← (eq_cornerPoint_iff a y).2 fun i hi => ?_]
        rcases eq_or_ne i b with rfl | hib
        · rw [coord_right_of_mem_edgeOf hab hye, h, sub_self]
        · exact hye i hi hib
      have he := eq_edgePoint_of_mem hab hye
      refine ⟨(g.edgeClass ⟨(t, a, b), hab⟩, ⟨(y : Fin 4 → ℝ) a,
        lt_of_le_of_ne (coord_nonneg y _) (Ne.symm h0),
        lt_of_le_of_ne (coord_le_one y _) h1⟩), ?_, ?_⟩
      · rw [hU, classPoint_edgeClass]
        simp only [← he]
        exact hz
      · rw [classPoint_edgeClass]
        simp only [← he]
    · rintro ⟨⟨C, s⟩, hq, rfl⟩
      refine ⟨(hU _).1 hq, ?_⟩
      obtain ⟨o, rfl⟩ := g.exists_edgeClass C
      exact ⟨o.1.1, {o.1.2.1, o.1.2.2}, Finset.card_pair o.2, _, fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact edgePoint_mem _ _ (s : ℝ) s.2.1.le s.2.2.le i hi.1 hi.2, rfl⟩
  rw [surfaceWeight, himage, encard_coe_eq_coe_finsetCard]
  norm_cast
  rw [← card_add_card_fixed U inv hinv _ hfib, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.card_biUnion fun C _ D _ hne => Finset.disjoint_left.2 fun q hC hD => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨_, _, e⟩ := Finset.mem_image.1 hD
      exact hne (congrArg Prod.fst e).symm]
    exact Finset.sum_congr rfl fun C _ => by
      rw [Finset.card_image_of_injective _ fun a b e => congrArg Prod.snd e, hT]
  · rw [Finset.filter_biUnion, Finset.card_biUnion fun C _ D _ hne =>
      Finset.disjoint_left.2 fun q hC hD => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hC).1
        obtain ⟨_, _, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hD).1
        exact hne (congrArg Prod.fst e).symm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.filter_image, Finset.card_image_of_injective _ fun a b e => congrArg Prod.snd e]
    split_ifs with hC
    · rw [Finset.filter_congr fun s _ => show inv (C, s) = (C, s) ↔ opposite s = s by
        simp [inv, hC]]
      have hmem : ∀ s ∈ T C, opposite s ∈ T C := fun s hs => by
        simp only [T, Set.Finite.mem_toFinset, classTrace] at hs ⊢
        change g.classPoint C (opposite s) ∈ S
        rw [← hC, classPoint_reverse]
        exact hs
      have hpair := card_add_card_fixed (T C) opposite hmem
        (fun s => ({s, opposite s} : Finset (Ioo (0 : ℝ) 1))) fun s _ s' _ => by
          constructor
          · intro e
            simpa using (Finset.ext_iff.1 e s').1 (by simp)
          · rintro (rfl | rfl)
            · rfl
            · rw [show opposite (opposite s) = s from Subtype.ext (sub_sub_cancel 1 (s : ℝ)),
                Finset.pair_comm]
      have hle : ((T C).filter fun s => opposite s = s).card ≤ 1 :=
        Finset.card_le_one.2 fun s hs s' hs' => Subtype.ext <| by
          have h : 1 - (s : ℝ) = s := congrArg Subtype.val (Finset.mem_filter.1 hs).2
          have h' : 1 - (s' : ℝ) = s' := congrArg Subtype.val (Finset.mem_filter.1 hs').2
          linarith
      rw [hT] at hpair
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun s _ e => hC (congrArg Prod.fst e)

end TetrahedralGluing
