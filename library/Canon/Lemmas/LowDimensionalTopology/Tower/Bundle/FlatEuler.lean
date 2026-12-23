/-
The alternating count of the cells on the band ends of a flat disc.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatEndCells
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatSheets
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold

/-!
# The count of the band ends of a flat disc

The weights on nested faces on the band ends are the polyhedron of the complex of chains of these
faces.  The alternating count of chains reduces to the alternating count of the faces, as a side
has two corners and a polygon as many corners as sides.  Over a disc the polyhedron is two discs,
so the count is two.

## Main results

* `LowDimensionalTopology.Tower.exists_mem_endFaces`: the kinds exhaust the faces on band ends.
* `LowDimensionalTopology.Tower.ncard_endFaces_eq_two`: the alternating count over a disc.
-/

open Set Metric AlgebraicTopology Geometry Geometry.SimplicialComplex NormalSurface NormalSurfaces
  NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

open scoped Classical in
/-- An alternating count of the chains in a finite ordered set, by a weight that cancels below
each element. -/
theorem sum_chains_eq {A : Type*} [PartialOrder A] (S : Finset A) (w : A → ℤ)
    (hw : ∀ a ∈ S, w a + ∑ b ∈ S with b < a, w b = 1) (D : Finset A) (hDS : D ⊆ S)
    (hD : ∀ a ∈ D, ∀ b ∈ S, b < a → b ∈ D) :
    ∑ t ∈ D.powerset.filter fun t : Finset A => t.Nonempty ∧ IsChain (· ≤ ·) (t : Set A),
      (-1 : ℤ) ^ (t.card + 1) = ∑ a ∈ D, w a := by
  induction hn : D.card using Nat.strong_induction_on generalizing D with
  | _ n ih =>
  subst hn
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp [Finset.filter_singleton]
  obtain ⟨a, haD, hmax⟩ := D.exists_maximal hne
  set chains := fun D : Finset A =>
    D.powerset.filter fun t : Finset A => t.Nonempty ∧ IsChain (· ≤ ·) (t : Set A) with hchains
  set L := S.filter (· < a) with hL
  have hLD : L ⊆ D.erase a := fun b hb => by
    obtain ⟨hbS, hba⟩ := Finset.mem_filter.1 hb
    exact Finset.mem_erase.2 ⟨hba.ne, hD a haD b hbS hba⟩
  have hlt : (D.erase a).card < D.card := Finset.card_erase_lt_of_mem haD
  have hrest := ih _ hlt (D.erase a) ((Finset.erase_subset _ _).trans hDS)
    (fun c hc b hb hbc => Finset.mem_erase.2 ⟨fun g => by
        subst g; exact hbc.not_ge (hmax (Finset.mem_erase.1 hc).2 hbc.le),
      hD c (Finset.mem_erase.1 hc).2 b hb hbc⟩) rfl
  have hbelow := ih _ ((Finset.card_le_card hLD).trans_lt hlt) L (Finset.filter_subset _ _)
    (fun c hc b hb hbc => Finset.mem_filter.2 ⟨hb, hbc.trans (Finset.mem_filter.1 hc).2⟩) rfl
  have ha : ∀ t ∈ insert ∅ (chains L), a ∉ t := fun t ht g => by
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact Finset.notMem_empty _ g
    · exact (Finset.mem_filter.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1 g)).2.false
  have hsplit : chains D = chains (D.erase a) ∪ (insert ∅ (chains L)).image (insert a) := by
    ext t
    simp only [hchains, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
      Finset.mem_insert]
    constructor
    · rintro ⟨ht, hne', hch⟩
      by_cases hat : a ∈ t
      · refine Or.inr ⟨t.erase a, ?_, Finset.insert_erase hat⟩
        rcases (t.erase a).eq_empty_or_nonempty with g | g
        · exact Or.inl g
        · refine Or.inr ⟨fun b hb => ?_, g,
            hch.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))⟩
          obtain ⟨hba, hbt⟩ := Finset.mem_erase.1 hb
          refine Finset.mem_filter.2 ⟨hDS (ht hbt), ?_⟩
          rcases hch hbt hat hba with g' | g'
          · exact g'.lt_of_ne hba
          · exact absurd (le_antisymm (hmax (ht hbt) g') g') hba
      · exact Or.inl ⟨fun b hb => Finset.mem_erase.2 ⟨fun g => hat (g ▸ hb), ht hb⟩, hne', hch⟩
    · rintro (⟨ht, hne', hch⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨ht.trans (Finset.erase_subset _ _), hne', hch⟩
      · rcases hs with rfl | ⟨hs, -, hch⟩
        · simp [haD]
        · refine ⟨Finset.insert_subset haD ((hs.trans hLD).trans (Finset.erase_subset _ _)),
            Finset.insert_nonempty _ _, ?_⟩
          rw [Finset.coe_insert]
          exact hch.insert fun b hb _ => Or.inr (Finset.mem_filter.1 (hs hb)).2.le
  change ∑ t ∈ chains D, (-1 : ℤ) ^ (t.card + 1) = _
  rw [hsplit, Finset.sum_union, Finset.sum_image, Finset.sum_insert (by simp [hchains]),
    ← Finset.add_sum_erase _ _ haD]
  · have hneg : ∑ t ∈ chains L, (-1 : ℤ) ^ ((insert a t).card + 1) = -∑ b ∈ L, w b := by
      rw [← hbelow, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.card_insert_of_notMem (ha t (Finset.mem_insert_of_mem ht)), pow_succ]
      ring
    have := hw a (hDS haD)
    simp only [Finset.card_insert_of_notMem (Finset.notMem_empty a), Finset.card_empty, hneg]
    simp only [hchains, hrest, ← hL] at this ⊢
    norm_num
    linarith
  · intro s hs t ht g
    rw [← Finset.erase_insert (ha s hs), ← Finset.erase_insert (ha t ht)]
    exact congrArg (Finset.erase · a) g
  · rw [Finset.disjoint_left]
    rintro t ht ht'
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht'
    exact (Finset.mem_erase.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1
      (Finset.mem_insert_self a s))).1 rfl

variable {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}

/-- A face with its centre on a band end has one of the three kinds. -/
theorem exists_mem_endFaces (h : IsLabelledNumbers V x) (a : CutFace V x)
    (ha : centreOf a.1 ∈ placedBand V x {r | |r| ≤ 1 / 4}) : ∃ k, a.1 ∈ endFaces V x k := by
  obtain ⟨C, c, S, hS, rfl⟩ := a
  obtain ⟨q, hq⟩ := (centreOf_faceSet_mem_band_iff h hS).1 ha
  obtain ⟨j, hj⟩ := hS
  have h3 := (card_positionSides_of_mem (hj hq)).1
  have hle := Finset.card_le_card hj
  have hpos := Finset.card_pos.2 ⟨_, hq⟩
  exact ⟨⟨3 - S.card, by omega⟩, (faceSet_mem_endFaces_iff h hq ⟨j, hj⟩ _).2
    (show S.card + (3 - S.card) = 3 by omega)⟩

/-- The kind of a face on a band end is unique. -/
theorem eq_of_mem_endFaces {k k' : Fin 3} {C : Finset (Fin N → ℝ)} (hC : C ∈ endFaces V x k)
    (hC' : C ∈ endFaces V x k') : k = k' :=
  Fin.ext (by have := hC.2.2.symm.trans hC'.2.2; omega)

/-- The faces of a kind among the faces of the cells. -/
theorem card_filter_endFaces [Fintype (CutFace V x)] (k : Fin 3)
    (p : Finset (Fin N → ℝ) → Prop)
    [DecidablePred fun a : CutFace V x => a.1 ∈ endFaces V x k ∧ p a.1] :
    (Finset.univ.filter fun a : CutFace V x => a.1 ∈ endFaces V x k ∧ p a.1).card =
      {C | C ∈ endFaces V x k ∧ p C}.ncard := by
  classical
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
  congr 1
  ext C
  simp only [Finset.coe_image, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hC => ⟨⟨C, hC.1.1⟩, hC, rfl⟩⟩

/-- The sign of a face by the number of its labels. -/
def faceSign (a : CutFace V x) : ℤ :=
  (-1) ^ (faceSupport a.1).card

/-- The faces with their centres on band ends. -/
def endSet (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) [Fintype (CutFace V x)] :
    Finset (CutFace V x) :=
  open scoped Classical in
  Finset.univ.filter fun a => centreOf a.1 ∈ placedBand V x {r | |r| ≤ 1 / 4}

open scoped Classical in
/-- The signs of the faces with a property count the kinds with alternating signs. -/
theorem sum_faceSign [Fintype (CutFace V x)] (h : IsLabelledNumbers V x)
    (p : Finset (Fin N → ℝ) → Prop) [DecidablePred fun a : CutFace V x => p a.1] :
    ∑ a ∈ endSet V x with p a.1, faceSign a =
      ({C | C ∈ endFaces V x 0 ∧ p C}.ncard : ℤ) - {C | C ∈ endFaces V x 1 ∧ p C}.ncard +
        {C | C ∈ endFaces V x 2 ∧ p C}.ncard := by
  set F := fun k : Fin 3 => Finset.univ.filter fun a : CutFace V x =>
    a.1 ∈ endFaces V x k ∧ p a.1 with hF
  have hu : (endSet V x).filter (fun a => p a.1) = Finset.univ.biUnion F := by
    ext a
    simp only [endSet, hF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨ha, hp⟩ => (exists_mem_endFaces h a ha).imp fun k hk => ⟨hk, hp⟩,
      fun ⟨k, hk, hp⟩ => ⟨hk.2.1, hp⟩⟩
  have hF' : ∀ k, ∑ a ∈ F k, faceSign a = (-1) ^ ((k : ℕ) + 2) * (F k).card := fun k => by
    rw [Finset.sum_congr rfl fun a ha => show faceSign a = (-1 : ℤ) ^ ((k : ℕ) + 2) by
      rw [faceSign, (Finset.mem_filter.1 ha).2.1.2.2], Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hu, Finset.sum_biUnion, Fin.sum_univ_three, hF', hF', hF']
  · simp only [hF, card_filter_endFaces]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  · intro k _ k' _ hk
    exact Finset.disjoint_left.2 fun a ha ha' => hk
      (eq_of_mem_endFaces (Finset.mem_filter.1 ha).2.1 (Finset.mem_filter.1 ha').2.1)

/-- The faces of a kind properly inside a face of a kind. -/
theorem setOf_ssubset_eq_endBelow (h : IsLabelledNumbers V x) {k k' : Fin 3}
    {C : Finset (Fin N → ℝ)} (hC : C ∈ endFaces V x k') :
    {D | D ∈ endFaces V x k ∧ D ⊂ C} = if k < k' then endBelow V x k C else ∅ := by
  ext D
  split_ifs with hk
  · exact ⟨fun g => ⟨g.1, g.2.subset⟩, fun g => ⟨g.1, g.2.ssubset_of_ne fun e =>
      hk.ne (eq_of_mem_endFaces g.1 (e ▸ hC))⟩⟩
  · simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hD hs
    obtain ⟨hle, heq⟩ := eq_of_endFaces_subset h hD hC hs.subset
    exact hs.ne (heq (le_antisymm hle (not_lt.1 hk)))

open scoped Classical in
/-- The signs below a face on a band end cancel against its own. -/
theorem faceSign_add_sum_below [Fintype (CutFace V x)] (h : IsLabelledNumbers V x)
    {a : CutFace V x} (ha : a ∈ endSet V x) :
    faceSign a + ∑ b ∈ endSet V x with b < a, faceSign b = 1 := by
  obtain ⟨k', hk'⟩ := exists_mem_endFaces h a (Finset.mem_filter.1 ha).2
  have hf : (endSet V x).filter (· < a) = (endSet V x).filter fun b => b.1 ⊂ a.1 := by
    ext b
    simp only [Finset.mem_filter]
    rfl
  rw [hf, sum_faceSign h (· ⊂ a.1), setOf_ssubset_eq_endBelow h hk',
    setOf_ssubset_eq_endBelow h hk',
    setOf_ssubset_eq_endBelow h hk', faceSign, hk'.2.2]
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k' with rfl | rfl | rfl
  · simp
  · simp [ncard_endBelow_side h hk']
  · simp [ncard_endBelow_polygon h hk']

open scoped Classical in
/-- The complex of nested faces on band ends. -/
def endComplex (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) [Fintype (CutFace V x)] :
    PreAbstractSimplicialComplex (CutFace V x) where
  faces := {s | s.Nonempty ∧ s ⊆ endSet V x ∧ IsChain (· ≤ ·) (s : Set (CutFace V x))}
  isRelLowerSet_faces _ hs := ⟨hs.1, fun _ ht hne =>
    ⟨hne, ht.trans hs.2.1, hs.2.2.mono (Finset.coe_subset.2 ht)⟩⟩

open scoped Classical in
/-- The weights on band ends are the polyhedron of the complex of nested faces. -/
theorem space_endComplex [Fintype (CutFace V x)] :
    (standardRealization (endComplex V x)).space = endWeights (V := V) (x := x) := by
  have hK : IsBasisRealization (standardRealization (endComplex V x)) (endComplex V x) := rfl
  ext y
  rw [hK.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨-, hsS, hch⟩, h0, h1, hoff⟩
    have hin : ∀ a, y a ≠ 0 → a ∈ s := fun a ha => by_contra fun g => ha (hoff a g)
    refine ⟨⟨⟨h0, ?_⟩, fun a _ => a.2, fun a b ha hb => ?_⟩,
      fun a ha => (Finset.mem_filter.1 (hsS (hin a ha))).2⟩
    · rw [← h1]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hoff i hi).symm
    · by_cases hab : a = b
      · exact Or.inl (hab ▸ subset_rfl)
      · exact hch (hin a ha) (hin b hb) hab
  · rintro ⟨⟨⟨h0, h1⟩, -, hnest⟩, hband⟩
    set s := Finset.univ.filter fun a => y a ≠ 0 with hs
    have h1' : ∑ a ∈ s, y a = 1 := by rw [hs, Finset.sum_filter_ne_zero, h1]
    refine ⟨s, ⟨Finset.nonempty_of_sum_ne_zero (h1'.trans_ne one_ne_zero),
      fun a ha => ?_, fun a ha b hb _ => ?_⟩, h0, h1', fun a ha => by simpa [hs] using ha⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hband a (Finset.mem_filter.1 ha).2⟩
    · exact hnest a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2

open scoped Classical in
/-- **The alternating count of the cells on the band ends of a flat disc.** -/
theorem ncard_endFaces_eq_two [Finite τ] (h : IsLabelledNumbers V x)
    (e : placedBand V x {0} ≃ₜ closedBall (0 : ℂ) 1) :
    ((endFaces V x 0).ncard : ℤ) - (endFaces V x 1).ncard + (endFaces V x 2).ncard = 2 := by
  have : Fintype (CutFace V x) := Fintype.ofFinite _
  have hK : IsBasisRealization (standardRealization (endComplex V x)) (endComplex V x) := rfl
  obtain ⟨g⟩ := nonempty_endWeights_homeomorph h e
  obtain ⟨-, -, hχ⟩ := exists_isHomologyFinite_and_eulerCharacteristic_space
    (standardRealization (endComplex V x)) hK.finite_faces
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have hball : IsHomologyFinite (closedBall (0 : ℂ) 1) 1 := isHomologyFinite_of_contractibleSpace
  rw [eulerCharacteristic_eq_of_homeomorph (Homeomorph.setCongr space_endComplex),
    ← eulerCharacteristic_eq_of_homeomorph g, (hball.sum hball).2,
    SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace] at hχ
  have hfaces : hK.finite_faces.toFinset =
      ((endSet V x).powerset.filter fun t : Finset (CutFace V x) =>
        t.Nonempty ∧ IsChain (· ≤ ·) (t : Set (CutFace V x))).image
        fun u => u.image fun v => (Pi.single v 1 : CutFace V x → ℝ) := by
    ext t
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨u, ⟨hn, hs, hc⟩, e⟩ => ⟨u, ⟨hs, hn, hc⟩, e⟩,
      fun ⟨u, ⟨hs, hn, hc⟩, e⟩ => ⟨u, ⟨hn, hs, hc⟩, e⟩⟩
  rw [hfaces, Finset.sum_image (Finset.image_injective single_one_injective').injOn] at hχ
  simp only [Finset.card_image_of_injective _ single_one_injective'] at hχ
  rw [sum_chains_eq (endSet V x) faceSign (fun a ha => by convert faceSign_add_sum_below h ha)
    (endSet V x) subset_rfl fun a _ b hb _ => hb] at hχ
  have hall : ∑ a ∈ endSet V x, faceSign a =
      ((endFaces V x 0).ncard : ℤ) - (endFaces V x 1).ncard + (endFaces V x 2).ncard := by
    simpa [Set.ofPred_mem_eq] using sum_faceSign h fun _ => True
  rw [hall] at hχ
  linarith

end LowDimensionalTopology.Tower
