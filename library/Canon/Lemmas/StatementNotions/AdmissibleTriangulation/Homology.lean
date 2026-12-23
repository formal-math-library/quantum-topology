import Canon.Lemmas.SingularHomology.ThreeSets
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Cover

/-!
# The homology of the pieces of a triangulated space

The three open sets of the space of a triangulation without its vertices have no homology in
positive degrees, nor have their intersections, and in degree zero it consists of the functions on
their labels.

## Main results

* `TriangulatedSpace.union_eq`: the three sets cover the space without its vertices.
* `TriangulatedSpace.tet_inter_face_inter_edge` and others: their intersections.
* `TriangulatedSpace.Sheets.homologyEquiv_incl`: the maps between them in degree zero.
-/

noncomputable section

open AlgebraicTopology QuantumTeichmuller SingularHomology Topology TuraevViro

namespace StatementNotions

namespace TriangulatedSpace

variable {X : OrderedTriangulation}

namespace Sheets

variable {J : Type} (D : Sheets X J)

theorem ofPoint_mem_carrier {p : Point X} : ofPoint p ∈ D.carrier ↔ ∃ k, D.Mem k p := by
  simp only [carrier, Set.mem_iUnion, ofPoint_mem_sheet]
  exact ⟨fun ⟨_, k, hk, _⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨_, k, hk, rfl⟩⟩

theorem subsingleton_homology {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ) D.carrier n) := by
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  exact subsingleton_singularHomology_of_contractibleSpace_fibres (ModuleCat.of ℤ ℤ)
    D.continuous_labelOf D.contractibleSpace_preimage hn

/-- The homology in degree zero of the points in the pieces: the functions of the labels. -/
def homologyEquiv : subspaceHomology (ModuleCat.of ℤ ℤ) D.carrier 0 ≃ₗ[ℤ] J →₀ ℤ :=
  letI : TopologicalSpace J := ⊥
  haveI : DiscreteTopology J := ⟨rfl⟩
  sheetEquiv (ModuleCat.of ℤ ℤ) D.labelOf D.continuous_labelOf fun j =>
    haveI := D.contractibleSpace_preimage j
    inferInstance

theorem homologyEquiv_incl {J' : Type} (D' : Sheets X J') (φ : J → J')
    (h : D.carrier ⊆ D'.carrier)
    (hφ : ∀ k p, D.Mem k p → ∃ k', D'.Mem k' p ∧ D'.label k' = φ (D.label k))
    (z : subspaceHomology (ModuleCat.of ℤ ℤ) D.carrier 0) :
    D'.homologyEquiv (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) h 0 z) =
      Finsupp.mapDomain φ (D.homologyEquiv z) := by
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  let _ : TopologicalSpace J' := ⊥
  have : DiscreteTopology J' := ⟨rfl⟩
  refine sheetEquiv_map (ModuleCat.of ℤ ℤ) D.labelOf D.continuous_labelOf _ D'.labelOf
    D'.continuous_labelOf _ _ φ (fun y => ?_) z
  obtain ⟨y, hy⟩ := y
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  obtain ⟨k, hk⟩ := D.ofPoint_mem_carrier.1 hy
  rw [(D.labelOf_eq_iff (y := ⟨_, hy⟩)).2 (D.ofPoint_mem_sheet.2 ⟨k, hk, rfl⟩)]
  exact D'.labelOf_eq_iff.2 (D'.ofPoint_mem_sheet.2 (hφ k p hk))

end Sheets

theorem mem_tetSheets {p : Point X} : ofPoint p ∈ (tetSheets X).carrier ↔ ∀ a, 0 < p.2 a := by
  rw [Sheets.ofPoint_mem_carrier]
  exact ⟨fun ⟨_, h⟩ => (mem_cone.1 h.2).2 trivial, fun h => ⟨p.1, rfl,
    mem_cone.2 ⟨fun _ _ => False.elim, fun _ => h⟩⟩⟩

theorem mem_faceSheets {p : Point X} : ofPoint p ∈ (faceSheets X).carrier ↔
    ∃ i, ∀ a, a ≠ i → p.2 i < p.2 a := by
  rw [Sheets.ofPoint_mem_carrier]
  exact ⟨fun ⟨k, h⟩ => ⟨k.2, fun a ha => (mem_cone.1 h.2).1 _ a ⟨rfl, ha⟩⟩, fun ⟨i, h⟩ =>
    ⟨(p.1, i), rfl, mem_cone.2 ⟨by rintro _ b ⟨rfl, hb⟩; exact h b hb, False.elim⟩⟩⟩

theorem mem_edgeSheets {p : Point X} : ofPoint p ∈ (edgeSheets X).carrier ↔
    ∃ s : TetEdge, ∀ a ∉ s.1, ∀ b ∈ s.1, p.2 a < p.2 b := by
  rw [Sheets.ofPoint_mem_carrier]
  exact ⟨fun ⟨k, h⟩ => ⟨k.2, fun a ha b hb => (mem_cone.1 h.2).1 a b ⟨ha, hb⟩⟩, fun ⟨s, h⟩ =>
    ⟨(p.1, s), rfl, mem_cone.2 ⟨fun a b hab => h a hab.1 b hab.2, False.elim⟩⟩⟩

theorem tet_inter_face : (tetSheets X).carrier ∩ (faceSheets X).carrier =
    (sideSheets X).carrier := by
  ext y
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  refine (and_congr mem_tetSheets mem_faceSheets).trans ?_
  refine Iff.trans ?_ (Sheets.ofPoint_mem_carrier _).symm
  exact ⟨fun ⟨h, i, hi⟩ => ⟨(p.1, i), rfl, mem_cone.2 ⟨by rintro _ b ⟨rfl, hb⟩; exact hi b hb,
    fun _ => h⟩⟩, fun ⟨k, h⟩ => ⟨(mem_cone.1 h.2).2 trivial, k.2, fun a ha =>
      (mem_cone.1 h.2).1 _ a ⟨rfl, ha⟩⟩⟩

theorem tet_inter_edge : (tetSheets X).carrier ∩ (edgeSheets X).carrier =
    (tetEdgeSheets X).carrier := by
  ext y
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  refine (and_congr mem_tetSheets mem_edgeSheets).trans ?_
  refine Iff.trans ?_ (Sheets.ofPoint_mem_carrier _).symm
  exact ⟨fun ⟨h, s, hs⟩ => ⟨(p.1, s), rfl, mem_cone.2 ⟨fun a b hab => hs a hab.1 b hab.2,
    fun _ => h⟩⟩, fun ⟨k, h⟩ => ⟨(mem_cone.1 h.2).2 trivial, k.2, fun a ha b hb =>
      (mem_cone.1 h.2).1 a b ⟨ha, hb⟩⟩⟩

theorem exists_third : ∀ j k : Fin 3, ∃ m, m ≠ j ∧ m ≠ k := by
  decide

theorem exists_others : ∀ k : Fin 3, ∃ j l : Fin 3, j ≠ l ∧ j ≠ k ∧ l ≠ k := by
  decide

private theorem eq_or_eq_of_ne : ∀ {j k m l : Fin 3}, j ≠ k → m ≠ j → m ≠ k → l ≠ m →
    l = j ∨ l = k := by
  decide

/-- The two conditions on the order of the coordinates together. -/
theorem exists_flag_iff {x : Fin 4 → ℝ} {P : Prop} (hP : P → ∀ a, 0 < x a) :
    ((∃ i, ∀ a, a ≠ i → x i < x a) ∧ ∃ s : TetEdge, ∀ a ∉ s.1, ∀ b ∈ s.1, x a < x b) ↔
      ∃ i k, x ∈ cone (Flag i k) P := by
  constructor
  · rintro ⟨⟨i, hi⟩, s, hs⟩
    have his : i ∉ s.1 := by
      intro h
      obtain ⟨a, ha⟩ : ∃ a, a ∉ s.1 := by
        by_contra! hall
        have := Finset.card_le_card (fun a _ => hall a : Finset.univ ⊆ s.1)
        rw [s.2] at this
        simp at this
      exact (hs a ha i h).asymm (hi a fun e => ha (e ▸ h))
    obtain ⟨j, k, hjk, e⟩ := exists_eq_pair his
    obtain ⟨m, hmj, hmk⟩ := exists_third j k
    have hm : i.succAbove m ∉ s.1 := by
      rw [e, succAbove_mem_pair]
      exact not_or.2 ⟨hmj, hmk⟩
    refine ⟨i, m, mem_cone.2 ⟨?_, hP⟩⟩
    rintro a b (⟨rfl, hb⟩ | ⟨rfl, hb, hb'⟩)
    · exact hi b hb
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hb
      refine hs _ hm _ ?_
      rw [e, succAbove_mem_pair]
      exact eq_or_eq_of_ne hjk hmj hmk fun h => hb' (h ▸ rfl)
  · rintro ⟨i, k, h⟩
    have h' := (mem_cone.1 h).1
    obtain ⟨j, l, hjl, hj, hl⟩ := exists_others k
    refine ⟨⟨i, fun a ha => h' i a (.inl ⟨rfl, ha⟩)⟩,
      ⟨{i.succAbove j, i.succAbove l}, Finset.card_pair fun e =>
        hjl (Fin.succAbove_right_injective e)⟩, fun a ha b hb => ?_⟩
    have hb' : b ≠ i := fun e => notMem_pair (e ▸ hb)
    rcases eq_or_ne a i with rfl | hai
    · exact h' a b (.inl ⟨rfl, hb'⟩)
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hai
      obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq hb'
      simp only [succAbove_mem_pair] at ha hb
      obtain rfl : m = k := by
        by_contra hm
        exact ha (eq_or_eq_of_ne hjl hj.symm hl.symm hm)
      refine h' _ _ (.inr ⟨rfl, hb', fun e => ?_⟩)
      have hn := Fin.succAbove_right_injective e
      subst hn
      exact ha hb

theorem face_inter_edge : (faceSheets X).carrier ∩ (edgeSheets X).carrier =
    (flagSheets X).carrier := by
  ext y
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  refine (and_congr mem_faceSheets mem_edgeSheets).trans ?_
  refine Iff.trans ?_ (Sheets.ofPoint_mem_carrier _).symm
  refine (exists_flag_iff (P := False) False.elim).trans ?_
  exact ⟨fun ⟨i, k, h⟩ => ⟨((p.1, i), k), rfl, h⟩, fun ⟨k, h⟩ => ⟨k.1.2, k.2, h.2⟩⟩

theorem tet_inter_face_inter_edge :
    (tetSheets X).carrier ∩ (faceSheets X).carrier ∩ (edgeSheets X).carrier =
      (tetFlagSheets X).carrier := by
  rw [Set.inter_assoc]
  ext y
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  refine (and_congr mem_tetSheets (and_congr mem_faceSheets mem_edgeSheets)).trans ?_
  refine Iff.trans ?_ (Sheets.ofPoint_mem_carrier _).symm
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨i, k, hik⟩ := (exists_flag_iff (P := True) fun _ => h).1 h'
    exact ⟨((p.1, i), k), rfl, hik⟩
  · rintro ⟨k, h⟩
    have h0 := (mem_cone.1 h.2).2 trivial
    exact ⟨h0, (exists_flag_iff (P := True) fun _ => h0).2 ⟨_, _, h.2⟩⟩

private theorem exists_fourth : ∀ i c b : Fin 4, c ≠ i → b ≠ i → b ≠ c →
    ∃ d, ∀ a, a = i ∨ a = c ∨ a = b ∨ a = d := by
  decide

theorem union_eq : (tetSheets X).carrier ∪ (faceSheets X).carrier ∪ (edgeSheets X).carrier =
    (vertices X)ᶜ := by
  ext y
  constructor
  · rintro h ⟨t, a, rfl⟩
    have hv (b : Fin 4) (hb : b ≠ a) : stdSimplex.vertex (S := ℝ) a b = 0 := by
      simp [stdSimplex.vertex, hb]
    have h0 (b : Fin 4) : 0 ≤ stdSimplex.vertex (S := ℝ) a b := (stdSimplex.vertex a).2.1 b
    rcases h with (h | h) | h
    · obtain ⟨b, hb⟩ := exists_ne a
      exact (mem_tetSheets.1 h b).ne' (hv b hb)
    · obtain ⟨i, hi⟩ := mem_faceSheets.1 h
      obtain ⟨b, hb, hb'⟩ : ∃ b : Fin 4, b ≠ a ∧ b ≠ i := by
        clear h hi hv h0
        revert a i
        decide
      exact ((h0 i).trans_lt (hi b hb')).ne' (hv b hb)
    · obtain ⟨s, hs⟩ := mem_edgeSheets.1 h
      obtain ⟨b, hbs, hb⟩ : ∃ b ∈ s.1, b ≠ a :=
        Finset.exists_mem_ne (by rw [s.2]; norm_num) a
      obtain ⟨c, hc⟩ : ∃ c, c ∉ s.1 := by
        by_contra! hall
        have := Finset.card_le_card (fun a _ => hall a : Finset.univ ⊆ s.1)
        rw [s.2] at this
        simp at this
      exact ((h0 c).trans_lt (hs c hc b hbs)).ne' (hv b hb)
  · refine fun h => not_not.1 fun hy => h ?_
    obtain ⟨p, rfl⟩ := Quot.exists_rep y
    obtain ⟨t, x⟩ := p
    have h1 : ¬ ∀ a, 0 < x a := fun h => hy (.inl (.inl (mem_tetSheets.2 h)))
    have h2 : ¬ ∃ i, ∀ a, a ≠ i → x i < x a := fun h => hy (.inl (.inr (mem_faceSheets.2 h)))
    have h3 : ¬ ∃ s : TetEdge, ∀ a ∉ s.1, ∀ b ∈ s.1, x a < x b := fun h =>
      hy (.inr (mem_edgeSheets.2 h))
    push Not at h1 h2 h3
    obtain ⟨i, hi⟩ := h1
    obtain ⟨c, hci, hc⟩ := h2 i
    obtain ⟨a, ha, b, hb, hab⟩ := h3 ⟨{i, c}ᶜ, by
      rw [Finset.card_compl, Finset.card_pair hci.symm]
      rfl⟩
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, not_and_or,
      not_not] at ha hb
    have hi0 : x i = 0 := hi.antisymm (x.2.1 i)
    have hc0 : x c = 0 := (hc.trans hi).antisymm (x.2.1 c)
    have hb0 : x b = 0 := by
      refine (hab.trans ?_).antisymm (x.2.1 b)
      rcases ha with rfl | rfl
      · exact hi
      · exact hc0.le
    obtain ⟨d, hd⟩ := exists_fourth i c b hci hb.1 hb.2
    have h0 (a : Fin 4) (had : a ≠ d) : x a = 0 := by
      rcases hd a with rfl | rfl | rfl | rfl
      · exact hi0
      · exact hc0
      · exact hb0
      · exact absurd rfl had
    have hd1 : x d = 1 :=
      (Finset.sum_eq_single d (fun a _ => h0 a) fun h => absurd (Finset.mem_univ d) h).symm.trans
        x.2.2
    refine ⟨t, d, congrArg (fun x => ofPoint ⟨t, x⟩) (?_ : x = stdSimplex.vertex d)⟩
    ext a
    rcases eq_or_ne a d with rfl | had
    · simp [stdSimplex.vertex, hd1]
    · simp [stdSimplex.vertex, had, h0 a had]

end TriangulatedSpace

end StatementNotions

end
