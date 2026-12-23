/-
Two lists of tetrahedra side by side, and the cut of such a list along discs in one summand.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.CornerLabels
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutList
import Canon.Manifold3.SphereRecognition

/-!
# The list of a disjoint union

The labels of the second list are shifted past those of the first.  The space of the joined list
is the disjoint union of the two spaces, and numbers of discs on the first list, continued by
zeros, cut it into the cut of the first and all of the second.

## Main definitions and results

* `NormalSurfaces.Haken.joinList`, `NormalSurfaces.Haken.joinNumbers`.
* `NormalSurfaces.Haken.exists_homeomorph_joinList`.
* `NormalSurfaces.Haken.exists_cutList_joinList`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology NormalSurface AbstractSimplicialComplex Manifold3
open NormalSurfaces.Retriangulate TetrahedralGluing

namespace NormalSurfaces.Haken

/-- Two lists of simplices side by side: the labels of the second are moved past the first. -/
def joinList (d d₀ : ℕ × List (List ℕ)) : ℕ × List (List ℕ) :=
  (d.1 + d₀.1, d.2 ++ d₀.2.map (List.map (· + d.1)))

variable {d d₀ : ℕ × List (List ℕ)}

/-- The joined list is a list of tetrahedra. -/
theorem isTetrahedronList_joinList (hd : IsTetrahedronList d) (hd₀ : IsTetrahedronList d₀) :
    IsTetrahedronList (joinList d d₀) := by
  intro l hl
  rcases List.mem_append.1 hl with h | h
  · obtain ⟨h1, h2, h3⟩ := hd l h
    exact ⟨h1, h2, fun v hv => ⟨(h3 v hv).1, (h3 v hv).2.trans (Nat.le_add_right _ _)⟩⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2, h3⟩ := hd₀ k hk
    refine ⟨by simpa using h1, h2.map fun _ _ => Nat.add_right_cancel, fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    obtain ⟨hu1, hu2⟩ := h3 u hu
    exact ⟨by omega, by show u + d.1 ≤ d.1 + d₀.1; omega⟩

/-- More room for labels does not change a sorted list. -/
private theorem sortLabels_add {n k : ℕ} {l : List ℕ} (hl : ∀ v ∈ l, v ≤ n) :
    sortLabels (n + k) l = sortLabels n l := by
  rw [sortLabels, sortLabels, show n + k + 1 = n + 1 + k by omega, List.range_add,
    List.filter_append, List.filter_map,
    List.filter_eq_nil_iff (l := List.range k).2 fun v _ => ?_, List.map_nil, List.append_nil]
  simp only [comp_apply, decide_eq_true_eq, List.idxOf_lt_length_iff]
  exact fun h => by have := hl _ h; omega

/-- Sorting commutes with a shift of the labels. -/
private theorem sortLabels_map_add {n k : ℕ} {l : List ℕ} :
    sortLabels (k + n) (l.map (· + k)) = (sortLabels n l).map (· + k) := by
  rw [sortLabels, sortLabels, show k + n + 1 = k + (n + 1) by omega, List.range_add,
    List.filter_append, List.filter_map, List.filter_eq_nil_iff.2 fun v hv => ?_, List.nil_append,
    show (fun x => k + x) = fun x => x + k from funext fun x => Nat.add_comm k x]
  · refine congrArg _ (List.filter_congr fun v _ => decide_eq_decide.2 ?_)
    simp only [List.idxOf_lt_length_iff, List.mem_map, Nat.add_right_cancel_iff, exists_eq_right]
  · simp only [decide_eq_true_eq, List.idxOf_lt_length_iff, List.mem_map]
    rintro ⟨u, -, hu⟩
    have := List.mem_range.1 hv
    omega

/-- An old member is not added. -/
private theorem insertNew_of_mem {l : List ℕ} {acc : List (List ℕ)} (h : l ∈ acc) :
    insertNew l acc = acc := by
  rw [insertNew, decide_eq_true (List.idxOf_lt_length_iff.2 h), cond_true]

/-- A new member is put in front. -/
private theorem insertNew_of_notMem {l : List ℕ} {acc : List (List ℕ)} (h : l ∉ acc) :
    insertNew l acc = l :: acc := by
  rw [insertNew, decide_eq_false fun e => h (List.idxOf_lt_length_iff.1 e), cond_false]

/-- **The tetrahedra of the joined list.** -/
theorem tetraList_joinList (hd : IsTetrahedronList d) (hd₀ : IsTetrahedronList d₀) :
    tetraList (joinList d d₀) = tetraList d ++ (tetraList d₀).map (List.map (· + d.1)) := by
  have hmap : ∀ L : List (List ℕ), (L.map (List.map (· + d.1))).foldr insertNew [] =
      (L.foldr insertNew []).map (List.map (· + d.1)) := by
    have hinj : Injective (List.map (· + d.1)) :=
      List.map_injective_iff.2 fun a b => Nat.add_right_cancel
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih]
      have hiff := List.mem_map_of_injective hinj (a := a) (l := L.foldr insertNew [])
      by_cases h : a ∈ L.foldr insertNew []
      · rw [insertNew_of_mem (hiff.2 h), insertNew_of_mem h]
      · rw [insertNew_of_notMem (mt hiff.1 h), insertNew_of_notMem h, List.map_cons]
  have happ : ∀ (A acc : List (List ℕ)), (∀ a ∈ A, a ∉ acc) →
      A.foldr insertNew acc = A.foldr insertNew [] ++ acc := fun A acc => by
    induction A with
    | nil => simp
    | cons a A ih =>
      intro h
      rw [List.foldr_cons, List.foldr_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
      by_cases h' : a ∈ A.foldr insertNew []
      · rw [insertNew_of_mem (List.mem_append_left acc h'), insertNew_of_mem h']
      · rw [insertNew_of_notMem fun e => (List.mem_append.1 e).elim h' (h a List.mem_cons_self),
          insertNew_of_notMem h', List.cons_append]
  have h1 : d.2.map (sortLabels (d.1 + d₀.1)) = d.2.map (sortLabels d.1) :=
    List.map_congr_left fun l hl => sortLabels_add fun v hv => ((hd l hl).2.2 v hv).2
  have h2 : (d₀.2.map (List.map (· + d.1))).map (sortLabels (d.1 + d₀.1)) =
      (d₀.2.map (sortLabels d₀.1)).map (List.map (· + d.1)) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun l _ => sortLabels_map_add
  simp only [tetraList, joinList]
  rw [List.map_append, List.foldr_append, h1, h2, hmap]
  refine happ _ _ fun a ha ha' => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha'
  obtain ⟨l, hl, hla⟩ := List.mem_map.1 ha
  obtain ⟨l₀, hl₀, rfl⟩ := mem_tetraList.1 hb
  obtain ⟨hlen, -, hle⟩ := hd₀ l₀ hl₀
  obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (show 0 < l₀.length by omega)
  have hv' : v + d.1 ∈ sortLabels d.1 l := hla ▸ List.mem_map.2
    ⟨v, mem_sortLabels.2 ⟨(hle v hv).2, hv⟩, rfl⟩
  have := (hle v hv).1
  have := (mem_sortLabels.1 hv').1
  omega

/-- The labels of the first list among those of the joined one. -/
def leftLabel (d d₀ : ℕ × List (List ℕ)) (v : Fin (d.1 + 1)) : Fin ((joinList d d₀).1 + 1) :=
  ⟨v, by show (v : ℕ) < d.1 + d₀.1 + 1; omega⟩

/-- The labels of the second list among those of the joined one. -/
def rightLabel (d d₀ : ℕ × List (List ℕ)) (v : Fin (d₀.1 + 1)) : Fin ((joinList d d₀).1 + 1) :=
  ⟨v + d.1, by show (v : ℕ) + d.1 < d.1 + d₀.1 + 1; omega⟩

/-- The shift of labels is injective. -/
theorem rightLabel_injective : Injective (rightLabel d d₀) := fun _ _ h =>
  Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

/-- The inclusion of labels is injective. -/
theorem leftLabel_injective : Injective (leftLabel d d₀) := fun _ _ h =>
  Fin.ext (congrArg Fin.val h :)

/-- Weights on the first labels as weights on all. -/
noncomputable def leftWeights (d d₀ : ℕ × List (List ℕ)) (x : Fin (d.1 + 1) → ℝ) :
    Fin ((joinList d d₀).1 + 1) → ℝ :=
  extend (leftLabel d d₀) x 0

/-- Weights on the second labels as weights on all. -/
noncomputable def rightWeights (d d₀ : ℕ × List (List ℕ)) (x : Fin (d₀.1 + 1) → ℝ) :
    Fin ((joinList d d₀).1 + 1) → ℝ :=
  extend (rightLabel d d₀) x 0

/-- Weights moved along an injection make a point of the simplex just when the first do. -/
private theorem extend_mem_stdSimplex {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → κ}
    (hf : Injective f) (x : ι → ℝ) :
    extend f x 0 ∈ stdSimplex ℝ κ ↔ x ∈ stdSimplex ℝ ι := by
  have hsum : ∑ i, x i = ∑ k, extend f x 0 k :=
    Fintype.sum_of_injective f hf _ _ (fun k hk => extend_apply' _ _ _ hk)
      fun i => (hf.extend_apply _ _ i).symm
  refine ⟨fun h => ⟨fun i => hf.extend_apply x 0 i ▸ h.1 (f i), hsum.trans h.2⟩,
    fun h => ⟨fun k => ?_, hsum ▸ h.2⟩⟩
  by_cases hk : ∃ i, f i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [hf.extend_apply]
    exact h.1 i
  · rw [extend_apply' _ _ _ hk]
    rfl

/-- A point whose weights lie on the image of the labels comes from one. -/
private theorem extend_comp_eq {ι κ : Type*} {f : ι → κ} (hf : Injective f) {z : κ → ℝ}
    (hz : ∀ k, z k ≠ 0 → ∃ i, f i = k) : extend f (z ∘ f) 0 = z := by
  funext k
  by_cases hk : ∃ i, f i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [hf.extend_apply, comp_apply]
  · rw [extend_apply' _ _ _ hk]
    exact (not_not.1 (mt (hz k) hk)).symm

/-- The first space goes into the joined one. -/
theorem leftWeights_mem {x : Fin (d.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace d) :
    leftWeights d d₀ x ∈ tetrahedraSpace (joinList d d₀) := by
  obtain ⟨h1, l, hl, h2⟩ := mem_space_iff_support.1 hx
  refine mem_space_iff_support.2 ⟨(extend_mem_stdSimplex leftLabel_injective x).2 h1, l,
    List.mem_append_left _ hl, fun v hv => ?_⟩
  by_cases hk : ∃ i, leftLabel d d₀ i = v
  · obtain ⟨i, rfl⟩ := hk
    rw [leftWeights, leftLabel_injective.extend_apply] at hv
    exact h2 i hv
  · exact (hv (extend_apply' _ _ _ hk)).elim

/-- The second space goes into the joined one. -/
theorem rightWeights_mem {x : Fin (d₀.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace d₀) :
    rightWeights d d₀ x ∈ tetrahedraSpace (joinList d d₀) := by
  obtain ⟨h1, l, hl, h2⟩ := mem_space_iff_support.1 hx
  refine mem_space_iff_support.2 ⟨(extend_mem_stdSimplex rightLabel_injective x).2 h1,
    l.map (· + d.1), List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩), fun v hv => ?_⟩
  by_cases hk : ∃ i, rightLabel d d₀ i = v
  · obtain ⟨i, rfl⟩ := hk
    rw [rightWeights, rightLabel_injective.extend_apply] at hv
    exact List.mem_map.2 ⟨i, h2 i hv, rfl⟩
  · exact (hv (extend_apply' _ _ _ hk)).elim

/-- The two spaces do not meet in the joined one. -/
theorem leftWeights_ne_rightWeights (hd₀ : IsTetrahedronList d₀)
    (x : Fin (d.1 + 1) → ℝ) {y : Fin (d₀.1 + 1) → ℝ}
    (hy : y ∈ tetrahedraSpace d₀) : leftWeights d d₀ x ≠ rightWeights d d₀ y := by
  intro he
  obtain ⟨hy1, l, hl, hy2⟩ := mem_space_iff_support.1 hy
  obtain ⟨v, hv⟩ : ∃ v, y v ≠ 0 := by
    by_contra! h
    simpa [h] using hy1.2
  have h := congrFun he (rightLabel d d₀ v)
  rw [rightWeights, rightLabel_injective.extend_apply, leftWeights, extend_apply'] at h
  · exact hv h.symm
  · rintro ⟨u, hu⟩
    have h' : (u : ℕ) = v + d.1 := congrArg Fin.val hu
    have := ((hd₀ l hl).2.2 v (hy2 v hv)).1
    omega

/-- Every point of the joined space comes from one of the two. -/
theorem exists_weights_eq (hd : IsTetrahedronList d) {z : Fin ((joinList d d₀).1 + 1) → ℝ}
    (hz : z ∈ tetrahedraSpace (joinList d d₀)) :
    (∃ x ∈ tetrahedraSpace d, leftWeights d d₀ x = z) ∨
      ∃ y ∈ tetrahedraSpace d₀, rightWeights d d₀ y = z := by
  obtain ⟨h1, l, hl, h2⟩ := mem_space_iff_support.1 hz
  rcases List.mem_append.1 hl with hl | hl
  · have he : leftWeights d d₀ (z ∘ leftLabel d d₀) = z :=
      extend_comp_eq leftLabel_injective fun k hk =>
        ⟨⟨k, Nat.lt_succ_of_le ((hd l hl).2.2 k (h2 k hk)).2⟩, Fin.ext rfl⟩
    refine Or.inl ⟨z ∘ leftLabel d d₀, mem_space_iff_support.2 ⟨?_, l, hl, fun v hv => h2 _ hv⟩, he⟩
    rw [← extend_mem_stdSimplex leftLabel_injective]
    exact he.symm ▸ h1
  · obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.1 hl
    have he : rightWeights d d₀ (z ∘ rightLabel d d₀) = z :=
      extend_comp_eq rightLabel_injective fun k hk => by
        obtain ⟨u, hu, huk⟩ := List.mem_map.1 (h2 k hk)
        exact ⟨⟨u, by have hk' : (k : ℕ) < d.1 + d₀.1 + 1 := k.isLt; omega⟩, Fin.ext huk⟩
    refine Or.inr ⟨z ∘ rightLabel d d₀, mem_space_iff_support.2 ⟨?_, k₀, hk₀, fun v hv => ?_⟩, he⟩
    · rw [← extend_mem_stdSimplex rightLabel_injective]
      exact he.symm ▸ h1
    · obtain ⟨u, hu, huk⟩ := List.mem_map.1 (h2 _ hv)
      obtain rfl : u = v := Nat.add_right_cancel huk
      exact hu

/-- The space of a list is compact. -/
private theorem isCompact_space (c : ℕ × List (List ℕ)) : IsCompact (tetrahedraSpace c) := by
  rw [tetrahedraSpace]
  refine c.2.finite_toSet.isCompact_biUnion fun l _ => ?_
  refine (isCompact_stdSimplex ℝ _).of_isClosed_subset ?_ fun _ h => h.1
  simp only [closedFace, ofPred_and, ofPred_forall]
  exact (isClosed_stdSimplex ℝ _).inter
    (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const)

/-- Two compact sets placed apart by injective maps make their sum. -/
theorem exists_homeomorph_sum {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] [T2Space Z] {P : Set A} {Q : Set B} {R : Set Z} (hP : IsCompact P)
    (hQ : IsCompact Q) {f : A → Z} {g : B → Z} (hf : Continuous f) (hg : Continuous g)
    (hfi : InjOn f P) (hgi : InjOn g Q) (hne : ∀ a ∈ P, ∀ b ∈ Q, f a ≠ g b)
    (hR : R = f '' P ∪ g '' Q) : ∃ e : ↥P ⊕ ↥Q ≃ₜ ↥R,
      (∀ a, (e (.inl a) : Z) = f a) ∧ ∀ b, (e (.inr b) : Z) = g b := by
  have := isCompact_iff_compactSpace.1 hP
  have := isCompact_iff_compactSpace.1 hQ
  subst hR
  let φ : ↥P ⊕ ↥Q → ↥(f '' P ∪ g '' Q) := Sum.elim
    (fun a => ⟨f a, Or.inl ⟨a, a.2, rfl⟩⟩) (fun b => ⟨g b, Or.inr ⟨b, b.2, rfl⟩⟩)
  have hφc : Continuous φ := continuous_sum_dom.2
    ⟨(hf.comp continuous_subtype_val).subtype_mk _, (hg.comp continuous_subtype_val).subtype_mk _⟩
  have hφb : Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) h <;> replace h := congrArg Subtype.val h
      · exact congrArg _ (Subtype.ext (hfi a.2 b.2 h))
      · exact (hne _ a.2 _ b.2 h).elim
      · exact (hne _ b.2 _ a.2 h.symm).elim
      · exact congrArg _ (Subtype.ext (hgi a.2 b.2 h))
    · rintro ⟨-, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩⟩
      exacts [⟨.inl ⟨a, ha⟩, rfl⟩, ⟨.inr ⟨b, hb⟩, rfl⟩]
  exact ⟨hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb), fun _ => rfl, fun _ => rfl⟩

/-- Moving weights along a map of labels is continuous. -/
private theorem continuous_extend_weights {ι κ : Type*} (f : ι → κ) :
    Continuous fun x : ι → ℝ => extend f x 0 := continuous_pi fun k => by
  classical
  by_cases hk : ∃ i, f i = k
  · simp only [extend_def, dif_pos hk]
    exact continuous_apply _
  · simp only [extend_def, dif_neg hk]
    exact continuous_const

/-- Weights moved along an injection determine the first. -/
private theorem injOn_extend {ι κ : Type*} {f : ι → κ} (hf : Injective f) (P : Set (ι → ℝ)) :
    InjOn (fun x => extend f x (0 : κ → ℝ)) P := fun x _ y _ h => funext fun i => by
  have h' := congrFun h (f i)
  simpa only [hf.extend_apply] using h'

/-- **The space of the joined list is the disjoint union.** -/
theorem exists_homeomorph_joinList (hd : IsTetrahedronList d) (hd₀ : IsTetrahedronList d₀) :
    ∃ e : ↥(tetrahedraSpace d) ⊕ ↥(tetrahedraSpace d₀) ≃ₜ ↥(tetrahedraSpace (joinList d d₀)),
      (∀ x, (e (.inl x) : Fin _ → ℝ) = leftWeights d d₀ x) ∧
        ∀ x, (e (.inr x) : Fin _ → ℝ) = rightWeights d d₀ x :=
  exists_homeomorph_sum (isCompact_space d) (isCompact_space d₀)
    (continuous_extend_weights _) (continuous_extend_weights _)
    (injOn_extend leftLabel_injective _)
    (injOn_extend rightLabel_injective _)
    (fun x _ _ hy => leftWeights_ne_rightWeights hd₀ x hy)
    (Subset.antisymm (fun _ hz => exists_weights_eq hd hz) (union_subset
      (image_subset_iff.2 fun _ => leftWeights_mem) (image_subset_iff.2 fun _ => rightWeights_mem)))

/-! ### Numbers on the first summand -/

/-- Numbers on the tetrahedra of the first list, continued by zeros. -/
def joinNumbers (d d₀ : ℕ × List (List ℕ)) (y : Fin (tetraList d).length × Fin 10 → ℕ) :
    Fin (tetraList (joinList d d₀)).length × Fin 10 → ℕ :=
  fun p => if h : (p.1 : ℕ) < (tetraList d).length then y (⟨p.1, h⟩, p.2) else 0

/-- The numbers of discs in a tetrahedron fix its bands. -/
private theorem flatBand_congr {τ σ : Type} {x : τ × Fin 10 → ℕ} {y : σ × Fin 10 → ℕ} {t : τ}
    {s : σ} (h : ∀ k, x (t, k) = y (s, k)) (R : Set ℝ) : flatBand x t R = flatBand y s R := by
  ext z
  simp [flatBand, discLevel, cornerLevel, squareLevel, edgeGaps, edgeCount, arcSum, h]

/-- The numbers of discs in a tetrahedron fix its gaps. -/
private theorem edgeGaps_congr {τ σ : Type} {x : τ × Fin 10 → ℕ} {y : σ × Fin 10 → ℕ} {t : τ}
    {s : σ} (h : ∀ k, x (t, k) = y (s, k)) (b c : Fin 4) : edgeGaps x t b c = edgeGaps y s b c := by
  simp [edgeGaps, edgeCount, arcSum, h]

/-- The labels of the corners of a listed tetrahedron increase. -/
theorem strictMono_of_cornerLabel {c : ℕ × List (List ℕ)} (hc : IsTetrahedronList c)
    {V : Fin (tetraList c).length → Fin 4 → Fin (c.1 + 1)}
    (hlab : ∀ (t : Fin (tetraList c).length) (b : Fin 4), cornerLabel (tetraList c) t b = V t b)
    (t : Fin (tetraList c).length) : StrictMono (V t) := fun a b hab => by
  obtain ⟨-, -, -, -, -, hlen, -⟩ := exists_cornerLabels hc
  obtain ⟨k, -, hk⟩ := mem_tetraList.1 (List.getElem_mem t.isLt)
  have hsort : ((tetraList c)[(t : ℕ)]).Pairwise (· < ·) :=
    hk ▸ List.pairwise_lt_range.filter _
  have hget : ∀ b : Fin 4, (V t b : ℕ) =
      ((tetraList c)[(t : ℕ)])[(b : ℕ)]'(by rw [hlen]; exact b.isLt) := fun b => by
    rw [← hlab, cornerLabel, List.getD_eq_getElem _ _ t.isLt, List.getD_eq_getElem]
  rw [Fin.lt_def, hget, hget]
  exact List.pairwise_iff_getElem.1 hsort _ _ _ _ hab

/-- Placing commutes with moving the labels. -/
private theorem placeMap_comp {τ : Type} {N M : ℕ} {f : Fin N → Fin M} (hf : Injective f)
    {W : τ → Fin 4 → Fin M} {V : τ → Fin 4 → Fin N} (hV : ∀ t, Injective (V t)) {t : τ}
    (h : ∀ b, W t b = f (V t b)) (hW : ∀ t, Injective (W t)) (z : Fin 4 → ℝ) :
    placeMap W t z = extend f (placeMap V t z) 0 := by
  funext v
  by_cases hv : ∃ b, W t b = v
  · obtain ⟨b, rfl⟩ := hv
    rw [placeMap_apply_label hW, h, hf.extend_apply, placeMap_apply_label hV]
  · rw [placeMap_apply_of_notMem _ _ fun b hb => hv ⟨b, hb⟩]
    by_cases hk : ∃ u, f u = v
    · obtain ⟨u, rfl⟩ := hk
      rw [hf.extend_apply, placeMap_apply_of_notMem]
      exact fun b hb => hv ⟨b, by rw [h, hb]⟩
    · rw [extend_apply' _ _ _ hk]
      rfl

/-- The labels of a joined list are the labels of the two lists. -/
private theorem exists_joinLabels (hd : IsTetrahedronList d) (hd₀ : IsTetrahedronList d₀)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) :
    ∃ (W : Fin (tetraList (joinList d d₀)).length → Fin 4 → Fin ((joinList d d₀).1 + 1))
      (U : Fin (tetraList d₀).length → Fin 4 → Fin (d₀.1 + 1))
      (inl : Fin (tetraList d).length → Fin (tetraList (joinList d d₀)).length)
      (inr : Fin (tetraList d₀).length → Fin (tetraList (joinList d d₀)).length),
      (∀ (t : Fin (tetraList (joinList d d₀)).length) (b : Fin 4),
        cornerLabel (tetraList (joinList d d₀)) t b = W t b) ∧
      (∀ t, Injective (W t)) ∧ (∀ t u, range (W t) = range (W u) → t = u) ∧
      (∀ t, Injective (U t)) ∧ (∀ t b, 1 ≤ (U t b : ℕ)) ∧
      tetrahedraSpace d₀ = (⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap U t z) '' univ) ∧
      (∀ t, (∃ u, inl u = t) ∨ ∃ u, inr u = t) ∧
      (∀ (y : Fin (tetraList d).length × Fin 10 → ℕ) t k,
        joinNumbers d d₀ y (inl t, k) = y (t, k)) ∧
      (∀ (y : Fin (tetraList d).length × Fin 10 → ℕ) t k, joinNumbers d d₀ y (inr t, k) = 0) ∧
      (∀ t b, W (inl t) b = leftLabel d d₀ (V t b)) ∧
      ∀ t b, W (inr t) b = rightLabel d d₀ (U t b) := by
  obtain ⟨W, hWlab, hWinj, hWset, -, -, -⟩ :=
    exists_cornerLabels (isTetrahedronList_joinList hd hd₀)
  obtain ⟨U, hUlab, hUinj, -, hU1, hU4, hUspace⟩ := exists_cornerLabels hd₀
  have hlen : (tetraList (joinList d d₀)).length =
      (tetraList d).length + (tetraList d₀).length := by
    rw [tetraList_joinList hd hd₀, List.length_append, List.length_map]
  let inl : Fin (tetraList d).length → Fin (tetraList (joinList d d₀)).length := fun t =>
    ⟨t, by omega⟩
  let inr : Fin (tetraList d₀).length → Fin (tetraList (joinList d d₀)).length := fun t =>
    ⟨(tetraList d).length + t, by omega⟩
  have hcases : ∀ t, (∃ u, inl u = t) ∨ ∃ u, inr u = t := fun t => by
    rcases lt_or_ge (t : ℕ) (tetraList d).length with h | h
    · exact Or.inl ⟨⟨t, h⟩, rfl⟩
    · exact Or.inr ⟨⟨t - (tetraList d).length, by omega⟩,
        Fin.ext (show (tetraList d).length + _ = (t : ℕ) by simp; omega)⟩
  have hWl : ∀ t b, W (inl t) b = leftLabel d d₀ (V t b) := fun t b => Fin.ext <| by
    rw [← hWlab]
    show cornerLabel _ (t : ℕ) b = (V t b : ℕ)
    rw [← hlab, cornerLabel, cornerLabel, tetraList_joinList hd hd₀,
      List.getD_append _ _ _ _ t.isLt]
  have hWr : ∀ t b, W (inr t) b = rightLabel d d₀ (U t b) := fun t b => Fin.ext <| by
    rw [← hWlab]
    show cornerLabel _ ((tetraList d).length + t) b = (U t b : ℕ) + d.1
    have e : ((tetraList d₀).map (List.map (· + d.1))).getD t [] =
        (tetraList d₀)[(t : ℕ)].map (· + d.1) := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact t.isLt), List.getElem_map]
    rw [← hUlab, cornerLabel, cornerLabel, tetraList_joinList hd hd₀,
      List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, e,
      List.getD_eq_getElem _ [] t.isLt,
      List.getD_eq_getElem _ _ (by rw [List.length_map, hU4]; exact b.isLt), List.getElem_map,
      List.getD_eq_getElem _ 0 (by rw [hU4]; exact b.isLt)]
  refine ⟨W, U, inl, inr, hWlab, hWinj, hWset, hUinj, hU1, hUspace, hcases, fun y t k => ?_,
    fun y t k => ?_, hWl, hWr⟩
  · simp only [joinNumbers, inl]
    rw [dif_pos t.isLt]
  · simp only [joinNumbers, inr]
    rw [dif_neg (by omega)]

/-- Numbers on the first list, continued by zeros, are labelled numbers on the joined list. -/
private theorem isLabelledNumbers_join
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {W : Fin (tetraList (joinList d d₀)).length → Fin 4 → Fin ((joinList d d₀).1 + 1)}
    {U : Fin (tetraList d₀).length → Fin 4 → Fin (d₀.1 + 1)}
    {inl : Fin (tetraList d).length → Fin (tetraList (joinList d d₀)).length}
    {inr : Fin (tetraList d₀).length → Fin (tetraList (joinList d d₀)).length}
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y)
    (hcases : ∀ t, (∃ u, inl u = t) ∨ ∃ u, inr u = t)
    (hxl : ∀ t k, joinNumbers d d₀ y (inl t, k) = y (t, k))
    (hxr : ∀ t k, joinNumbers d d₀ y (inr t, k) = 0)
    (hWl : ∀ t b, W (inl t) b = leftLabel d d₀ (V t b))
    (hWr : ∀ t b, W (inr t) b = rightLabel d d₀ (U t b)) (hWinj : ∀ t, Injective (W t))
    (hWset : ∀ t u, range (W t) = range (W u) → t = u) (hU1 : ∀ t b, 1 ≤ (U t b : ℕ)) :
    IsLabelledNumbers W (joinNumbers d d₀ y) := by
  have hsep : ∀ t u b b', W (inl t) b ≠ W (inr u) b' := fun t u b b' h => by
    have h' : (W (inl t) b : ℕ) = W (inr u) b' := congrArg Fin.val h
    rw [hWl, hWr] at h'
    change (V t b : ℕ) = U u b' + d.1 at h'
    have := hU1 u b'
    omega
  have hgapr : ∀ t b c, edgeGaps (joinNumbers d d₀ y) (inr t) b c = if b = c then 0 else 1 :=
    fun t b c => by simp [edgeGaps, edgeCount, arcSum, hxr]
  refine ⟨⟨fun t k l hk hl hkl => ?_, fun t k hk => ?_⟩, hWinj, hWset,
    fun t u b c b' c' hb hc => ?_⟩
  · rcases hcases t with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [hxl, hxl]
      exact hy.numbers.compatible t k l hk hl hkl
    · exact Or.inl (hxr t k)
  · rcases hcases t with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [hxl]
      exact hy.numbers.octagon t k hk
    · exact hxr t k
  · rcases hcases t with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> rcases hcases u with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [edgeGaps_congr (hxl t), edgeGaps_congr (hxl u)]
      rw [hWl, hWl] at hb hc
      exact hy.edgeGaps_eq t u b c b' c' (leftLabel_injective hb) (leftLabel_injective hc)
    · exact (hsep t u b b' hb).elim
    · exact (hsep u t b' b hb.symm).elim
    · rw [hgapr, hgapr]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · exact hWinj (inr u) (by rw [← hb, ← hc, h])
      · exact hWinj (inr t) (by rw [hb, hc, h])

/-- The band and its complement in the joined list. -/
private theorem cutComplement_join
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {W : Fin (tetraList (joinList d d₀)).length → Fin 4 → Fin ((joinList d d₀).1 + 1)}
    {U : Fin (tetraList d₀).length → Fin 4 → Fin (d₀.1 + 1)}
    {inl : Fin (tetraList d).length → Fin (tetraList (joinList d d₀)).length}
    {inr : Fin (tetraList d₀).length → Fin (tetraList (joinList d d₀)).length}
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y)
    (hcases : ∀ t, (∃ u, inl u = t) ∨ ∃ u, inr u = t)
    (hxl : ∀ t k, joinNumbers d d₀ y (inl t, k) = y (t, k))
    (hxr : ∀ t k, joinNumbers d d₀ y (inr t, k) = 0)
    (hWl : ∀ t b, W (inl t) b = leftLabel d d₀ (V t b))
    (hWr : ∀ t b, W (inr t) b = rightLabel d d₀ (U t b)) (hWinj : ∀ t, Injective (W t))
    (hUinj : ∀ t, Injective (U t))
    (hUspace : tetrahedraSpace d₀ = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap U t z) '' univ) :
    ((⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap W t z) ''
        flatBand (joinNumbers d d₀ y) t {0}) = leftWeights d d₀ ''
      ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' flatBand y t {0}) ∧
    cutComplement W (joinNumbers d d₀ y) =
      leftWeights d d₀ '' cutComplement V y ∪ rightWeights d d₀ '' tetrahedraSpace d₀ := by
  have hright : ∀ t R (w : stdSimplex ℝ (Fin 4)),
      w ∉ flatBand (joinNumbers d d₀ y) (inr t) R := fun t R w => by
    rintro ⟨k, j, hj, -⟩
    rw [hxr] at hj
    exact Nat.not_lt_zero j hj
  have hplace : ∀ t (z : Fin 4 → ℝ), placeMap W (inl t) z = leftWeights d d₀ (placeMap V t z) :=
    fun t z => placeMap_comp (W := fun t => W (inl t)) leftLabel_injective hy.label_injective
      (hWl t) (fun t => hWinj _) z
  have hplace' : ∀ t (z : Fin 4 → ℝ), placeMap W (inr t) z = rightWeights d d₀ (placeMap U t z) :=
    fun t z => placeMap_comp (W := fun t => W (inr t)) rightLabel_injective hUinj
      (hWr t) (fun t => hWinj _) z
  refine ⟨?_, ?_⟩
  · simp only [image_iUnion, image_image]
    ext z
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨t, w, hw, rfl⟩
      rcases hcases t with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t, w, by rwa [← flatBand_congr (hxl t)], (hplace t w).symm⟩
      · exact (hright t _ w hw).elim
    · rintro ⟨t, w, hw, rfl⟩
      exact ⟨inl t, w, by rwa [flatBand_congr (hxl t)], hplace t w⟩
  · rw [hUspace]
    simp only [cutComplement, image_iUnion, image_image]
    ext z
    simp only [mem_iUnion, mem_union, mem_image]
    constructor
    · rintro ⟨t, w, hw, rfl⟩
      rcases hcases t with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact Or.inl ⟨t, w, by rwa [← flatBand_congr (hxl t)], (hplace t w).symm⟩
      · exact Or.inr ⟨t, w, mem_univ _, (hplace' t w).symm⟩
    · rintro (⟨t, w, hw, rfl⟩ | ⟨t, w, -, rfl⟩)
      · exact ⟨inl t, w, by rwa [flatBand_congr (hxl t)], hplace t w⟩
      · exact ⟨inr t, w, hright t _ w, hplace' t w⟩

/-- **Cutting inside the first summand.**  Numbers on the first list, continued by zeros, are
numbers on the joined list, and the cut is the cut of the first with all of the second. -/
theorem exists_cutList_joinList (hd : IsTetrahedronList d) (hd₀ : IsTetrahedronList d₀)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y) :
    ∃ W : Fin (tetraList (joinList d d₀)).length → Fin 4 → Fin ((joinList d d₀).1 + 1),
      (∀ (t : Fin (tetraList (joinList d d₀)).length) (b : Fin 4),
        cornerLabel (tetraList (joinList d d₀)) t b = W t b) ∧
      IsLabelledNumbers W (joinNumbers d d₀ y) ∧
      ((⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap W t z) ''
          flatBand (joinNumbers d d₀ y) t {0}) = leftWeights d d₀ ''
        ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' flatBand y t {0}) ∧
      Nonempty (↥(tetrahedraSpace (cutList d (coordinateList y))) ⊕ ↥(tetrahedraSpace d₀) ≃ₜ
        ↥(tetrahedraSpace (cutList (joinList d d₀)
          (coordinateList (joinNumbers d d₀ y))))) := by
  classical
  obtain ⟨W, U, inl, inr, hWlab, hWinj, hWset, hUinj, hU1, hUspace, hcases, hxl, hxr, hWl, hWr⟩ :=
    exists_joinLabels (d₀ := d₀) hd hd₀ hlab
  have hW : IsLabelledNumbers W (joinNumbers d d₀ y) :=
    isLabelledNumbers_join hy hcases (hxl y) (hxr y) hWl hWr hWinj hWset hU1
  obtain ⟨hband, hcut⟩ :=
    cutComplement_join hy hcases (hxl y) (hxr y) hWl hWr hWinj hUinj hUspace
  obtain ⟨e⟩ := IsLabelledNumbers.nonempty_homeomorph_cutList hlab hy
  obtain ⟨e'⟩ := IsLabelledNumbers.nonempty_homeomorph_cutList hWlab hW
  refine ⟨W, hWlab, hW, hband, ?_⟩
  have hKc : IsCompact (cutComplement V y) :=
    haveI := isCompact_iff_compactSpace.1 (isCompact_space (cutList d (coordinateList y)))
    isCompact_iff_compactSpace.2 e.compactSpace
  obtain ⟨s, -, -⟩ := exists_homeomorph_sum hKc (isCompact_space d₀)
    (continuous_extend_weights (leftLabel d d₀)) (continuous_extend_weights (rightLabel d d₀))
    (injOn_extend leftLabel_injective _) (injOn_extend rightLabel_injective _)
    (fun x _ _ hy' => leftWeights_ne_rightWeights hd₀ x hy') hcut
  exact ⟨((e.sumCongr (Homeomorph.refl _)).trans s).trans e'.symm⟩

end NormalSurfaces.Haken
