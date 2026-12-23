import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.MatchingBracket
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotLinear
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Configurations of matchings span the graded pieces

A Borromean insertion is a box at three positions, so an alternating sum over insertions is, modulo
the next step, the value of a slot configuration. Clearing the components other than the meridians
and expanding in the rows writes it through configurations of matchings. With an odd number of
slots there is no matching, so the step equals the next one.

## Main results

* `Canon.BraidGroup.mk_mem_span_matchingValue`
* `Canon.BraidGroup.yGraphFiltration_le_span_matchingBracket`
* `Canon.BraidGroup.yGraphFiltration_odd_le`
-/

noncomputable section

open scoped commutatorElement

namespace Canon.BraidGroup

open Matrix MonoidAlgebra

variable {m n : ℕ}

/-- A conjugate of the Borromean braid is trivial or a box at three positions modulo weight
two. -/
theorem conj_borromeanBraid_eq_one_or (g : BraidGroup m) :
    g * borromeanBraid m * g⁻¹ = 1 ∨ ∃ t : Fin 3 → Fin m, Function.Injective t ∧
      g * borromeanBraid m * g⁻¹ * (tripleBox (t 0) (t 1) (t 2))⁻¹ ∈ pureSeries m 2 := by
  by_cases hm : 3 ≤ m
  · right
    let e : Fin 3 → Fin m := fun k => ⟨k, by omega⟩
    have he : Function.Injective e := fun a b h => Fin.ext (congrArg Fin.val h :)
    obtain ⟨u, hu, hub⟩ := isBand_conj_sq (1 : BraidGroup m) ⟨0, by omega⟩
    obtain ⟨v, hv, hvb⟩ := isBand_conj_sq (1 : BraidGroup m) ⟨1, by omega⟩
    simp only [map_one, Equiv.Perm.one_apply, one_mul, inv_one, mul_one] at hu hv hub hvb
    rw [show left (⟨0, by omega⟩ : Fin (m - 1)) = e 0 from Fin.ext rfl,
      show right (⟨0, by omega⟩ : Fin (m - 1)) = e 1 from Fin.ext rfl] at hub
    rw [show left (⟨1, by omega⟩ : Fin (m - 1)) = e 1 from Fin.ext rfl,
      show right (⟨1, by omega⟩ : Fin (m - 1)) = e 2 from Fin.ext rfl] at hvb
    have hb : borromeanBraid m = ((⁅u, v⁆ : pureBraidGroup m) : BraidGroup m) := by
      simp [borromeanBraid, natGen_of_lt (show 0 < m - 1 by omega),
        natGen_of_lt (show 1 < m - 1 by omega), commutatorElement_def, hu, hv]
    refine ⟨fun k => toPerm g (e k), (toPerm g).injective.comp he, ?_⟩
    have := mul_mem ((normal_pureSeries m 2).conj_mem _
      (commutatorElement_mul_tripleBox_inv_mem hub hvb) g)
      (conj_tripleBox_mul_inv_mem (he.ne (by simp)) (he.ne (by simp)) g
        (a := e 0) (b := e 1) (c := e 2))
    rw [hb]
    simpa [mul_assoc] using this
  · left
    simp [borromeanBraid, show natGen m 1 = 1 from dif_neg (by omega), commutatorElement_def]

/-- A braid that presents no homology sphere still presents none after insertions. -/
theorem classMap_eq_zero_of_not_exists {φ : Fin m → ℤ} {l : List (BraidGroup m)}
    (hl : ∀ x ∈ l, x ∈ pureSeries m 1) {β : BraidGroup m}
    (h : ¬∃ c, IsClosureClass β φ c) :
    classMap m φ (of ℚ _ β * augmentationProd ℚ l) = 0 := by
  induction l generalizing β with
  | nil =>
    rw [show augmentationProd ℚ ([] : List (BraidGroup m)) = 1 from rfl, mul_one, classMap_of,
      closureClass_of_not h]
  | cons x l ih =>
    have hl' := fun y hy => hl y (List.mem_cons_of_mem x hy)
    have hx : x ∈ ⁅pureBraidGroup m, pureBraidGroup m⁆ := by
      simpa [pureSeries] using hl x (List.mem_cons_self)
    rw [augmentationProd_cons, ← mul_assoc, mul_sub, mul_one, ← map_mul, sub_mul, map_sub,
      ih hl' h, ih hl' fun h' => h ((exists_isClosureClass_mul_iff hx).1 h'), sub_zero]

/-- An alternating sum over insertions is a combination of the configurations of matchings modulo
the next step. -/
theorem mk_mem_span_matchingValue (hF : RespectsWeight)
    {x : HomologySphereClass →₀ ℚ} (hx : x ∈ insertionBrackets n) :
    (Submodule.Quotient.mk x : YGraphQuotient n) ∈ Submodule.span ℚ
      (matchingValue '' {τ : Equiv.Perm (Fin n × Fin 3) | Function.Involutive τ ∧ ∀ a,
          τ a ≠ a}) := by
  obtain ⟨N, φ, β, g, rfl⟩ := hx
  set b := fun i => g i * borromeanBraid N * (g i)⁻¹ with hb
  rw [show insertionProduct β g = of ℚ _ β * augmentationProd ℚ (List.ofFn b) by
    simp [insertionProduct, augmentationProd, List.map_ofFn, Function.comp_def, hb]]
  by_cases h1 : ∃ i, b i = 1
  · obtain ⟨i, hi⟩ := h1
    rw [show augmentationProd ℚ (List.ofFn b) = 0 from List.prod_eq_zero
      (List.mem_map.2 ⟨1, List.mem_ofFn.2 ⟨i, hi⟩, by rw [map_one, sub_self]⟩)]
    simp
  choose t ht hx' using fun i => (conj_borromeanBraid_eq_one_or (g i)).resolve_left
    (not_exists.1 h1 i)
  by_cases hc : ∃ c, IsClosureClass β φ c
  swap
  · rw [classMap_eq_zero_of_not_exists (fun y hy => ?_) hc]
    · simp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    simpa [b] using mul_mem (pureSeries_antitone N one_le_two (hx' i))
      (tripleBox_mem (t i 0) (t i 1) (t i 2))
  obtain ⟨c, hc⟩ := hc
  rw [← boxValue_eq_mk hF φ β t b hx']
  -- the components and linking numbers of the closed word
  obtain ⟨v, hv⟩ := ofWord_surjective β
  obtain ⟨w, hw, -, hn, -, -⟩ := hc.exists_closedLink hv
  subst hv
  obtain ⟨hg, hl⟩ := v.exists_isLabelledClosure_closedLink
  set A := SpatialFramedLink.linkingMatrix ⟨v.closedLink, w, hw⟩ with hA
  set f := v.componentAt with hf
  have hAs : A.IsSymm := SpatialFramedLink.isSymm_linkingMatrix _
  have hcount : ∀ j k, j ≠ k → crossingCount (ofWord v) f s(j, k) = 2 * A j k := fun j k h =>
    (hl.crossingCount_eq h).trans
      (congrArg _ ((dif_neg h).trans (dif_neg h).symm))
  have hd : ∀ p, A (f p) (f p) = φ p := fun p => (dif_pos rfl).trans (hn p)
  have hu : IsUnit A.det := (exists_isClosureClass_iff hl.isComponentLabelling
    v.componentAt_surjective hd fun j k h => (hcount j k h).symm).1 ⟨c, hc⟩
  rw [show boxValue φ (ofWord v) t = slotValue (fromBlocks A
      (legMatrix f fun s => t s.1 s.2) (legMatrix f fun s => t s.1 s.2)ᵀ 0) by
    obtain rfl : (fun a => A (f a) (f a)) = φ := funext hd
    exact boxValue_eq_slotValue hF (ofWord v)
      hl.isComponentLabelling v.componentAt_surjective (fun s => t s.1 s.2) ht hAs hcount,
    slotValue_eq_schur hF hAs hu isSymm_zero]
  refine mem_of_additive_row_of_matching
    (g := fun C => slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 C))
    (H := (Submodule.span ℚ _).toAddSubgroup)
    (fun C C' hC _ h => slotValue_congr_offDiag hF hC h)
    (fun C hC => slotValue_row_add hF hC) (fun τ hτ hne => ?_)
    (isSymm_zero.sub ?_)
  · exact Submodule.subset_span ⟨τ, ⟨hτ, hne⟩, rfl⟩
  · simp [IsSymm, transpose_mul, Matrix.mul_assoc, transpose_nonsing_inv, hAs.eq]

/-- The configurations of matchings span each step of the Y-graph filtration modulo the next,
given that insertions span it. -/
theorem yGraphFiltration_le_span_matchingBracket (hF : RespectsWeight)
    (hgeo : yGraphFiltration ℚ n ≤ Submodule.span ℚ (insertionBrackets n)) :
    yGraphFiltration ℚ n ≤ Submodule.span ℚ
        (matchingBracket '' {τ : Equiv.Perm (Fin n × Fin 3) |
          Function.Involutive τ ∧ ∀ a, τ a ≠ a}) ⊔ yGraphFiltration ℚ (n + 1) := by
  intro x hx
  have h : (yGraphFiltration ℚ (n + 1)).mkQ x ∈ Submodule.span ℚ
      (matchingValue '' {τ : Equiv.Perm (Fin n × Fin 3) | Function.Involutive τ ∧ ∀ a, τ a ≠ a}) :=
    (Submodule.span_le (p := Submodule.comap (yGraphFiltration ℚ (n + 1)).mkQ (Submodule.span ℚ
      (matchingValue '' {τ : Equiv.Perm (Fin n × Fin 3) |
        Function.Involutive τ ∧ ∀ a, τ a ≠ a})))).2
      (fun y hy => mk_mem_span_matchingValue hF hy) (hgeo hx)
  rw [show matchingValue = (yGraphFiltration ℚ (n + 1)).mkQ ∘ matchingBracket (n := n) from rfl,
    Set.image_comp, ← Submodule.map_span, ← Submodule.mem_comap, Submodule.comap_map_mkQ] at h
  rwa [sup_comm]

/-- An odd step of the Y-graph filtration equals the next one, given that insertions span it. -/
theorem yGraphFiltration_odd_le (hF : RespectsWeight) (hn : Odd n)
    (hgeo : yGraphFiltration ℚ n ≤ Submodule.span ℚ (insertionBrackets n)) :
    yGraphFiltration ℚ n ≤ yGraphFiltration ℚ (n + 1) := by
  refine (yGraphFiltration_le_span_matchingBracket hF hgeo).trans (sup_le ?_ le_rfl)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨τ, ⟨hτ, hne⟩, rfl⟩
  have h2 : τ ^ 2 ^ 1 = 1 := Equiv.ext fun a => by simp [pow_two, hτ a]
  have := Equiv.Perm.card_compl_support_modEq h2
  rw [show τ.supportᶜ = ∅ by ext a; simp [hne a]] at this
  obtain ⟨k, rfl⟩ := hn
  simp [Nat.ModEq] at this
  omega

end Canon.BraidGroup

end
