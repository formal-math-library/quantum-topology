/-
Longest words with letters in a set of indices.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.FormAutomorphism
import Canon.Lemmas.RootSystem.AffineWeylNormalForm
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.RootSystem.LongestRotation
import Canon.Lemmas.RootSystem.Matsumoto

/-!
# The longest element of a parabolic subgroup and the map `Θ`

A longest reduced word with letters in a set `X` of indices spells the longest element `w_X` of
`W_X`.  As in the case of the whole index set it makes the simple roots of `X` negative, hence
any two such words have the same product, `w_X` is an involution and every letter of `X` can be
the first or the last one.  No finiteness of `W` is needed.

## Main results

* `CartanDatum.IsReducedWord.forall_mem_of_wordProd_eq`: the letters of a reduced word lie in
  `X` as soon as some word with letters in `X` has the same product.
* `CartanDatum.IsLongestWordIn.wordProd_eq`, `CartanDatum.IsLongestWordIn.wordProd_wordProd`.
* `CartanDatum.IsLongestWordIn.exists_cons`,
  `CartanDatum.IsLongestWordIn.exists_append_singleton`.
* `CartanDatum.IsLongestWordIn.corootSum_eq`, `CartanDatum.IsAdmissiblePair.corootSum_apply`.
* `CartanDatum.IsAdmissiblePair.wordProd_mapDomain`: `w_X τ = τ w_X`.
* `CartanDatum.IsAdmissiblePair.thetaWord_thetaWord`: `Θ` is an involution.
-/

namespace QuantumGroup.CartanDatum

open Finsupp

variable {I : Type*} {C : CartanDatum I}

/-! ### Roots of a word and their signs -/

/-- A positive root that the inverse of a word makes negative is one of the roots of the word. -/
theorem exists_wordRoot_eq_of_reverse_nonpos (w x : List I) (i : I)
    (hpos : 0 ≤ C.wordProd x (single i 1))
    (hneg : C.wordProd w.reverse (C.wordProd x (single i 1)) ≤ 0) :
    ∃ r, C.wordRoot w r = C.wordProd x (single i 1) := by
  induction w generalizing x with
  | nil => exact absurd (le_antisymm hneg hpos) (C.wordProd_single_ne_zero x i)
  | cons l w ih =>
    rw [List.reverse_cons, wordProd_append_singleton, AddMonoidHom.comp_apply,
      ← AddMonoidHom.comp_apply (C.rootLatticeReflection l), ← wordProd_cons] at hneg
    rcases C.wordProd_single_nonneg_or_nonpos (l :: x) i with h | h
    · obtain ⟨r, hr⟩ := ih (l :: x) h hneg
      refine ⟨r.succ, ?_⟩
      have h1 := congrArg (C.rootLatticeReflection l) hr
      simpa [wordRoot, rootLatticeReflection_rootLatticeReflection] using h1
    · refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
      rw [wordRoot_zero, C.wordProd_single_eq_single_of_nonneg_of_nonpos x i l hpos h]

/-- The roots of two reduced words with the same product are the same. -/
theorem IsReducedWord.range_wordRoot_subset {u v : List I} (hu : C.IsReducedWord u)
    (h : C.wordProd u.reverse = C.wordProd v.reverse) :
    Set.range (C.wordRoot u) ⊆ Set.range (C.wordRoot v) := by
  rintro _ ⟨r, rfl⟩
  refine exists_wordRoot_eq_of_reverse_nonpos v (u.take r) (u.get r)
    (IsReducedWord.wordRoot_nonneg C hu r) ?_
  have h1 := IsReducedWord.wordProd_reverse_take_wordRoot_nonpos C hu r (k := u.length) r.2
  rwa [List.take_length, h] at h1

/-- A reduced word has all its letters in `X` when some word with letters in `X` has the same
product. -/
theorem IsReducedWord.forall_mem_of_wordProd_eq {X : Set I} {y x : List I}
    (hy : C.IsReducedWord y) (hx : ∀ i ∈ x, i ∈ X) (h : C.wordProd y = C.wordProd x) :
    ∀ i ∈ y, i ∈ X := by
  induction y generalizing x with
  | nil => simp
  | cons a y ih =>
    have ha : a ∈ X := by
      by_contra ha
      have h1 := Finsupp.le_def.mp hy.wordProd_reverse_nonpos a
      have hrev : C.wordProd (a :: y).reverse = C.wordProd x.reverse :=
        AddMonoidHom.ext fun μ => C.wordProd_injective (a :: y) <| by
          rw [C.wordProd_apply_reverse, h, C.wordProd_apply_reverse]
      rw [hrev,
        C.wordProd_apply_of_not_mem fun hm => ha (hx a (List.mem_reverse.mp hm)),
        single_eq_same, Finsupp.zero_apply] at h1
      omega
    refine List.forall_mem_cons.mpr ⟨ha, ih (x := a :: x) ?_ ?_ ?_⟩
    · exact IsReducedWord.of_append_right C (u := [a]) (by simpa using hy)
    · exact List.forall_mem_cons.mpr ⟨ha, hx⟩
    · rw [C.wordProd_cons a x, ← h, ← wordProd_cons, wordProd_cons_cons_self]

/-! ### Longest words with letters in a set -/

variable {X : Set I} {w w' : List I}

/-- A longest word in `X` read backwards is a longest word in `X`. -/
theorem IsLongestWordIn.reverse (hw : C.IsLongestWordIn X w) :
    C.IsLongestWordIn X w.reverse :=
  ⟨fun i hi => hw.1 i (List.mem_reverse.mp hi), IsReducedWord.reverse C hw.2.1,
    fun v hv hv' => by rw [List.length_reverse]; exact hw.2.2 v hv hv'⟩

/-- A longest word in `X` makes the simple roots of `X` negative. -/
theorem IsLongestWordIn.wordProd_single_nonpos (hw : C.IsLongestWordIn X w) {j : I}
    (hj : j ∈ X) : C.wordProd w (single j 1) ≤ 0 := by
  refine (C.wordProd_single_nonneg_or_nonpos w j).resolve_left fun h => ?_
  have h1 := hw.2.2 (w ++ [j])
    (List.forall_mem_append.mpr ⟨hw.1, List.forall_mem_singleton.mpr hj⟩)
    (IsReducedWord.append_singleton C hw.2.1 j h)
  simp at h1

/-- A longest word in `X` makes negative every positive combination of the simple roots of
`X`. -/
theorem IsLongestWordIn.wordProd_nonpos (hw : C.IsLongestWordIn X w) {b : I →₀ ℤ} (hb : 0 ≤ b)
    (hbX : ∀ i ∉ X, b i = 0) : C.wordProd w b ≤ 0 := by
  rw [← Finsupp.sum_single b, Finsupp.sum, map_sum]
  refine Finset.sum_nonpos fun j hj => ?_
  have hjX : j ∈ X := by_contra fun h => Finsupp.mem_support_iff.mp hj (hbX j h)
  rw [← smul_single_one, map_zsmul]
  exact Finsupp.le_def.mpr fun l => mul_nonpos_of_nonneg_of_nonpos (Finsupp.le_def.mp hb j)
    (Finsupp.le_def.mp (hw.wordProd_single_nonpos hjX) l)

/-- All longest words in `X` have the same product `w_X`. -/
theorem IsLongestWordIn.wordProd_eq (hw : C.IsLongestWordIn X w)
    (hw' : C.IsLongestWordIn X w') : C.wordProd w = C.wordProd w' := by
  have h1 : C.wordProd (w'.reverse ++ w) = AddMonoidHom.id _ := by
    refine C.wordProd_eq_id_of_forall_nonneg _ fun j => ?_
    by_cases hj : j ∈ X
    · rw [wordProd_append, AddMonoidHom.comp_apply, ← neg_nonpos, ← map_neg]
      refine hw'.reverse.wordProd_nonpos (neg_nonneg.mpr (hw.wordProd_single_nonpos hj))
        fun i hi => ?_
      rw [Finsupp.neg_apply, C.wordProd_apply_of_not_mem fun h => hi (hw.1 i h),
        single_eq_of_ne (fun h : i = j => hi (h ▸ hj)), neg_zero]
    · refine (C.wordProd_single_nonneg_or_nonpos _ j).resolve_right fun h => ?_
      have h2 := Finsupp.le_def.mp h j
      rw [C.wordProd_apply_of_not_mem fun h' => (List.mem_append.mp h').elim
        (fun h3 => hj (hw'.1 j (List.mem_reverse.mp h3))) fun h3 => hj (hw.1 j h3),
        single_eq_same, Finsupp.zero_apply] at h2
      omega
  refine AddMonoidHom.ext fun μ => ?_
  have h3 := DFunLike.congr_fun h1 μ
  rw [wordProd_append, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h3
  rw [← C.wordProd_apply_reverse w' (C.wordProd w μ), h3]

/-- The longest element of `W_X` is an involution. -/
theorem IsLongestWordIn.wordProd_wordProd (hw : C.IsLongestWordIn X w) (μ : I →₀ ℤ) :
    C.wordProd w (C.wordProd w μ) = μ := by
  have h1 := C.wordProd_reverse_apply w μ
  rwa [← hw.wordProd_eq hw.reverse] at h1

/-- Longest words in `X` have the same length. -/
theorem IsLongestWordIn.length_eq (hw : C.IsLongestWordIn X w)
    (hw' : C.IsLongestWordIn X w') : w.length = w'.length :=
  le_antisymm (hw'.2.2 w hw.1 hw.2.1) (hw.2.2 w' hw'.1 hw'.2.1)

/-- A word of the same length and product as a longest word in `X` is one. -/
theorem IsLongestWordIn.of_wordProd_eq (hw : C.IsLongestWordIn X w)
    (h : C.wordProd w' = C.wordProd w) (hlen : w'.length = w.length) :
    C.IsLongestWordIn X w' :=
  have hred := hw.2.1.of_wordProd_eq h hlen
  ⟨hred.forall_mem_of_wordProd_eq hw.1 h, hred, fun v hv hv' => hlen ▸ hw.2.2 v hv hv'⟩

/-- Every letter of `X` starts a longest word in `X`. -/
theorem IsLongestWordIn.exists_cons (hw : C.IsLongestWordIn X w) {j : I} (hj : j ∈ X) :
    ∃ u, C.IsLongestWordIn X (j :: u) := by
  obtain ⟨u, -, hu, hlen⟩ := exists_cons_of_wordProd_reverse_nonpos hw.2.1
    (hw.reverse.wordProd_single_nonpos hj)
  exact ⟨u, hw.of_wordProd_eq hu hlen⟩

/-- Every letter of `X` ends a longest word in `X`. -/
theorem IsLongestWordIn.exists_append_singleton (hw : C.IsLongestWordIn X w) {j : I}
    (hj : j ∈ X) : ∃ u, C.IsLongestWordIn X (u ++ [j]) := by
  obtain ⟨u, hu⟩ := hw.exists_cons hj
  exact ⟨u.reverse, List.reverse_cons (a := j) ▸ hu.reverse⟩

/-- A longest word in `X` followed by an index outside `X` is reduced. -/
theorem IsLongestWordIn.isReducedWord_append_singleton (hw : C.IsLongestWordIn X w) {i : I}
    (hi : i ∉ X) : C.IsReducedWord (w ++ [i]) := by
  refine IsReducedWord.append_singleton C hw.2.1 i
    ((C.wordProd_single_nonneg_or_nonpos w i).resolve_right fun h => ?_)
  have h2 := Finsupp.le_def.mp h i
  rw [C.wordProd_apply_of_not_mem fun h' => hi (hw.1 i h'), single_eq_same,
    Finsupp.zero_apply] at h2
  omega

/-- The roots of all longest words in `X` are the same. -/
theorem IsLongestWordIn.range_wordRoot_eq (hw : C.IsLongestWordIn X w)
    (hw' : C.IsLongestWordIn X w') : Set.range (C.wordRoot w) = Set.range (C.wordRoot w') :=
  (hw.2.1.range_wordRoot_subset (hw.reverse.wordProd_eq hw'.reverse)).antisymm
    (hw'.2.1.range_wordRoot_subset (hw'.reverse.wordProd_eq hw.reverse))

section corootSum

variable [Fintype I]

/-- The number `α_i (2 ρ_X^∨)` does not depend on the longest word in `X`. -/
theorem IsLongestWordIn.corootSum_eq (hw : C.IsLongestWordIn X w)
    (hw' : C.IsLongestWordIn X w') (i : I) : C.corootSum w i = C.corootSum w' i := by
  classical
  have himg : Finset.univ.image (C.wordRoot w) = Finset.univ.image (C.wordRoot w') :=
    Finset.coe_injective (by simpa using hw.range_wordRoot_eq hw')
  have h1 := fun u : List I => fun hu : C.IsReducedWord u => (Finset.sum_image
    (f := fun β : I →₀ ℤ => C.corootPairing (⇑β) (C.simpleRoot i)) (s := Finset.univ)
    fun _ _ _ _ h => IsReducedWord.wordRoot_injective C hu h)
  rw [corootSum, corootSum, ← h1 w hw.2.1, ← h1 w' hw'.2.1, himg]

end corootSum

/-! ### Diagram automorphisms -/

section Automorphism

variable {σ : Equiv.Perm I} (hσ : C.IsDiagramAutomorphism σ)

include hσ

/-- The inverse of a diagram automorphism is one. -/
theorem IsDiagramAutomorphism.symm : C.IsDiagramAutomorphism σ.symm :=
  ⟨fun i j => by simpa using (hσ.cartan_apply (σ.symm i) (σ.symm j)).symm⟩

/-- A diagram automorphism carries the reflection of `i` to that of `σ i`. -/
theorem IsDiagramAutomorphism.rootLatticeReflection_mapDomain (i : I) (μ : I →₀ ℤ) :
    C.rootLatticeReflection (σ i) (mapDomain σ μ) =
      mapDomain σ (C.rootLatticeReflection i μ) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [mapDomain_add, map_add, hf, hg]
  | single j n =>
    rw [mapDomain_single, rootLatticeReflection_single, rootLatticeReflection_single,
      mapDomain_sub, mapDomain_single, mapDomain_single, hσ.cartan_apply]

/-- A diagram automorphism carries the product of a word to that of its image. -/
theorem IsDiagramAutomorphism.wordProd_map (u : List I) (μ : I →₀ ℤ) :
    C.wordProd (u.map σ) (mapDomain σ μ) = mapDomain σ (C.wordProd u μ) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.map_cons, wordProd_cons, wordProd_cons, AddMonoidHom.comp_apply, ih,
      hσ.rootLatticeReflection_mapDomain, AddMonoidHom.comp_apply]

/-- The roots of the image of a word are the images of its roots. -/
theorem IsDiagramAutomorphism.wordRoot_map (u : List I) (r : Fin u.length) :
    C.wordRoot (u.map σ) (Fin.cast (List.length_map σ).symm r) =
      mapDomain σ (C.wordRoot u r) := by
  rw [wordRoot, wordRoot, ← hσ.wordProd_map, mapDomain_single]
  simp [List.map_take]

/-- The image of a reduced word under a diagram automorphism is reduced. -/
theorem IsDiagramAutomorphism.isReducedWord_map {u : List I} (hu : C.IsReducedWord u) :
    C.IsReducedWord (u.map σ) := by
  intro v hv
  have h1 : C.wordProd (v.map σ.symm) = C.wordProd u := AddMonoidHom.ext fun μ => by
    refine mapDomain_injective σ.injective ?_
    rw [← hσ.wordProd_map, List.map_map, σ.self_comp_symm, List.map_id, hv, hσ.wordProd_map]
  simpa using hu _ h1

/-- The image of a longest word in `X` under a diagram automorphism that preserves `X` is
one. -/
theorem IsLongestWordIn.map (hX : ∀ i, σ i ∈ X ↔ i ∈ X) (hw : C.IsLongestWordIn X w) :
    C.IsLongestWordIn X (w.map σ) := by
  refine ⟨fun i hi => ?_, hσ.isReducedWord_map hw.2.1, fun v hv hv' => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact (hX j).mpr (hw.1 j hj)
  · rw [List.length_map]
    have h1 := hw.2.2 (v.map σ.symm) (fun i hi => ?_) (hσ.symm.isReducedWord_map hv')
    · simpa using h1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact (hX _).mp (by simpa using hv j hj)

variable [Fintype I]

/-- The pairing with the coroot of the image of a simple root under the product of a word is
carried by a diagram automorphism, which need not preserve the symmetrizers. -/
theorem IsDiagramAutomorphism.corootPairing_wordProd_map [DecidableEq I] (u : List I) (j : I) :
    ∀ x y : I → ℤ, (∀ l, y (σ l) = x l) →
      C.corootPairing (⇑(C.wordProd (u.map σ) (single (σ j) 1))) y =
        C.corootPairing (⇑(C.wordProd u (single j 1))) x := by
  induction u with
  | nil =>
    intro x y h
    simp only [List.map_nil, wordProd_nil, AddMonoidHom.id_apply, Finsupp.single_eq_pi_single,
      corootPairing_single_left, h]
  | cons i u ih =>
    intro x y h
    simp only [List.map_cons, wordProd_cons, AddMonoidHom.comp_apply, coe_rootLatticeReflection,
      corootPairing_rootReflection_left]
    refine ih _ _ fun l => ?_
    simp [simpleReflection, simpleRoot, h, hσ.cartan_apply]

/-- The pairings with the coroots of the roots of a word are carried to those of its image. -/
theorem IsDiagramAutomorphism.corootPairing_wordRoot_map (u : List I) (r : Fin u.length) (i : I) :
    C.corootPairing (⇑(C.wordRoot (u.map σ) (Fin.cast (List.length_map σ).symm r)))
        (C.simpleRoot (σ i)) =
      C.corootPairing (⇑(C.wordRoot u r)) (C.simpleRoot i) := by
  classical
  have h := hσ.corootPairing_wordProd_map (u.take r) (u.get r) (C.simpleRoot i)
    (C.simpleRoot (σ i)) fun l => hσ.cartan_apply l i
  rw [wordRoot, wordRoot]
  simpa [List.map_take] using h

end Automorphism

/-- The inverse of an automorphism that preserves the symmetrizers is one. -/
theorem IsFormAutomorphism.symm {σ : Equiv.Perm I} (hσ : C.IsFormAutomorphism σ) :
    C.IsFormAutomorphism σ.symm :=
  ⟨hσ.toIsDiagramAutomorphism.symm,
    fun i => by rw [← hσ.d_apply (σ.symm i), σ.apply_symm_apply]⟩

/-! ### Admissible pairs -/

variable {τ : Equiv.Perm I}

/-- The longest element of `W_X` commutes with `τ`. -/
theorem IsAdmissiblePair.wordProd_mapDomain [Fintype I] (hadm : C.IsAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) (μ : I →₀ ℤ) :
    C.wordProd w (mapDomain τ μ) = mapDomain τ (C.wordProd w μ) := by
  rw [hw.wordProd_eq (hw.map hadm.isDiagramAutomorphism hadm.apply_mem_iff),
    hadm.isDiagramAutomorphism.wordProd_map,
    ← hw.wordProd_eq (hw.map hadm.isDiagramAutomorphism hadm.apply_mem_iff)]

/-- The map `Θ` in terms of `w_X` and `τ`. -/
theorem thetaWord_apply (C : CartanDatum I) (τ : Equiv.Perm I) (w : List I) (μ : I →₀ ℤ) :
    C.thetaWord τ w μ = -C.wordProd w (mapDomain τ μ) :=
  rfl

/-- `Θ` fixes the simple roots of `X`. -/
theorem IsAdmissiblePair.thetaWord_single_of_mem [Fintype I]
    (hadm : C.IsAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) {j : I} (hj : j ∈ X) :
    C.thetaWord τ w (single j 1) = single j 1 := by
  rw [thetaWord_apply, mapDomain_single, hadm.wordProd_single w hw _
    ((hadm.apply_mem_iff j).mpr hj), hadm.involutive j, neg_neg]

/-- `Θ` is an involution. -/
theorem IsAdmissiblePair.thetaWord_thetaWord [Fintype I] (hadm : C.IsAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) (μ : I →₀ ℤ) :
    C.thetaWord τ w (C.thetaWord τ w μ) = μ := by
  rw [C.thetaWord_apply τ w μ, map_neg, thetaWord_apply, neg_neg,
    hadm.wordProd_mapDomain hw, hw.wordProd_wordProd, ← mapDomain_comp,
    hadm.involutive.comp_self, mapDomain_id]

/-- The number `α_i (2 ρ_X^∨)` is invariant under `τ`. -/
theorem IsAdmissiblePair.corootSum_apply [Fintype I] (hadm : C.IsAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) (i : I) : C.corootSum w (τ i) = C.corootSum w i := by
  rw [hw.corootSum_eq (hw.map hadm.isDiagramAutomorphism hadm.apply_mem_iff) (τ i), corootSum,
    corootSum, ← Equiv.sum_comp (finCongr (List.length_map τ).symm)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [finCongr_apply, hadm.isDiagramAutomorphism.corootPairing_wordRoot_map]

end QuantumGroup.CartanDatum
