/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Relabel
import Canon.Lemmas.SimplicialComplex.StellarMove

/-!
# Invariance of the normalised state sum under oriented elementary moves

The state sum of a system of scalar weights is shown to be invariant under the moves of type 2-3
and 1-4 only when the five vertices of the move are in standard position for the order of the
vertices.  Here an elementary move of an oriented singular manifold with vertices in `ℕ`, in any
position, is brought into standard position by an injective renaming of the vertices
(`StateSum.standardize`), the signs of its five tetrahedra are read off from the orientation,
and the moves of type 3-2 and 4-1 are the inverses of those of type 2-3 and 1-4.  The result is
`StateSum.normalized_combSum_eq_of_isOrientedFlip`: the state sum divided by the power
`(∑ j, d j ^ 2) ^ v`, `v` the number of vertices, takes the same value at both ends of an
oriented elementary move, as soon as the state sum is invariant under renamings and satisfies
the two statements in standard position.
-/

open PreAbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex V}
  {s t : Finset V}

/-- A flip that removes and inserts simplices with at least two vertices keeps the vertices. -/
theorem Flippable.vertices_flip (h : K.Flippable s t) (hs : 2 ≤ s.card) (ht : 2 ≤ t.card) :
    (K.flip s t).vertices = K.vertices := by
  ext v
  change {v} ∈ K.flip s t ↔ {v} ∈ K
  rw [mem_flip]
  constructor
  · rintro ⟨-, hv | ⟨-, hv⟩⟩
    · exact hv
    · rw [Finset.singleton_subset_iff, Finset.mem_union] at hv
      rcases hv with hv | hv
      · exact mem_of_subset h.mem (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
      · have hss : ({v} : Finset V) ⊂ t := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hv, fun he => ?_⟩
          rw [← he, Finset.card_singleton] at ht
          omega
        exact mem_of_subset ((h.link_iff _ (Finset.singleton_nonempty v)).2 hss).2
          Finset.subset_union_left (Finset.singleton_nonempty v)
  · intro hv
    refine ⟨fun hsv => ?_, Or.inl hv⟩
    have := Finset.card_le_card hsv
    rw [Finset.card_singleton] at this
    omega

/-- A flip that inserts a new vertex `a` adds `a` to the vertices. -/
theorem Flippable.vertices_flip_singleton {a : V} (h : K.Flippable s {a}) (hs : 2 ≤ s.card) :
    (K.flip s {a}).vertices = insert a K.vertices := by
  ext v
  change {v} ∈ K.flip s {a} ↔ v = a ∨ {v} ∈ K
  rw [mem_flip]
  constructor
  · rintro ⟨-, hv | ⟨-, hv⟩⟩
    · exact Or.inr hv
    · rw [Finset.singleton_subset_iff, Finset.mem_union, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · exact Or.inr
          (mem_of_subset h.mem (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
      · exact Or.inl hv
  · intro hv
    refine ⟨fun hsv => ?_, ?_⟩
    · have := Finset.card_le_card hsv
      rw [Finset.card_singleton] at this
      omega
    · rcases hv with rfl | hv
      · exact Or.inr ⟨Finset.singleton_nonempty v, Finset.subset_union_right⟩
      · exact Or.inl hv

variable {P : Set (Fin 4 → V)}

/-- Away from the two flipped simplices the induced orientation of a flip is the old one. -/
theorem IsOrientation.mem_flipOrientation_iff_of_not_subset (hP : K.IsOrientation P)
    (h : K.Flippable s t) (hcard : s.card + t.card = 5) {w : Fin 4 → V}
    (hs : ¬ s ⊆ Finset.univ.image w) (ht : ¬ t ⊆ Finset.univ.image w) :
    w ∈ flipOrientation P s t ↔ w ∈ P := by
  constructor
  · rintro (hw | ⟨v, hv, x, hx, y, hy, hsv, hyv, rfl⟩)
    · exact hw.1
    · have hvim := h.eq_erase_of_subset hcard (hP.1 v hv).2
        (card_image_of_injective_ordering (hP.1 v hv).1) hsv hy hyv
      rw [h.image_swap_comp_of_erase_right hx hy hvim] at ht
      refine absurd (fun z hz => ?_) ht
      exact Finset.mem_erase.2 ⟨fun hzx => h.ne_of_mem hx hz hzx.symm, Finset.mem_union_right _ hz⟩
  · exact fun hw => Or.inl ⟨hw, hs⟩

end PreAbstractSimplicialComplex

namespace StateSum

open Classical in
/-- A renaming of the natural numbers that sends the entries of an injective `5`-tuple to their
positions `0, …, 4`. -/
noncomputable def standardize (u : Fin 5 → ℕ) (x : ℕ) : ℕ :=
  if h : ∃ i, u i = x then ((Classical.choose h : Fin 5) : ℕ) else x + 5

theorem standardize_apply {u : Fin 5 → ℕ} (hu : Function.Injective u) (i : Fin 5) :
    standardize u (u i) = i := by
  have h : ∃ j, u j = u i := ⟨i, rfl⟩
  unfold standardize
  rw [dif_pos h]
  exact congrArg _ (hu (Classical.choose_spec h))

theorem standardize_injective {u : Fin 5 → ℕ} : Function.Injective (standardize u) := by
  intro x y hxy
  unfold standardize at hxy
  by_cases hx : ∃ i, u i = x <;> by_cases hy : ∃ i, u i = y
  · rw [dif_pos hx, dif_pos hy] at hxy
    rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, Fin.val_injective hxy]
  · rw [dif_pos hx, dif_neg hy] at hxy
    have := (Classical.choose hx).isLt
    omega
  · rw [dif_neg hx, dif_pos hy] at hxy
    have := (Classical.choose hy).isLt
    omega
  · rw [dif_neg hx, dif_neg hy] at hxy
    omega

section Flip

variable {k : Type*} [Field k] {J I₀ : Type*} {d : J → k} {gp gn : TetWeights k J I₀}

/-- The data of an elementary move after the standardizing renaming. -/
theorem standardize_flip_data {K : PreAbstractSimplicialComplex ℕ} {P : Set (Fin 4 → ℕ)}
    {s t : Finset ℕ} (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (hfl : K.Flippable s t) (hcard : s.card + t.card = 5) {u : Fin 5 → ℕ}
    (hu : Function.Injective u) (him : Finset.univ.image u = s ∪ t)
    (h1 : u 1 ∈ t) (hpos : u ∘ (1 : Fin 5).succAbove ∈ P) :
    (K.map (standardize u)).IsSingularManifold ∧
    (K.map (standardize u)).Flippable (s.image (standardize u)) (t.image (standardize u)) ∧
    (∀ σ : Fin 4 → ℕ, ¬ s.image (standardize u) ⊆ Finset.univ.image σ →
      ¬ t.image (standardize u) ⊆ Finset.univ.image σ →
      (σ ∈ (fun v => standardize u ∘ v) '' flipOrientation P s t ↔
        σ ∈ (fun v => standardize u ∘ v) '' P)) ∧
    (∀ i : Fin 5, u i ∈ t → ((fun m : Fin 4 => ((i.succAbove m : Fin 5) : ℕ)) ∈
      (fun v => standardize u ∘ v) '' P ↔ (-1 : ℤˣ) ^ (i : ℕ) = -1)) ∧
    (∀ j : Fin 5, u j ∈ s → ((fun m : Fin 4 => ((j.succAbove m : Fin 5) : ℕ)) ∈
      (fun v => standardize u ∘ v) '' flipOrientation P s t ↔ (-1 : ℤˣ) ^ (j : ℕ) = 1)) := by
  have hf : Function.Injective (standardize u) := standardize_injective
  have hfc : Function.Injective (fun v : Fin 4 → ℕ => standardize u ∘ v) := hf.comp_left
  obtain ⟨ε, hε1, hε2⟩ := hP.exists_sign_flip hfl hcard hu him
  have hε : ε = -1 := by
    have := (hε1 1 h1).1 hpos
    simpa using this.symm
  have htuple : ∀ i : Fin 5, (fun m : Fin 4 => ((i.succAbove m : Fin 5) : ℕ)) =
      standardize u ∘ (u ∘ i.succAbove) := fun i =>
    funext fun m => (standardize_apply hu _).symm
  refine ⟨hK.map_of_injOn hf.injOn, hfl.map hf.injOn, fun σ hs ht => ?_, fun i hi => ?_,
    fun j hj => ?_⟩
  · constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, (hP.mem_flipOrientation_iff_of_not_subset hfl hcard (fun h => hs ?_)
        (fun h => ht ?_)).1 hw, rfl⟩
      · rw [← Finset.image_image]
        exact Finset.image_subset_image h
      · rw [← Finset.image_image]
        exact Finset.image_subset_image h
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, (hP.mem_flipOrientation_iff_of_not_subset hfl hcard (fun h => hs ?_)
        (fun h => ht ?_)).2 hw, rfl⟩
      · rw [← Finset.image_image]
        exact Finset.image_subset_image h
      · rw [← Finset.image_image]
        exact Finset.image_subset_image h
  · rw [htuple, hfc.mem_set_image, hε1 i hi, hε]
  · rw [htuple, hfc.mem_set_image, hε2 j hj, hε, neg_neg]

/-- A listing of the five vertices of a move of type 2-3 in standard position. -/
theorem exists_listing_two_three {K : PreAbstractSimplicialComplex ℕ} {P : Set (Fin 4 → ℕ)}
    {s t : Finset ℕ} (hP : K.IsOrientation P) (hfl : K.Flippable s t) (hs : s.card = 3)
    (ht : t.card = 2) :
    ∃ u : Fin 5 → ℕ, Function.Injective u ∧ Finset.univ.image u = s ∪ t ∧
      s = {u 0, u 2, u 4} ∧ t = {u 1, u 3} ∧ u ∘ (1 : Fin 5).succAbove ∈ P := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hs
  have hd := hfl.disjoint
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hd
  obtain ⟨⟨hap, haq⟩, ⟨hbp, hbq⟩, hcp, hcq⟩ := hd
  have hface : ({a, b, q, c} : Finset ℕ) ∈ K := by
    have := hfl.erase_mem (y := p) (by simp)
    convert this using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> simp [*, Ne.symm hpq]
    · rintro ⟨hx, (h | h | h) | h | h⟩ <;> simp_all
  have hv : Function.Injective ![a, b, q, c] := by
    rw [← List.nodup_ofFn]
    simp [*, Ne.symm hcq]
  have hvim : Finset.univ.image ![a, b, q, c] = {a, b, q, c} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  by_cases hvP : ![a, b, q, c] ∈ P
  · refine ⟨![a, p, b, q, c], ?_, ?_, ?_, ?_, ?_⟩
    · rw [← List.nodup_ofFn]
      simp [*, Ne.symm hcq, Ne.symm hbp, Ne.symm hcp]
    · ext x
      simp [Fin.exists_fin_succ, eq_comm]
      tauto
    · simp
    · simp
    · convert hvP using 1
      funext m
      fin_cases m <;> rfl
  · refine ⟨![b, p, a, q, c], ?_, ?_, ?_, ?_, ?_⟩
    · rw [← List.nodup_ofFn]
      simp [*, Ne.symm hcq, Ne.symm hcp, Ne.symm hap, Ne.symm hab]
    · ext x
      simp [Fin.exists_fin_succ, eq_comm]
      tauto
    · ext x
      simp
      tauto
    · simp
    · have := (hP.comp_swap_mem_iff hv (hvim ▸ hface) (i := 0) (j := 1) (by decide)).2 hvP
      convert this using 1
      funext m
      fin_cases m <;> rfl

/-- A listing of the five vertices of a move of type 1-4 in standard position. -/
theorem exists_listing_one_four {K : PreAbstractSimplicialComplex ℕ} {P : Set (Fin 4 → ℕ)}
    {s t : Finset ℕ} (hP : K.IsOrientation P) (hfl : K.Flippable s t) (hs : s.card = 4)
    (ht : t.card = 1) :
    ∃ u : Fin 5 → ℕ, Function.Injective u ∧ Finset.univ.image u = s ∪ t ∧
      s = {u 0, u 2, u 3, u 4} ∧ t = {u 1} ∧ u ∘ (1 : Fin 5).succAbove ∈ P := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 ht
  obtain ⟨v, hvP, hvim⟩ := hP.exists_mem_image_eq hfl.mem hs
  have hvinj := (hP.1 v hvP).1
  have ha : a ∉ s := Finset.disjoint_singleton_right.1 hfl.disjoint
  have hav : ∀ i, v i ≠ a := fun i h =>
    ha (hvim ▸ h ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
  have hs' : s = {v 0, v 1, v 2, v 3} := by
    rw [← hvim]
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  refine ⟨![v 0, a, v 1, v 2, v 3], ?_, ?_, ?_, ?_, ?_⟩
  · rw [← List.nodup_ofFn]
    simp [hvinj.eq_iff, hav, fun i => (hav i).symm]
  · rw [hs']
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
    tauto
  · simpa using hs'
  · simp
  · convert hvP using 1
    funext m
    fin_cases m <;> rfl

variable (d gp gn)

/-- The state sum of the scalar weights is unchanged by injective renamings of the vertices of
oriented singular manifolds with vertices in `ℕ`. -/
def MapInvariant : Prop :=
  ∀ (K : PreAbstractSimplicialComplex ℕ) (P : Set (Fin 4 → ℕ)), K.IsSingularManifold →
    K.IsOrientation P → ∀ f : ℕ → ℕ, Function.Injective f →
      combSum d gp gn (K.map f) ((fun v => f ∘ v) '' P) = combSum d gp gn K P

/-- The state sum of the scalar weights is unchanged by a move of type 2-3 in standard position
(complexes with vertices in `ℕ`). -/
def TwoThreeInvariant : Prop :=
  ∀ (K : PreAbstractSimplicialComplex ℕ) (P P' : Set (Fin 4 → ℕ)), K.faces.Finite →
    ∀ u : Fin 5 → ℕ, StrictMono u → K.Flippable {u 0, u 2, u 4} {u 1, u 3} →
    (∀ σ : Fin 4 → ℕ, ¬ {u 0, u 2, u 4} ⊆ Finset.univ.image σ →
      ¬ {u 1, u 3} ⊆ Finset.univ.image σ → (σ ∈ P' ↔ σ ∈ P)) →
    ![u 0, u 2, u 3, u 4] ∈ P → ![u 0, u 1, u 2, u 4] ∈ P → ![u 0, u 1, u 2, u 3] ∈ P' →
    ![u 0, u 1, u 3, u 4] ∈ P' → ![u 1, u 2, u 3, u 4] ∈ P' →
      combSum d gp gn (K.flip {u 0, u 2, u 4} {u 1, u 3}) P' = combSum d gp gn K P

/-- The state sum of the scalar weights is multiplied by the sum of the squares of `d` by a move
of type 1-4 in standard position (complexes with vertices in `ℕ`). -/
def OneFourInvariant [Fintype J] : Prop :=
  ∀ (K : PreAbstractSimplicialComplex ℕ) (P P' : Set (Fin 4 → ℕ)), K.faces.Finite →
    ∀ u : Fin 5 → ℕ, StrictMono u → K.Flippable {u 0, u 2, u 3, u 4} {u 1} →
    (∀ σ : Fin 4 → ℕ, ¬ {u 0, u 2, u 3, u 4} ⊆ Finset.univ.image σ →
      u 1 ∉ Finset.univ.image σ → (σ ∈ P' ↔ σ ∈ P)) →
    ![u 0, u 2, u 3, u 4] ∈ P → ![u 0, u 1, u 2, u 3] ∈ P' → ![u 0, u 1, u 3, u 4] ∈ P' →
    ![u 1, u 2, u 3, u 4] ∈ P' → ![u 0, u 1, u 2, u 4] ∉ P' →
      combSum d gp gn (K.flip {u 0, u 2, u 3, u 4} {u 1}) P' =
        (∑ j, d j ^ 2) * combSum d gp gn K P

variable {d gp gn}

/-- A move of type 2-3 of an oriented singular manifold, in any position, does not change the
state sum. -/
theorem combSum_flip_of_card_eq_three (hmap : MapInvariant d gp gn)
    (h23 : TwoThreeInvariant d gp gn) {K : PreAbstractSimplicialComplex ℕ}
    {P : Set (Fin 4 → ℕ)} {s t : Finset ℕ} (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (hfl : K.Flippable s t) (hs : s.card = 3) (ht : t.card = 2) :
    combSum d gp gn (K.flip s t) (flipOrientation P s t) = combSum d gp gn K P := by
  have hcard : s.card + t.card = 5 := by omega
  obtain ⟨u, hu, him, hsu, htu, hpos⟩ := exists_listing_two_three hP hfl hs ht
  have h1 : u 1 ∈ t := by rw [htu]; simp
  have h3 : u 3 ∈ t := by rw [htu]; simp
  have h0 : u 0 ∈ s := by rw [hsu]; simp
  have h2 : u 2 ∈ s := by rw [hsu]; simp
  have h4 : u 4 ∈ s := by rw [hsu]; simp
  obtain ⟨hK', hfl', hout, hold, hnew⟩ := standardize_flip_data hK hP hfl hcard hu him h1 hpos
  have hf : Function.Injective (standardize u) := standardize_injective
  have hsi : s.image (standardize u) =
      {((0 : Fin 5) : ℕ), ((2 : Fin 5) : ℕ), ((4 : Fin 5) : ℕ)} := by
    rw [hsu]
    simp [Finset.image_insert, standardize_apply hu]
  have hti : t.image (standardize u) = {((1 : Fin 5) : ℕ), ((3 : Fin 5) : ℕ)} := by
    rw [htu]
    simp [Finset.image_insert, standardize_apply hu]
  rw [hsi, hti] at hfl' hout
  have key := h23 (K.map (standardize u)) ((fun v => standardize u ∘ v) '' P)
    ((fun v => standardize u ∘ v) '' flipOrientation P s t) hK'.1
    (fun i : Fin 5 => (i : ℕ)) Fin.val_strictMono hfl' hout
    (by convert (hold 1 h1).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hold 3 h3).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 4 h4).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 2 h2).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 0 h0).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
  rw [← hmap K P hK hP _ hf, ← hmap _ _ (hK.flip hfl hcard) (hP.flip hfl hcard) _ hf]
  simp only [flip_map hf.injOn, hsi, hti]
  exact key

/-- A move of type 1-4 of an oriented singular manifold, in any position, multiplies the state
sum by the sum of the squares of `d`. -/
theorem combSum_flip_of_card_eq_four [Fintype J] (hmap : MapInvariant d gp gn)
    (h14 : OneFourInvariant d gp gn) {K : PreAbstractSimplicialComplex ℕ}
    {P : Set (Fin 4 → ℕ)} {s t : Finset ℕ} (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (hfl : K.Flippable s t) (hs : s.card = 4) (ht : t.card = 1) :
    combSum d gp gn (K.flip s t) (flipOrientation P s t) =
      (∑ j, d j ^ 2) * combSum d gp gn K P := by
  have hcard : s.card + t.card = 5 := by omega
  obtain ⟨u, hu, him, hsu, htu, hpos⟩ := exists_listing_one_four hP hfl hs ht
  have h1 : u 1 ∈ t := by rw [htu]; simp
  have h0 : u 0 ∈ s := by rw [hsu]; simp
  have h2 : u 2 ∈ s := by rw [hsu]; simp
  have h3 : u 3 ∈ s := by rw [hsu]; simp
  have h4 : u 4 ∈ s := by rw [hsu]; simp
  obtain ⟨hK', hfl', hout, hold, hnew⟩ := standardize_flip_data hK hP hfl hcard hu him h1 hpos
  have hf : Function.Injective (standardize u) := standardize_injective
  have hsi : s.image (standardize u) =
      {((0 : Fin 5) : ℕ), ((2 : Fin 5) : ℕ), ((3 : Fin 5) : ℕ), ((4 : Fin 5) : ℕ)} := by
    rw [hsu]
    simp [Finset.image_insert, standardize_apply hu]
  have hti : t.image (standardize u) = {((1 : Fin 5) : ℕ)} := by
    rw [htu]
    simp [standardize_apply hu]
  rw [hsi, hti] at hfl' hout
  have key := h14 (K.map (standardize u)) ((fun v => standardize u ∘ v) '' P)
    ((fun v => standardize u ∘ v) '' flipOrientation P s t) hK'.1
    (fun i : Fin 5 => (i : ℕ)) Fin.val_strictMono hfl'
    (fun σ hσs hσt => hout σ hσs (fun h => hσt (Finset.singleton_subset_iff.1 h)))
    (by convert (hold 1 h1).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 4 h4).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 2 h2).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 0 h0).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by
      intro hmem
      have : (fun m : Fin 4 => (((3 : Fin 5).succAbove m : Fin 5) : ℕ)) ∈
          (fun v => standardize u ∘ v) '' flipOrientation P s t := by
        convert hmem using 1
        funext m
        fin_cases m <;> rfl
      exact absurd ((hnew 3 h3).1 this) (by decide))
  rw [← hmap K P hK hP _ hf, ← hmap _ _ (hK.flip hfl hcard) (hP.flip hfl hcard) _ hf]
  simp only [flip_map hf.injOn, hsi, hti]
  exact key

/-- **Invariance under elementary moves.**  The normalised state sum of scalar weights that
satisfy the two move identities in standard position and are invariant under renamings takes
the same value at the two ends of an oriented elementary move. -/
theorem normalized_combSum_eq_of_isOrientedFlip [Fintype J] (hd : ∑ j, d j ^ 2 ≠ 0)
    (hmap : MapInvariant d gp gn) (h23 : TwoThreeInvariant d gp gn)
    (h14 : OneFourInvariant d gp gn)
    {X Y : PreAbstractSimplicialComplex ℕ × Set (Fin 4 → ℕ)} (h : IsOrientedFlip X Y) :
    (∑ j, d j ^ 2)⁻¹ ^ X.1.vertices.ncard * combSum d gp gn X.1 X.2 =
      (∑ j, d j ^ 2)⁻¹ ^ Y.1.vertices.ncard * combSum d gp gn Y.1 Y.2 := by
  obtain ⟨K, P⟩ := X
  obtain ⟨hK, hP, s, t, hfl, hcard, rfl⟩ := h
  dsimp only at hK hP hfl ⊢
  have hspos : 0 < s.card := Finset.card_pos.2 (nonempty_of_mem hfl.mem)
  have htpos : 0 < t.card := Finset.card_pos.2 hfl.nonempty
  have hK' := hK.flip hfl hcard
  have hP' := hP.flip hfl hcard
  have hcard' : t.card + s.card = 5 := by omega
  have hback : combSum d gp gn ((K.flip s t).flip t s)
      (flipOrientation (flipOrientation P s t) t s) = combSum d gp gn K P := by
    rw [hfl.flip_flip, hP.flipOrientation_flipOrientation hfl hcard]
  have hvback : ((K.flip s t).flip t s).vertices = K.vertices := by rw [hfl.flip_flip]
  have hsc : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases hsc with hs | hs | hs | hs
  · -- the inverse of a move of type 1-4
    have ht : t.card = 4 := by omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hs
    have h := combSum_flip_of_card_eq_four hmap h14 hK' hP' hfl.symm ht hs
    rw [hback] at h
    have hv := hfl.symm.vertices_flip_singleton (by omega)
    rw [hvback] at hv
    have ha : a ∉ (K.flip {a} t).vertices := fun ha => hfl.symm.not_mem ha
    rw [hv, Set.ncard_insert_of_notMem ha (finite_vertices hK'.1), h, pow_succ]
    field_simp
  · -- the inverse of a move of type 2-3
    have ht : t.card = 3 := by omega
    have h := combSum_flip_of_card_eq_three hmap h23 hK' hP' hfl.symm ht hs
    rw [hback] at h
    rw [hfl.vertices_flip (by omega) (by omega), h]
  · have ht : t.card = 2 := by omega
    rw [hfl.vertices_flip (by omega) (by omega),
      combSum_flip_of_card_eq_three hmap h23 hK hP hfl hs ht]
  · have ht : t.card = 1 := by omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 ht
    have ha : a ∉ K.vertices := fun ha => hfl.not_mem ha
    rw [hfl.vertices_flip_singleton (by omega),
      Set.ncard_insert_of_notMem ha (finite_vertices hK.1),
      combSum_flip_of_card_eq_four hmap h14 hK hP hfl hs ht, pow_succ]
    field_simp

end Flip

end StateSum
