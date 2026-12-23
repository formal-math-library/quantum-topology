import Canon.Skein.Triangulation.Realization

/-!
# Ideal realisations with a face are not compact

An ideal triangle runs off to its vertices, which are missing, and gluing along sides does not
close it up. So a space with an ideal realisation that has at least one face is not compact.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace CombinatorialTriangulation.IdealRealization

/-- A sequence converging to `v`, restricted to any set of indices, has image closed up by `v`. -/
private theorem isCompact_insert_image {Y : Type*} [TopologicalSpace Y] {u : ℕ → Y} {v : Y}
    (h : Tendsto u atTop (𝓝 v)) (N : Set ℕ) : IsCompact (insert v (u '' N)) := by
  classical
  have hu : Tendsto (fun n => if n ∈ N then u n else v) atTop (𝓝 v) :=
    Tendsto.if' h tendsto_const_nhds
  convert hu.isCompact_insert_range using 1
  ext y
  simp only [mem_insert_iff, mem_image, mem_range]
  constructor
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨n, if_pos hn⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact Or.inl rfl
    · split_ifs with hn
      · exact Or.inr ⟨n, hn, rfl⟩
      · exact Or.inl rfl

/-- The point `(1 - 2 a, a, a)`, `a = 1 / (n + 4)`, inside the ideal triangle. -/
private def nearVertex (n : ℕ) : stdSimplex ℝ (Fin 3) :=
  ⟨fun j => if j = 0 then 1 - 2 / ((n : ℝ) + 4) else 1 / ((n : ℝ) + 4), by
    have hn : (0 : ℝ) < n + 4 := by positivity
    have h1 : 2 / ((n : ℝ) + 4) ≤ 1 := by rw [div_le_one hn]; linarith [n.cast_nonneg (α := ℝ)]
    refine ⟨fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · linarith
      · positivity
    · rw [Fin.sum_univ_three]
      simp
      ring⟩

/-- The coordinates of the points near the vertex are strictly between `0` and `1`. -/
private theorem nearVertex_mem_Ioo (n : ℕ) (j : Fin 3) : (nearVertex n).1 j ∈ Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n + 4 := by positivity
  have h1 : 1 / ((n : ℝ) + 4) < 1 := by rw [div_lt_one hn]; linarith [n.cast_nonneg (α := ℝ)]
  have h2 : 2 / ((n : ℝ) + 4) < 1 := by rw [div_lt_one hn]; linarith [n.cast_nonneg (α := ℝ)]
  have h3 : (0 : ℝ) < 2 / ((n : ℝ) + 4) := by positivity
  simp only [nearVertex]
  split_ifs
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by positivity, h1⟩

/-- A space with an ideal realisation that has a face is not compact. -/
theorem not_compactSpace {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
    (T : Δ.IdealRealization X) (f : Δ.Face) : ¬CompactSpace X := by
  intro hX
  let v : stdSimplex ℝ (Fin 3) := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
  have hlim : Tendsto nearVertex atTop (𝓝 v) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro j
    have h0 : ∀ c : ℝ, Tendsto (fun n : ℕ => c / ((n : ℝ) + 4)) atTop (𝓝 0) := fun c =>
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simp only [nearVertex, v]
    by_cases hj : j = 0
    · simpa [hj] using tendsto_const_nhds.sub (h0 2)
    · simpa [hj] using h0 1
  let S : ℕ → Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
    fun n => ⟨f, nearVertex n, fun j => (nearVertex_mem_Ioo n j).2.ne⟩
  have hclass : ∀ x n, T.toFun x = T.toFun (S n) → x = S n := by
    intro x n h
    have key : ∀ {a b : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}},
        Relation.EqvGen (fun x y => ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧
          x.1 = f ∧ x.2.1 = triangleEdge i t ∧ y.1 = g ∧
          y.2.1 = triangleEdge j (unitInterval.symm t)) a b →
        ((∀ j, a.2.1.1 j ≠ 0) ∨ ∀ j, b.2.1.1 j ≠ 0) → a = b := by
      intro a b hab
      induction hab with
      | rel a b hr =>
        obtain ⟨_, _, i, j, t, -, -, -, ha, -, hb⟩ := hr
        have hz : ∀ (i : Fin 3) t, (triangleEdge i t).1 (i + 2) = 0 := by
          intro i t
          fin_cases i <;> simp [triangleEdge]
        rintro (h | h)
        · exact absurd (by rw [ha]; exact hz i t) (h (i + 2))
        · exact absurd (by rw [hb]; exact hz j _) (h (j + 2))
      | refl a => exact fun _ => rfl
      | symm a b _ ih => exact fun h => (ih h.symm).symm
      | trans a b c _ _ ih₁ ih₂ =>
        rintro (h | h)
        · obtain rfl := ih₁ (Or.inl h)
          exact ih₂ (Or.inl h)
        · obtain rfl := ih₂ (Or.inr h)
          exact ih₁ (Or.inr h)
    exact key ((T.apply_eq_iff _ _).1 h) (Or.inr fun j => (nearVertex_mem_Ioo n j).1.ne')
  have hclosed : ∀ B ⊆ range (T.toFun ∘ S), IsClosed B := by
    intro B hB
    rw [← T.isQuotientMap.isClosed_preimage]
    have hpre : T.toFun ⁻¹' B = S '' {n | T.toFun (S n) ∈ B} := by
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := hB hx
        exact ⟨n, by rw [mem_ofPred_eq, show T.toFun (S n) = T.toFun x from hn]; exact hx,
          (hclass x n hn.symm).symm⟩
      · rintro ⟨n, hn, rfl⟩
        exact hn
    rw [hpre]
    generalize {n | T.toFun (S n) ∈ B} = N
    refine isClosed_sigma_iff.2 fun g => ?_
    have hc := (isCompact_insert_image hlim N).isClosed
    by_cases hg : g = f
    · subst hg
      convert hc.preimage (continuous_subtype_val (p := fun x : stdSimplex ℝ (Fin 3) =>
        ∀ j, x.1 j ≠ 1)) using 1
      ext y
      simp only [mem_preimage, mem_image, mem_insert_iff, S]
      constructor
      · rintro ⟨n, hn, hy⟩
        exact Or.inr ⟨n, hn, congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 hy).2)⟩
      · rintro (hy | ⟨n, hn, hy⟩)
        · exact absurd (by rw [hy]; simp [v]) (y.2 0)
        · exact ⟨n, hn, Sigma.mk.inj_iff.2 ⟨rfl, heq_of_eq (Subtype.ext hy)⟩⟩
    · convert isClosed_empty (X := {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) using 1
      ext y
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, S]
      rintro ⟨n, -, hy⟩
      exact hg (Sigma.mk.inj_iff.1 hy).1.symm
  have hinj : Function.Injective (T.toFun ∘ S) := by
    intro m n h
    have hS := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (hclass _ _ h)).2)
    have := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 1) hS
    simp [nearVertex] at this
    exact this
  have hA : IsCompact (range (T.toFun ∘ S)) := (hclosed _ subset_rfl).isCompact
  have hd : DiscreteTopology (range (T.toFun ∘ S)) := discreteTopology_iff_forall_isClosed.2
    fun B => ⟨⟨(Subtype.val '' B)ᶜ, (hclosed _ (Subtype.coe_image_subset _ _)).isOpen_compl, by
      rw [preimage_compl, preimage_image_eq _ Subtype.val_injective]⟩⟩
  exact (infinite_range_of_injective hinj) (hA.finite ⟨hd⟩)

end CombinatorialTriangulation.IdealRealization
