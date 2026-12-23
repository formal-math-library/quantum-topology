/-
A closed product end of a space: collars of its levels and the push into its complement.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Lattice

/-!
# Closed product ends

Let `E : F × [1, ∞) → Y` be a closed embedding whose restriction to `F × (1, ∞)` has open image:
the image of `E` is a closed end of `Y` of the form `F × [1, ∞)`, attached along `F × {1}`.

* `ClosedEnd.isOpen_image`: the image of an open subset of `F × (1, ∞)` is open in `Y`.
* `ClosedEnd.nonempty_homeomorph_image_Ioi`: the part `E (F × (c, ∞))` of the end is a copy of
  `F × ℝ`.
* `ClosedEnd.collar`, `ClosedEnd.isOpenEmbedding_collar`, `ClosedEnd.range_collar_zero`: the level
  `E (F × {2})` has the product neighbourhood `(a, t) ↦ E (a, 1 + exp t)`.
* `ClosedEnd.exists_homeomorph_compl`: the space `Y` is homeomorphic to the complement of the part
  `E (F × [2, ∞))` of the end, by a homeomorphism that is the identity off `E (F × (1, ∞))`: the
  end is pushed into `E (F × [1, 2))`.
* `ClosedEnd.connectedComponentIn_eq_of_mem`: the components of a set that is the union of two
  disjoint open connected sets.
-/

open Set Topology

namespace ClosedEnd

variable {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F] {E : F × Ici (1 : ℝ) → Y}

/-- The image of an open subset of the open end `F × (1, ∞)` is open. -/
theorem isOpen_image (hE : IsEmbedding E) (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)}))
    {U : Set (F × Ici (1 : ℝ))} (hU : IsOpen U) (hsub : U ⊆ {q | 1 < (q.2 : ℝ)}) :
    IsOpen (E '' U) := by
  obtain ⟨V, hV, hVU⟩ := hE.isOpen_iff.1 hU
  have h : E '' U = V ∩ E '' {q | 1 < (q.2 : ℝ)} := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨by rw [← hVU] at hq; exact hq, q, hsub hq, rfl⟩
    · rintro ⟨hy, q, -, rfl⟩
      exact ⟨q, by rw [← hVU]; exact hy, rfl⟩
  rw [h]
  exact hV.inter hopen

/-- The level `c + exp t` of the ray `[1, ∞)`, for `c ≥ 1`. -/
noncomputable def level (c : Ici (1 : ℝ)) (t : ℝ) : Ici (1 : ℝ) :=
  ⟨c + Real.exp t, le_add_of_le_of_nonneg c.2 (Real.exp_pos t).le⟩

theorem coe_level (c : Ici (1 : ℝ)) (t : ℝ) : (level c t : ℝ) = c + Real.exp t := rfl

theorem lt_coe_level (c : Ici (1 : ℝ)) (t : ℝ) : (c : ℝ) < (level c t : ℝ) := by
  rw [coe_level]
  linarith [Real.exp_pos t]

/-- The map `t ↦ c + exp t` is an open embedding of the line into the ray `[1, ∞)`. -/
theorem isOpenEmbedding_level (c : Ici (1 : ℝ)) : IsOpenEmbedding (level c) := by
  have h1 : IsOpenEmbedding fun t : ℝ => (c : ℝ) + Real.exp t := by
    have h := (Homeomorph.addLeft (c : ℝ)).isOpenEmbedding.comp
      (isOpen_Ioi.isOpenEmbedding_subtypeVal.comp Real.expOrderIso.toHomeomorph.isOpenEmbedding)
    exact h
  refine ⟨h1.isEmbedding.codRestrict _ _, ?_⟩
  have h2 : range (level c) = Subtype.val ⁻¹' range fun t : ℝ => (c : ℝ) + Real.exp t := by
    ext s
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, Subtype.ext ht⟩
  rw [h2]
  exact h1.isOpen_range.preimage continuous_subtype_val

/-- The map `t ↦ c + exp t` fills the open ray `(c, ∞)`. -/
theorem range_level (c : Ici (1 : ℝ)) :
    range (level c) = {s : Ici (1 : ℝ) | (c : ℝ) < (s : ℝ)} := by
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    exact lt_coe_level c t
  · intro hs
    have hs' : 0 < (s : ℝ) - c := sub_pos.2 hs
    refine ⟨Real.log ((s : ℝ) - c), Subtype.ext ?_⟩
    rw [coe_level, Real.exp_log hs']
    ring

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The part of the end beyond the level `c` is the image of `F × ℝ` under
`(a, t) ↦ E (a, c + exp t)`. -/
theorem range_comp_level (E : F × Ici (1 : ℝ) → Y) (c : Ici (1 : ℝ)) :
    (range fun p : F × ℝ => E (p.1, level c p.2)) = E '' {q | (c : ℝ) < (q.2 : ℝ)} := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, lt_coe_level c p.2, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have hq' : q.2 ∈ range (level c) := by
      rw [range_level]
      exact hq
    obtain ⟨t, ht⟩ := hq'
    exact ⟨(q.1, t), by simp only [ht]⟩

/-- The part of a closed end beyond the level `c` is homeomorphic to `F × ℝ`. -/
theorem nonempty_homeomorph_image_Ioi (hE : IsEmbedding E) (c : Ici (1 : ℝ)) :
    Nonempty (F × ℝ ≃ₜ ↥(E '' {q | (c : ℝ) < (q.2 : ℝ)})) := by
  have hj : IsEmbedding fun p : F × ℝ => ((p.1, level c p.2) : F × Ici (1 : ℝ)) :=
    IsEmbedding.id.prodMap (isOpenEmbedding_level c).isEmbedding
  exact ⟨(hE.comp hj).toHomeomorph.trans (Homeomorph.setCongr (range_comp_level E c))⟩

/-- The product neighbourhood of the level `E (F × {2})` of a closed end: the point `(a, t)` goes
to `E (a, 1 + exp t)`. -/
noncomputable def collar (E : F × Ici (1 : ℝ) → Y) (p : F × ℝ) : Y :=
  E (p.1, level ⟨1, self_mem_Ici⟩ p.2)

omit [TopologicalSpace Y] [TopologicalSpace F] in
theorem range_collar (E : F × Ici (1 : ℝ) → Y) :
    range (collar E) = E '' {q | 1 < (q.2 : ℝ)} :=
  range_comp_level E ⟨1, self_mem_Ici⟩

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The zero level of the product neighbourhood is the level `E (F × {2})`. -/
theorem range_collar_zero (E : F × Ici (1 : ℝ) → Y) :
    (range fun a => collar E (a, 0)) = E '' {q | (q.2 : ℝ) = 2} := by
  have h0 : ((level ⟨1, self_mem_Ici⟩ 0 : Ici (1 : ℝ)) : ℝ) = 2 := by
    rw [coe_level, Real.exp_zero]
    norm_num
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, h0, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.1, ?_⟩
    have h : level ⟨1, self_mem_Ici⟩ 0 = q.2 := Subtype.ext (by rw [h0]; exact hq.symm)
    change E (q.1, level ⟨1, self_mem_Ici⟩ 0) = E q
    rw [h]

/-- The product neighbourhood of the level `E (F × {2})` is an open embedding of `F × ℝ`. -/
theorem isOpenEmbedding_collar (hE : IsEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)})) : IsOpenEmbedding (collar E) := by
  have hj : IsOpenEmbedding fun p : F × ℝ =>
      ((p.1, level ⟨1, self_mem_Ici⟩ p.2) : F × Ici (1 : ℝ)) :=
    IsOpenEmbedding.id.prodMap (isOpenEmbedding_level _)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hE.continuous.comp hj.continuous)
    (hE.injective.comp hj.injective) fun U hU => ?_
  have h : collar E '' U =
      E '' ((fun p : F × ℝ => ((p.1, level ⟨1, self_mem_Ici⟩ p.2) : F × Ici (1 : ℝ))) '' U) :=
    (image_image E _ U).symm
  rw [h]
  refine isOpen_image hE hopen (hj.isOpenMap U hU) ?_
  rintro _ ⟨p, -, rfl⟩
  exact lt_coe_level ⟨1, self_mem_Ici⟩ p.2

/-- The squeezing `s ↦ 2 - 1 / s` of the ray `[1, ∞)` onto `[1, 2)`. -/
noncomputable def squeeze (s : Ici (1 : ℝ)) : Ici (1 : ℝ) :=
  ⟨2 - 1 / (s : ℝ), by
    have hs : (1 : ℝ) ≤ s := s.2
    have h : 1 / (s : ℝ) ≤ 1 := by
      rw [div_le_one (lt_of_lt_of_le one_pos hs)]
      exact hs
    show (1 : ℝ) ≤ 2 - 1 / (s : ℝ)
    linarith⟩

/-- The inverse `u ↦ 1 / (2 - u)` of the squeezing, on `[1, 2)`; it is `1` elsewhere. -/
noncomputable def stretch (u : Ici (1 : ℝ)) : Ici (1 : ℝ) :=
  ⟨max 1 (1 / (2 - (u : ℝ))), mem_Ici.2 (le_max_left _ _)⟩

theorem coe_squeeze (s : Ici (1 : ℝ)) : (squeeze s : ℝ) = 2 - 1 / (s : ℝ) := rfl

theorem coe_squeeze_lt_two (s : Ici (1 : ℝ)) : (squeeze s : ℝ) < 2 := by
  have hs : (0 : ℝ) < s := lt_of_lt_of_le one_pos s.2
  have h : 0 < 1 / (s : ℝ) := one_div_pos.2 hs
  rw [coe_squeeze]
  linarith

theorem squeeze_of_coe_eq_one {s : Ici (1 : ℝ)} (hs : (s : ℝ) = 1) : squeeze s = s := by
  apply Subtype.ext
  rw [coe_squeeze, hs]
  norm_num

theorem coe_stretch {u : Ici (1 : ℝ)} (hu : (u : ℝ) < 2) : (stretch u : ℝ) = 1 / (2 - (u : ℝ)) := by
  have hu1 : (1 : ℝ) ≤ u := u.2
  have h : (1 : ℝ) ≤ 1 / (2 - (u : ℝ)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  change max 1 (1 / (2 - (u : ℝ))) = 1 / (2 - (u : ℝ))
  exact max_eq_right h

theorem stretch_squeeze (s : Ici (1 : ℝ)) : stretch (squeeze s) = s := by
  have hs : (0 : ℝ) < s := lt_of_lt_of_le one_pos s.2
  apply Subtype.ext
  rw [coe_stretch (coe_squeeze_lt_two s), coe_squeeze]
  field_simp
  ring

theorem squeeze_stretch {u : Ici (1 : ℝ)} (hu : (u : ℝ) < 2) : squeeze (stretch u) = u := by
  apply Subtype.ext
  rw [coe_squeeze, coe_stretch hu]
  have h : (2 : ℝ) - u ≠ 0 := by linarith
  field_simp
  ring

theorem stretch_of_coe_eq_one {u : Ici (1 : ℝ)} (hu : (u : ℝ) = 1) : stretch u = u := by
  apply Subtype.ext
  rw [coe_stretch (by rw [hu]; norm_num), hu]
  norm_num

theorem continuous_squeeze : Continuous squeeze := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_const.sub (continuous_const.div continuous_subtype_val fun s => ?_)
  exact (lt_of_lt_of_le one_pos s.2).ne'

theorem continuousOn_stretch : ContinuousOn stretch {u | (u : ℝ) < 2} := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  change ContinuousOn (fun u : Ici (1 : ℝ) => max 1 (1 / (2 - (u : ℝ)))) {u | (u : ℝ) < 2}
  refine ContinuousOn.sup continuousOn_const (ContinuousOn.div continuousOn_const ?_ fun u hu => ?_)
  · exact (continuous_const.sub continuous_subtype_val).continuousOn
  · have hu' : (u : ℝ) < 2 := hu
    linarith

/-- Pushing a closed end into itself: if `E : F × [1, ∞) → Y` is a closed embedding whose
restriction to `F × (1, ∞)` has open image, then `Y` is homeomorphic to the complement of
`E (F × [2, ∞))`, by a homeomorphism that is the identity off `E (F × (1, ∞))`. -/
theorem exists_homeomorph_compl (hE : IsClosedEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)})) :
    ∃ Φ : Y ≃ₜ ↥(E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ, ∀ y ∉ E '' {q | 1 < (q.2 : ℝ)}, (Φ y : Y) = y := by
  classical
  set e : F × Ici (1 : ℝ) ≃ₜ range E := hE.isEmbedding.toHomeomorph with he
  have heE : ∀ q, (e q : Y) = E q := fun q => rfl
  have hesymm : ∀ q (h : E q ∈ range E), e.symm ⟨E q, h⟩ = q := fun q h =>
    e.symm_apply_eq.2 (Subtype.ext (heE q).symm)
  set φ : Y → Y := fun y =>
    if h : y ∈ range E then E ((e.symm ⟨y, h⟩).1, squeeze (e.symm ⟨y, h⟩).2) else y with hφ
  set ψ : Y → Y := fun y =>
    if h : y ∈ range E then E ((e.symm ⟨y, h⟩).1, stretch (e.symm ⟨y, h⟩).2) else y with hψ
  have hφE : ∀ q, φ (E q) = E (q.1, squeeze q.2) := fun q => by
    rw [hφ]
    simp only [dif_pos (mem_range_self q), hesymm]
  have hψE : ∀ q, ψ (E q) = E (q.1, stretch q.2) := fun q => by
    rw [hψ]
    simp only [dif_pos (mem_range_self q), hesymm]
  have hφn : ∀ y ∉ range E, φ y = y := fun y hy => by
    rw [hφ]
    simp only [dif_neg hy]
  have hψn : ∀ y ∉ range E, ψ y = y := fun y hy => by
    rw [hψ]
    simp only [dif_neg hy]
  -- the closed cover of `Y` by the complement of the open end and the end
  have hA : IsClosed (E '' {q | 1 < (q.2 : ℝ)})ᶜ := hopen.isClosed_compl
  have hB : IsClosed (range E) := hE.isClosed_range
  have hcover : (E '' {q | 1 < (q.2 : ℝ)})ᶜ ∪ range E = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ range E
    · exact Or.inr hy
    · exact Or.inl fun ⟨q, _, hq⟩ => hy ⟨q, hq⟩
  have hφA : ∀ y ∈ (E '' {q | 1 < (q.2 : ℝ)})ᶜ, φ y = y := by
    intro y hy
    by_cases hyE : y ∈ range E
    · obtain ⟨q, rfl⟩ := hyE
      have hq : (q.2 : ℝ) = 1 :=
        le_antisymm (not_lt.1 fun h => hy ⟨q, h, rfl⟩) q.2.2
      rw [hφE, squeeze_of_coe_eq_one hq]
    · exact hφn y hyE
  have hψA : ∀ y ∈ (E '' {q | 1 < (q.2 : ℝ)})ᶜ, ψ y = y := by
    intro y hy
    by_cases hyE : y ∈ range E
    · obtain ⟨q, rfl⟩ := hyE
      have hq : (q.2 : ℝ) = 1 :=
        le_antisymm (not_lt.1 fun h => hy ⟨q, h, rfl⟩) q.2.2
      rw [hψE, stretch_of_coe_eq_one hq]
    · exact hψn y hyE
  have hφc : Continuous φ := by
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact continuousOn_id.congr hφA
    · rw [continuousOn_iff_continuous_domRestrict]
      have h : (range E).domRestrict φ =
          fun y : range E => E ((e.symm y).1, squeeze (e.symm y).2) := by
        funext y
        change φ y = _
        rw [hφ]
        simp only [dif_pos y.2]
      rw [h]
      exact hE.continuous.comp ((continuous_fst.comp e.symm.continuous).prodMk
        (continuous_squeeze.comp (continuous_snd.comp e.symm.continuous)))
  have hφmem : ∀ y, φ y ∈ (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ := by
    intro y
    by_cases hyE : y ∈ range E
    · obtain ⟨q, rfl⟩ := hyE
      rw [hφE]
      rintro ⟨q', hq', hqq⟩
      have h1 : q' = (q.1, squeeze q.2) := hE.injective hqq
      rw [h1] at hq'
      exact absurd (coe_squeeze_lt_two q.2) (not_lt.2 hq')
    · rw [hφn y hyE]
      exact fun ⟨q, _, hq⟩ => hyE ⟨q, hq⟩
  have hψφ : ∀ y, ψ (φ y) = y := by
    intro y
    by_cases hyE : y ∈ range E
    · obtain ⟨q, rfl⟩ := hyE
      rw [hφE, hψE, stretch_squeeze]
    · rw [hφn y hyE, hψn y hyE]
  have hφψ : ∀ y ∈ (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ, φ (ψ y) = y := by
    intro y hy
    by_cases hyE : y ∈ range E
    · obtain ⟨q, rfl⟩ := hyE
      have hq : (q.2 : ℝ) < 2 := not_le.1 fun h => hy ⟨q, h, rfl⟩
      rw [hψE, hφE, squeeze_stretch hq]
    · rw [hψn y hyE, hφn y hyE]
  -- continuity of the inverse on the complement of `E (F × [2, ∞))`
  have hψc : Continuous fun y : ↥(E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ => ψ y := by
    set A' : Set ↥(E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ :=
      Subtype.val ⁻¹' (E '' {q | 1 < (q.2 : ℝ)})ᶜ with hA'
    set B' : Set ↥(E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ := Subtype.val ⁻¹' range E with hB'
    have hcover' : A' ∪ B' = univ := by
      rw [hA', hB', ← preimage_union, hcover, preimage_univ]
    rw [← continuousOn_univ, ← hcover']
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA.preimage continuous_subtype_val)
      (hB.preimage continuous_subtype_val)
    · exact continuous_subtype_val.continuousOn.congr fun y hy => hψA y hy
    · rw [continuousOn_iff_continuous_domRestrict]
      set k : B' → F × Ici (1 : ℝ) := fun y => e.symm ⟨y.1.1, y.2⟩ with hk
      have hkc : Continuous k :=
        e.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      have hkE : ∀ y : B', E (k y) = y.1.1 := fun y => by
        have h := heE (k y)
        rw [hk] at h ⊢
        simp only [Homeomorph.apply_symm_apply] at h
        exact h.symm
      have hk2 : ∀ y : B', ((k y).2 : ℝ) < 2 := fun y =>
        not_le.1 fun h => y.1.2 ⟨k y, h, hkE y⟩
      have h : B'.domRestrict (fun y : ↥(E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ => ψ y) =
          fun y : B' => E ((k y).1, stretch (k y).2) := by
        funext y
        change ψ y.1.1 = _
        rw [hψ]
        simp only [dif_pos (show y.1.1 ∈ range E from y.2)]
        rfl
      rw [h]
      refine hE.continuous.comp ((continuous_fst.comp hkc).prodMk ?_)
      exact continuousOn_stretch.comp_continuous (continuous_snd.comp hkc) hk2
  refine ⟨{ toFun := fun y => ⟨φ y, hφmem y⟩
            invFun := fun y => ψ y
            left_inv := hψφ
            right_inv := fun y => Subtype.ext (hφψ y y.2)
            continuous_toFun := hφc.subtype_mk _
            continuous_invFun := hψc }, fun y hy => hφA y hy⟩

/-- The components of a union of two disjoint open sets that are connected: the component of a
point of the first set is the first set. -/
theorem connectedComponentIn_eq_of_mem {X : Type*} [TopologicalSpace X] {P Q : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : Disjoint P Q) (hPc : IsPreconnected P) {x : X}
    (hx : x ∈ P) : connectedComponentIn (P ∪ Q) x = P := by
  refine Subset.antisymm ?_ (hPc.subset_connectedComponentIn hx subset_union_left)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hP hQ hPQ
    (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩

end ClosedEnd
