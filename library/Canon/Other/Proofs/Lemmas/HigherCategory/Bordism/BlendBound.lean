import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BandGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendDerivative
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CompactImage
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields

/-!
# Uniform bounds for blending a family of bordisms

A family of bordisms normal in a direction is blended between the members over two parameters along
the time in that direction. Over the times away from the ends, compact, all that a blend needs
holds for parameters closer than some bound: the points lie in the domain, surjectivity onto the
times persists, labels are kept and every point over the second parameter comes from the first.

## Main definitions

* `Canon.Bordism.innerTimes`: the times away from the ends by multiples of a margin.
* `Canon.Bordism.StructuredFamily.IsBlendBound`: the conditions on a blend.

## Main results

* `Canon.Bordism.StructuredFamily.exists_blendBound`
-/

open CategoryTheory Set Filter
open scoped Topology ContDiff

namespace Canon.Bordism

variable {n : ℕ} {k₀ : Fin n → ℕ}

/-- A fraction of the length of a standard interval. -/
noncomputable def margin (k : ℕ) : ℝ := 1 / (32 * ((2 * k : ℕ) + 1))

theorem margin_pos (k : ℕ) : 0 < margin k := by
  unfold margin
  positivity

theorem margin_le (k : ℕ) : margin k ≤ 1 / 32 := by
  unfold margin
  gcongr
  have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by positivity
  linarith

/-- The times at least `c` margins away from both ends of the unit intervals. -/
def innerTimes (k₀ : Fin n → ℕ) (c : ℝ) : Set (Fin n → ℝ) :=
  univ.pi fun j ↦ Icc (c * margin (k₀ j)) (1 - c * margin (k₀ j))

theorem isCompact_innerTimes (c : ℝ) : IsCompact (innerTimes k₀ c) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem innerTimes_two_subset_interior :
    innerTimes k₀ 2 ⊆ interior (innerTimes k₀ 1) := fun t ht ↦ by
  simp only [innerTimes, interior_pi_set finite_univ, interior_Icc, mem_univ_pi, mem_Icc,
    mem_Ioo] at ht ⊢
  exact fun j ↦ ⟨by linarith [(ht j).1, margin_pos (k₀ j)],
    by linarith [(ht j).2, margin_pos (k₀ j)]⟩

namespace IntervalGrid

variable {l l' : ℕ} {i : Fin n}

/-- A grid normal at its only interval in a direction has the box of the open unit cube. -/
theorem IsNormal.lo_zero {I : IntervalGrid k₀ l} (hI : I.IsNormal i 0) (hi : k₀ i = 0) (j : Fin n)
    (s : TopologicalSimplex l) : (I j).lo 0 s = 0 ∧ (I j).hi (Fin.last _) s = 1 := by
  rcases eq_or_ne j i with rfl | hj
  · rw [show (Fin.last (k₀ j)) = 0 from Fin.ext (by simp [hi])]
    exact hI.2 s
  · rw [hI.1 j hj]
    have h : ((2 * k₀ j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨by simp [IntervalFamily.standard], ?_⟩
    show ((2 * (Fin.last (k₀ j) : ℕ) + 1 : ℕ) : ℝ) / _ = 1
    rw [Fin.val_last]
    push_cast at h ⊢
    exact div_self h

/-- The intervals of bands keep two margins from the ends of the unit interval. -/
theorem band_mem_innerTimes (j : Fin n) (t : Fin (k₀ j + 1)) (s : TopologicalSimplex l) :
    2 * margin (k₀ j) ≤ (band k₀ l i j).lo t s ∧
      (band k₀ l i j).hi t s ≤ 1 - 2 * margin (k₀ j) := by
  have hm := margin_le (k₀ j)
  rcases eq_or_ne j i with rfl | hj
  · rw [band_self]
    exact ⟨by simp only [IntervalFamily.band]; linarith,
      by simp only [IntervalFamily.band]; linarith⟩
  · rw [band_of_ne hj]
    simp only [IntervalFamily.shrink, IntervalFamily.standard, ContinuousMap.const_apply,
      Icc.coe_one]
    have ht : ((2 * t.1 : ℕ) : ℝ) ≤ ((2 * k₀ j : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ t.2))
    have h₀ : (0 : ℝ) ≤ ((2 * t.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hd : (0 : ℝ) < ((2 * k₀ j : ℕ) : ℝ) + 1 := by positivity
    have hM : 2 * margin (k₀ j) * (((2 * k₀ j : ℕ) : ℝ) + 1) = 1 / 16 := by
      unfold margin
      field_simp
      norm_num
    rw [Nat.cast_succ]
    constructor
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ hd, hM]
      linarith
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ hd,
        sub_mul (1 : ℝ) (2 * margin (k₀ j)), hM]
      linarith

/-- Bands do not depend on the parameter. -/
theorem band_eq (j : Fin n) (t : Fin (k₀ j + 1)) (s : TopologicalSimplex l)
    (s' : TopologicalSimplex l') :
    (band k₀ l i j).lo t s = (band k₀ l' i j).lo t s' ∧
      (band k₀ l i j).hi t s = (band k₀ l' i j).hi t s' := by
  rcases eq_or_ne j i with rfl | hj
  · rw [band_self, band_self]
    exact ⟨rfl, rfl⟩
  · rw [band_of_ne hj, band_of_ne hj]
    exact ⟨rfl, rfl⟩

/-- The times in the box of a band keep two margins from the ends. -/
theorem mem_innerTimes_of_mem_box {q : (Fin n → ℝ) × TopologicalSimplex l}
    (hq : q ∈ (band k₀ l i).box) : q.1 ∈ innerTimes k₀ 2 := fun j _ ↦
  ⟨((band_mem_innerTimes j 0 q.2).1.trans_lt (hq j).1).le,
    ((hq j).2.trans_le (band_mem_innerTimes j _ q.2).2).le⟩

/-- The times one margin away from the ends lie in the box of a normal grid. -/
theorem IsNormal.mem_box {I : IntervalGrid k₀ l} (hI : I.IsNormal i 0) (hi : k₀ i = 0)
    {t : Fin n → ℝ} (ht : t ∈ innerTimes k₀ 1) (s : TopologicalSimplex l) : (t, s) ∈ I.box :=
  fun j ↦ by
    rw [(hI.lo_zero hi j s).1, (hI.lo_zero hi j s).2]
    obtain ⟨h₁, h₂⟩ := ht j trivial
    exact ⟨by linarith [margin_pos (k₀ j)], by linarith [margin_pos (k₀ j)]⟩

end IntervalGrid

/-- The time in one direction, on finitely many coordinates. -/
noncomputable def timeForm (N : ℕ) (i : Fin n) : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

@[simp]
theorem timeForm_apply {N : ℕ} {i : Fin n} (v : (Fin N → ℝ) × (Fin n → ℝ)) :
    timeForm N i v = v.2 i :=
  rfl

/-- Each part of a family whose total set is a submanifold in finitely many coordinates is one. -/
theorem BordismFamily.isFibrewiseSubmanifold_part {m N : ℕ} {b : SimplexCategory}
    (σ : BordismFamily n m k₀ b.len)
    (hS : IsFibrewiseSubmanifold n
      (inclPoint N ⁻¹' σ.total : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)))
    (γ : Fin m) :
    IsFibrewiseSubmanifold n
      (inclPoint N ⁻¹' σ.part γ :
        Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)) := by
  refine IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_
  obtain ⟨W, hWev, hW, hqW⟩ := mem_nhds_iff.1 ((continuous_inclPoint N).continuousAt.eventually
    (show ∀ᶠ x in 𝓝 (inclPoint N q), x ∈ σ.part γ ↔ x ∈ σ.total by
      have h := IsBordismFamily.eventually_eq_or_notMem σ.isBordismFamily
        σ.disjoint (𝟙 b) (β := γ) (p := inclPoint N q)
        (by rw [TopologicalSimplex.map_id]; exact hq)
        (by rw [TopologicalSimplex.map_id]; exact (σ.isBordismFamily γ).mem_box _ hq)
      filter_upwards [h] with x hx
      refine ⟨σ.mem_total_of_mem_part, fun hx' ↦ ?_⟩
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hx'
      rcases hx β with rfl | hne
      · exact hβ
      · exact (hne (by rw [TopologicalSimplex.map_id]; exact hβ)).elim))
  exact ⟨_, W, hS, σ.mem_total_of_mem_part hq, hW, hqW, fun x hx ↦ hWev hx⟩

namespace StructuredFamily

variable {m N : ℕ} {D : FieldType n} {b : SimplexCategory}
  {Q : StructuredFamily (fieldStructure D) m k₀ b}

variable {U : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)}
  {ρ : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len → (Fin N → ℝ) × (Fin n → ℝ)}
  {G : OpenPartialHomeomorph
    ((((Fin N → ℝ) × (Fin n → ℝ)) × ℝ) × (TopologicalSimplex b.len × TopologicalSimplex b.len))
    ((((Fin N → ℝ) × (Fin n → ℝ)) × ℝ) × (TopologicalSimplex b.len × TopologicalSimplex b.len))}
  {i : Fin n}

/-- What a blend of parameters closer than `δ` needs, over the inner times. -/
structure IsBlendBound (Q : StructuredFamily (fieldStructure D) m k₀ b) (i : Fin n)
    (ρ : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len → (Fin N → ℝ) × (Fin n → ℝ))
    (G : OpenPartialHomeomorph
      ((((Fin N → ℝ) × (Fin n → ℝ)) × ℝ) × (TopologicalSimplex b.len × TopologicalSimplex b.len))
      ((((Fin N → ℝ) × (Fin n → ℝ)) × ℝ) × (TopologicalSimplex b.len × TopologicalSimplex b.len)))
    (δ : ℝ) : Prop where
  mem_source : ∀ e a b', inclPoint N (e, a) ∈ Q.family.total → e.2 ∈ innerTimes k₀ 1 →
    dist a b' < δ → ∀ c ∈ Icc (0 : ℝ) 1, ((e, c), (a, b')) ∈ G.source
  mem_interior : ∀ e a b', inclPoint N (e, a) ∈ Q.family.total → e.2 ∈ innerTimes k₀ 1 →
    dist a b' < δ → ∀ c ∈ Icc (0 : ℝ) 1,
      (blendPoint ρ ((e, c), (a, b'))).1.2 ∈ innerTimes k₀ 2 → e.2 ∈ interior (innerTimes k₀ 1)
  surjective : ∀ e a b', inclPoint N (e, a) ∈ Q.family.total → e.2 ∈ innerTimes k₀ 1 →
    dist a b' < δ → ∀ c ∈ Icc (0 : ℝ) 1, ∀ j t,
      (blendPoint ρ ((e, c), (a, b'))).1.2 j ∈ Icc ((IntervalGrid.band k₀ b.len i j).lo t a)
        ((IntervalGrid.band k₀ b.len i j).hi t a) → ∀ w : Fin n → ℝ,
      ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | inclPoint N (x, a) ∈ Q.family.total} e),
        ∀ j', j ≤ j' → (fibreDeriv (blendPoint ρ) ((e, c), (a, b')) (v, 0)).1.2 j' = w j'
  mem_part : ∀ e a b', inclPoint N (e, a) ∈ Q.family.total → e.2 ∈ innerTimes k₀ 1 →
    dist a b' < δ → ∀ γ, inclPoint N (e, a) ∈ Q.family.part γ →
      inclPoint N (ρ (e, b'), b') ∈ Q.family.part γ
  exists_preimage : ∀ y a b', inclPoint N (y, b') ∈ Q.family.total → y.2 ∈ innerTimes k₀ 2 →
    dist a b' < δ → ∃ e, inclPoint N (e, a) ∈ Q.family.total ∧ e.2 ∈ innerTimes k₀ 1 ∧
      ((e, (1 : ℝ)), (a, b')) ∈ G.source ∧ ρ (e, b') = y

/-- Blends along a retraction which are the identity near the inner times satisfy the conditions
for nearby parameters. -/
theorem exists_blendBound (hi : k₀ i = 0) (hQ : Q.family.intervals.IsNormal i 0)
    (hN : ∀ p ∈ Q.family.total, ∀ j, N ≤ j → p.1.1 j = 0)
    (hS : IsFibrewiseSubmanifold n
      (inclPoint N ⁻¹' Q.family.total :
        Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)))
    (hG : IsBlending (inclPoint N ⁻¹' Q.family.total) (timeForm N i) U ρ G)
    (hdiag : ∀ e a, inclPoint N (e, a) ∈ Q.family.total → e.2 ∈ innerTimes k₀ 1 →
      ∀ c ∈ Icc (0 : ℝ) 1, ((e, c), (a, a)) ∈ G.source) :
    ∃ δ > 0, IsBlendBound Q i ρ G δ := by
  set S : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len) :=
    inclPoint N ⁻¹' Q.family.total with hSdef
  have hM : IsBordismFamily Q.family.intervals Q.family.total := Q.family.isBordismFamily_total
  have hcompact : ∀ c, 1 ≤ c → IsCompact {q | q ∈ S ∧ q.1.2 ∈ innerTimes k₀ c} := by
    intro c hc
    exact isCompact_compactPiece (α := ContinuousMap.id _) hM (isCompact_innerTimes c)
      fun t ht s ↦ hQ.mem_box hi (fun j hj ↦ ⟨le_trans (mul_le_mul_of_nonneg_right hc
        (margin_pos _).le) (ht j hj).1, (ht j hj).2.trans (sub_le_sub_left
          (mul_le_mul_of_nonneg_right hc (margin_pos _).le) 1)⟩) s
  have hpart : ∀ γ, IsFibrewiseSubmanifold n
      (inclPoint N ⁻¹' Q.family.part γ :
        Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)) :=
    fun γ ↦ Q.family.isFibrewiseSubmanifold_part hS γ
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_forall_dist_lt (hcompact 1 le_rfl) (Pr := fun q ↦ q.1 ∈ S →
    (((q.1.1, q.2.1), (q.1.2, q.2.2)) ∈ G.source ∧ ((q.1.1, (1 : ℝ)), (q.1.2, q.2.2)) ∈ G.source) ∧
    ((blendPoint ρ ((q.1.1, q.2.1), (q.1.2, q.2.2))).1.2 ∈ innerTimes k₀ 2 →
      q.1.1.2 ∈ interior (innerTimes k₀ 1)) ∧
    (∀ j t, (blendPoint ρ ((q.1.1, q.2.1), (q.1.2, q.2.2))).1.2 j ∈
      Icc ((IntervalGrid.band k₀ b.len i j).lo t q.1.2)
        ((IntervalGrid.band k₀ b.len i j).hi t q.1.2) →
      ∀ w : {j' // j ≤ j'} → ℝ, ∃ v ∈ Submodule.span ℝ
        (tangentConeAt ℝ {e | (e, q.1.2) ∈ S} q.1.1),
        (ContinuousLinearMap.pi fun j' : {j' // j ≤ j'} ↦ timeForm N j'.1)
          (fibreDeriv (blendPoint ρ) ((q.1.1, q.2.1), (q.1.2, q.2.2)) (v, 0)).1 = w) ∧
    (∀ γ, inclPoint N q.1 ∈ Q.family.part γ →
      inclPoint N (ρ (q.1.1, q.2.2), q.2.2) ∈ Q.family.part γ)) <| by
    rintro p ⟨hp, hpt⟩ c hc
    have hx := hdiag p.1 p.2 hp hpt c hc
    have hx₁ := hdiag p.1 p.2 hp hpt 1 (right_mem_Icc.2 zero_le_one)
    have hcx : Continuous fun q : (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len) × ℝ ×
        TopologicalSimplex b.len ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by fun_prop
    have hcx₁ : Continuous fun q : (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len) × ℝ ×
        TopologicalSimplex b.len ↦ ((q.1.1, (1 : ℝ)), (q.1.2, q.2.2)) := by fun_prop
    have hsrc := (hcx.continuousAt (x := (p, c, p.2))).eventually (G.open_source.eventually_mem
      (x := ((p.1, c), (p.2, p.2))) hx)
    have hsrc₁ := (hcx₁.continuousAt (x := (p, c, p.2))).eventually (G.open_source.eventually_mem
      (x := ((p.1, (1 : ℝ)), (p.2, p.2))) hx₁)
    have hblend : ContinuousAt (fun q : (((Fin N → ℝ) × (Fin n → ℝ)) ×
        TopologicalSimplex b.len) × ℝ × TopologicalSimplex b.len ↦
          (blendPoint ρ ((q.1.1, q.2.1), (q.1.2, q.2.2))).1.2) (p, c, p.2) :=
      (continuous_snd.comp continuous_fst).continuousAt.comp
        (ContinuousAt.comp (g := blendPoint ρ) (hG.smooth.continuousOn.continuousAt
          (G.open_source.mem_nhds hx)) hcx.continuousAt)
    have hblend₀ : blendPoint ρ ((p.1, c), (p.2, p.2)) = (p.1, c) :=
      hG.blendPoint_of_eq (x := ((p.1, c), (p.2, p.2))) hx rfl
    have hint : ∀ᶠ q in 𝓝 (p, c, p.2),
        (blendPoint ρ ((q.1.1, q.2.1), (q.1.2, q.2.2))).1.2 ∈ innerTimes k₀ 2 →
          q.1.1.2 ∈ interior (innerTimes k₀ 1) := by
      by_cases h : p.1.2 ∈ interior (innerTimes k₀ 1)
      · have hc' : Continuous fun q : (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len) ×
            ℝ × TopologicalSimplex b.len ↦ q.1.1.2 := by fun_prop
        exact ((hc'.continuousAt (x := (p, c, p.2))).eventually
          (isOpen_interior.eventually_mem h)).mono fun q hq _ ↦ hq
      · have h' : (blendPoint ρ ((p.1, c), (p.2, p.2))).1.2 ∉ innerTimes k₀ 2 := by
          rw [hblend₀]
          exact fun h' ↦ h (innerTimes_two_subset_interior h')
        exact (hblend.eventually ((isCompact_innerTimes (k₀ := k₀) 2).isClosed.isOpen_compl
          |>.eventually_mem h')).mono fun q hq hq' ↦ absurd hq' hq
    have hsurj : ∀ᶠ q in 𝓝 (p, c, p.2), ∀ j t, q.1 ∈ S →
        (blendPoint ρ ((q.1.1, q.2.1), (q.1.2, q.2.2))).1.2 j ∈
          Icc ((IntervalGrid.band k₀ b.len i j).lo t q.1.2)
            ((IntervalGrid.band k₀ b.len i j).hi t q.1.2) →
        ∀ w : {j' // j ≤ j'} → ℝ, ∃ v ∈ Submodule.span ℝ
          (tangentConeAt ℝ {e | (e, q.1.2) ∈ S} q.1.1),
          (ContinuousLinearMap.pi fun j' : {j' // j ≤ j'} ↦ timeForm N j'.1)
            (fibreDeriv (blendPoint ρ) ((q.1.1, q.2.1), (q.1.2, q.2.2)) (v, 0)).1 = w := by
      refine eventually_all.2 fun j ↦ eventually_all.2 fun t ↦ ?_
      by_cases ht : p.1.2 j ∈ Icc ((IntervalGrid.band k₀ b.len i j).lo t p.2)
          ((IntervalGrid.band k₀ b.len i j).hi t p.2)
      · refine (hG.eventually_surjective hS
          (ContinuousLinearMap.pi fun j' : {j' // j ≤ j'} ↦ timeForm N j'.1) hp hx fun w ↦ ?_).mono
            fun q hq hqS _ ↦ hq hqS
        obtain ⟨t', ht₁, ht₂⟩ := IntervalGrid.refines_band hi hQ (ContinuousMap.id _) j t p.2
        obtain ⟨u, hu, huw⟩ := hM.submersive _ hp j t'
          (by simpa [inclPoint] using And.intro (ht₁.trans ht.1) (ht.2.trans ht₂))
          (fun j' ↦ if h : j ≤ j' then w ⟨j', h⟩ else 0)
        rw [verticalTangent_inclPoint hN] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        refine ⟨v, hv, funext fun j' ↦ ?_⟩
        have h := huw j'.1 j'.2
        rw [dif_pos j'.2] at h
        exact h
      · have h' : (blendPoint ρ ((p.1, c), (p.2, p.2))).1.2 j ∉
            Icc ((IntervalGrid.band k₀ b.len i j).lo t p.2)
              ((IntervalGrid.band k₀ b.len i j).hi t p.2) := by rw [hblend₀]; exact ht
        have hj := ((continuous_apply j).continuousAt.comp hblend).eventually
          (isClosed_Icc.isOpen_compl.eventually_mem h')
        refine hj.mono fun q hq _ hq' ↦ absurd ?_ hq
        show _ ∈ Icc _ _
        rw [(IntervalGrid.band_eq j t p.2 q.1.2).1, (IntervalGrid.band_eq j t p.2 q.1.2).2]
        exact hq'
    have hlab : ∀ᶠ q in 𝓝 (p, c, p.2), q.1 ∈ S →
        ((q.1.1, (1 : ℝ)), (q.1.2, q.2.2)) ∈ G.source →
        ∀ γ, inclPoint N q.1 ∈ Q.family.part γ →
          inclPoint N (ρ (q.1.1, q.2.2), q.2.2) ∈ Q.family.part γ := by
      obtain ⟨γ₀, hγ₀⟩ := mem_iUnion.1 (show inclPoint N p ∈ ⋃ γ, Q.family.part γ from hp)
      have hev := hS.eventually_mem_of_subset (hpart γ₀)
        (fun q hq ↦ Q.family.mem_total_of_mem_part hq) hγ₀
      have him : ContinuousAt (fun q : (((Fin N → ℝ) × (Fin n → ℝ)) ×
          TopologicalSimplex b.len) × ℝ × TopologicalSimplex b.len ↦
            ((blendPoint ρ ((q.1.1, (1 : ℝ)), (q.1.2, q.2.2))).1, q.2.2)) (p, c, p.2) :=
        (continuous_fst.continuousAt.comp
          (ContinuousAt.comp (g := blendPoint ρ) (f := fun q : (((Fin N → ℝ) × (Fin n → ℝ)) ×
            TopologicalSimplex b.len) × ℝ × TopologicalSimplex b.len ↦
              ((q.1.1, (1 : ℝ)), (q.1.2, q.2.2))) (hG.smooth.continuousOn.continuousAt
            (G.open_source.mem_nhds hx₁)) (hcx₁.continuousAt (x := (p, c, p.2))))).prodMk
          (continuous_snd.comp continuous_snd).continuousAt
      have him₀ : ((blendPoint ρ ((p.1, (1 : ℝ)), (p.2, p.2))).1, p.2) = p := by
        rw [hG.blendPoint_of_eq (x := ((p.1, (1 : ℝ)), (p.2, p.2))) hx₁ rfl]
      filter_upwards [continuous_fst.continuousAt.eventually hev,
        him.eventually (show ∀ᶠ x in 𝓝 ((blendPoint ρ ((p.1, (1 : ℝ)), (p.2, p.2))).1, p.2),
          x ∈ S → x ∈ inclPoint N ⁻¹' Q.family.part γ₀ by rw [him₀]; exact hev)]
        with q hq hq' hqS hq₁ γ hγ
      obtain rfl : γ = γ₀ := by
        by_contra hne
        exact disjoint_left.1 (Q.family.disjoint hne) hγ (hq hqS)
      obtain ⟨hval, hmem⟩ := hG.blendPoint_of_mem hq₁ hqS
      rw [hval] at hq'
      exact hq' hmem
    filter_upwards [hsrc, hsrc₁, hint, hsurj, hlab] with q h₁ h₂ h₃ h₄ h₅ hqS
    exact ⟨⟨h₁, h₂⟩, h₃, fun j t ↦ h₄ j t hqS, h₅ hqS h₂⟩
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_pos_forall_dist_lt (hcompact 2 one_le_two) (Pr := fun q ↦
    q.1 ∈ S → ∃ e, inclPoint N (e, q.2.2) ∈ Q.family.total ∧ e.2 ∈ innerTimes k₀ 1 ∧
      ((e, (1 : ℝ)), (q.2.2, q.1.2)) ∈ G.source ∧ ρ (e, q.1.2) = q.1.1) <| by
    rintro p ⟨hp, hpt⟩ c -
    have hp₁ : p.1.2 ∈ innerTimes k₀ 1 := interior_subset (innerTimes_two_subset_interior hpt)
    have hx := hdiag p.1 p.2 hp hp₁ 1 (right_mem_Icc.2 zero_le_one)
    have hτ : ∀ x ∈ G.source, timeForm N i (blendPoint ρ x).1 = timeForm N i x.1.1 :=
      fun x hx ↦ hG.tau_blendPoint hx
    set Θ := blendMap hG.apply_eq hτ ⟨Prod.fst, continuous_fst⟩ ⟨Prod.snd, continuous_snd⟩
      (ContinuousMap.const ℝ 1)
    obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_blendMap (hG := hG.apply_eq) (hτ := hτ)
      (α := (⟨Prod.fst, continuous_fst⟩ :
        C(TopologicalSimplex b.len × TopologicalSimplex b.len, TopologicalSimplex b.len)))
      (β := ⟨Prod.snd, continuous_snd⟩) (χ := ContinuousMap.const ℝ 1) contDiff_const
      hG.smooth hG.smooth_symm
    have hSa := hS.preimage (f := (Prod.fst :
      TopologicalSimplex b.len × TopologicalSimplex b.len → TopologicalSimplex b.len))
      continuous_fst
    have hSb := hS.preimage (f := (Prod.snd :
      TopologicalSimplex b.len × TopologicalSimplex b.len → TopologicalSimplex b.len))
      continuous_snd
    have hval : ∀ z ∈ Prod.map id Prod.fst ⁻¹' S ∩ Θ.source,
        Θ z = (ρ (z.1, z.2.2), z.2) ∧ (ρ (z.1, z.2.2), z.2.2) ∈ S := by
      intro z hz
      obtain ⟨h, h'⟩ := hG.blendPoint_of_mem (a := z.2.1) (b := z.2.2) hz.2 hz.1
      refine ⟨?_, h'⟩
      show ((G ((z.1, (1 : ℝ)), (z.2.1, z.2.2))).1.1, z.2) = _
      rw [hG.apply_eq, h]
    have himg : Θ '' (Prod.map id Prod.fst ⁻¹' S ∩ Θ.source) ⊆ Prod.map id Prod.snd ⁻¹' S := by
      rintro _ ⟨z, hz, rfl⟩
      rw [(hval z hz).1]
      exact (hval z hz).2
    have hz₀ : ((p.1, (p.2, p.2)) : _ × _) ∈ Prod.map id Prod.fst ⁻¹' S ∩ Θ.source := ⟨hp, hx⟩
    have hΘ₀ : Θ (p.1, (p.2, p.2)) = (p.1, (p.2, p.2)) := by
      rw [(hval _ hz₀).1]
      exact Prod.ext (hG.retraction.2.2.2 _ (hG.mem_domain _ hx).1 hp) rfl
    have hev := hSb.eventually_mem_of_subset
      (hSa.image_inter_source Θ (fun _ _ ↦ rfl) hs hs') himg ⟨_, hz₀, hΘ₀⟩
    have htime : ∀ᶠ x in 𝓝 ((p.1, (p.2, p.2)) : _ × _),
        (Θ.symm x).1.2 ∈ interior (innerTimes k₀ 1) := by
      have hmem : ((p.1, (p.2, p.2)) : _ × _) ∈ Θ.target := hΘ₀ ▸ Θ.map_source hz₀.2
      refine ((continuous_snd.comp continuous_fst).continuousAt.comp
        (Θ.continuousAt_symm hmem)).eventually (isOpen_interior.eventually_mem ?_)
      show (Θ.symm (p.1, (p.2, p.2))).1.2 ∈ _
      rw [← hΘ₀, Θ.left_inv hz₀.2]
      exact innerTimes_two_subset_interior hpt
    have hcq : Continuous fun q : (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len) × ℝ ×
        TopologicalSimplex b.len ↦ ((q.1.1, (q.2.2, q.1.2)) : _ × _) := by fun_prop
    filter_upwards [(hcq.continuousAt (x := (p, c, p.2))).eventually hev,
      (hcq.continuousAt (x := (p, c, p.2))).eventually htime]
      with q hq hqt hqS
    obtain ⟨z, hz, hzq⟩ := hq hqS
    rw [← hzq, Θ.left_inv hz.2] at hqt
    obtain ⟨e, a, b'⟩ := z
    rw [(hval _ hz).1] at hzq
    simp only [Prod.mk.injEq] at hzq
    obtain ⟨hρ, rfl, rfl⟩ := hzq
    exact ⟨e, hz.1, interior_subset hqt, hz.2, hρ⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  have h := fun e a b' (he : inclPoint N (e, a) ∈ Q.family.total) (ht : e.2 ∈ innerTimes k₀ 1)
    (hd : dist a b' < min δ₁ δ₂) c (hc : c ∈ Icc (0 : ℝ) 1) ↦
      h₁ (e, a) ⟨he, ht⟩ c hc b' (hd.trans_le (min_le_left _ _)) he
  exact
    { mem_source := fun e a b' he ht hd c hc ↦ (h e a b' he ht hd c hc).1.1
      mem_interior := fun e a b' he ht hd c hc ↦ (h e a b' he ht hd c hc).2.1
      surjective := fun e a b' he ht hd c hc j t hj w ↦ by
        obtain ⟨v, hv, hvw⟩ := (h e a b' he ht hd c hc).2.2.1 j t hj fun j' ↦ w j'.1
        exact ⟨v, hv, fun j' hj' ↦ congrFun hvw ⟨j', hj'⟩⟩
      mem_part := fun e a b' he ht hd γ hγ ↦
        (h e a b' he ht hd 1 (right_mem_Icc.2 zero_le_one)).2.2.2 γ hγ
      exists_preimage := fun y a b' hy ht hd ↦ h₂ (y, b') ⟨hy, ht⟩ 1
        (right_mem_Icc.2 zero_le_one) a
        (by rw [dist_comm]; exact hd.trans_le (min_le_right _ _)) hy }

end StructuredFamily

end Canon.Bordism
