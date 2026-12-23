import Canon.Other.Proofs.Lemmas.Manifold.PL.Face

/-!
# The flow across a level of a map affine on the faces

Let a function affine on the faces of a finite complex take no vertex into `(-η, η)`. A point
where it is less than `η` in absolute value lies on a segment from the mean of the positive
vertices of its face to that of the negative ones, along which the function is affine. Sliding
along these segments keeps every open face and identifies the band around the level zero with the
product of the level and an interval.
-/

open Set Topology Geometry

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E)
  (P : E → ℝ)

/-- The total weight of the positive vertices. -/
noncomputable def posWeight (x : E) : ℝ :=
  vertexMap K (fun v ↦ if 0 < P v then 1 else 0) x

/-- The weighted sum of the positive vertices. -/
noncomputable def posSum (x : E) : E :=
  vertexMap K (fun v ↦ if 0 < P v then v else 0) x

/-- The weighted sum of the values at the positive vertices. -/
noncomputable def posValue (x : E) : ℝ :=
  vertexMap K (fun v ↦ if 0 < P v then P v else 0) x

/-- The vector from the mean of the negative vertices to that of the positive ones, scaled so that
the map grows at rate one along it. -/
noncomputable def levelDirection (x : E) : E :=
  (posValue K P x / posWeight K P x -
      (vertexMap K P x - posValue K P x) / (1 - posWeight K P x))⁻¹ •
    ((posWeight K P x)⁻¹ • posSum K P x - (1 - posWeight K P x)⁻¹ • (x - posSum K P x))

/-- The point to which `x` slides at the level `t`. -/
noncomputable def levelFlow (x : E) (t : ℝ) : E :=
  x + (t - vertexMap K P x) • levelDirection K P x

variable {K P} {η t : ℝ} {x : E}

/-- A point slides onto itself at its own level. -/
theorem levelFlow_self : levelFlow K P x (vertexMap K P x) = x := by
  simp [levelFlow]

/-- Sliding keeps the open face, reaches the level and keeps the direction. -/
theorem levelFlow_spec (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) (hx : x ∈ K.space)
    (hxη : |vertexMap K P x| < η) (ht : |t| < η) :
    (∀ s ∈ K.faces, x ∈ openFace s → levelFlow K P x t ∈ openFace s) ∧
      vertexMap K P (levelFlow K P x t) = t ∧
      levelDirection K P (levelFlow K P x t) = levelDirection K P x ∧
      posWeight K P x ∈ Ioo (0 : ℝ) 1 ∧
      0 < posValue K P x / posWeight K P x -
        (vertexMap K P x - posValue K P x) / (1 - posWeight K P x) := by
  classical
  have hη : 0 < η := (abs_nonneg t).trans_lt ht
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx
  obtain ⟨w, hw, hw₁, hwx⟩ := hxs
  have hxmem : x ∈ openFace s := ⟨w, hw, hw₁, hwx⟩
  set sp := s.filter fun v ↦ 0 < P v with hsp
  set sn := s.filter fun v ↦ ¬ 0 < P v with hsn
  have hbary : ∀ {w' : E → ℝ}, (∀ v ∈ s, 0 < w' v) → ∑ v ∈ s, w' v = 1 →
      vertexMap K P (∑ v ∈ s, w' v • v) = ∑ v ∈ sp, w' v * P v + ∑ v ∈ sn, w' v * P v ∧
      posWeight K P (∑ v ∈ s, w' v • v) = ∑ v ∈ sp, w' v ∧
      posValue K P (∑ v ∈ s, w' v • v) = ∑ v ∈ sp, w' v * P v ∧
      posSum K P (∑ v ∈ s, w' v • v) = ∑ v ∈ sp, w' v • v := by
    intro w' hw' hw'₁
    have hmem : ∑ v ∈ s, w' v • v ∈ convexHull ℝ (s : Set E) :=
      openFace_subset_convexHull s ⟨w', hw', hw'₁, rfl⟩
    have hb : ∀ v ∈ s, bary K v (∑ y ∈ s, w' y • y) = w' v := fun v hv ↦ by
      rw [bary_eq_of_pos hs hw' hw'₁, if_pos hv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [posWeight, posValue, posSum, vertexMap_eq_sum hs hmem, hsp, hsn,
        Finset.sum_filter, smul_eq_mul]
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv ↦ by rw [hb v hv]; split_ifs <;> simp
    · exact Finset.sum_congr rfl fun v hv ↦ by rw [hb v hv]; split_ifs <;> simp
    · exact Finset.sum_congr rfl fun v hv ↦ by rw [hb v hv]; split_ifs <;> simp
    · exact Finset.sum_congr rfl fun v hv ↦ by rw [hb v hv]; split_ifs <;> simp
  obtain ⟨hk, hσ, hA, hq⟩ := hwx ▸ hbary hw hw₁
  set σ := ∑ v ∈ sp, w v
  set A := ∑ v ∈ sp, w v * P v
  set B := ∑ v ∈ sn, w v * P v
  set q := ∑ v ∈ sp, w v • v
  have hsplit : σ + ∑ v ∈ sn, w v = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hw₁]
  have hrest : x - q = ∑ v ∈ sn, w v • v := by
    rw [sub_eq_iff_eq_add', Finset.sum_filter_add_sum_filter_not, hwx]
  have hAσ : η * σ ≤ A := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    obtain ⟨hvs, hv⟩ := Finset.mem_filter.1 hv
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hw v hvs).le
    simpa [abs_of_pos hv] using hP s hs v hvs
  have hBσ : B ≤ -η * (1 - σ) := by
    rw [show 1 - σ = ∑ v ∈ sn, w v by linarith, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    obtain ⟨hvs, hv⟩ := Finset.mem_filter.1 hv
    rw [mul_comm (-η)]
    refine mul_le_mul_of_nonneg_left ?_ (hw v hvs).le
    have := hP s hs v hvs
    rw [abs_of_nonpos (not_lt.1 hv)] at this
    linarith
  rw [hk] at hxη
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hxη
  have hσ0 : 0 < σ := by
    rcases Finset.eq_empty_or_nonempty sp with h | h
    · have h1 : A = 0 := by simp [A, h]
      have h2 : σ = 0 := by simp [σ, h]
      rw [h2] at hBσ
      linarith
    · exact Finset.sum_pos (fun v hv ↦ hw v (Finset.mem_filter.1 hv).1) h
  have hσ1 : 0 < 1 - σ := by
    rcases Finset.eq_empty_or_nonempty sn with h | h
    · have h1 : B = 0 := by simp [B, h]
      have h2 : σ = 1 := by simpa [h] using hsplit
      rw [h2] at hAσ
      linarith
    · have := Finset.sum_pos (fun v hv ↦ hw v (Finset.mem_filter.1 hv).1) h
      linarith
  set α := A / σ with hαdef
  set β := B / (1 - σ) with hβdef
  have hα : η ≤ α := by rw [hαdef, le_div_iff₀ hσ0]; exact hAσ
  have hβ : β ≤ -η := by rw [hβdef, div_le_iff₀ hσ1]; exact hBσ
  obtain ⟨htlo, hthi⟩ := abs_lt.1 ht
  have hαβ : 0 < α - β := by linarith
  set l := (t - β) / (α - β) with hldef
  have hl0 : 0 < l := div_pos (by linarith) hαβ
  have hl1 : 0 < 1 - l := by
    rw [hldef, sub_pos, div_lt_one hαβ]
    linarith
  have hσl : A + B = σ * α + (1 - σ) * β := by
    rw [hαdef, hβdef]; field_simp
  have hlt : l * α + (1 - l) * β = t := by
    rw [hldef]; field_simp; ring
  let w' : E → ℝ := fun v ↦ if 0 < P v then l / σ * w v else (1 - l) / (1 - σ) * w v
  have hp : ∀ (f : E → ℝ), ∑ v ∈ sp, w' v * f v = l / σ * ∑ v ∈ sp, w v * f v := fun f ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv ↦ by
      simp only [w', if_pos (Finset.mem_filter.1 hv).2, mul_assoc]
  have hn : ∀ (f : E → ℝ), ∑ v ∈ sn, w' v * f v = (1 - l) / (1 - σ) * ∑ v ∈ sn, w v * f v :=
    fun f ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv ↦ by
      simp only [w', if_neg (Finset.mem_filter.1 hv).2, mul_assoc]
  have hpv : ∑ v ∈ sp, w' v • v = (l / σ) • q := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun v hv ↦ by
      simp only [w', if_pos (Finset.mem_filter.1 hv).2, mul_smul]
  have hnv : ∑ v ∈ sn, w' v • v = ((1 - l) / (1 - σ)) • (x - q) := by
    rw [hrest, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v hv ↦ by
      simp only [w', if_neg (Finset.mem_filter.1 hv).2, mul_smul]
  have hps : ∑ v ∈ sp, w' v = l := by
    have := hp fun _ ↦ 1
    simp only [mul_one] at this
    rw [this, div_mul_cancel₀ _ hσ0.ne']
  have hns : ∑ v ∈ sn, w' v = 1 - l := by
    have := hn fun _ ↦ 1
    simp only [mul_one] at this
    rw [this, show ∑ v ∈ sn, w v = 1 - σ by linarith, div_mul_cancel₀ _ hσ1.ne']
  have hw' : ∀ v ∈ s, 0 < w' v := fun v hv ↦ by
    simp only [w']
    split_ifs
    · exact mul_pos (div_pos hl0 hσ0) (hw v hv)
    · exact mul_pos (div_pos hl1 hσ1) (hw v hv)
  have hw'₁ : ∑ v ∈ s, w' v = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun v ↦ 0 < P v), ← hsp, ← hsn, hps, hns]
    ring
  have hdir : levelDirection K P x =
      (α - β)⁻¹ • (σ⁻¹ • q - (1 - σ)⁻¹ • (x - q)) := by
    simp only [levelDirection, hk, hσ, hA, hq, add_sub_cancel_left, α, β]
  have hflow : levelFlow K P x t = ∑ v ∈ s, w' v • v := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun v ↦ 0 < P v), ← hsp, ← hsn, hpv, hnv,
      levelFlow, hdir, hk, smul_smul]
    have key : (t - (A + B)) * (α - β)⁻¹ = l - σ := by
      rw [hldef, hσl]; field_simp; ring
    have h1 : l / σ = 1 + (l - σ) * σ⁻¹ := by field_simp; ring
    have h2 : (1 - l) / (1 - σ) = 1 - (l - σ) * (1 - σ)⁻¹ := by field_simp; ring
    rw [key, h1, h2, smul_sub, smul_smul, smul_smul, add_smul, sub_smul, one_smul, one_smul]
    abel
  obtain ⟨hk', hσ', hA', hq'⟩ := hbary hw' hw'₁
  rw [hp P, hn P] at hk'
  rw [hps] at hσ'
  rw [hp P] at hA'
  rw [hpv] at hq'
  rw [← hflow] at hk' hσ' hA' hq'
  have hk'' : vertexMap K P (levelFlow K P x t) = t := by
    rw [hk', show l / σ * A = l * α by ring, show (1 - l) / (1 - σ) * B = (1 - l) * β by ring, hlt]
  refine ⟨fun u hu hxu ↦ ?_, hk'', ?_, by rw [hσ]; exact ⟨hσ0, by linarith⟩, ?_⟩
  · rw [← face_eq_of_mem_openFace hs hu hxmem hxu, hflow]
    exact ⟨w', hw', hw'₁, rfl⟩
  · have hqn : levelFlow K P x t - (l / σ) • q = ((1 - l) / (1 - σ)) • (x - q) := by
      rw [sub_eq_iff_eq_add', hflow, ← hpv, ← hnv, Finset.sum_filter_add_sum_filter_not]
    rw [hdir, levelDirection, hk'', hσ', hA', hq', hqn, smul_smul, smul_smul,
      show l⁻¹ * (l / σ) = σ⁻¹ by field_simp,
      show (1 - l)⁻¹ * ((1 - l) / (1 - σ)) = (1 - σ)⁻¹ by field_simp,
      show l / σ * A / l = α by rw [hαdef]; field_simp,
      show (t - l / σ * A) / (1 - l) = β by
        rw [show l / σ * A = l * α by ring, ← hlt]; field_simp; ring]
  · simp only [hk, hσ, hA, add_sub_cancel_left]
    exact hαβ

variable (K P) in
/-- The points of the open band that slide into the part `S` of the level zero. -/
def levelBand (η : ℝ) (S : Set E) : Set E :=
  {x | x ∈ K.space ∧ |vertexMap K P x| < η ∧ levelFlow K P x 0 ∈ S}

section Band

variable (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|)
include hP

/-- Sliding stays in the space. -/
theorem levelFlow_mem (hx : x ∈ K.space) (hxη : |vertexMap K P x| < η) (ht : |t| < η) :
    levelFlow K P x t ∈ K.space := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx
  exact openFace_subset_space hs ((levelFlow_spec hP hx hxη ht).1 s hs hxs)

/-- A point slid twice is slid once. -/
theorem levelFlow_levelFlow (hx : x ∈ K.space) (hxη : |vertexMap K P x| < η) (ht : |t| < η)
    (t' : ℝ) : levelFlow K P (levelFlow K P x t) t' = levelFlow K P x t' := by
  obtain ⟨-, hk, hd, -⟩ := levelFlow_spec hP hx hxη ht
  rw [levelFlow, hd, hk, levelFlow, levelFlow, add_assoc, ← add_smul]
  ring_nf

/-- A point of the level zero slid up or down lies in the band of any part holding it. -/
theorem levelFlow_mem_levelBand {S : Set E} (hxS : x ∈ S) (hx : x ∈ K.space)
    (hx0 : vertexMap K P x = 0) (ht : |t| < η) : levelFlow K P x t ∈ levelBand K P η S := by
  have hη : |vertexMap K P x| < η := by rw [hx0, abs_zero]; exact (abs_nonneg t).trans_lt ht
  refine ⟨levelFlow_mem hP hx hη ht, by rwa [(levelFlow_spec hP hx hη ht).2.1], ?_⟩
  rw [levelFlow_levelFlow hP hx hη ht]
  rwa [← hx0, levelFlow_self]

variable [FiniteDimensional ℝ E] (hK : K.faces.Finite)
include hK

/-- Sliding is continuous on the open band. -/
theorem continuousOn_levelFlow :
    ContinuousOn (fun z : E × ℝ ↦ levelFlow K P z.1 z.2)
      ({x | x ∈ K.space ∧ |vertexMap K P x| < η} ×ˢ univ) := by
  set D := {x | x ∈ K.space ∧ |vertexMap K P x| < η}
  have hsub : D ⊆ K.space := fun x hx ↦ hx.1
  have hk : ContinuousOn (vertexMap K P) D := (isPiecewiseAffineOn_vertexMap hK P).1.mono hsub
  have hσ : ContinuousOn (posWeight K P) D := (isPiecewiseAffineOn_vertexMap hK _).1.mono hsub
  have hA : ContinuousOn (posValue K P) D := (isPiecewiseAffineOn_vertexMap hK _).1.mono hsub
  have hq : ContinuousOn (posSum K P) D := (isPiecewiseAffineOn_vertexMap hK _).1.mono hsub
  have hspec := fun x (hx : x ∈ D) ↦
    (levelFlow_spec hP hx.1 hx.2 (t := 0) (by simpa using (abs_nonneg _).trans_lt hx.2)).2.2.2
  have hσ' : ContinuousOn (fun x ↦ 1 - posWeight K P x) D := continuousOn_const.sub hσ
  have hd : ContinuousOn (levelDirection K P) D :=
    (((hA.div hσ fun x hx ↦ (hspec x hx).1.1.ne').sub ((hk.sub hA).div hσ' fun x hx ↦
      (sub_pos.2 (hspec x hx).1.2).ne')).inv₀ fun x hx ↦ (hspec x hx).2.ne').smul
      (((hσ.inv₀ fun x hx ↦ (hspec x hx).1.1.ne').smul hq).sub
        ((hσ'.inv₀ fun x hx ↦ (sub_pos.2 (hspec x hx).1.2).ne').smul (continuousOn_id.sub hq)))
  have hfst : MapsTo (Prod.fst : E × ℝ → E) (D ×ˢ univ) D := fun z hz ↦ hz.1
  exact continuousOn_fst.add
    ((continuousOn_snd.sub (hk.comp continuousOn_fst hfst)).smul (hd.comp continuousOn_fst hfst))

/-- The part of a closed band that slides into a compact part of the level is compact, and it is
the image of the product with an interval. -/
theorem isCompact_levelBand {S : Set E} (hS : IsCompact S)
    (hSK : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0) {r : ℝ} (hr : r < η) :
    IsCompact {x | x ∈ K.space ∧ |vertexMap K P x| ≤ r ∧ levelFlow K P x 0 ∈ S} ∧
      {x | x ∈ K.space ∧ |vertexMap K P x| ≤ r ∧ levelFlow K P x 0 ∈ S} =
        (fun z : E × ℝ ↦ levelFlow K P z.1 z.2) '' (S ×ˢ Icc (-r) r) := by
  have heq : {x | x ∈ K.space ∧ |vertexMap K P x| ≤ r ∧ levelFlow K P x 0 ∈ S} =
      (fun z : E × ℝ ↦ levelFlow K P z.1 z.2) '' (S ×ˢ Icc (-r) r) := by
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · have hη : |vertexMap K P x| < η := hx.2.1.trans_lt hr
      refine ⟨(levelFlow K P x 0, vertexMap K P x), ⟨hx.2.2, abs_le.1 hx.2.1⟩, ?_⟩
      show levelFlow K P (levelFlow K P x 0) _ = x
      rw [levelFlow_levelFlow hP hx.1 hη (by simpa using (abs_nonneg _).trans_lt hη),
        levelFlow_self]
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have ht' : |t| ≤ r := abs_le.2 ht
      obtain ⟨h₁, h₂, h₃⟩ := levelFlow_mem_levelBand hP hy (hSK y hy).1 (hSK y hy).2
        (ht'.trans_lt hr)
      refine ⟨h₁, ?_, h₃⟩
      rwa [(levelFlow_spec hP (hSK y hy).1
        (by rw [(hSK y hy).2, abs_zero]; exact (abs_nonneg t).trans_lt (ht'.trans_lt hr))
        (ht'.trans_lt hr)).2.1]
  refine ⟨heq ▸ (hS.prod isCompact_Icc).image_of_continuousOn ?_, heq⟩
  refine (continuousOn_levelFlow hP hK).mono ?_
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  refine ⟨⟨(hSK y hy).1, ?_⟩, trivial⟩
  rw [(hSK y hy).2, abs_zero]
  exact ((abs_nonneg t).trans (abs_le.2 ht)).trans_lt hr

end Band

end Canon
