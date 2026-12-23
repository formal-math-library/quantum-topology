import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLines

/-!
# The part of a band between two levels

The framed points between two levels, the levels stretched onto the whole slab. When they are
those of a slab band, turning the fields of the whole towards the line of sight and moving it
along the levels carry this band to homotopic bands with the same relation.

## Main definitions

* `Canon.levelStretch`, `Canon.slabPiece`, `Canon.IsSlabPiece`

## Main results

* `Canon.IsSlabPiece.eventually_sightBlend`, `Canon.IsSlabPiece.exists_moved`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l k : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
  {p q : ℝ} {S : Set (E × E)}

/-- The increasing affine map of the levels that takes `p` to `0` and `q` to `1`. -/
def levelStretch (p q z : ℝ) : ℝ := (q - p)⁻¹ * z + -p * (q - p)⁻¹

lemma levelStretch_eq (p q z : ℝ) : levelStretch p q z = (z - p) / (q - p) := by
  rw [levelStretch, div_eq_mul_inv]
  ring

lemma deriv_levelStretch (p q z : ℝ) : deriv (levelStretch p q) z = (q - p)⁻¹ := by
  unfold levelStretch
  simp

lemma levelStretch_mem_Icc (hpq : p < q) {z : ℝ} :
    levelStretch p q z ∈ Icc (0 : ℝ) 1 ↔ z ∈ Icc p q := by
  have hd := sub_pos.2 hpq
  rw [levelStretch_eq, mem_Icc, mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The framed points between the levels `p` and `q`, stretched onto the slab. -/
def slabPiece (p q : ℝ) (S : Set (E × E)) : Set (E × E) :=
  levelPoint (levelStretch p q) '' (S ∩ {x | x.1 2 ∈ Icc p q})

/-- A point between the levels, stretched. -/
lemma mem_slabPiece {x : E × E} (hx : x ∈ S) (hz : x.1 2 ∈ Icc p q) :
    levelPoint (levelStretch p q) x ∈ slabPiece p q S := ⟨x, ⟨hx, hz⟩, rfl⟩

/-- Maps that keep the levels and match after stretching act on the pieces alike. -/
lemma slabPiece_image {Φ Φ' : E × E → E × E} (hlev : ∀ x, (Φ x).1 2 = x.1 2)
    (hcomm : ∀ x : E × E, x.1 2 ∈ Icc p q →
      levelPoint (levelStretch p q) (Φ x) = Φ' (levelPoint (levelStretch p q) x)) :
    slabPiece p q (Φ '' S) = Φ' '' slabPiece p q S := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hz⟩, rfl⟩
    have hz' : x.1 2 ∈ Icc p q := hlev x ▸ hz
    exact ⟨_, mem_slabPiece hx hz', (hcomm x hz').symm⟩
  · rintro ⟨_, ⟨x, ⟨hx, hz⟩, rfl⟩, rfl⟩
    rw [← hcomm x hz]
    exact mem_slabPiece ⟨x, hx, rfl⟩ (show (Φ x).1 2 ∈ Icc p q by rw [hlev]; exact hz)

/-- A slab band whose framed points are those of `S` between the levels `p` and `q`, stretched. -/
structure IsSlabPiece (p q : ℝ) (S : Set (E × E)) (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m)
    (γ W : Fin a ⊕ Fin l → ℝ → E) : Prop where
  band : IsSlabBand e γ W
  framedPoints_eq : slabFramedPoints γ W = slabPiece p q S

namespace IsSlabPiece

/-- The field towards the line of sight near the two levels. -/
theorem eventually_sightBlend (hpq : p < q) (h : IsSlabPiece p q S e γ W) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ z, χ z ∈ Icc (0 : ℝ) 1) →
      (∀ z ∈ Icc p q, w ≤ |z - p| → w ≤ |z - q| → χ z = 0) →
      ∃ W', IsSlabPiece p q (Canon.sightBlend χ '' S) e γ W' ∧
        SlabHomotopic e (γ, W) (γ, W') := by
  have hd := sub_pos.2 hpq
  have hev := h.band.eventually_sightBlend (S := {0, 1}) fun c hc => h.band.isSightLevel (by
    simpa using hc)
  have hlim : Tendsto (fun w => w / (q - p)) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.div_const _).tendsto' _ _ (zero_div _)),
      eventually_mem_nhdsWithin.mono fun w hw => div_pos hw hd⟩
  filter_upwards [hlim.eventually hev] with w hw χ hχ hχI hχ0
  have hinv : ∀ z, p + (q - p) * levelStretch p q z = z := fun z => by
    rw [levelStretch_eq]; field_simp; ring
  obtain ⟨W', hW', hom, hpts⟩ := hw (fun z => χ (p + (q - p) * z))
    (hχ.comp (contDiff_const.add (contDiff_const.mul contDiff_id))) (fun z => hχI _)
    fun z hz hfar => by
      have h0 := hfar 0 (by simp)
      have h1 := hfar 1 (by simp)
      have key : ∀ r : ℝ, w / (q - p) ≤ |z - r| → w ≤ |(q - p) * (z - r)| := fun r hr => by
        rw [abs_mul, abs_of_pos hd]
        calc w = (q - p) * (w / (q - p)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hr hd.le
      refine hχ0 _ ⟨?_, ?_⟩ ?_ ?_
      · nlinarith [hz.1]
      · nlinarith [hz.2]
      · convert key 0 h0 using 2; ring
      · convert key 1 h1 using 2; ring
  refine ⟨W', ⟨hW', ?_⟩, hom⟩
  rw [hpts, h.framedPoints_eq]
  refine (slabPiece_image (Φ := Canon.sightBlend χ) (fun x => rfl) fun x _ => ?_).symm
  refine Prod.ext rfl ?_
  simp only [Canon.sightBlend, levelPoint, deriv_levelStretch]
  ext i
  fin_cases i <;> simp [hinv, sightVector]
  ring

/-- A move along the levels of the whole moves the piece. -/
theorem exists_moved (hpq : p < q) (h : IsSlabPiece p q S e γ W)
    (hsight : ∀ x ∈ S, (x.1 2 = p ∨ x.1 2 = q) → x.2 = sightVector) {M : ℝ → E → E}
    (hM : IsLevelMove M) :
    ∃ γ' W', IsSlabPiece p q (pushFramedPoint (M 1) '' S) e γ' W' ∧
      SlabHomotopic e (γ, W) (γ', W') := by
  have hd := sub_pos.2 hpq
  obtain ⟨hM', hcomm⟩ := hM.conj (inv_pos.2 hd).ne' (-p * (q - p)⁻¹)
  have hends : ∀ i (b : Fin 2), W (.inl i) ((b : ℕ) : ℝ) = sightVector := fun i b => by
    have hmem : (γ (.inl i) ((b : ℕ) : ℝ), W (.inl i) ((b : ℕ) : ℝ)) ∈ slabPiece p q S :=
      h.framedPoints_eq ▸ mem_slabFramedPoints.2
        ⟨.inl i, _, by fin_cases b <;> simp [slabTimes], rfl⟩
    obtain ⟨x, ⟨hx, -⟩, he⟩ := hmem
    have h2 : levelStretch p q (x.1 2) = tangleBoundaryPoint (e (i, b)) 2 := by
      rw [← h.band.end_height i b]
      have := congrArg (fun y : E × E => y.1 2) he
      simpa [levelPoint] using this
    have hz : x.1 2 = p ∨ x.1 2 = q := by
      rw [levelStretch_eq, tangleBoundaryPoint_two, div_eq_iff hd.ne'] at h2
      split_ifs at h2
      exacts [.inr (by linarith), .inl (by linarith)]
    rw [← show _ = W (.inl i) ((b : ℕ) : ℝ) from congrArg Prod.snd he]
    simp only [levelPoint, hsight x hx hz]
    ext r
    fin_cases r <;> simp [sightVector]
  obtain ⟨γ', W', hb, hom, -, hpts⟩ := h.band.exists_moved hends hM'
  refine ⟨γ', W', ⟨hb, ?_⟩, hom⟩
  rw [hpts, h.framedPoints_eq]
  refine (slabPiece_image (Φ := pushFramedPoint (M 1))
    (fun x => by simp [pushFramedPoint, hM.apply_two]) fun x _ => ?_).symm
  exact (hcomm 1 x).symm

end IsSlabPiece

/-- A change of the levels moves the standard lines along themselves. -/
lemma levelPoint_linePoint (φ : ℝ → ℝ) (j : ℕ) (z : ℝ) :
    levelPoint φ (linePoint j z) = linePoint j (φ z) := by
  refine Prod.ext ?_ ?_ <;> ext r <;> fin_cases r <;> simp [levelPoint, linePoint, sightVector]

/-- Lines at a level are lines at its stretched level, and the other way round. -/
lemma IsLineLevel.slabPiece (hpq : p < q) (hp : 0 ≤ p) (hq : q ≤ 1) {c η : ℝ}
    (h : IsLineLevel k S c η) :
    IsLineLevel k (Canon.slabPiece p q S) (levelStretch p q c) (η / (q - p)) := by
  have hd := sub_pos.2 hpq
  have habs : ∀ z, |levelStretch p q z - levelStretch p q c| ≤ η / (q - p) ↔ |z - c| ≤ η :=
    fun z => by
      rw [levelStretch_eq, levelStretch_eq, ← sub_div, abs_div, abs_of_pos hd,
        div_le_div_iff_of_pos_right hd, sub_sub_sub_cancel_right]
  refine ⟨?_, fun j z hz hz' => ?_⟩
  · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ hz
    obtain ⟨j, hj⟩ := h.eq_line x hx ((habs _).1 (by simpa [levelPoint] using hz))
    refine ⟨j, ?_⟩
    conv_lhs => rw [hj]
    rw [levelPoint_linePoint]
    simp [levelPoint]
  · have hu : levelStretch p q (p + (q - p) * z) = z := by
      rw [levelStretch_eq]; field_simp; ring
    have hmem : p + (q - p) * z ∈ Icc p q := ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
    rw [← hu, ← levelPoint_linePoint]
    refine mem_slabPiece (h.line_mem j _ ⟨hp.trans hmem.1, hmem.2.trans hq⟩ ?_)
      (by simpa using hmem)
    rw [← habs, hu]
    exact hz'

end Canon
