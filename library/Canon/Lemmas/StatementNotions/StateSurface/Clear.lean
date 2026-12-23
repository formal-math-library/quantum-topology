/-
The discs of a state surface pushed below its bands.
-/
import Canon.Lemmas.SkeinStructure.StateSurface.LowerRegions
import Canon.Lemmas.StatementNotions.StateSurface.Seam

/-!
# Discs below the bands

A homeomorphism of space which keeps heights and fixes the bands, and everything above the
plane, pushes the discs of a state surface out of all the pockets over the lower halves of the
bands. Afterwards no disc has a point over the inside of a band at or above the band.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_clear`
-/

open Set Filter Topology Metric Diagram Diagram.PlaneDiagram SkeinStructure.StateSurface
open scoped ContDiff

noncomputable section

namespace StatementNotions.StateSurfaceGuts

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}

/-- A point of the zone of a pocket is below the plane, over a point of the square with positive
section. -/
theorem exists_of_mem_pocketZone {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ pocketZone φ) :
    p 2 < 0 ∧ ∃ q ∈ square, 0 < q.1 - q.2 ∧ vertProj p = φ q := by
  obtain ⟨w, ⟨hs, hz, hw⟩, rfl⟩ := hp
  refine ⟨(slicePoint_two w).trans_lt hz, _, mem_square_of_slice (Ioo_subset_Icc_self hs) hw.1.le
    hw.2.le, by simpa using hs.1, by rw [slicePoint, vertProj_lift]⟩

/-- A point over the inside of the band, below the plane and not below the band, is in the pocket
and in its zone. -/
theorem mem_pocket_of_le (h : IsFinBox φ a b) {s u z : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hz : z < 0) (hle : (1 - u) * a s + u * b (-s) ≤ z) :
    lift (φ ((1 - u) * s, -(u * s))) z ∈ slicePoint φ '' pocket a b ∧
      lift (φ ((1 - u) * s, -(u * s))) z ∈ pocketZone φ := by
  have ha := (h.signs s ⟨by linarith [hs.1], hs.2⟩).1
  have hb := (h.signs (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
  have he : slicePoint φ ((s, z), 2 * ((1 - u) * s)) = lift (φ ((1 - u) * s, -(u * s))) z := by
    rw [slicePoint]
    congr 2
    refine Prod.ext ?_ ?_ <;> simp only [] <;> ring
  have hu0 : 0 < u := hu.1.lt_of_ne' fun h0 => by rw [h0] at hle; linarith
  have h1 : 0 ≤ (1 - u) * s := mul_nonneg (by linarith [hu.2]) hs.1.le
  have h2 : 0 < u * s := mul_pos hu0 hs.1
  refine ⟨⟨_, ⟨hs, hz, ⟨by simp only []; linarith, by simp only []; linarith⟩, ?_⟩, he⟩,
    _, ⟨hs, hz, by simp only []; linarith [hs.2], by simp only []; linarith⟩, he⟩
  simp only []
  nlinarith [hs.1]

/-- The half turn of the box keeps the corner segments. -/
theorem neg_mem_cornerSegments {q : ℝ × ℝ} : -q ∈ cornerSegments ↔ q ∈ cornerSegments := by
  have h : ∀ q : ℝ × ℝ, q ∈ cornerSegments → -q ∈ cornerSegments := by
    rintro _ ⟨σ, u, hσ, hu, rfl⟩
    refine ⟨-σ, u, ?_, hu, Prod.ext ?_ ?_⟩
    · rcases hσ with rfl | rfl <;> simp
    all_goals simp
  exact ⟨fun hq => neg_neg q ▸ h _ hq, h q⟩

/-- The points of a corner segment have section `1` or `-1`. -/
theorem abs_sub_of_mem_cornerSegments {q : ℝ × ℝ} (hq : q ∈ cornerSegments) : |q.1 - q.2| = 1 := by
  obtain ⟨σ, u, hσ, hu, rfl⟩ := hq
  rcases hσ with rfl | rfl <;> simp

variable {ι : Type*} {m : ℕ}

/-- One pocket of one box is cleared. -/
theorem exists_clear_corner {Δ : Fin m → closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)}
    (h : IsFinBox φ a b) (hemb : ∀ j, IsEmbedding (Δ j))
    (hdis : Pairwise fun j k => Disjoint (range (Δ j)) (range (Δ k)))
    (hh : ∀ j z, Δ j z 2 ≤ 0 ∧ (Δ j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1))
    (hband : (⋃ j, range (Δ j)) ∩ band φ a b ⊆ {p | p 2 = 0})
    (hrim : ∀ q ∈ square, lift (φ q) 0 ∈ ⋃ j, range (Δ j) ↔ q ∈ cornerSegments) :
    ∃ k : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), (∀ p ∉ pocketZone φ, k p = p) ∧
      (∀ p, k p 2 = p 2) ∧ (∀ p ∈ band φ a b, k p = p) ∧
      Disjoint (k '' ⋃ j, range (Δ j)) (slicePoint φ '' pocket a b) := by
  refine exists_clear_pocket h
    (isCompact_iUnion fun j => isCompact_range (hemb j).continuous) (fun p hp => ?_)
    (fun q hq => (hrim q hq).1) hband fun w hw =>
      eventually_notMem_pocket h hemb hdis hh hband (fun q hq => (hrim q hq).1) (fun v hv => ?_) hw
  · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hp
    exact (hh j z).1
  · refine (hrim _ (mem_square_of_slice (s := 1) ⟨zero_le_one, le_rfl⟩ (by linarith [hv.1])
      (by linarith [hv.2]))).2
      ⟨1, 1 - v / 2, Or.inl rfl, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [] <;> ring

/-- **The discs of a state surface are pushed below its bands.** -/
theorem exists_clear [Finite ι] (S : LowerSystem ι m)
    (hrim : ∀ x, ∀ q ∈ square, lift (S.φ x q) 0 ∈ ⋃ j, range (S.Δ j) ↔ q ∈ cornerSegments) :
    ∃ k : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), (∀ p, k p 2 = p 2) ∧
      (∀ p, 0 ≤ p 2 → k p = p) ∧ (∀ x, ∀ p ∈ band (S.φ x) (S.a x) (S.b x), k p = p) ∧
      ∀ x, ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z,
        lift (S.φ x ((1 - u) * s, -(u * s))) z ∈ k '' ⋃ j, range (S.Δ j) →
        z < (1 - u) * S.a x s + u * S.b x (-s) := by
  set K := ⋃ j, range (S.Δ j) with hKdef
  have hK0 : ∀ p ∈ K, p 2 ≤ 0 := fun p hp => by
    obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hp
    exact (S.rim j z).1
  have hKB : ∀ x, K ∩ band (S.φ x) (S.a x) (S.b x) ⊆ {p | p 2 = 0} := fun x p hp => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp.1
    exact S.meet j x ⟨hj, hp.2⟩
  -- the boxes and their half turns
  let φ' : ι × Bool → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun i w => S.φ i.1 (if i.2 then -w else w)
  let a' : ι × Bool → ℝ → ℝ := fun i s => S.a i.1 (if i.2 then -s else s)
  let b' : ι × Bool → ℝ → ℝ := fun i s => S.b i.1 (if i.2 then -s else s)
  have hbox : ∀ i, IsFinBox (φ' i) (a' i) (b' i) := by
    rintro ⟨x, σ⟩
    cases σ
    · simpa [φ', a', b'] using S.box x
    · simpa [φ', a', b'] using (S.box x).neg
  have hbands : ∀ i, band (φ' i) (a' i) (b' i) = band (S.φ i.1) (S.a i.1) (S.b i.1) := by
    rintro ⟨x, σ⟩
    cases σ
    · simp [φ', a', b']
    · simpa [φ', a', b'] using band_neg (S.φ x) (S.a x) (S.b x)
  have hcol : ∀ i, ∀ p ∈ pocketZone (φ' i), p 2 < 0 ∧ ∃ q ∈ square, vertProj p = S.φ i.1 q ∧
      if i.2 then q.1 < q.2 else q.2 < q.1 := by
    rintro ⟨x, σ⟩ p hp
    obtain ⟨hp2, q, hq, hs, he⟩ := exists_of_mem_pocketZone hp
    cases σ
    · exact ⟨hp2, q, hq, by simpa [φ'] using he, by simpa using hs⟩
    · exact ⟨hp2, -q, neg_mem_square hq, by simpa [φ'] using he, by simpa using hs⟩
  have hsame : ∀ {x y : ι} {q r : ℝ × ℝ}, q ∈ square → r ∈ square → S.φ x q = S.φ y r →
      x = y ∧ q = r := fun {x y q r} hq hr he => by
    obtain rfl : x = y := by
      by_contra hne
      exact disjoint_left.1 (S.disjoint_box hne) (mem_image_of_mem _ hq) ⟨r, hr, he.symm⟩
    exact ⟨rfl, (S.box x).injOn hq hr he⟩
  have hdis : Pairwise fun i j => Disjoint (pocketZone (φ' i)) (pocketZone (φ' j)) := by
    rintro ⟨x, σ⟩ ⟨y, τ⟩ hne
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨-, q, hq, he, hs⟩ := hcol _ p hp
    obtain ⟨-, r, hr, he', hs'⟩ := hcol _ p hp'
    obtain ⟨rfl, rfl⟩ := hsame hq hr (he.symm.trans he')
    cases σ <;> cases τ <;> simp at hne hs hs' <;> linarith
  choose k hk0 hk2 hkB hkK using fun i => exists_clear_corner (hbox i) S.isEmbedding S.disjoint_disc
    S.rim (by rw [hbands i]; exact hKB i.1) (fun q hq => by
      obtain ⟨x, σ⟩ := i
      cases σ
      · exact hrim x q hq
      · exact (hrim x (-q) (neg_mem_square hq)).trans neg_mem_cornerSegments)
  obtain ⟨g, hg, hg0⟩ := exists_homeomorph_of_disjoint hdis k hk0
  have hgh : ∀ p, g p 2 = p 2 := fun p => by
    by_cases h : ∃ i, p ∈ pocketZone (φ' i)
    · obtain ⟨i, hi⟩ := h
      rw [hg i p hi, hk2]
    · rw [hg0 p (not_exists.1 h)]
  have hg1 : ∀ p, 0 ≤ p 2 → g p = p := fun p hp => hg0 p fun i hi => (hcol i p hi).1.not_ge hp
  refine ⟨g, hgh, hg1, fun x p hp => ?_, fun x s hs u hu z hz => ?_⟩
  · by_cases h : ∃ i, p ∈ pocketZone (φ' i)
    · obtain ⟨i, hi⟩ := h
      obtain ⟨-, q, hq, he, -⟩ := hcol i p hi
      have hp' := hp
      obtain ⟨s, hs, u, hu, rfl⟩ := hp
      rw [vertProj_lift] at he
      obtain ⟨rfl, -⟩ := hsame (model_mem_square hs hu) hq he
      rw [hg i _ hi, hkB i _ (by rwa [hbands i])]
    · exact hg0 p (not_exists.1 h)
  -- the discs are below the bands
  set P := lift (S.φ x ((1 - u) * s, -(u * s))) z with hPdef
  have hP2 : P 2 = z := by simp [P, lift]
  have hPq : vertProj P = S.φ x ((1 - u) * s, -(u * s)) := vertProj_lift _ _
  have hsq := model_mem_square (Ioo_subset_Icc_self hs) hu
  obtain ⟨P', hP', he⟩ := hz
  have hz0 : z ≤ 0 := by rw [← hP2, ← he, hgh]; exact hK0 P' hP'
  by_contra! hle
  have hz1 : z < 0 := by
    refine hz0.lt_of_ne fun h0 => ?_
    have hPK : P ∈ K := by
      rw [← he, hg1 P' (by rw [← hgh, he, hP2, h0])]
      exact hP'
    rw [hPdef, h0] at hPK
    have := abs_sub_of_mem_cornerSegments ((hrim x _ hsq).1 hPK)
    rw [show ((1 - u) * s, -(u * s)).1 - ((1 - u) * s, -(u * s)).2 = s by ring] at this
    exact (abs_lt.2 hs).ne this
  -- a point in a zone and in its pocket is not on a disc
  have key : ∀ i, P ∈ pocketZone (φ' i) → P ∉ slicePoint (φ' i) '' pocket (a' i) (b' i) := by
    intro i hi hi'
    have h1 : (k i).symm P ∈ pocketZone (φ' i) := by
      by_contra hn
      have := hk0 i _ hn
      rw [Homeomorph.apply_symm_apply] at this
      exact hn (this ▸ hi)
    have h2 : (k i).symm P = P' := g.injective (by rw [hg i _ h1, Homeomorph.apply_symm_apply, he])
    exact disjoint_left.1 (hkK i) ⟨P', hP', by rw [← h2, Homeomorph.apply_symm_apply]⟩ hi'
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have := mem_pocket_of_le (hbox (x, true)) (s := -s) ⟨by linarith, by linarith [hs.1]⟩ hu hz1
      (by simpa [a', b'] using hle)
    simp only [φ', if_true, Prod.neg_mk, mul_neg, neg_neg] at this
    exact key (x, true) this.2 this.1
  · have hPK : P ∈ K := by
      have : g P = P := hg0 P fun i hi => by
        obtain ⟨-, q, hq, he', hlt⟩ := hcol i P hi
        obtain ⟨-, rfl⟩ := hsame hsq hq (hPq.symm.trans he')
        split_ifs at hlt <;> simp at hlt
      rwa [← g.injective (he.trans this.symm)]
    obtain ⟨ha, hb⟩ := (S.box x).signs 0 hs
    rw [neg_zero] at hle
    have hpos : 0 < S.a x 0 - S.b x 0 := by linarith
    have hu0 : (S.a x 0 - z) / (S.a x 0 - S.b x 0) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by nlinarith [hu.1, hu.2])⟩
    have hPB : P ∈ band (S.φ x) (S.a x) (S.b x) := by
      refine ⟨0, ⟨by norm_num, by norm_num⟩, _, hu0, ?_⟩
      rw [hPdef]
      congr 1
      · simp
      · rw [neg_zero]
        field_simp
        ring
    exact hz1.ne (hP2.symm.trans (hKB x ⟨hPK, hPB⟩))
  · have := mem_pocket_of_le (S.box x) ⟨hs0, hs.2⟩ hu hz1 hle
    exact key (x, false) this.2 this.1

end StatementNotions.StateSurfaceGuts

end
