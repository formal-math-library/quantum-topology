import Canon.Other.Proofs.Lemmas.Knot.Alexander.Slicing

/-!
# Pieces of a sliced surface

A piece of a sliced surface is what a component becomes when the surface is cut along some of the
circles of the slicing. Cutting a piece along one more of its circles leaves two pieces, one on
each side of that circle, as every circle separates the surface.

## Main definitions

* `Canon.Alexander.Slicing.Inside`, `Canon.Alexander.Slicing.collar`
* `Canon.Alexander.Slicing.Piece`

## Main results

* `Canon.Alexander.Slicing.Piece.exists_split`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander.Slicing

variable {S : Set (ℂ × ℝ)} (D : Slicing S)

/-- The height of a circle. -/
def height (j : Fin D.numCircles) : ℝ := D.level (D.circleLevel j)

/-- The first circle is inside the second, in the same level. -/
def Inside (k j : Fin D.numCircles) : Prop :=
  D.circleLevel k = D.circleLevel j ∧ D.chart k '' sphere 0 1 ⊆ D.chart j '' ball 0 1

/-- The vertical collar over a circle, at the heights `height j + t` for `t` in a set. -/
def collar (j : Fin D.numCircles) (I : Set ℝ) : Set (ℂ × ℝ) :=
  {p | p.1 ∈ D.chart j '' sphere 0 1 ∧ p.2 - D.height j ∈ I}

/-- The circle in space. -/
def circle (j : Fin D.numCircles) : Set (ℂ × ℝ) := D.collar j {0}

/-- The half of the collar above the circle. -/
def upper (j : Fin D.numCircles) : Set (ℂ × ℝ) := D.collar j (Ioc 0 D.width)

/-- The half of the collar below the circle. -/
def lower (j : Fin D.numCircles) : Set (ℂ × ℝ) := D.collar j (Ico (-D.width) 0)

variable {D} {j k m : Fin D.numCircles}

/-- No circle is inside itself. -/
lemma Inside.irrefl (j : Fin D.numCircles) : ¬ D.Inside j j := fun h =>
  not_subset_disc_both h.2 h.2

/-- Being inside is transitive. -/
lemma Inside.trans (h : D.Inside k j) (h' : D.Inside j m) : D.Inside k m :=
  ⟨h.1.trans h'.1, h.2.trans ((image_mono ball_subset_closedBall).trans
    (closedDisc_subset_disc h'.2))⟩

/-- Circles of one level which are not nested bound disjoint closed discs. -/
lemma disjoint_disc (hl : D.circleLevel k = D.circleLevel j) (hne : k ≠ j)
    (h : ¬ D.Inside k j) (h' : ¬ D.Inside j k) :
    Disjoint (D.chart j '' closedBall 0 1) (D.chart k '' closedBall 0 1) :=
  disjoint_closedDisc (D.disjoint_circles j k hne.symm hl.symm) (fun hk => h ⟨hl, hk⟩)
    fun hj => h' ⟨hl.symm, hj⟩

/-- A circle of the same level which meets a closed disc is its circle or inside. -/
lemma inside_of_mem_disc (hl : D.circleLevel k = D.circleLevel j) (hne : k ≠ j) {x : ℂ}
    (hk : x ∈ D.chart k '' sphere 0 1) (hj : x ∈ D.chart j '' closedBall 0 1) : D.Inside k j := by
  by_contra h
  by_cases h' : D.Inside j k
  · obtain ⟨p, hp, rfl⟩ := hk
    obtain ⟨q, hq, e⟩ := closedDisc_subset_disc h'.2 hj
    rw [(D.chart k).injective e, mem_ball_zero_iff] at hq
    exact hq.ne (mem_sphere_zero_iff_norm.1 hp)
  · exact disjoint_left.1 (disjoint_disc hl hne h h') hj (image_mono sphere_subset_closedBall hk)

variable (D)

/-- Levels at the same band are equal. -/
lemma circleLevel_eq {i i' : ℕ} {z : ℝ} (h : |z - D.level i| ≤ D.width)
    (h' : |z - D.level i'| ≤ D.width) : i = i' := by
  have key : ∀ a b : ℕ, a < b → |z - D.level a| ≤ D.width → |z - D.level b| ≤ D.width → False := by
    intro a b hab ha hb
    have hle : D.level (a + 1) ≤ D.level b := by
      have hmono : Monotone D.level := monotone_nat_of_le_succ fun i => by
        linarith [D.gap i, D.width_pos]
      exact hmono hab
    linarith [abs_le.1 ha, abs_le.1 hb, D.gap a]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key i i' hlt h h'
  · exact key i' i hlt h' h

/-- The collars lie on the surface. -/
lemma collar_subset {I : Set ℝ} (hI : I ⊆ Icc (-D.width) D.width) (j : Fin D.numCircles) :
    D.collar j I ⊆ S := fun p hp =>
  (D.vertical _ (D.circleLevel_le j) p.1 p.2 (abs_le.2 (hI hp.2))).2
    ((D.mem_level_iff _ (D.circleLevel_le j) p.1).2 ⟨j, rfl, hp.1⟩)

/-- In the band around a level the surface consists of collars. -/
lemma exists_collar {i : ℕ} (hi : i ≤ D.numSlabs) {p : ℂ × ℝ} (hp : p ∈ S)
    (h : |p.2 - D.level i| ≤ D.width) :
    ∃ j, D.circleLevel j = i ∧ p ∈ D.collar j {p.2 - D.level i} := by
  obtain ⟨j, hj, hx⟩ :=
    (D.mem_level_iff i hi p.1).1 ((D.vertical i hi p.1 p.2 h).1 hp)
  exact ⟨j, hj, hx, by rw [height, hj]; rfl⟩

/-- Collars over different circles are disjoint within the bands. -/
lemma collar_disjoint {I J : Set ℝ} (hI : I ⊆ Icc (-D.width) D.width)
    (hJ : J ⊆ Icc (-D.width) D.width) (hjk : j ≠ k) : Disjoint (D.collar j I) (D.collar k J) :=
  disjoint_left.2 fun p hp hp' => by
    have hl := D.circleLevel_eq (abs_le.2 (hI hp.2)) (abs_le.2 (hJ hp'.2))
    exact disjoint_left.1 (D.disjoint_circles j k hjk hl) hp.1 hp'.1

/-- A collar over an interval is connected. -/
lemma isPreconnected_collar {I : Set ℝ} (hI : Convex ℝ I) (j : Fin D.numCircles) :
    IsPreconnected (D.collar j I) := by
  have e : D.collar j I = (D.chart j '' sphere 0 1) ×ˢ ((fun t => t + D.height j) '' I) := by
    ext p
    simp only [collar, mem_prod, mem_ofPred_eq]
    exact and_congr_right fun _ =>
      ⟨fun h => ⟨_, h, sub_add_cancel _ _⟩, fun ⟨t, ht, e⟩ => by rwa [← e, add_sub_cancel_right]⟩
  rw [e]
  exact ((isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1).image _
    (D.chart j).continuous.continuousOn).prod
      (hI.isPreconnected.image _ (continuous_id.add continuous_const).continuousOn)

/-- A circle is closed. -/
lemma isClosed_circle (j : Fin D.numCircles) : IsClosed (D.circle j) :=
  (((isCompact_sphere (0 : ℂ) 1).image (D.chart j).continuous).isClosed.preimage
    continuous_fst).inter (isClosed_singleton.preimage (continuous_snd.sub continuous_const))

/-- The collar over an open interval is cut out of the surface by an open set. -/
lemma exists_open_collar {I : Set ℝ} (hIo : IsOpen I) (hI : I ⊆ Icc (-D.width) D.width)
    (j : Fin D.numCircles) : ∃ U, IsOpen U ∧ S ∩ U = D.collar j I := by
  classical
  refine ⟨{p | p.1 ∉ ⋃ k ∈ {k | k ≠ j ∧ D.circleLevel k = D.circleLevel j},
    D.chart k '' sphere 0 1} ∩ (fun p => p.2 - D.height j) ⁻¹' I, ?_, ?_⟩
  · exact (((Set.toFinite _).isClosed_biUnion fun k _ => ((isCompact_sphere (0 : ℂ) 1).image
      (D.chart k).continuous).isClosed).isOpen_compl.preimage continuous_fst).inter
        (hIo.preimage (continuous_snd.sub continuous_const))
  · ext p
    refine ⟨fun ⟨hp, hn, ht⟩ => ?_, fun hp => ⟨D.collar_subset hI j hp, fun hmem => ?_, hp.2⟩⟩
    · obtain ⟨k, hk, hpk, -⟩ := D.exists_collar (D.circleLevel_le j) hp (abs_le.2 (hI ht))
      obtain rfl : k = j := by_contra fun hne => hn (mem_biUnion ⟨hne, hk⟩ hpk)
      exact ⟨hpk, ht⟩
    · obtain ⟨k, ⟨hne, hk⟩, hpk⟩ := mem_iUnion₂.1 hmem
      exact disjoint_left.1 (D.disjoint_circles k j hne hk) hpk hp.1

/-- The bounds of the halves of a collar. -/
lemma Ioc_subset_band : Ioc 0 D.width ⊆ Icc (-D.width) D.width := fun _ h =>
  ⟨by linarith [h.1, D.width_pos], h.2⟩

/-- The bounds of the halves of a collar. -/
lemma Ico_subset_band : Ico (-D.width) 0 ⊆ Icc (-D.width) D.width := fun _ h =>
  ⟨h.1, by linarith [h.2, D.width_pos]⟩

/-- A circle's two sides lie in separated parts of the surface without it. -/
lemma exists_sides (j : Fin D.numCircles) :
    ∃ A B : Set (ℂ × ℝ), IsOpen A ∧ IsOpen B ∧ S \ D.circle j ⊆ A ∪ B ∧
      Disjoint ((S \ D.circle j) ∩ A) B ∧ D.upper j ⊆ A ∧ D.lower j ⊆ B := by
  have hw := D.width_pos
  have hne : ¬ IsPreconnected (S \ D.circle j) := by
    have e : D.circle j = (fun z => (D.chart j z, D.height j)) '' sphere 0 1 := by
      ext ⟨x, z⟩
      simp only [circle, collar, mem_ofPred_eq, mem_singleton_iff, sub_eq_zero, mem_image,
        Prod.mk.injEq]
      exact ⟨fun ⟨⟨w, hw, e⟩, hz⟩ => ⟨w, hw, e, hz.symm⟩, fun ⟨w, hw, e, hz⟩ => ⟨⟨w, hw, e⟩, hz.symm⟩⟩
    have hsub : D.circle j ⊆ S := D.collar_subset (by simp [hw.le]) j
    rw [e] at hsub ⊢
    exact D.separated _ ((D.chart j).continuous.prodMk continuous_const).continuousOn
      (fun a _ b _ h => (D.chart j).injective (congrArg Prod.fst h)) hsub
  simp only [IsPreconnected, not_forall] at hne
  obtain ⟨U, V, hU, hV, hUV, hUne, hVne, hmeet⟩ := hne
  obtain ⟨N, hN, hNS⟩ := D.exists_open_collar (I := Ioo (-D.width) D.width) isOpen_Ioo
    Ioo_subset_Icc_self j
  have hhalf : ∀ I : Set ℝ, Convex ℝ I → I ⊆ Icc (-D.width) D.width → (0 : ℝ) ∉ I →
      D.collar j I ⊆ U ∨ D.collar j I ⊆ V := fun I hI hI' h0 => by
    refine isPreconnected_iff_subset_of_disjoint.1 (D.isPreconnected_collar hI j) U V hU hV
      (fun p hp => hUV ⟨D.collar_subset hI' j hp, fun hc => h0 (hc.2 ▸ hp.2)⟩) ?_
    refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, hpUV⟩ => hmeet ⟨p, ?_, hpUV⟩
    exact ⟨D.collar_subset hI' j hp, fun hc => h0 (hc.2 ▸ hp.2)⟩
  -- both halves cannot lie on one side
  have hboth : ∀ U V : Set (ℂ × ℝ), IsOpen U → IsOpen V → S \ D.circle j ⊆ U ∪ V →
      ((S \ D.circle j) ∩ V).Nonempty → (¬ ((S \ D.circle j) ∩ (U ∩ V)).Nonempty) →
      D.upper j ⊆ U → D.lower j ⊆ U → False := by
    intro U V hU hV hUV ⟨q, hq, hqV⟩ hmeet hu hl
    have hS := D.isConnected.isPreconnected (U ∪ N) (V \ D.circle j) (hU.union hN)
      (hV.sdiff (D.isClosed_circle j)) (fun p hp => ?_) ⟨_, D.collar_subset (I := {0})
        (by simp [hw.le]) j (show (D.chart j 1, D.height j) ∈ D.circle j from
          ⟨⟨1, by simp, rfl⟩, sub_self _⟩), Or.inr ?_⟩ ⟨q, hq.1, hqV, hq.2⟩
    · obtain ⟨p, hp, hp1, hp2, hp3⟩ := hS
      refine hmeet ⟨p, ⟨hp, hp3⟩, hp1.elim id fun hpN => ?_, hp2⟩
      obtain ⟨h1, h2⟩ := (hNS ▸ ⟨hp, hpN⟩ : p ∈ D.collar j (Ioo (-D.width) D.width))
      rcases lt_trichotomy (p.2 - D.height j) 0 with h | h | h
      · exact hl ⟨h1, h2.1.le, h⟩
      · exact absurd ⟨h1, h⟩ hp3
      · exact hu ⟨h1, h, h2.2.le⟩
    · by_cases hc : p ∈ D.circle j
      · have hpN : p ∈ S ∩ N := hNS.symm ▸ ⟨hc.1, by
          rw [show p.2 - D.height j = 0 from hc.2]; exact ⟨by linarith, hw⟩⟩
        exact Or.inl (Or.inr hpN.2)
      · exact (hUV ⟨hp, hc⟩).elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr ⟨h, hc⟩
    · exact (hNS.symm ▸ ⟨⟨1, by simp, rfl⟩, by
        show (D.height j : ℝ) - D.height j ∈ _
        rw [sub_self]; exact ⟨by linarith, hw⟩⟩ : (D.chart j 1, D.height j) ∈ S ∩ N).2
  have hdis : ∀ U V : Set (ℂ × ℝ), (¬ ((S \ D.circle j) ∩ (U ∩ V)).Nonempty) →
      Disjoint ((S \ D.circle j) ∩ U) V := fun U V h =>
    disjoint_left.2 fun p hp hpV => h ⟨p, hp.1, hp.2, hpV⟩
  have hmeet' : ¬ ((S \ D.circle j) ∩ (V ∩ U)).Nonempty := by rwa [inter_comm V U]
  have hUV' : S \ D.circle j ⊆ V ∪ U := by rwa [union_comm]
  rcases hhalf (Ioc 0 D.width) (convex_Ioc _ _) D.Ioc_subset_band (by simp) with hu | hu <;>
    rcases hhalf (Ico (-D.width) 0) (convex_Ico _ _) D.Ico_subset_band (by simp) with hl | hl
  · exact (hboth U V hU hV hUV hVne hmeet hu hl).elim
  · exact ⟨U, V, hU, hV, hUV, hdis U V hmeet, hu, hl⟩
  · exact ⟨V, U, hV, hU, hUV', hdis V U hmeet', hu, hl⟩
  · exact (hboth V U hV hU hUV' hUne hmeet' hu hl).elim

/-- A piece of the surface cut along some of the circles. -/
structure Piece (T : Set (ℂ × ℝ)) : Prop where
  isConnected : IsConnected T
  exists_open : ∃ U, IsOpen U ∧ S ∩ U = T
  circle_or : ∀ j, D.circle j ⊆ T ∨ Disjoint (D.circle j) T
  closure_subset : closure T ⊆ T ∪ ⋃ j, D.circle j
  not_inside : ∀ j k, ¬ D.circle j ⊆ T → (D.upper j ⊆ T ∨ D.lower j ⊆ T) → D.Inside k j →
    ¬ D.circle k ⊆ T

/-- The whole surface is a piece. -/
lemma piece_self : D.Piece S :=
  ⟨D.isConnected, ⟨univ, isOpen_univ, inter_univ S⟩,
    fun j => Or.inl (D.collar_subset (by simp [D.width_pos.le]) j),
    fun _ hp => Or.inl (D.isCompact.isClosed.closure_subset hp),
    fun j _ hj => absurd (D.collar_subset (by simp [D.width_pos.le]) j) hj⟩

variable {D} {T : Set (ℂ × ℝ)}

/-- A piece lies on the surface. -/
lemma Piece.subset (hT : D.Piece T) : T ⊆ S := by
  obtain ⟨U, -, rfl⟩ := hT.exists_open
  exact inter_subset_left

/-- A half of a collar lies in a piece or misses it. -/
lemma Piece.half_or (hT : D.Piece T) {I : Set ℝ} (hI : Convex ℝ I)
    (hI' : I ⊆ Icc (-D.width) D.width) (h0 : (0 : ℝ) ∉ I) (j : Fin D.numCircles) :
    D.collar j I ⊆ T ∨ Disjoint (D.collar j I) T := by
  obtain ⟨U, hU, hUT⟩ := hT.exists_open
  have hcov : D.collar j I ⊆ U ∪ (closure T)ᶜ := fun p hp => by
    by_cases hpT : p ∈ closure T
    · rcases hT.closure_subset hpT with h | h
      · exact Or.inl (hUT.symm.subset h).2
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        rcases eq_or_ne k j with rfl | hkj
        · exact absurd (hk.2 ▸ hp.2) h0
        · exact absurd hp (disjoint_left.1 (D.collar_disjoint (by simp [D.width_pos.le]) hI' hkj) hk)
    · exact Or.inr hpT
  have hempty : D.collar j I ∩ (U ∩ (closure T)ᶜ) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun p ⟨hp, hpU, hpn⟩ =>
      hpn (subset_closure (hUT.subset ⟨D.collar_subset hI' j hp, hpU⟩))
  rcases isPreconnected_iff_subset_of_disjoint.1 (D.isPreconnected_collar hI j) U (closure T)ᶜ hU
      isClosed_closure.isOpen_compl hcov hempty with h | h
  · exact Or.inl fun p hp => hUT.subset ⟨D.collar_subset hI' j hp, h hp⟩
  · exact Or.inr (disjoint_left.2 fun p hp hpT => h hp (subset_closure hpT))

/-- The upper half of a collar lies in a piece or misses it. -/
lemma Piece.upper_or (hT : D.Piece T) (j : Fin D.numCircles) :
    D.upper j ⊆ T ∨ Disjoint (D.upper j) T :=
  hT.half_or (convex_Ioc _ _) D.Ioc_subset_band (by simp) j

/-- The lower half of a collar lies in a piece or misses it. -/
lemma Piece.lower_or (hT : D.Piece T) (j : Fin D.numCircles) :
    D.lower j ⊆ T ∨ Disjoint (D.lower j) T :=
  hT.half_or (convex_Ico _ _) D.Ico_subset_band (by simp) j

/-- A piece contains the whole collar over each of its circles. -/
lemma Piece.collar_subset_of_circle (hT : D.Piece T) (h : D.circle j ⊆ T) :
    D.collar j (Icc (-D.width) D.width) ⊆ T := by
  obtain ⟨U, hU, hUT⟩ := hT.exists_open
  have hw := D.width_pos
  set c : ℂ × ℝ := (D.chart j 1, D.height j)
  have hc : c ∈ T := h ⟨⟨1, by simp, rfl⟩, sub_self _⟩
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (c.1, c.2 + t) ∈ U :=
    (continuous_const.prodMk (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by simpa using (hUT.symm.subset hc).2))
  have hpt : ∀ I : Set ℝ, I ⊆ Icc (-D.width) D.width → (∃ t ∈ I, (c.1, c.2 + t) ∈ U) →
      ¬ Disjoint (D.collar j I) T := fun I hI ⟨t, ht, htU⟩ hd => by
    have hm : (c.1, c.2 + t) ∈ D.collar j I := ⟨⟨1, by simp, rfl⟩, by
      show D.height j + t - D.height j ∈ I
      rwa [add_sub_cancel_left]⟩
    exact disjoint_left.1 hd hm (hUT.subset ⟨D.collar_subset hI j hm, htU⟩)
  have hu : D.upper j ⊆ T := (hT.upper_or j).resolve_right (hpt _ D.Ioc_subset_band
    (((hev.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT hw)).exists.imp
      fun t ht => ⟨ht.2, ht.1⟩))
  have hl : D.lower j ⊆ T := (hT.lower_or j).resolve_right (hpt _ D.Ico_subset_band
    (((hev.filter_mono nhdsWithin_le_nhds).and (Ico_mem_nhdsLT (neg_neg_of_pos hw))).exists.imp
      fun t ht => ⟨ht.2, ht.1⟩))
  intro p ⟨hp1, hp2⟩
  rcases lt_trichotomy (p.2 - D.height j) 0 with hn | hn | hn
  · exact hl ⟨hp1, hp2.1, hn⟩
  · exact h ⟨hp1, hn⟩
  · exact hu ⟨hp1, hn, hp2.2⟩

/-- A piece cut along one of its circles, with none inside it, gives two pieces, each with one
half of that circle's collar, and with fewer circles. -/
theorem Piece.exists_split (hT : D.Piece T) (hj : D.circle j ⊆ T)
    (hmin : ∀ k, D.Inside k j → ¬ D.circle k ⊆ T) :
    ∃ T₁ T₂ : Set (ℂ × ℝ), D.Piece T₁ ∧ D.Piece T₂ ∧ Disjoint T₁ T₂ ∧
      T₁ ∪ T₂ = T \ D.circle j ∧ D.upper j ⊆ T₁ ∧ D.lower j ⊆ T₂ := by
  obtain ⟨A, B, hA, hB, hcov, hAB, huA, hlB⟩ := D.exists_sides j
  have hall := hT.collar_subset_of_circle hj
  have hne : ∀ {I : Set ℝ}, I ⊆ Icc (-D.width) D.width → (0 : ℝ) ∉ I →
      D.collar j I ⊆ T \ D.circle j := fun hI h0 p hp =>
    ⟨hall ⟨hp.1, hI hp.2⟩, fun hc => h0 (hc.2 ▸ hp.2)⟩
  obtain ⟨N, hN, hNS⟩ := D.exists_open_collar (I := Ioo (-D.width) D.width) isOpen_Ioo
    Ioo_subset_Icc_self j
  have key : ∀ (A B : Set (ℂ × ℝ)) (I I' : Set ℝ), IsOpen A → IsOpen B → Convex ℝ I →
      S \ D.circle j ⊆ A ∪ B → Disjoint ((S \ D.circle j) ∩ A) B →
      D.collar j I ⊆ A → D.collar j I' ⊆ B → Ioo (-D.width) D.width \ {0} ⊆ I ∪ I' →
      (D.collar j I).Nonempty → D.collar j I ⊆ T \ D.circle j →
      D.Piece ((T \ D.circle j) ∩ A) := by
    intro A B I I' hA hB hIc hcov hAB hIA hIB hI hne hIT
    obtain ⟨U, hU, hUT⟩ := hT.exists_open
    have hpart : ∀ (K : Set (ℂ × ℝ)), IsPreconnected K → K ⊆ S \ D.circle j →
        K ⊆ A ∨ Disjoint K A := fun K hK hKS => by
      rcases isPreconnected_iff_subset_of_disjoint.1 hK A B hA hB (hKS.trans hcov)
          (eq_empty_iff_forall_notMem.2 fun p ⟨hp, hpA, hpB⟩ =>
            disjoint_left.1 hAB ⟨hKS hp, hpA⟩ hpB) with h | h
      · exact Or.inl h
      · exact Or.inr (disjoint_left.2 fun p hp hpA => disjoint_left.1 hAB ⟨hKS hp, hpA⟩ (h hp))
    refine ⟨⟨hne.mono fun p hp => ⟨hIT hp, hIA hp⟩, fun U₁ U₂ hU₁ hU₂ hcov' ⟨a, haT, haU⟩
      ⟨b, hbT, hbU⟩ => ?_⟩, ⟨(U ∩ A) \ D.circle j, (hU.inter hA).sdiff (D.isClosed_circle j), ?_⟩,
      fun k => ?_, fun p hp => ?_, fun k m hk hbord hins hm => ?_⟩
    · -- connectedness: the other side and the collar join either part
      by_contra hsep
      have hcol : ∀ W₁ W₂ : Set (ℂ × ℝ), IsOpen W₁ → IsOpen W₂ →
          (T \ D.circle j) ∩ A ⊆ W₁ ∪ W₂ → ¬((T \ D.circle j) ∩ A ∩ (W₁ ∩ W₂)).Nonempty →
          D.collar j I ⊆ W₁ → ((T \ D.circle j) ∩ A ∩ W₂).Nonempty → False := by
        intro W₁ W₂ hW₁ hW₂ hW hsep hIW ⟨b, hbT, hbW⟩
        obtain ⟨p, hpT, hp1, hp2⟩ := hT.isConnected.isPreconnected (W₁ ∩ A ∪ B ∪ N)
          ((W₂ ∩ A) \ D.circle j) (((hW₁.inter hA).union hB).union hN)
          ((hW₂.inter hA).sdiff (D.isClosed_circle j))
          (fun p hp => by
            by_cases hc : p ∈ D.circle j
            · have hpN : p ∈ S ∩ N := hNS.symm ▸ ⟨hc.1, by
                rw [show p.2 - D.height j = 0 from hc.2]
                exact ⟨by linarith [D.width_pos], D.width_pos⟩⟩
              exact Or.inl (Or.inr hpN.2)
            · rcases hcov ⟨hT.subset hp, hc⟩ with h | h
              · rcases hW ⟨⟨hp, hc⟩, h⟩ with h' | h'
                · exact Or.inl (Or.inl (Or.inl ⟨h', h⟩))
                · exact Or.inr ⟨⟨h', h⟩, hc⟩
              · exact Or.inl (Or.inl (Or.inr h)))
          (hne.imp fun q hq => ⟨(hIT hq).1, Or.inl (Or.inl ⟨hIW hq, hIA hq⟩)⟩)
          ⟨b, hbT.1.1, ⟨hbW, hbT.2⟩, hbT.1.2⟩
        obtain ⟨⟨hp2W, hpA⟩, hpc⟩ := hp2
        have hin : p ∉ W₁ := fun h => hsep ⟨p, ⟨⟨hpT, hpc⟩, hpA⟩, h, hp2W⟩
        rcases hp1 with (h | h) | h
        · exact hin h.1
        · exact disjoint_left.1 hAB ⟨⟨hT.subset hpT, hpc⟩, hpA⟩ h
        · obtain ⟨h1, h2⟩ := (hNS ▸ ⟨hT.subset hpT, h⟩ : p ∈ D.collar j (Ioo (-D.width) D.width))
          rcases hI ⟨h2, fun h0 => hpc ⟨h1, h0⟩⟩ with h3 | h3
          · exact hin (hIW ⟨h1, h3⟩)
          · exact disjoint_left.1 hAB ⟨⟨hT.subset hpT, hpc⟩, hpA⟩ (hIB ⟨h1, h3⟩)
      rcases isPreconnected_iff_subset_of_disjoint.1
          (D.isPreconnected_collar hIc j) U₁ U₂ hU₁ hU₂
          (fun p hp => hcov' ⟨hIT hp, hIA hp⟩)
          (eq_empty_iff_forall_notMem.2 fun p ⟨hp, hp'⟩ =>
            hsep ⟨p, ⟨hIT hp, hIA hp⟩, hp'⟩) with h | h
      · exact hcol U₁ U₂ hU₁ hU₂ hcov' hsep h ⟨b, hbT, hbU⟩
      · exact hcol U₂ U₁ hU₂ hU₁ (union_comm U₁ U₂ ▸ hcov') (inter_comm U₁ U₂ ▸ hsep) h
          ⟨a, haT, haU⟩
    · rw [← hUT]
      ext p
      simp only [mem_inter_iff, Set.mem_sdiff]
      tauto
    · rcases eq_or_ne k j with rfl | hkj
      · exact Or.inr (disjoint_left.2 fun p hp hp' => hp'.1.2 hp)
      · rcases hT.circle_or k with h | h
        · have hsub : D.circle k ⊆ S \ D.circle j := fun p hp => ⟨hT.subset (h hp),
            disjoint_left.1 (D.collar_disjoint (by simp [D.width_pos.le]) (by simp [D.width_pos.le])
              hkj) hp⟩
          exact (hpart _ (D.isPreconnected_collar (convex_singleton 0) k) hsub).imp
            (fun h' p hp => ⟨⟨h hp, (hsub hp).2⟩, h' hp⟩)
            fun h' => h'.mono_right inter_subset_right
        · exact Or.inr (h.mono_right fun p hp => hp.1.1)
    · rcases hT.closure_subset (closure_mono (fun q hq => hq.1.1) hp) with h | h
      · by_cases hc : p ∈ D.circle j
        · exact Or.inr (mem_iUnion.2 ⟨j, hc⟩)
        · refine Or.inl ⟨⟨h, hc⟩, (hcov ⟨hT.subset h, hc⟩).resolve_right fun hpB => ?_⟩
          obtain ⟨q, hqB, ⟨hqT, hqc⟩, hqA⟩ := mem_closure_iff.1 hp B hB hpB
          exact disjoint_left.1 hAB ⟨⟨hT.subset hqT, hqc⟩, hqA⟩ hqB
      · exact Or.inr h
    · rcases eq_or_ne k j with rfl | hkj
      · exact hmin m hins fun p hp => (hm hp).1.1
      refine hT.not_inside k m (fun hkT => hk fun p hp => ?_)
        (hbord.imp (fun h p hp => (h hp).1.1) fun h p hp => (h hp).1.1) hins
        fun p hp => (hm hp).1.1
      have hcol : D.collar k (Icc (-D.width) D.width) ⊆ T \ D.circle j := fun q hq =>
        ⟨hT.collar_subset_of_circle hkT hq,
          disjoint_left.1 (D.collar_disjoint Subset.rfl (by simp [D.width_pos.le]) hkj) hq⟩
      have hside : D.collar k (Icc (-D.width) D.width) ⊆ A := by
        refine (hpart _ (D.isPreconnected_collar (convex_Icc _ _) k)
          (hcol.trans (sdiff_subset_sdiff_left hT.subset))).resolve_right fun hd => ?_
        have hw := D.width_pos
        rcases hbord with h | h
        · have hq : (D.chart k 1, D.height k + D.width) ∈ D.upper k :=
            ⟨⟨1, by simp, rfl⟩, by simp [hw]⟩
          exact disjoint_left.1 hd ⟨hq.1, D.Ioc_subset_band hq.2⟩ (h hq).2
        · have hq : (D.chart k 1, D.height k - D.width) ∈ D.lower k :=
            ⟨⟨1, by simp, rfl⟩, by simp [hw]⟩
          exact disjoint_left.1 hd ⟨hq.1, D.Ico_subset_band hq.2⟩ (h hq).2
      have hband : p ∈ D.collar k (Icc (-D.width) D.width) :=
        ⟨hp.1, by rw [show p.2 - D.height k = 0 from hp.2]; simp [D.width_pos.le]⟩
      exact ⟨hcol hband, hside hband⟩
  have hw := D.width_pos
  have hnu : (D.upper j).Nonempty :=
    ⟨(D.chart j 1, D.height j + D.width), ⟨1, by simp, rfl⟩, by simp [hw]⟩
  have hnl : (D.lower j).Nonempty :=
    ⟨(D.chart j 1, D.height j - D.width), ⟨1, by simp, rfl⟩, by simp [hw]⟩
  have hu := hne D.Ioc_subset_band (by simp)
  have hl := hne D.Ico_subset_band (by simp)
  refine ⟨(T \ D.circle j) ∩ A, (T \ D.circle j) ∩ B,
    key A B (Ioc 0 D.width) (Ico (-D.width) 0) hA hB (convex_Ioc _ _) hcov hAB huA hlB ?_ hnu hu,
    key B A (Ico (-D.width) 0) (Ioc 0 D.width) hB hA (convex_Ico _ _) (union_comm A B ▸ hcov)
      (disjoint_left.2 fun p hp hpA => disjoint_left.1 hAB ⟨hp.1, hpA⟩ hp.2) hlB huA ?_ hnl hl,
    disjoint_left.2 fun p hp hp' =>
      disjoint_left.1 hAB ⟨⟨hT.subset hp.1.1, hp.1.2⟩, hp.2⟩ hp'.2,
    ?_, fun p hp => ⟨hu hp, huA hp⟩, fun p hp => ⟨hl hp, hlB hp⟩⟩
  · exact fun t ⟨⟨h1, h2⟩, h0⟩ => (lt_or_gt_of_ne (by simpa using h0)).symm.imp
      (fun h => ⟨h, h2.le⟩) fun h => ⟨h1.le, h⟩
  · exact fun t ⟨⟨h1, h2⟩, h0⟩ => (lt_or_gt_of_ne (by simpa using h0)).imp
      (fun h => ⟨h1.le, h⟩) fun h => ⟨h, h2.le⟩
  · rw [← inter_union_distrib_left, inter_eq_left]
    exact fun p hp => hcov ⟨hT.subset hp.1, hp.2⟩

end Canon.Alexander.Slicing

end
