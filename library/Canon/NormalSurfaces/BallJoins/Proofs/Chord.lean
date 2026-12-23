/-
Discs split along chords.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.ChordHull
import Canon.Lemmas.NormalSurfaces.BallCells.DiscJoins
import Canon.NormalSurfaces.BallJoins.Proofs.Union

/-!
# Discs split along chords

An arc of the rim of a disc is cut off by a chord: a new arc with the same ends and otherwise
inside the disc.

## Main results

* `NormalSurfaces.exists_chord_of_arc`: the split.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X]

/-- The part of a disc on one side of the chord between two points of its rim. -/
private theorem exists_half_disc {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X}
    (hφ : IsEmbedding φ) {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    IsBallPair (EuclideanSpace ℝ (Fin 2)) (φ '' {p | 0 ≤ ChordHull.side a b p.1})
      (φ '' {p | 0 ≤ ChordHull.side a b p.1 ∧ (‖p.1‖ = 1 ∨ ChordHull.side a b p.1 = 0)}) := by
  obtain ⟨u, hu, hu0⟩ := ChordHull.exists_side_pos ha hb hab
  obtain ⟨v, hv, hv0⟩ := ChordHull.exists_side_pos hb ha hab.symm
  rw [ChordHull.side_swap, neg_pos] at hv0
  set K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1 ∩ {x | 0 ≤ ChordHull.side a b x}
  have hpos : IsOpen {x : (EuclideanSpace ℝ (Fin 2)) | 0 < ChordHull.side a b x} :=
    isOpen_lt continuous_const (ChordHull.continuous_side a b)
  have hint : interior K = ball 0 1 ∩ {x | 0 < ChordHull.side a b x} := by
    rw [interior_inter, interior_closedBall _ one_ne_zero]
    refine congrArg _ (subset_antisymm (fun x hx => ?_)
      (interior_maximal (ofPred_subset_ofPred.2 fun x => le_of_lt) hpos))
    have hx' : x ∈ {y : (EuclideanSpace ℝ (Fin 2)) | 0 ≤ ChordHull.side a b y} := interior_subset hx
    refine (show 0 ≤ ChordHull.side a b x from hx').lt_of_ne fun h0 => ?_
    have hc : Continuous fun r : ℝ => AffineMap.lineMap x v r :=
      AffineMap.lineMap_continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hc.isOpen_preimage _ isOpen_interior) 0
      (by simpa using hx)
    have hmem : AffineMap.lineMap x v (ε / 2) ∈ {x | 0 ≤ ChordHull.side a b x} :=
      interior_subset (hball (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith))
    rw [mem_ofPred_eq, ChordHull.side_lineMap, ← h0] at hmem
    nlinarith
  obtain ⟨h, hh⟩ := Convex.exists_homeomorph_of_finrank_eq
      (rfl : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = _)
    ((convex_closedBall 0 1).inter (ChordHull.convex_nonneg a b))
    ((isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (ChordHull.continuous_side a b))) (by
      rw [hint, inter_comm]
      exact mem_closure_iff.1 ((closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).symm.subset
        (mem_closedBall_zero_iff.2 hu.le)) _ hpos hu0)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (isCompact_closedBall _ _)
      (by simp [interior_closedBall])
  let ψ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X := fun p =>
    φ ⟨(h.symm p).1, (h.symm p).2.1⟩
  have hψ : IsEmbedding ψ := hφ.comp ((IsEmbedding.inclusion inter_subset_left).comp
    h.symm.isEmbedding)
  have key : ∀ x (hx : x ∈ K), ‖(h ⟨x, hx⟩ : (EuclideanSpace ℝ (Fin 2)))‖ = 1 ↔
      ‖x‖ = 1 ∨ ChordHull.side a b x = 0 := by
    intro x hx
    rw [← mem_sphere_zero_iff_norm (a := (h ⟨x, hx⟩ : (EuclideanSpace ℝ (Fin 2)))),
      ← frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, ← hh ⟨x, hx⟩, frontier,
      mem_sdiff, IsClosed.closure_eq (isClosed_closedBall.inter
        (isClosed_le continuous_const (ChordHull.continuous_side a b))), hint]
    simp only [mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨-, hn⟩
      by_contra! hne
      exact hn ⟨(mem_closedBall_zero_iff.1 hx.1).lt_of_ne hne.1,
        (show 0 ≤ ChordHull.side a b x from hx.2).lt_of_ne hne.2.symm⟩
    · exact fun he => ⟨hx, fun ⟨h1, h2⟩ => he.elim h1.ne h2.ne'⟩
  refine isBallPair_of_isEmbedding hψ ?_ ?_
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨⟨(h.symm p).1, (h.symm p).2.1⟩, (h.symm p).2.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨h ⟨p.1, p.2, hp⟩, by simp [ψ]⟩
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨(h.symm p).1, (h.symm p).2.1⟩, ⟨(h.symm p).2.2, ?_⟩, rfl⟩
      refine (key (h.symm p).1 (h.symm p).2).1 ?_
      rw [Subtype.coe_eta, h.apply_symm_apply]
      exact hp
    · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
      exact ⟨h ⟨p.1, p.2, hp⟩, (key p.1 ⟨p.2, hp⟩).2 hp', by simp [ψ]⟩

/-- The inside of an arc is connected. -/
theorem isPreconnected_range_diff_ends {k : (closedBall (0 : ℝ) 1) → X} (hk : IsEmbedding k)
    {T : Set X}
    (hT : k '' {t | ‖(t : ℝ)‖ = 1} = T) : IsPreconnected (range k \ T) := by
  have hoI : IsPreconnected {t : (closedBall (0 : ℝ) 1) | ‖(t : ℝ)‖ < 1} := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert (convex_ball (0 : ℝ) 1).isPreconnected using 1
    ext v
    exact ⟨fun ⟨t, ht, e⟩ => e ▸ mem_ball_zero_iff.2 ht, fun hv =>
      ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩⟩
  convert hoI.image k hk.continuous.continuousOn using 1
  subst hT
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, hn⟩
    exact ⟨t, (mem_closedBall_zero_iff.1 t.2).lt_of_ne fun h => hn ⟨t, h, rfl⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mem_range_self t, fun ⟨t', ht', e⟩ =>
      (show ‖(t : ℝ)‖ < 1 from ht).ne (hk.injective e ▸ ht')⟩

variable [T2Space X]

omit [T2Space X] in
/-- The chord between two points of the rim of a disc is an arc with these ends. -/
private theorem isBallPair_chord {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X}
    (hφ : IsEmbedding φ) {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    IsBallPair ℝ (φ '' {p | ChordHull.side a b p.1 = 0})
      (φ '' {p | p.1 = a ∨ p.1 = b}) := by
  have hr : ∀ t : (closedBall (0 : ℝ) 1), ((t : ℝ) + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun t => by
    have := abs_le.1 (show |(t : ℝ)| ≤ 1 from mem_closedBall_zero_iff.1 t.2)
    constructor <;> linarith
  have hmem : ∀ t : (closedBall (0 : ℝ) 1), AffineMap.lineMap a b
      (((t : ℝ) + 1) / 2) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun t => (convex_closedBall 0 1).segment_subset (mem_closedBall_zero_iff.2 ha.le)
      (mem_closedBall_zero_iff.2 hb.le)
      (segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ (hr t))
  let c : (closedBall (0 : ℝ) 1) → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun t => ⟨AffineMap.lineMap a b (((t : ℝ) + 1) / 2), hmem t⟩
  have : CompactSpace (closedBall (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hc : IsEmbedding c := (Continuous.isClosedEmbedding
    ((AffineMap.lineMap_continuous.comp (by fun_prop)).subtype_mk _) fun t t' e => Subtype.ext (by
      have := AffineMap.lineMap_injective ℝ hab (congrArg Subtype.val e)
      linarith)).isEmbedding
  refine isBallPair_of_isEmbedding (hφ.comp hc) ?_ ?_
  · rw [range_comp]
    refine congrArg _ (Set.ext fun p => ⟨?_, fun hp => ?_⟩)
    · rintro ⟨t, rfl⟩
      show ChordHull.side a b (AffineMap.lineMap a b _) = 0
      simp [ChordHull.side_lineMap]
    · obtain ⟨r, hr, e⟩ := (segment_eq_image_lineMap ℝ a b).subset
        (ChordHull.mem_segment_of_side_eq_zero ha hb hab (mem_closedBall_zero_iff.1 p.2) hp)
      refine ⟨⟨2 * r - 1, mem_closedBall_zero_iff.2 (abs_le.2 ⟨by linarith [hr.1],
        by linarith [hr.2]⟩)⟩, Subtype.ext ?_⟩
      simpa [c] using e
  · rw [image_comp]
    refine congrArg _ (Set.ext fun p => ⟨?_, fun hp => ?_⟩)
    · rintro ⟨⟨t, ht⟩, hn, rfl⟩
      rcases abs_eq (zero_le_one' ℝ) |>.1 (show |t| = 1 from hn) with rfl | rfl
      exacts [.inr (by simp [c]), .inl (by simp [c])]
    · rcases hp with e | e
      · exact ⟨⟨-1, by simp⟩, by simp, Subtype.ext (by simp [c, e])⟩
      · exact ⟨⟨1, by simp⟩, by simp, Subtype.ext (by simp [c, e])⟩

omit [T2Space X] in
/-- A chord of a model disc separates two complementary arcs of its circle. -/
theorem exists_separating_chord {C e : Set X}
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X}
    (hφ : IsEmbedding φ) (hφC : φ '' {p | ‖p.1‖ = 1} = range φ ∩ C)
    {f g : closedBall (0 : ℝ) 1 → X} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hαC : range f ⊆ range φ ∩ C) (hfE : f '' {t | ‖(t : ℝ)‖ = 1} = range f ∩ e)
    (hgE : g '' {t | ‖(t : ℝ)‖ = 1} = range f ∩ e) (hun : range f ∪ range g = range φ ∩ C) :
    ∃ a b : EuclideanSpace ℝ (Fin 2), ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ a ≠ b ∧
      φ '' {p | p.1 = a ∨ p.1 = b} = range f ∩ e ∧
      (∀ p, ‖p.1‖ = 1 → (ChordHull.side a b p.1 = 0 ↔ φ p ∈ range f ∩ e)) ∧
      (∀ p, φ p ∈ range f → 0 ≤ ChordHull.side a b p.1 ∧
        (ChordHull.side a b p.1 = 0 → φ p ∈ range f ∩ e)) ∧
      ∀ p, φ p ∈ range g → ChordHull.side a b p.1 ≤ 0 := by
  have hends : range f ∩ e = {f ⟨-1, by simp⟩, f ⟨1, by simp⟩} := by
    rw [← hfE]
    ext x
    constructor
    · rintro ⟨⟨t, ht⟩, hn, rfl⟩
      rcases abs_eq (zero_le_one' ℝ) |>.1 (show |t| = 1 from hn) with rfl | rfl
      exacts [.inr rfl, .inl rfl]
    · rintro (rfl | rfl) <;> exact ⟨_, by simp, rfl⟩
  obtain ⟨p₁, hp₁, hp₁'⟩ := hφC.superset
    (hαC (mem_range_self (⟨-1, by simp⟩ : (closedBall (0 : ℝ) 1))))
  obtain ⟨p₂, hp₂, hp₂'⟩ := hφC.superset
    (hαC (mem_range_self (⟨1, by simp⟩ : (closedBall (0 : ℝ) 1))))
  have hab : p₁.1 ≠ p₂.1 := fun h => by
    have := congrArg Subtype.val
      (hf.injective (hp₁' ▸ hp₂' ▸ congrArg φ (Subtype.ext h)))
    norm_num at this
  have hfgC : range f ∪ range g ⊆ range φ ∩ C := hun.subset
  have harc : ∀ {k : (closedBall (0 : ℝ) 1) → X}, IsEmbedding k →
      k '' {t | ‖(t : ℝ)‖ = 1} = range f ∩ e →
      range k ⊆ range φ → IsPreconnected (Subtype.val '' (φ ⁻¹' (range k \ (range f ∩ e)))) := by
    intro k hk hke hsub
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    rw [← hφ.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (sdiff_subset.trans hsub)]
    exact isPreconnected_range_diff_ends hk hke
  obtain ⟨a, b, hab', hset, hpos, hneg⟩ := ChordHull.exists_side hp₁ hp₂ hab
    (harc hf hfE (hαC.trans inter_subset_left))
    (harc hg hgE (subset_union_right.trans (hfgC.trans inter_subset_left))) (by
    ext v
    constructor
    · rintro (⟨p, ⟨hp, hn⟩, rfl⟩ | ⟨p, ⟨hp, hn⟩, rfl⟩) <;>
      · obtain ⟨p', hp', h⟩ := hφC.superset (hfgC (by first | exact .inl hp | exact .inr hp))
        obtain rfl := hφ.injective h
        refine ⟨mem_sphere_zero_iff_norm.2 hp', fun hv => hn ?_⟩
        rw [hends]
        rcases hv with h | h
        · exact .inl (by rw [Subtype.ext h]; exact hp₁')
        · exact .inr (by rw [Subtype.ext h]; exact hp₂')
    · rintro ⟨hv, hne⟩
      have hv' := mem_sphere_zero_iff_norm.1 hv
      let p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨v, mem_closedBall_zero_iff.2 hv'.le⟩
      have hn : φ p ∉ range f ∩ e := by
        rw [hends]
        rintro (h | h)
        · exact hne (.inl (congrArg Subtype.val (hφ.injective (h.trans hp₁'.symm))))
        · exact hne (.inr (congrArg Subtype.val (hφ.injective (h.trans hp₂'.symm))))
      exact (hun.superset (hφC.subset ⟨p, hv', rfl⟩)).imp (fun h => ⟨p, ⟨h, hn⟩, rfl⟩)
        fun h => ⟨p, ⟨h, hn⟩, rfl⟩)
  have ha' : ‖a‖ = 1 ∧ ‖b‖ = 1 := by
    have h1 : a ∈ ({p₁.1, p₂.1} : Set (EuclideanSpace ℝ (Fin 2))) := hset ▸ .inl rfl
    have h2 : b ∈ ({p₁.1, p₂.1} : Set (EuclideanSpace ℝ (Fin 2))) := hset ▸ .inr rfl
    constructor
    · rcases h1 with rfl | rfl <;> assumption
    · rcases h2 with rfl | rfl <;> assumption
  have hends' : φ '' {p | p.1 = a ∨ p.1 = b} = range f ∩ e := by
    rw [hends]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have : p.1 ∈ ({p₁.1, p₂.1} : Set (EuclideanSpace ℝ (Fin 2))) := hset ▸ hp
      exact this.imp (fun h => (congrArg φ (Subtype.ext h)).trans hp₁') fun h =>
        (congrArg φ (Subtype.ext h)).trans hp₂'
    · rintro (rfl | rfl)
      · exact ⟨p₁, hset.symm.subset (.inl rfl), hp₁'⟩
      · exact ⟨p₂, hset.symm.subset (.inr rfl), hp₂'⟩
  have hzero : ∀ p, ‖p.1‖ = 1 → (ChordHull.side a b p.1 = 0 ↔ φ p ∈ range f ∩ e) := fun p hp => by
    rw [← hends', hφ.injective.mem_set_image]
    refine ⟨fun h => ChordHull.eq_or_eq_of_mem_segment ha'.1 ha'.2
      (ChordHull.mem_segment_of_side_eq_zero ha'.1 ha'.2 hab' hp.le h) hp, ?_⟩
    rintro (h | h) <;> simp [h]
  have hfside : ∀ p, φ p ∈ range f → 0 ≤ ChordHull.side a b p.1 ∧
      (ChordHull.side a b p.1 = 0 → φ p ∈ range f ∩ e) := fun p hp => by
    by_cases h : φ p ∈ range f ∩ e
    · obtain ⟨q, hq, hqp⟩ := hφC.superset (hfgC (.inl hp))
      obtain rfl := hφ.injective hqp
      exact ⟨((hzero _ hq).2 h).ge, fun _ => h⟩
    · have := hpos p.1 ⟨p, ⟨hp, h⟩, rfl⟩
      exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  have hgside : ∀ p, φ p ∈ range g → ChordHull.side a b p.1 ≤ 0 := fun p hp => by
    by_cases h : φ p ∈ range f ∩ e
    · obtain ⟨q, hq, hqp⟩ := hφC.superset (hfgC (.inr hp))
      obtain rfl := hφ.injective hqp
      exact ((hzero _ hq).2 h).le
    · exact (hneg p.1 ⟨p, ⟨hp, h⟩, rfl⟩).le
  exact ⟨a, b, ha'.1, ha'.2, hab', hends', hzero, hfside, hgside⟩

/-- **An arc of the rim of a disc is cut off by a chord.** -/
theorem exists_chord_of_arc {D C α e : Set X} (hD : IsBallPair (EuclideanSpace ℝ (Fin 2)) D C)
    (hα : IsBallPair ℝ α e) (hαC : α ⊆ D ∩ C) :
    ∃ χ D₁ D₂ : Set X, D₁ ∪ D₂ = D ∧ D₁ ∩ D₂ = χ ∧ IsBallPair ℝ χ (α ∩ e) ∧
      χ ∩ C = α ∩ e ∧ α ∩ e ⊆ χ ∧ D₁ ∩ C = α ∧ D₂ ∩ C = (D ∩ C) \ (α \ e) ∧
      IsBallPair (EuclideanSpace ℝ (Fin 2)) D₁ (α ∪ χ) ∧
      IsBallPair (EuclideanSpace ℝ (Fin 2)) D₂ ((D ∩ C) \ (α \ e) ∪ χ) := by
  obtain ⟨f, hf, rfl, hfE⟩ := exists_isEmbedding_of_isBallPair hα
  obtain ⟨g, hg, hge, hfg, hun⟩ := exists_complementary_arc
    (isBallPair_congr_model Complex.orthonormalBasisOneI.repr.symm hD) hf hαC
  obtain ⟨φ, hφ, rfl, hφC⟩ := exists_isEmbedding_of_isBallPair hD
  rw [hfE] at hfg
  have hgE : g '' {t | ‖(t : ℝ)‖ = 1} = range f ∩ e := (image_congr hge).trans hfE
  have hrest : (range φ ∩ C) \ (range f \ e) = range g := by
    rw [← hun]
    ext x
    constructor
    · rintro ⟨hx | hx, hn⟩
      exacts [image_subset_range _ _ (hgE.superset ⟨hx, by_contra fun h => hn ⟨hx, h⟩⟩), hx]
    · exact fun hx => ⟨.inr hx, fun h => h.2 (hfg ⟨h.1, hx⟩).2⟩
  obtain ⟨a, b, hna, hnb, hab', hends', hzero, hfside, hgside⟩ :=
    exists_separating_chord hφ hφC hf hg hαC hfE hgE hun
  have hfgC : range f ∪ range g ⊆ range φ ∩ C := hun.subset
  have hχC : φ '' {p | ChordHull.side a b p.1 = 0} ∩ C = range f ∩ e := by
    refine subset_antisymm ?_ fun x hx => ⟨?_, (hαC hx.1).2⟩
    · rintro _ ⟨⟨p, hp, rfl⟩, hpC⟩
      obtain ⟨q, hq, hqp⟩ := hφC.superset ⟨mem_range_self p, hpC⟩
      obtain rfl := hφ.injective hqp
      exact (hzero _ hq).1 hp
    · obtain ⟨q, hq, rfl⟩ := hφC.superset (hαC hx.1)
      exact ⟨q, (hzero q hq).2 hx, rfl⟩
  refine ⟨φ '' {p | ChordHull.side a b p.1 = 0}, φ '' {p | 0 ≤ ChordHull.side a b p.1},
    φ '' {p | ChordHull.side a b p.1 ≤ 0}, ?_, ?_, hends' ▸ isBallPair_chord hφ hna hnb hab',
    hχC, hχC.superset.trans inter_subset_left, ?_, ?_, ?_, ?_⟩
  · rw [← image_union, ← image_univ]
    exact congrArg _ (eq_univ_of_forall fun p => le_total 0 (ChordHull.side a b p.1))
  · rw [← image_inter hφ.injective]
    exact congrArg _ (Set.ext fun p => ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩)
  · refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨⟨p, hp, rfl⟩, hpC⟩
      rcases hun.superset ⟨mem_range_self p, hpC⟩ with h | h
      · exact h
      · obtain ⟨q, hq, hqp⟩ := hφC.superset (hfgC (.inr h))
        obtain rfl := hφ.injective hqp
        exact ((hzero _ hq).1 (le_antisymm (hgside _ h) hp)).1
    · obtain ⟨p, -, rfl⟩ := hφC.superset (hαC hx)
      exact ⟨⟨p, (hfside p hx).1, rfl⟩, (hαC hx).2⟩
  · rw [hrest]
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨⟨p, hp, rfl⟩, hpC⟩
      rcases hun.superset ⟨mem_range_self p, hpC⟩ with h | h
      · have h0 := le_antisymm hp (hfside p h).1
        exact image_subset_range _ _ (hgE.superset ((hfside p h).2 h0))
      · exact h
    · obtain ⟨p, -, rfl⟩ := hφC.superset (hfgC (.inr hx))
      exact ⟨⟨p, hgside p hx, rfl⟩, (hfgC (.inr hx)).2⟩
  · convert exists_half_disc hφ hna hnb hab' using 1
    ext x
    constructor
    · rintro (hx | ⟨p, hp, rfl⟩)
      · obtain ⟨p, hp, rfl⟩ := hφC.superset (hαC hx)
        exact ⟨p, ⟨(hfside p hx).1, .inl hp⟩, rfl⟩
      · exact ⟨p, ⟨(show ChordHull.side a b p.1 = 0 from hp).ge, .inr hp⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hp' | hp'⟩, rfl⟩
      · rcases hun.superset (hφC.subset ⟨p, hp', rfl⟩) with h | h
        · exact .inl h
        · exact .inr ⟨p, le_antisymm (hgside p h) hp, rfl⟩
      · exact .inr ⟨p, hp', rfl⟩
  · rw [hrest]
    have h := exists_half_disc hφ hnb hna hab'.symm
    simp only [ChordHull.side_swap a b, neg_nonneg, neg_eq_zero] at h
    convert h using 1
    ext x
    constructor
    · rintro (hx | ⟨p, hp, rfl⟩)
      · obtain ⟨p, hp, rfl⟩ := hφC.superset (hfgC (.inr hx))
        exact ⟨p, ⟨hgside p hx, .inl hp⟩, rfl⟩
      · exact ⟨p, ⟨(show ChordHull.side a b p.1 = 0 from hp).le, .inr hp⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hp' | hp'⟩, rfl⟩
      · rcases hun.superset (hφC.subset ⟨p, hp', rfl⟩) with h | h
        · exact .inr ⟨p, le_antisymm hp (hfside p h).1, rfl⟩
        · exact .inl h
      · exact .inr ⟨p, hp', rfl⟩

end NormalSurfaces
