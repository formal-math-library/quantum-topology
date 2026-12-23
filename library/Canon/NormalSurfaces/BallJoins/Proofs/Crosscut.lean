/-
Circles made of two arcs in a sphere, and crosscuts of a disc.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.Chord
import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Crosscuts in a sphere

An arc in a sphere that joins two points of the rim of a disc from outside makes a circle with the
chord between them.  So a second such arc cannot join a point between them to a point beyond.

## Main results

* `NormalSurfaces.exists_circle_of_arcs`: two arcs with common ends make a circle.
* `NormalSurfaces.exists_sides_of_circle`: the two discs a circle bounds in a sphere.
* `NormalSurfaces.union_eq_of_discs`: two discs with a common rim fill a sphere.
* `NormalSurfaces.not_crossing`: two arcs outside a disc do not cross.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X]

/-- A ball without a part of its sphere is connected. -/
theorem isPreconnected_diff_of_subset_rim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A T Y : Set X} (h : IsBallPair E A T) (hY : Y ⊆ T) : IsPreconnected (A \ Y) := by
  obtain ⟨φ, hφ, rfl, hφT⟩ := exists_isEmbedding_of_isBallPair h
  have ho : IsPreconnected {p : closedBall (0 : E) 1 | ‖p.1‖ < 1} := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert (convex_ball (0 : E) 1).isPreconnected using 1
    ext v
    exact ⟨fun ⟨p, hp, e⟩ => e ▸ mem_ball_zero_iff.2 hp, fun hv =>
      ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩⟩
  refine (ho.image φ hφ.continuous.continuousOn).subset_closure ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨mem_range_self p, fun hy => ?_⟩
    obtain ⟨q, hq, e⟩ := hφT.superset ⟨mem_range_self p, hY hy⟩
    exact (show ‖p.1‖ < 1 from hp).ne (hφ.injective e ▸ hq)
  · rintro _ ⟨⟨p, rfl⟩, -⟩
    refine mem_closure_image hφ.continuous.continuousAt ?_
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
    refine closure_mono ?_ ((closure_ball (0 : E) one_ne_zero).symm.subset p.2)
    exact fun v hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩

/-- The ends of an arc, in the order of a parameter. -/
theorem exists_param_of_isBallPair {A T : Set X} (h : IsBallPair ℝ A T) :
    ∃ f : closedBall (0 : ℝ) 1 → X, IsEmbedding f ∧ range f = A ∧
      A ∩ T = {f ⟨-1, by simp⟩, f ⟨1, by simp⟩} := by
  obtain ⟨f, hf, hfA, hfT⟩ := exists_isEmbedding_of_isBallPair h
  refine ⟨f, hf, hfA, hfT.symm.trans ?_⟩
  ext x
  constructor
  · rintro ⟨⟨t, ht⟩, hn, rfl⟩
    rcases abs_eq (zero_le_one' ℝ) |>.1 (show |t| = 1 from hn) with rfl | rfl
    exacts [.inr rfl, .inl rfl]
  · rintro (rfl | rfl) <;> exact ⟨_, by simp, rfl⟩

variable [T2Space X]

omit [T2Space X] in
/-- An arc with given ends is parametrised from either one to the other. -/
private theorem exists_param_with_ends {f g₀ : closedBall (0 : ℝ) 1 → X} (hg₀ : IsEmbedding g₀)
    {t₀ t₁ : closedBall (0 : ℝ) 1} (ht₀ : t₀.1 = -1) (ht₁ : t₁.1 = 1) (hne : f t₀ ≠ f t₁)
    (hset : ({f t₀, f t₁} : Set X) = {g₀ t₀, g₀ t₁}) :
    ∃ g : closedBall (0 : ℝ) 1 → X, IsEmbedding g ∧
      range g = range g₀ ∧ g t₀ = f t₀ ∧ g t₁ = f t₁ := by
  rcases (hset.subset (mem_insert _ _) : f t₀ = g₀ t₀ ∨ f t₀ = g₀ t₁) with h | h
  · refine ⟨g₀, hg₀, rfl, h.symm, ?_⟩
    rcases (hset.subset (mem_insert_of_mem _ rfl) : f t₁ = g₀ t₀ ∨ f t₁ = g₀ t₁) with h' | h'
    exacts [absurd (h.trans h'.symm) hne, h'.symm]
  · let ν : closedBall (0 : ℝ) 1 → closedBall (0 : ℝ) 1 := fun t =>
      ⟨-t.1, mem_closedBall_zero_iff.2 ((norm_neg _).le.trans (mem_closedBall_zero_iff.1 t.2))⟩
    have hν : IsEmbedding ν := by
      have : CompactSpace (closedBall (0 : ℝ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      exact (Continuous.isClosedEmbedding (continuous_subtype_val.neg.subtype_mk _)
        fun a b e => Subtype.ext (neg_inj.1 (congrArg Subtype.val e :))).isEmbedding
    have hν₀ : ν t₀ = t₁ := Subtype.ext (by simp [ν, ht₀, ht₁])
    have hν₁ : ν t₁ = t₀ := Subtype.ext (by simp [ν, ht₀, ht₁])
    refine ⟨g₀ ∘ ν, hg₀.comp hν, ?_, (congrArg g₀ hν₀).trans h.symm, ?_⟩
    · exact (Function.Surjective.range_comp
        (fun t => ⟨ν t, Subtype.ext (neg_neg t.1)⟩) g₀)
    · rcases (hset.subset (mem_insert_of_mem _ rfl) : f t₁ = g₀ t₀ ∨ f t₁ = g₀ t₁) with h' | h'
      exacts [(congrArg g₀ hν₁).trans h'.symm, absurd (h.trans h'.symm) hne]

omit [T2Space X] in
/-- Two arcs that meet in their common ends make a circle. -/
theorem exists_circle_of_arcs {A B T U : Set X} (hA : IsBallPair ℝ A T) (hB : IsBallPair ℝ B U)
    (hint : A ∩ B = A ∩ T) (hends : B ∩ U = A ∩ T) :
    ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧ range γ = A ∪ B := by
  obtain ⟨f, hf, rfl, hfT⟩ := exists_param_of_isBallPair hA
  obtain ⟨g₀, hg₀, rfl, hgU⟩ := exists_param_of_isBallPair hB
  let t₀ : closedBall (0 : ℝ) 1 := ⟨-1, by simp⟩
  let t₁ : closedBall (0 : ℝ) 1 := ⟨1, by simp⟩
  have hne : f t₀ ≠ f t₁ := fun e => by
    have := congrArg Subtype.val (hf.injective e)
    norm_num [t₀, t₁] at this
  obtain ⟨g, hg, hgr, hgm, hgp⟩ := exists_param_with_ends hg₀ (t₀ := t₀) (t₁ := t₁) rfl rfl hne
    (hfT.symm.trans (hends.symm.trans hgU))
  -- the upper half circle runs along the first arc, the lower along the second
  let pt : Circle → closedBall (0 : ℝ) 1 := fun z => ⟨(z : ℂ).re, mem_closedBall_zero_iff.2
    ((Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le)⟩
  have hpt : Continuous pt := (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _
  let γ : Circle → X := fun z => if 0 ≤ (z : ℂ).im then f (pt z) else g (pt z)
  have hend : ∀ z : Circle, (z : ℂ).im = 0 → pt z = t₀ ∨ pt z = t₁ := fun z hz => by
    have h1 : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    rw [hz, mul_zero, add_zero, mul_self_eq_one_iff] at h1
    exact h1.symm.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  have hagree : ∀ z : Circle, (z : ℂ).im = 0 → f (pt z) = g (pt z) := fun z hz => by
    rcases hend z hz with e | e <;> simp [e, hgm, hgp]
  have hmeet : ∀ s t, f s = g t → (s = t₀ ∧ t = t₀) ∨ s = t₁ ∧ t = t₁ := fun s t e => by
    have hmem : f s ∈ ({f t₀, f t₁} : Set X) :=
      hfT.subset (hint.subset ⟨mem_range_self s, hgr ▸ e ▸ mem_range_self t⟩)
    rcases (hmem : f s = f t₀ ∨ f s = f t₁) with h | h
    · exact .inl ⟨hf.injective h, hg.injective (e.symm.trans (h.trans hgm.symm))⟩
    · exact .inr ⟨hf.injective h, hg.injective (e.symm.trans (h.trans hgp.symm))⟩
  have hcirc : ∀ {z w : Circle}, pt z = pt w → (0 ≤ (z : ℂ).im ↔ 0 ≤ (w : ℂ).im) → z = w := by
    intro z w e hs
    have hre : (z : ℂ).re = (w : ℂ).re := congrArg Subtype.val e
    refine Circle.ext (Complex.ext hre ?_)
    have h1 := Circle.normSq_coe z
    have h2 := Circle.normSq_coe w
    rw [Complex.normSq_apply] at h1 h2
    rw [hre] at h1
    by_cases hz : 0 ≤ (z : ℂ).im
    · nlinarith [hs.1 hz]
    · have hw := lt_of_not_ge fun h => hz (hs.2 h)
      push Not at hz
      nlinarith
  have hzero : ∀ {w : Circle}, pt w = t₀ ∨ pt w = t₁ → (w : ℂ).im = 0 := fun {w} hw => by
    have hre : (w : ℂ).re * (w : ℂ).re = 1 := by
      rcases hw with e | e <;> rw [show (w : ℂ).re = _ from congrArg Subtype.val e] <;>
        norm_num [t₀, t₁]
    have h1 := Circle.normSq_coe w
    rw [Complex.normSq_apply, hre, add_eq_left, mul_self_eq_zero] at h1
    exact h1
  refine ⟨γ, ?_, fun z w e => ?_, subset_antisymm ?_ (union_subset ?_ ?_)⟩
  · refine continuous_if (fun z hz => hagree z ?_) ((hf.continuous.comp hpt).continuousOn)
      ((hg.continuous.comp hpt).continuousOn)
    exact (frontier_le_subset_eq (f := fun _ : Circle => (0 : ℝ)) continuous_const
      (Complex.continuous_im.comp continuous_subtype_val) hz).symm
  · by_cases hz : 0 ≤ (z : ℂ).im <;> by_cases hw : 0 ≤ (w : ℂ).im <;>
      simp only [γ, hz, hw, if_true, if_false] at e
    · exact hcirc (hf.injective e) (iff_of_true hz hw)
    · rcases hmeet _ _ e with ⟨-, h2⟩ | ⟨-, h2⟩
      exacts [absurd (hzero (.inl h2)).ge hw, absurd (hzero (.inr h2)).ge hw]
    · rcases hmeet _ _ e.symm with ⟨-, h2⟩ | ⟨-, h2⟩
      exacts [absurd (hzero (.inl h2)).ge hz, absurd (hzero (.inr h2)).ge hz]
    · exact hcirc (hg.injective e) (iff_of_false hz hw)
  · rintro _ ⟨z, rfl⟩
    by_cases hz : 0 ≤ (z : ℂ).im <;> simp only [γ, hz, if_true, if_false]
    exacts [.inl (mem_range_self _), .inr (hgr ▸ mem_range_self _)]
  all_goals
    rintro x hx
  · obtain ⟨t, rfl⟩ := hx
    have ht : t.1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t.1).2 (mem_closedBall_zero_iff.1 t.2)
    refine ⟨⟨⟨t.1, Real.sqrt (1 - t.1 ^ 2)⟩, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [Complex.norm_def, Complex.normSq_apply, Real.mul_self_sqrt (sub_nonneg.2 ht)]
      ring_nf
      exact Real.sqrt_one
    · simp [γ, pt, Real.sqrt_nonneg]
  · rw [← hgr] at hx
    obtain ⟨t, rfl⟩ := hx
    have ht : t.1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t.1).2 (mem_closedBall_zero_iff.1 t.2)
    let z : Circle := ⟨⟨t.1, -Real.sqrt (1 - t.1 ^ 2)⟩, mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_def, Complex.normSq_apply, neg_mul_neg,
        Real.mul_self_sqrt (sub_nonneg.2 ht)]
      ring_nf
      exact Real.sqrt_one)⟩
    refine ⟨z, ?_⟩
    have hz : pt z = t := rfl
    by_cases h : 0 ≤ (z : ℂ).im
    · have h0 : (z : ℂ).im = 0 := le_antisymm (neg_nonpos.2 (Real.sqrt_nonneg _)) h
      simp only [γ, h, if_true]
      exact (hagree z h0).trans (congrArg g hz)
    · simp only [γ, h, if_false]
      exact congrArg g hz

omit [T2Space X] in
/-- The rim of a disc is a circle. -/
theorem exists_circle_of_disc {K C : Set X}
    (hK : IsBallPair (EuclideanSpace ℝ (Fin 2)) K C) :
    ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧ range γ = K ∩ C := by
  obtain ⟨f, hf, -, hfC⟩ := exists_isEmbedding_of_isBallPair hK
  let l := Complex.orthonormalBasisOneI.repr
  refine ⟨fun z => f ⟨l z, mem_closedBall_zero_iff.2
    ((l.norm_map _).trans (Circle.norm_coe z)).le⟩, ?_, ?_, ?_⟩
  · exact hf.continuous.comp ((l.continuous.comp continuous_subtype_val).subtype_mk _)
  · exact fun z w hzw => Subtype.ext (l.injective (congrArg Subtype.val (hf.injective hzw)))
  · rw [← hfC]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨l z, mem_closedBall_zero_iff.2 ((l.norm_map _).trans (Circle.norm_coe z)).le⟩,
        (l.norm_map _).trans (Circle.norm_coe z), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨l.symm p.1, mem_sphere_zero_iff_norm.2 ((l.symm.norm_map _).trans hp)⟩,
        congrArg f (Subtype.ext (l.apply_symm_apply p.1))⟩

/-- **A circle bounds two discs in a sphere.** -/
theorem exists_sides_of_circle {Z : Set X}
    (e : Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {γ : Circle → X} (hγ : Continuous γ)
    (hi : Function.Injective γ) (hZ : range γ ⊆ Z) :
    ∃ D D' : Set X, IsBallPair (EuclideanSpace ℝ (Fin 2)) D (range γ) ∧
      IsBallPair (EuclideanSpace ℝ (Fin 2)) D' (range γ) ∧ range γ ⊆ D ∧ range γ ⊆ D' ∧
      D ∪ D' = Z ∧ D ∩ D' ⊆ range γ := by
  obtain ⟨f, g, hf, hg, hfC, hgC, hfg, hun⟩ :=
    Canon.exists_discs_of_homeomorph_sphere e hγ hi hZ
  exact ⟨_, _, isBallPair_of_isEmbedding hf rfl hfC, isBallPair_of_isEmbedding hg rfl hgC,
    hfC.symm.subset.trans (image_subset_range _ _), hgC.symm.subset.trans (image_subset_range _ _),
    hun, hfg⟩

omit [T2Space X] in
/-- A connected set off a circle lies in one of its two sides and misses the other. -/
theorem subset_or_subset_of_sides {P D D' J : Set X} (hP : IsPreconnected P) (hD : IsClosed D)
    (hD' : IsClosed D') (hcov : P ⊆ D ∪ D') (hint : D ∩ D' ⊆ J) (hd : Disjoint P J) :
    P ⊆ D ∧ Disjoint P D' ∨ P ⊆ D' ∧ Disjoint P D := by
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hP D D' hD hD' hcov
    (eq_empty_of_forall_notMem fun x hx => disjoint_left.1 hd hx.1 (hint hx.2))).imp
    (fun h => ⟨h, ?_⟩) fun h => ⟨h, ?_⟩
  · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 hd hx (hint ⟨h hx, hx'⟩)
  · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 hd hx (hint ⟨hx', h hx⟩)

/-- **Two discs with a common rim fill a sphere.** -/
theorem union_eq_of_discs {Z : Set X} (e : Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {A B C C' : Set X} (hA : IsBallPair (EuclideanSpace ℝ (Fin 2)) A C)
    (hB : IsBallPair (EuclideanSpace ℝ (Fin 2)) B C') (hrim : A ∩ C = B ∩ C') (hint : A ∩ B ⊆ C)
    (hAZ : A ⊆ Z) (hBZ : B ⊆ Z) : A ∪ B = Z := by
  obtain ⟨f, hf, rfl, hfC⟩ := exists_isEmbedding_of_isBallPair hA
  obtain ⟨g, hg, rfl, hgC⟩ := exists_isEmbedding_of_isBallPair hB
  obtain ⟨s⟩ := Canon.nonempty_homeomorph_sphere_of_discs hf hg (hfC.trans (hrim.trans hgC.symm))
    fun x hx => hfC.superset ⟨hx.1, hint hx⟩
  refine subset_antisymm (union_subset hAZ hBZ) fun y hy => ?_
  obtain ⟨x, hx⟩ := Canon.surjective_of_injective_sphere2
    (j := e ∘ inclusion (union_subset hAZ hBZ) ∘ s.symm)
    (e.continuous.comp ((continuous_inclusion _).comp s.symm.continuous))
    (e.injective.comp ((inclusion_injective _).comp s.symm.injective)) (e ⟨y, hy⟩)
  have hxy : (s.symm x : X) = y := congrArg Subtype.val (e.injective hx :)
  exact hxy ▸ (s.symm x).2

/-- **Two arcs outside a disc do not cross.**  The arc `H` joins the ends of the arc `α` of the rim
of the disc `K` from outside, so no connected set off `H` and off the disc joins a point inside
`α` to a point of the rim beyond it. -/
theorem not_crossing {Z : Set X} (e : Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {K C α E H EH L : Set X} (hK : IsBallPair (EuclideanSpace ℝ (Fin 2)) K C) (hKZ : K ⊆ Z)
    (hα : IsBallPair ℝ α E) (hαC : α ⊆ K ∩ C) (hH : IsBallPair ℝ H EH) (hHZ : H ⊆ Z)
    (hHK : H ∩ K = α ∩ E) (hHends : H ∩ EH = α ∩ E) (hL : IsPreconnected L) (hLZ : L ⊆ Z)
    (hLH : Disjoint L H) (hLK : L ∩ K ⊆ C) {s q : X} (hsL : s ∈ L) (hs : s ∈ α \ E)
    (hqL : q ∈ L) (hqK : q ∈ K) (hq : q ∉ α) : False := by
  obtain ⟨χ, D₁, D₂, hDU, hDI, hχ, hχC, hαχ, hD₁C, hD₂C, hD₁, hD₂⟩ :=
    exists_chord_of_arc hK hα hαC
  have hχK : χ ⊆ K := (hDI ▸ inter_subset_left : χ ⊆ D₁).trans (hDU ▸ subset_union_left)
  have hαEH : α ∩ E ⊆ H := hHK ▸ inter_subset_left
  obtain ⟨γ, hγ, hγi, hγr⟩ := exists_circle_of_arcs hH hχ
    (subset_antisymm
      (fun x hx => ⟨hx.1, (hHends.superset (hHK.subset ⟨hx.1, hχK hx.2⟩)).2⟩)
      fun x hx => ⟨hx.1, hαχ (hHends.subset hx)⟩)
    ((subset_antisymm (fun x hx => hx.2) fun x hx => ⟨hαχ hx, hx⟩ :
      χ ∩ (α ∩ E) = α ∩ E).trans hHends.symm)
  obtain ⟨A, A', hA, hA', hJA, hJA', hAU, hAI⟩ :=
    exists_sides_of_circle e hγ hγi (hγr ▸ union_subset hHZ (hχK.trans hKZ))
  rw [hγr] at hJA hJA' hAI hA hA'
  have hcov : ∀ {P}, P ⊆ Z → P ⊆ A ∪ A' := fun h => h.trans hAU.superset
  have hLχ : Disjoint L (H ∪ χ) := disjoint_union_right.2 ⟨hLH, disjoint_left.2 fun x hx hxχ =>
    disjoint_left.1 hLH hx (hαEH (hχC.subset ⟨hxχ, hLK ⟨hx, hχK hxχ⟩⟩))⟩
  have hpiece : ∀ {D T : Set X}, IsBallPair (EuclideanSpace ℝ (Fin 2)) D T → D ⊆ K → χ ⊆ T →
      D \ χ ⊆ A ∧ Disjoint (D \ χ) A' ∨ D \ χ ⊆ A' ∧ Disjoint (D \ χ) A := fun hD hDK hχT =>
    subset_or_subset_of_sides (isPreconnected_diff_of_subset_rim hD hχT) hA.isClosed hA'.isClosed
      (hcov (sdiff_subset.trans (hDK.trans hKZ))) hAI (disjoint_union_right.2
        ⟨disjoint_left.2 fun x hx hxH => hx.2 (hαχ (hHK.subset ⟨hxH, hDK hx.1⟩)),
          disjoint_left.2 fun x hx => hx.2⟩)
  -- the two halves of the disc are not on one side
  have hboth : ∀ {P P' : Set X}, IsBallPair (EuclideanSpace ℝ (Fin 2)) P' (H ∪ χ) → P' ⊆ Z →
      H ∪ χ ⊆ P' → P ∩ P' ⊆ H ∪ χ → χ ⊆ P → ¬(D₁ \ χ ⊆ P ∧ D₂ \ χ ⊆ P) := by
    intro P P' hP' hP'Z hJP' hPP hχP ⟨h1, h2⟩
    have hKP : K ⊆ P := by
      rw [← hDU]
      exact union_subset (fun x hx => (em (x ∈ χ)).elim (fun h => hχP h) fun h => h1 ⟨hx, h⟩)
        fun x hx => (em (x ∈ χ)).elim (fun h => hχP h) fun h => h2 ⟨hx, h⟩
    obtain ⟨h, hh, hhχ, hhT⟩ := exists_param_of_isBallPair hχ
    let o : closedBall (0 : ℝ) 1 := ⟨0, by simp⟩
    have hoχ : h o ∈ χ := hhχ.subset (mem_range_self o)
    have hoE : h o ∉ α ∩ E := fun hmem => by
      rcases (hhT.subset ⟨hoχ, hmem⟩ : h o = h ⟨-1, by simp⟩ ∨ h o = h ⟨1, by simp⟩) with
        e' | e' <;> exact absurd (congrArg Subtype.val (hh.injective e')) (by norm_num [o])
    have hoC : h o ∉ C := fun hC => hoE (hχC.subset ⟨hoχ, hC⟩)
    obtain ⟨c, hc, hcC⟩ := exists_circle_of_disc hK
    obtain ⟨B, B', hB, hB', hJB, hJB', hBU, hBI⟩ := exists_sides_of_circle e hc hcC.1
      (hcC.2.trans_subset (inter_subset_left.trans hKZ))
    rw [hcC.2] at hB hB' hJB hJB' hBI
    -- the disc is one of the two sides of its rim
    have hKside : ∃ V, IsClosed V ∧ Z ⊆ K ∪ V ∧ K ∩ V ⊆ C := by
      rcases subset_or_subset_of_sides (isPreconnected_diff_of_subset_rim hK subset_rfl)
        hB.isClosed hB'.isClosed ((sdiff_subset.trans hKZ).trans hBU.superset) hBI
        (disjoint_left.2 fun x hx hx' => hx.2 hx'.2) with ⟨hsub, hd⟩ | ⟨hsub, hd⟩
      · refine ⟨B', hB'.isClosed, (union_eq_of_discs e hK hB' ?_ ?_ hKZ
          (hBU ▸ subset_union_right)).superset, ?_⟩
        · rw [inter_eq_right.2 hJB']
        all_goals
          exact fun x hx => by_contra fun hn => disjoint_left.1 hd ⟨hx.1, hn⟩ hx.2
      · refine ⟨B, hB.isClosed, (union_eq_of_discs e hK hB ?_ ?_ hKZ
          (hBU ▸ subset_union_left)).superset, ?_⟩
        · rw [inter_eq_right.2 hJB]
        all_goals
          exact fun x hx => by_contra fun hn => disjoint_left.1 hd ⟨hx.1, hn⟩ hx.2
    obtain ⟨V, hV, hVZ, hKV⟩ := hKside
    have hoV : h o ∉ V := fun hv => hoC (hKV ⟨hχK hoχ, hv⟩)
    obtain ⟨φ, hφ, hφP, hφT⟩ := exists_isEmbedding_of_isBallPair hP'
    have hclos : h o ∈ closure (range φ \ φ '' {p | ‖p.1‖ = 1}) :=
      subset_closure_diff_of_isEmbedding hφ (hφP.superset (hJP' (.inr hoχ)))
    obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hclos _ hV.isOpen_compl hoV
    have hyP' : y ∈ P' := hφP.subset hy.1
    exact hy.2 (hφT.superset ⟨hyP', hPP ⟨hKP ((hVZ (hP'Z hyP')).resolve_right hyV), hyP'⟩⟩)
  have hs₁ : s ∈ D₁ \ χ := ⟨(hD₁C.superset hs.1).1,
    fun h => hs.2 (hχC.subset ⟨h, (hαC hs.1).2⟩).2⟩
  have hq₂ : q ∈ D₂ \ χ := ⟨(hD₂C.superset ⟨⟨hqK, hLK ⟨hqL, hqK⟩⟩, fun h => hq h.1⟩).1,
    fun h => hq (hχC.subset ⟨h, hLK ⟨hqL, hqK⟩⟩).1⟩
  have hD₁K : D₁ ⊆ K := hDU ▸ subset_union_left
  have hD₂K : D₂ ⊆ K := hDU ▸ subset_union_right
  rcases subset_or_subset_of_sides hL hA.isClosed hA'.isClosed (hcov hLZ) hAI hLχ with
    ⟨hLA, hLA'⟩ | ⟨hLA, hLA'⟩ <;>
  rcases hpiece hD₁ hD₁K subset_union_right with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases hpiece hD₂ hD₂K subset_union_right with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
  all_goals first
    | exact disjoint_left.1 hLA' hsL (h1 hs₁)
    | exact disjoint_left.1 hLA' hqL (h2 hq₂)
    | exact hboth hA' (hAU ▸ subset_union_right) hJA' hAI
        (subset_union_right.trans hJA) ⟨h1, h2⟩
    | exact hboth hA (hAU ▸ subset_union_left) hJA (inter_comm A' A ▸ hAI)
        (subset_union_right.trans hJA') ⟨h1, h2⟩

end NormalSurfaces
