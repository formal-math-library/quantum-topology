/-
Framed links and their isotopies in the complement of two disjoint circles.
-/
import Canon.Lemmas.Skein.TwoCores.Generic
import Canon.Lemmas.Skein.TwoCores.Chain
import Canon.Lemmas.Skein.IsotopyExtension.Links
import Canon.Lemmas.Skein.CoreTube

/-!
# Links and isotopies off two circles

Let `c₁`, `c₂` be disjoint circles in a Hausdorff three-manifold `M`, each with tubes in every
neighbourhood (`Skein.IsTubedCircle`), `U` the complement of `c₁ ∪ c₂` and `U₁`, `U₂` the
complements of `c₁` and of `c₂`.

* Every framed link of `M` is isotopic to a framed link of `U`: a small push across the two
  tubes carries the cores of its bands off the two circles, since the cores meet only a
  one-dimensional family of the parallel circles; then the bands are made thin.
* Framed links of `U` which are isotopic in `M` are joined by a finite chain of framed links of
  `U` in which consecutive links are isotopic in `U₁` or in `U₂`.  Indeed the two links are
  joined by one isotopy of bands (`Skein.FramedLink.IsotopicB.exists_band_family`); after a
  small push across the two tubes, supported away from the two links, the cores meet `c₁` and
  `c₂` at disjoint sets of times, since the pairs of parallel circles met at the same time form
  a three-dimensional family among a four-dimensional one; and such an isotopy is cut into
  pieces missing one of the circles (`Skein.FramedLink.reflTransGen_of_band_family`).

Together these say that the framed links of `M` up to isotopy are the framed links of `U` up to
the isotopies of `U₁` and of `U₂`: the isotopy part of the presentation of the skein module of
`M` by the skein modules of `U`, `U₁` and `U₂`.

## Main definitions and results

* `Skein.IsTubedCircle I c`: every neighbourhood of `c` contains a tube with core `c`;
  `Skein.isTubedCircle_of_isBandFamily`: the core of a band of an oriented three-manifold.
* `Skein.IsTubedCircle.exists_pushes`: the pushes across two tubes.
* `Skein.FramedLink.exists_isotopicB_map_val_compl_circles`: every framed link is isotopic to one
  off the two circles.
* `Skein.FramedLink.reflTransGen_of_isotopicB_map_val`: the chain.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The subset `c` of the manifold `M` is a *tubed circle*: every open set containing `c`
contains the range of a tube with core `c`, that is, of a lattice cover `π : ℝ³ → M` whose fibres
are the cosets of the integer multiples of the first basis vector and which maps the first axis
onto `c`. -/
def IsTubedCircle (I : ModelWithCorners ℝ E H) (c : Set M) : Prop :=
  ∀ V : Set M, IsOpen V → c ⊆ V → ∃ π : EuclideanSpace ℝ (Fin 3) → M,
    IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) ∧
    π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0} = c ∧ range π ⊆ V

/-- The image of the first axis under a tube is the image of a segment: it is compact. -/
theorem isCompact_image_axis {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))) :
    IsCompact (π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0}) := by
  have hset : π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0} =
      (fun s : ℝ => π (s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))) ''
        Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      refine ⟨Int.fract (p 0), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      refine (hπ.2.2.2 _ _).2 ?_
      have e : Int.fract (p 0) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) - p =
          (-⌊p 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
        ext j
        fin_cases j
        · simp [← Int.self_sub_floor]
        · simp [hp1]
        · simp [hp2]
      rw [e]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    · rintro ⟨s, -, rfl⟩
      exact ⟨_, ⟨by simp, by simp⟩, rfl⟩
  rw [hset]
  refine isCompact_Icc.image ?_
  exact hπ.1.continuous.comp (by fun_prop)

/-- A tubed circle is compact. -/
theorem IsTubedCircle.isCompact {c : Set M} (hc : IsTubedCircle I c) : IsCompact c := by
  obtain ⟨π, hπ, hπc, -⟩ := hc univ isOpen_univ (subset_univ c)
  rw [← hπc]
  exact isCompact_image_axis hπ

/-- The core of a band of an oriented Hausdorff three-manifold is a tubed circle. -/
theorem isTubedCircle_of_isBandFamily [T2Space M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {b : ℝ × ℝ → M}
    (hb : IsBandFamily I fun _ : Fin 1 => b) : IsTubedCircle I (range fun s : ℝ => b (s, 0)) := by
  intro V hV hcV
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  obtain ⟨π, hπ, -, hπb, hπV⟩ := CoreTube.exists_isLatticeCover_tube o hE (hb.1 0)
    (hb.2.1 0) (fun s => hb.2.2.1 0 s 0 h0)
    (fun s s' h => (hb.2.2.2.1 0 0 s 0 s' 0 h0 h0 h).2.2) (fun s => hb.2.2.2.2 0 s 0 h0) hV
    (fun s => hcV (mem_range_self s))
  have hπb' : ∀ s : ℝ, π !₂[s, 0, 0] = b (s, 0) := hπb
  refine ⟨π, hπ, ?_, hπV⟩
  ext x
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine ⟨p 0, ?_⟩
    show b (p 0, 0) = π p
    rw [← hπb']
    congr 1
    ext j
    fin_cases j
    · simp
    · simp [hp1]
    · simp [hp2]
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨by simp, by simp⟩, hπb' s⟩

variable [T2Space M] [IsManifold I ∞ M] {c₁ c₂ : Set M}

/-- **Pushes across two tubes.**  Let `c₁`, `c₂` be disjoint tubed circles of a Hausdorff
three-manifold and `S` a closed set which meets neither.  There are tubes `π₁`, `π₂` around `c₁`
and `c₂`, a bound `ε > 0` and, for all normal coordinates `w₁`, `w₂` of norm less than `ε`, a
diffeotopy of `M` which fixes the points of `S` and ends at a map sending a point to `c₁` exactly
when it lies on the circle of `π₁` with normal coordinates `w₁`, and to `c₂` exactly when it lies
on the circle of `π₂` with normal coordinates `w₂`. -/
theorem IsTubedCircle.exists_pushes (hE : Module.finrank ℝ E = 3) (h₁ : IsTubedCircle I c₁)
    (h₂ : IsTubedCircle I c₂) (hd : Disjoint c₁ c₂) {S : Set M} (hS : IsClosed S)
    (hS₁ : Disjoint S c₁) (hS₂ : Disjoint S c₂) :
    ∃ π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M,
      IsLatticeCover I π₁
        (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) ∧
      IsLatticeCover I π₂
        (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ Ψ : ℝ × ℝ → ℝ × ℝ → ℝ → M → M, ∀ w₁ w₂ : ℝ × ℝ, ‖w₁‖ < ε → ‖w₂‖ < ε →
        IsInteriorDiffeotopy I (Ψ w₁ w₂) ∧ (∀ u, ∀ x ∈ S, Ψ w₁ w₂ u x = x) ∧
        (∀ x, Ψ w₁ w₂ 1 x ∈ c₁ ↔ x ∈ range π₁ ∧ tubeNormal π₁ x = w₁) ∧
        ∀ x, Ψ w₁ w₂ 1 x ∈ c₂ ↔ x ∈ range π₂ ∧ tubeNormal π₂ x = w₂ := by
  obtain ⟨V₁, V₂, hV₁, hV₂, hcV₁, hcV₂, hVd⟩ :=
    SeparatedNhds.of_isCompact_isCompact h₁.isCompact h₂.isCompact hd
  obtain ⟨π₁, hπ₁, hπc₁, hπV₁⟩ := h₁ (V₁ ∩ Sᶜ) (hV₁.inter hS.isOpen_compl)
    fun x hx => ⟨hcV₁ hx, fun hxS => disjoint_left.1 hS₁ hxS hx⟩
  obtain ⟨π₂, hπ₂, hπc₂, hπV₂⟩ := h₂ (V₂ ∩ Sᶜ) (hV₂.inter hS.isOpen_compl)
    fun x hx => ⟨hcV₂ hx, fun hxS => disjoint_left.1 hS₂ hxS hx⟩
  obtain ⟨ε₁, hε₁, Φ₁, hΦ₁⟩ := hπ₁.exists_tubePush hE one_pos
  obtain ⟨ε₂, hε₂, Φ₂, hΦ₂⟩ := hπ₂.exists_tubePush hE one_pos
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the two ranges are disjoint and miss `S`
  have hr : ∀ x, x ∈ range π₁ → x ∉ range π₂ := fun x hx₁ hx₂ =>
    disjoint_left.1 hVd (hπV₁ hx₁).1 (hπV₂ hx₂).1
  refine ⟨π₁, π₂, hπ₁, hπ₂, min ε₁ ε₂, lt_min hε₁ hε₂,
    fun w₁ w₂ u => Φ₁ w₁ u ∘ Φ₂ w₂ u, fun w₁ w₂ hw₁ hw₂ => ?_⟩
  obtain ⟨hd₁, hid₁, hc₁, -⟩ := hΦ₁ w₁ (lt_of_lt_of_le hw₁ (min_le_left _ _))
  obtain ⟨hd₂, hid₂, hc₂, -⟩ := hΦ₂ w₂ (lt_of_lt_of_le hw₂ (min_le_right _ _))
  -- a point moved by a push lies in the tube, and so does its image
  have hmv₁ : ∀ x, Φ₁ w₁ 1 x ≠ x → x ∈ range π₁ ∧ Φ₁ w₁ 1 x ∈ range π₁ := by
    intro x hx
    have hx' : x ∈ π₁ '' {p : EuclideanSpace ℝ (Fin 3) | |p 1| ≤ 1 ∧ |p 2| ≤ 1} := by
      by_contra h
      exact hx (hid₁ 1 x h)
    refine ⟨image_subset_range _ _ hx', ?_⟩
    by_contra h
    have h' : Φ₁ w₁ 1 (Φ₁ w₁ 1 x) = Φ₁ w₁ 1 x :=
      hid₁ 1 _ fun h'' => h (image_subset_range _ _ h'')
    exact hx (hd₁.injective 1 hu1 h')
  have hmv₂ : ∀ x, Φ₂ w₂ 1 x ≠ x → x ∈ range π₂ ∧ Φ₂ w₂ 1 x ∈ range π₂ := by
    intro x hx
    have hx' : x ∈ π₂ '' {p : EuclideanSpace ℝ (Fin 3) | |p 1| ≤ 1 ∧ |p 2| ≤ 1} := by
      by_contra h
      exact hx (hid₂ 1 x h)
    refine ⟨image_subset_range _ _ hx', ?_⟩
    by_contra h
    have h' : Φ₂ w₂ 1 (Φ₂ w₂ 1 x) = Φ₂ w₂ 1 x :=
      hid₂ 1 _ fun h'' => h (image_subset_range _ _ h'')
    exact hx (hd₂.injective 1 hu1 h')
  refine ⟨hd₁.comp hd₂, fun u x hx => ?_, fun x => ?_, fun x => ?_⟩
  · have hx₂ : Φ₂ w₂ u x = x := hid₂ u x fun h => (hπV₂ (image_subset_range _ _ h)).2 hx
    have hx₁ : Φ₁ w₁ u x = x := hid₁ u x fun h => (hπV₁ (image_subset_range _ _ h)).2 hx
    show Φ₁ w₁ u (Φ₂ w₂ u x) = x
    rw [hx₂, hx₁]
  · show Φ₁ w₁ 1 (Φ₂ w₂ 1 x) ∈ c₁ ↔ x ∈ range π₁ ∧ tubeNormal π₁ x = w₁
    rw [← hπc₁, hc₁]
    by_cases hx : Φ₂ w₂ 1 x = x
    · rw [hx]
    · obtain ⟨hx₂, hy₂⟩ := hmv₂ x hx
      exact iff_of_false (fun h => hr _ h.1 hy₂) fun h => hr _ h.1 hx₂
  · show Φ₁ w₁ 1 (Φ₂ w₂ 1 x) ∈ c₂ ↔ x ∈ range π₂ ∧ tubeNormal π₂ x = w₂
    rw [← hπc₂]
    by_cases hy : Φ₁ w₁ 1 (Φ₂ w₂ 1 x) = Φ₂ w₂ 1 x
    · rw [hy, hc₂]
    · obtain ⟨hy₁, hz₁⟩ := hmv₁ _ hy
      refine iff_of_false (fun h => hr _ hz₁ (image_subset_range _ _ h)) fun h => ?_
      by_cases hx : Φ₂ w₂ 1 x = x
      · rw [hx] at hy₁
        exact hr _ hy₁ h.1
      · exact hr _ hy₁ (hmv₂ x hx).2

variable {U U₁ U₂ : TopologicalSpace.Opens M}

/-- **Links off two circles.**  Let `c₁`, `c₂` be disjoint tubed circles of a Hausdorff
three-manifold `M` and `U` the complement of `c₁ ∪ c₂`.  Every framed link of `M` is isotopic to
the image of a framed link of `U`. -/
theorem FramedLink.exists_isotopicB_map_val_compl_circles (hE : Module.finrank ℝ E = 3)
    (h₁ : IsTubedCircle I c₁) (h₂ : IsTubedCircle I c₂) (hd : Disjoint c₁ c₂)
    (hU : (U : Set M) = (c₁ ∪ c₂)ᶜ) (L : FramedLink I M) :
    ∃ K : FramedLink I U, L.IsotopicB (K.map (Subtype.val : U → M)) := by
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL : (L : Set M) = bandSet b := hL
  obtain ⟨π₁, π₂, hπ₁, hπ₂, ε, hε, Ψ, hΨ⟩ := h₁.exists_pushes hE h₂ hd isClosed_empty
    (disjoint_empty _).symm (disjoint_empty _).symm
  -- normal coordinates whose circles miss the cores
  have hcore : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => b i (s, 0) := fun i =>
    (hb.1 i).comp (contMDiff_iff_contDiff.2 (by fun_prop))
  obtain ⟨w₁, hw₁, hw₁b⟩ := exists_normal_forall_notMem hπ₁.2.2.2
    (hπ₁.isLocalDiffeomorphAt hE) hcore hε
  obtain ⟨w₂, hw₂, hw₂b⟩ := exists_normal_forall_notMem hπ₂.2.2.2
    (hπ₂.isLocalDiffeomorphAt hE) hcore hε
  obtain ⟨hΨd, -, hΨ₁, hΨ₂⟩ := hΨ w₁ w₂ hw₁ hw₂
  -- the pushed bands
  have hb' : IsBandFamily I fun i p => Ψ w₁ w₂ 1 (b i p) :=
    hb.comp_of_injOn (hΨd.contMDiff_apply 1) (hΨd.injective 1 hu1).injOn
      (fun x _ => hΨd.injective_mfderiv 1 hu1 x) fun x hx => by
        obtain ⟨i, s, t, ht, rfl⟩ := hx
        exact (hΨd.isInteriorPoint_apply_iff hu1).2 (hb.2.2.2.2 i s t ht)
  have hcoreU : ∀ i s, Ψ w₁ w₂ 1 (b i (s, 0)) ∈ U := by
    intro i s
    rw [← SetLike.mem_coe, hU, mem_compl_iff, mem_union, not_or]
    exact ⟨fun h => hw₁b i s ((hΨ₁ _).1 h), fun h => hw₂b i s ((hΨ₂ _).1 h)⟩
  -- thin bands about the pushed cores miss the two circles
  obtain ⟨η, hη, hηU⟩ := exists_pos_forall_mem_of_core_mem
    (F := fun _ i p => Ψ w₁ w₂ 1 (b i p))
    (fun i => (hb'.1 i).continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2))
    (fun _ _ => hb'.2.1) U.isOpen (fun _ _ i s => hcoreU i s)
  have hw0 : 0 < min (η / 2) 1 := lt_min (half_pos hη) one_pos
  have hw1 : min (η / 2) 1 ≤ 1 := min_le_right _ _
  have hthinU : bandSet (thinBand (min (η / 2) 1) fun i p => Ψ w₁ w₂ 1 (b i p)) ⊆ U := by
    rintro _ ⟨i, s, t, ht, rfl⟩
    rw [thinBand_apply]
    refine hηU 0 hu0 i s _ ?_
    rw [abs_mul, abs_of_pos hw0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hw0.le ht)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη))
  obtain ⟨K, hK⟩ := (hb'.thinBand hw0 hw1).exists_framedLink_opens hthinU
  refine ⟨K, ?_⟩
  -- the link moves with the push, then shrinks to the thin bands
  have h01 : L.BandIsotopic (⟨_, n, _, hb', rfl⟩ : FramedLink I M) := by
    refine FramedLink.bandIsotopic_of_family (L := L) (Ψ w₁ w₂) hΨd.contMDiff
      (fun u hu => (hΨd.injective u hu).injOn) (fun u hu x _ => hΨd.injective_mfderiv u hu x)
      (fun u hu x hx => ?_) ?_ ?_
    · rw [hL] at hx
      obtain ⟨i, s, t, ht, rfl⟩ := hx
      exact (hΨd.isInteriorPoint_apply_iff hu).2 (hb.2.2.2.2 i s t ht)
    · rw [hΨd.zero, image_id]
    · rw [hL]
      exact bandSet_comp (Ψ w₁ w₂ 1) b
  have h12 : (⟨_, n, _, hb', rfl⟩ : FramedLink I M).BandIsotopic
      (K.map (Subtype.val : U → M)) :=
    FramedLink.bandIsotopic_thinBand hb' hw0 hw1 rfl
      ((FramedLink.coe_map_subtype_val K).trans hK)
  exact Relation.EqvGen.trans _ _ _ h01.isotopic h12.isotopic

/-- **Isotopies off two circles.**  Let `c₁`, `c₂` be disjoint tubed circles of a Hausdorff
three-manifold `M`, `U` the complement of `c₁ ∪ c₂`, and `U₁`, `U₂` the complements of `c₁` and
of `c₂`.  Framed links `K`, `K'` of `U` whose images are isotopic in `M` are joined by a finite
chain of framed links of `U` in which consecutive links have isotopic images in `U₁` or isotopic
images in `U₂`. -/
theorem FramedLink.reflTransGen_of_isotopicB_map_val (hE : Module.finrank ℝ E = 3)
    (h₁ : IsTubedCircle I c₁) (h₂ : IsTubedCircle I c₂) (hd : Disjoint c₁ c₂)
    (hU : (U : Set M) = (c₁ ∪ c₂)ᶜ) (hU₁ : (U₁ : Set M) = c₁ᶜ) (hU₂ : (U₂ : Set M) = c₂ᶜ)
    (hUU₁ : U ≤ U₁) (hUU₂ : U ≤ U₂) {K K' : FramedLink I U}
    (h : (K.map (Subtype.val : U → M) : FramedLink I M).IsotopicB (K'.map Subtype.val)) :
    Relation.ReflTransGen (fun X Y : FramedLink I U =>
      (X.map (TopologicalSpace.Opens.inclusion hUU₁) : FramedLink I U₁).IsotopicB
        (Y.map (TopologicalSpace.Opens.inclusion hUU₁)) ∨
      (X.map (TopologicalSpace.Opens.inclusion hUU₂) : FramedLink I U₂).IsotopicB
        (Y.map (TopologicalSpace.Opens.inclusion hUU₂))) K K' := by
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- one isotopy of bands between the two links
  obtain ⟨n, b, hb, -, hKb⟩ := K.exists_bands_subtype_val
  obtain ⟨G, hG, hGband, hG0, hG1⟩ := h.exists_band_family hE hb
    ((FramedLink.coe_map_subtype_val K).trans hKb)
  rw [FramedLink.coe_map_subtype_val] at hG1
  -- the two links are closed and miss the two circles
  set S : Set M := Subtype.val '' (K : Set U) ∪ Subtype.val '' (K' : Set U) with hS
  have hSc : IsClosed S :=
    ((K.isCompact_coe.image continuous_subtype_val).union
      (K'.isCompact_coe.image continuous_subtype_val)).isClosed
  have hSU : ∀ x ∈ S, x ∉ c₁ ∧ x ∉ c₂ := by
    have key : ∀ y : U, (y : M) ∉ c₁ ∧ (y : M) ∉ c₂ := fun y => by
      have := y.2
      rwa [← SetLike.mem_coe, hU, mem_compl_iff, mem_union, not_or] at this
    rintro x (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩)
    · exact key y
    · exact key y
  obtain ⟨π₁, π₂, hπ₁, hπ₂, ε, hε, Ψ, hΨ⟩ := h₁.exists_pushes hE h₂ hd hSc
    (disjoint_left.2 fun x hx hxc => (hSU x hx).1 hxc)
    (disjoint_left.2 fun x hx hxc => (hSU x hx).2 hxc)
  -- normal coordinates whose circles are not met by the cores at the same time
  have hsurf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => G q.1 i (q.2, 0) := fun i =>
    (hG i).comp (contMDiff_iff_contDiff.2 (by fun_prop :
      ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, (q.2, (0 : ℝ)))))
  obtain ⟨w₁, w₂, hw₁, hw₂, hw⟩ := exists_normal_pair_forall_not hπ₁.2.2.2
    (hπ₁.isLocalDiffeomorphAt hE) hπ₂.2.2.2 (hπ₂.isLocalDiffeomorphAt hE)
    (g := fun k : Fin n × Fin n => fun q : ℝ × ℝ => G q.1 k.1 (q.2, 0))
    (g' := fun k : Fin n × Fin n => fun q : ℝ × ℝ => G q.1 k.2 (q.2, 0))
    (fun k => hsurf k.1) (fun k => hsurf k.2) hε
  obtain ⟨hΨd, hΨS, hΨ₁, hΨ₂⟩ := hΨ w₁ w₂ hw₁ hw₂
  -- the pushed isotopy
  have hG' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      fun q : ℝ × ℝ × ℝ => Ψ w₁ w₂ 1 (G q.1 i q.2) := fun i =>
    (hΨd.contMDiff_apply 1).comp (hG i)
  have hband' : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I fun i p => Ψ w₁ w₂ 1 (G u i p) :=
    fun u _ => (hGband u).comp_of_injOn (hΨd.contMDiff_apply 1) (hΨd.injective 1 hu1).injOn
      (fun x _ => hΨd.injective_mfderiv 1 hu1 x) fun x hx => by
        obtain ⟨i, s, t, ht, rfl⟩ := hx
        exact (hΨd.isInteriorPoint_apply_iff hu1).2 ((hGband u).2.2.2.2 i s t ht)
  have hfix : ∀ T : Set M, T ⊆ S → Ψ w₁ w₂ 1 '' T = T := fun T hT => by
    rw [image_congr fun x hx => hΨS 1 x (hT hx), image_id']
  refine FramedLink.reflTransGen_of_band_family (G := fun u i p => Ψ w₁ w₂ 1 (G u i p)) hG'
    hband' h₁.isCompact.isClosed h₂.isCompact.isClosed hU hU₁ hU₂ hUU₁ hUU₂
    (fun u _ i s i' s' hc₁ hc₂ => ?_) ?_ ?_
  · exact hw (i, i') u s s' ⟨(hΨ₁ _).1 hc₁, (hΨ₂ _).1 hc₂⟩
  · rw [bandSet_comp, hG0, ← hKb]
    exact (hfix _ subset_union_left).symm
  · rw [bandSet_comp, hG1]
    exact (hfix _ subset_union_right).symm

end Skein
