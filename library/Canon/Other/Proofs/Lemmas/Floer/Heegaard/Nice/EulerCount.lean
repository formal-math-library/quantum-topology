import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedEuler
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerPieces

/-!
# Regions less crossings is the Euler characteristic

If all regions of a transverse system on a surface of genus `g` are discs and every circle is
crossed, the numbers `F` of regions and `V` of crossings satisfy `F - V = 2 - 2 g`: off the
crossings the surface is covered by the regions and by disjoint strips round the `2 V` open
edges, meeting in `4 V` half strips.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.card_region_sub_card_crossings`: the count;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.hasEulerChar_band_strip`: a strip is a disc.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The Euler characteristic of a union of two open sets, by inclusion and exclusion. -/
theorem HasEulerChar.union_of_inter {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {a b c : ℤ}
    (ha : HasEulerChar U a) (hb : HasEulerChar V b) (hc : HasEulerChar ↥(U ∩ V) c) :
    HasEulerChar ↥(U ∪ V) (a + b - c) :=
  let part : ∀ {W : Set X}, W ⊆ U ∪ V → W ≃ₜ ↥(Subtype.val ⁻¹' W : Set ↥(U ∪ V)) := fun hW ↦
    { toFun := fun x ↦ ⟨⟨x.1, hW x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  HasEulerChar.of_cover (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x ↦ x.2) (ha.of_homeomorph (part subset_union_left))
    (hb.of_homeomorph (part subset_union_right))
    (hc.of_homeomorph (part (inter_subset_left.trans subset_union_left)))

namespace Floer.Heegaard.CurveSystem

open Nice

theorem isOpen_regionSet {S : Type} [TopologicalSpace S] [LocallyConnectedSpace S] {m k : ℕ}
    {H : CurveSystem S m k} (hH : IsOpen H.complement) (R : H.Region) :
    IsOpen (H.regionSet R) :=
  isOpen_iff_mem_nhds.2 fun _ hz => Filter.mem_of_superset
    (hH.connectedComponentIn.mem_nhds (mem_connectedComponentIn (regionSet_subset_complement R hz)))
    (subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn (regionSet_subset_complement R hz)) hz)

namespace CurveFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- The part of a band over a piece of the core shorter than a turn, with heights a positive
continuous multiple of those in an interval, is open and has Euler characteristic one. -/
theorem hasEulerChar_band_strip (a : Bool) (i : Fin m) {t t' : ℝ} (hlt : t < t')
    (hle : t' ≤ t + 1) {δ : ℝ → ℝ} (hδ : Continuous δ) (hpos : ∀ u ∈ Ioo t t', 0 < δ u)
    {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hIne : I.Nonempty) :
    IsOpen ((fun q : ℝ × ℝ => F.band a i (q.1, δ q.1 * q.2)) '' (Ioo t t' ×ˢ I)) ∧
      HasEulerChar ↥((fun q : ℝ × ℝ => F.band a i (q.1, δ q.1 * q.2)) '' (Ioo t t' ×ˢ I)) 1 := by
  set d : ↥(Ioo t t' ×ˢ I) → S := fun q => F.band a i (q.1.1, δ q.1.1 * q.1.2)
  have hcont : Continuous d := (F.continuous_band a i).comp
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((hδ.comp (continuous_fst.comp continuous_subtype_val)).mul
        (continuous_snd.comp continuous_subtype_val)))
  have hinj : Injective d := by
    rintro ⟨⟨u, s⟩, hu, hs⟩ ⟨⟨u', s'⟩, hu', hs'⟩ h
    obtain ⟨hw, n, hn⟩ := F.eq_of_band_eq h
    simp only at hw hn hu hu'
    obtain rfl : n = 0 := by
      have h1 : ((-1 : ℤ) : ℝ) < n ∧ (n : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
      rw [Int.cast_lt, Int.cast_lt] at h1
      omega
    simp only [Int.cast_zero, add_zero] at hn
    subst hn
    exact Subtype.ext (Prod.ext rfl (mul_left_cancel₀ (hpos _ hu).ne' hw))
  have hopen : IsOpenMap d := by
    intro V hV
    set A : Set (ℝ × ℝ) := Subtype.val '' V with hAdef
    have hA : IsOpen A := (isOpen_Ioo.prod hI).isOpenMap_subtype_val V hV
    have hAsub : ∀ q ∈ A, q.1 ∈ Ioo t t' := by
      rintro _ ⟨⟨q, hq⟩, -, rfl⟩
      exact hq.1
    have himg : (fun q : ℝ × ℝ => (q.1, δ q.1 * q.2)) '' A =
        (Ioo t t' ×ˢ univ) ∩ (fun q : ℝ × ℝ => (q.1, q.2 / δ q.1)) ⁻¹' A := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨⟨hAsub p hp, trivial⟩, ?_⟩
        rw [mem_preimage, mul_div_cancel_left₀ _ (hpos _ (hAsub p hp)).ne']
        exact hp
      · rintro ⟨⟨hq, -⟩, hqA⟩
        refine ⟨_, hqA, ?_⟩
        simp only
        rw [mul_div_cancel₀ _ (hpos _ hq).ne']
    have hdV : d '' V = F.band a i '' ((fun q : ℝ × ℝ => (q.1, δ q.1 * q.2)) '' A) := by
      rw [image_image, hAdef, image_image]
    rw [hdV, himg]
    exact (F.isOrientedBand a i).1.isLocalDiffeomorph.isOpenMap _
      ((continuousOn_fst.prodMk (continuousOn_snd.div (hδ.comp continuous_fst).continuousOn
        fun q hq => (hpos _ hq.1).ne')).isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) hA)
  have hd : IsOpenEmbedding d := .of_continuous_injective_isOpenMap hcont hinj hopen
  have hr : (fun q : ℝ × ℝ => F.band a i (q.1, δ q.1 * q.2)) '' (Ioo t t' ×ˢ I) = range d := by
    rw [image_eq_range]
  rw [hr]
  have : ContractibleSpace ↥(Ioo t t' ×ˢ I) :=
    ((convex_Ioo t t').prod hIc).contractibleSpace ((nonempty_Ioo.2 hlt).prod hIne)
  exact ⟨hd.isOpen_range, hasEulerChar_range_of_contractible hd.isEmbedding⟩

/-- The heights of one side, as an interval. -/
def halfInterval : Bool → Set ℝ
  | true => Ioo 0 1
  | false => Ioo (-1) 0

theorem mem_halfInterval {v : Bool} {s : ℝ} :
    s ∈ halfInterval v ↔ 0 < sgn v * s ∧ |s| < 1 := by
  cases v <;> simp only [halfInterval, mem_Ioo, sgn_true, sgn_false, abs_lt] <;>
    constructor <;> intro h
  all_goals first
    | exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    | exact ⟨by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2]⟩

variable [T2Space S] [CompactSpace S]

/-- If all regions are discs and all circles are crossed, the number of regions less that of
crossings is the Euler characteristic of the surface. -/
theorem card_region_sub_card_crossings [Finite H.Region] {g : ℕ} (hS : IsSurfaceOfType g 0 S)
    (hdisc : ∀ R : H.Region,
      Nonempty (H.regionSet R ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hne : ∀ a i, (F.times a i).Nonempty) :
    (Nat.card H.Region : ℤ) - Nat.card H.crossings = 2 - 2 * (g : ℤ) := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  let _ := TopologicalSpace.metrizableSpaceMetric S
  have := F.finite_crossings.fintype
  have := Fintype.ofFinite H.Region
  -- the regions
  have hU : HasEulerChar H.complement (Fintype.card H.Region) := by
    have h := HasEulerChar.iUnion_finset H.regionSet (isOpen_regionSet F.isOpen_complement)
      (fun R R' hne => Set.disjoint_left.2 fun z hz hz' => hne (eq_of_mem_regionSet hz hz'))
      (fun R => by
        obtain ⟨e⟩ := hdisc R
        have : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
          (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self one_pos⟩
        exact hasEulerChar_of_contractible.of_homeomorph e.symm) Finset.univ
    have hun : (⋃ R ∈ (Finset.univ : Finset H.Region), H.regionSet R) = H.complement := by
      refine Subset.antisymm (iUnion₂_subset fun R _ => regionSet_subset_complement R)
        fun z hz => mem_iUnion₂.2 ⟨_, Finset.mem_univ _, mem_regionSet.2 ⟨hz, rfl⟩⟩
    simpa using h.of_homeomorph (Homeomorph.setCongr hun)
  -- the open edges
  have hkey : ∀ b : Bool × H.crossings, ∃ (i : Fin m) (t t' : ℝ), F.core b.1 i t = b.2 ∧
      t ∈ F.times b.1 i ∧ t' ∈ F.times b.1 i ∧ t < t' ∧ t' ≤ t + 1 ∧
      ∀ x ∈ Ioo t t', x ∉ F.times b.1 i := by
    intro b
    obtain ⟨i, t, ht⟩ := F.exists_core_eq (a := b.1) ((mem_crossings_iff b.1).1 b.2.2).1
    have htT : t ∈ F.times b.1 i :=
      show F.core b.1 i t ∈ H.crossings from ht.symm ▸ b.2.2
    obtain ⟨t', ht', hlt, hfree⟩ := F.exists_next (hne b.1 i) t true
    simp only [sgn_true, one_mul, sub_pos] at hlt hfree
    exact ⟨i, t, t', ht, htT, ht', hlt, not_lt.1 fun h =>
      hfree (t + 1) (by linarith) h (by simpa using (F.times_add_int 1).2 htT),
      fun x hx => hfree x hx.1 hx.2⟩
  choose i t t' ht htT ht'T hlt hle hfree using hkey
  -- what an edge keeps away from
  let C : Bool × H.crossings → Set S := fun b =>
    (F.avoid b.1 (i b))ᶜ ∪ F.core b.1 (i b) '' Icc (t' b) (t b + 1)
  have hCc : ∀ b, IsClosed (C b) := fun b => (F.isOpen_avoid _ _).isClosed_compl.union
    (isCompact_Icc.image ((F.continuous_band _ _).comp (Continuous.prodMk_left 0))).isClosed
  have hCne : ∀ b, (C b).Nonempty := fun b =>
    ⟨_, Or.inr ⟨t' b, ⟨le_rfl, hle b⟩, rfl⟩⟩
  have hxC : ∀ b, ∀ u ∈ Ioo (t b) (t' b), F.core b.1 (i b) u ∉ C b := by
    rintro b u hu (h | ⟨s, hs, hsu⟩)
    · exact h (F.core_mem_avoid (hfree b u hu))
    · obtain ⟨-, n, hn⟩ := F.eq_of_core_eq hsu
      have h1 : ((-1 : ℤ) : ℝ) < n ∧ (n : ℝ) < ((0 : ℤ) : ℝ) := by
        push_cast; constructor <;> linarith [hs.1, hs.2, hu.1, hu.2]
      rw [Int.cast_lt, Int.cast_lt] at h1
      omega
  let O : Bool × H.crossings → Set (ℝ × ℝ) := fun b =>
    {q | q.1 ∈ Ioo (t b) (t' b)} ∩
      {q | dist (F.band b.1 (i b) q) (F.core b.1 (i b) q.1) <
        infDist (F.core b.1 (i b) q.1) (C b) / 2}
  have hOo : ∀ b, IsOpen (O b) := fun b => by
    have hc : Continuous fun q : ℝ × ℝ => F.core b.1 (i b) q.1 :=
      ((F.continuous_band _ _).comp (Continuous.prodMk_left 0)).comp continuous_fst
    exact (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_lt ((F.continuous_band _ _).dist hc)
          (((continuous_infDist_pt _).comp hc).div_const 2))
  let δ : Bool × H.crossings → ℝ → ℝ := fun b u => infDist (u, (0 : ℝ)) (O b)ᶜ
  have hδ : ∀ b, Continuous (δ b) := fun b =>
    (continuous_infDist_pt _).comp (Continuous.prodMk_left 0)
  have hOne : ∀ b, ((O b)ᶜ).Nonempty := fun b => ⟨(t b, 0), fun h => lt_irrefl _ h.1.1⟩
  have hmemO : ∀ b, ∀ u ∈ Ioo (t b) (t' b), (u, (0 : ℝ)) ∈ O b := fun b u hu => by
    refine ⟨hu, ?_⟩
    show dist (F.band b.1 (i b) (u, 0)) (F.core b.1 (i b) u) < _
    rw [dist_self]
    exact half_pos (((hCc b).notMem_iff_infDist_pos (hCne b)).1 (hxC b u hu))
  have hδpos : ∀ b, ∀ u ∈ Ioo (t b) (t' b), 0 < δ b u := fun b u hu =>
    ((hOo b).isClosed_compl.notMem_iff_infDist_pos (hOne b)).1 (not_not.2 (hmemO b u hu))
  have hin : ∀ b, ∀ u ∈ Ioo (t b) (t' b), ∀ s : ℝ, |s| < 1 → (u, δ b u * s) ∈ O b := by
    intro b u hu s hs
    by_contra h
    have h1 : δ b u ≤ dist (u, (0 : ℝ)) (u, δ b u * s) := infDist_le_dist_of_mem h
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, zero_sub, abs_neg,
      abs_mul, abs_of_pos (hδpos b u hu)] at h1
    exact absurd h1 (not_le.2 (mul_lt_of_lt_one_right (hδpos b u hu) hs))
  let strip : Bool × H.crossings → Set ℝ → Set S := fun b I =>
    (fun q : ℝ × ℝ => F.band b.1 (i b) (q.1, δ b q.1 * q.2)) '' (Ioo (t b) (t' b) ×ˢ I)
  -- two strips meet only if they belong to one edge
  have hmeet : ∀ b b' u s u' s', u ∈ Ioo (t b) (t' b) → |s| < 1 → u' ∈ Ioo (t b') (t' b') →
      |s'| < 1 →
      F.band b.1 (i b) (u, δ b u * s) = F.band b'.1 (i b') (u', δ b' u' * s') → b = b' := by
    have key : ∀ b b', b ≠ b' → ∀ u ∈ Ioo (t b) (t' b), F.core b.1 (i b) u ∈ C b' := by
      intro b b' hbb u hu
      by_contra h
      have hav : F.core b.1 (i b) u ∈ F.avoid b'.1 (i b') := by
        by_contra h'
        exact h (Or.inl h')
      have ha : b.1 = b'.1 := by
        by_contra hne
        have : b.1 = !b'.1 := by cases hb : b.1 <;> cases hb' : b'.1 <;> simp_all
        exact hav (Or.inl (this ▸ F.core_mem_circleUnion b.1 (i b) u))
      obtain ⟨a, p⟩ := b
      obtain ⟨a', p'⟩ := b'
      obtain rfl : a = a' := ha
      have hi : i (a, p) = i (a, p') := by
        by_contra hne
        exact hav (Or.inr (mem_iUnion.2 ⟨⟨_, hne⟩, F.core_mem_circle _ _ u⟩))
      set n : ℤ := -⌊u - t (a, p')⌋
      have hr1 : t (a, p') ≤ u + n := by
        simp only [n, Int.cast_neg]; linarith [Int.floor_le (u - t (a, p'))]
      have hr2 : u + n < t (a, p') + 1 := by
        simp only [n, Int.cast_neg]; linarith [Int.lt_floor_add_one (u - t (a, p'))]
      have hnot : u + n ∉ F.times a (i (a, p)) :=
        (F.times_add_int n).not.2 (hfree (a, p) u hu)
      rcases lt_or_ge (u + n) (t' (a, p')) with hr | hr
      · have htt : t (a, p) + n = t (a, p') := by
          rcases lt_trichotomy (t (a, p) + n) (t (a, p')) with h' | h' | h'
          · refine absurd ?_ (hfree (a, p) (t (a, p') - n) ⟨by linarith, ?_⟩)
            · have hT : t (a, p') ∈ F.times a (i (a, p')) := htT (a, p')
              rw [← hi] at hT
              exact (F.times_add_int n).1 (by simpa using hT)
            · linarith [hu.2]
          · exact h'
          · refine absurd ?_ (hfree (a, p') (t (a, p) + n) ⟨h', by linarith [hu.1]⟩)
            show t (a, p) + n ∈ F.times a (i (a, p'))
            rw [← hi]
            exact (F.times_add_int n).2 (htT (a, p))
        refine hbb (Prod.ext rfl (Subtype.ext ?_))
        have h1 : F.core a (i (a, p)) (t (a, p)) = p := ht (a, p)
        have h2 : F.core a (i (a, p')) (t (a, p')) = p' := ht (a, p')
        rw [← h1, ← h2, ← htt, ← hi]
        exact (F.band_add_int a (i (a, p)) (t (a, p)) 0 n).symm
      · refine h (Or.inr ⟨u + n, ⟨hr, hr2.le⟩, ?_⟩)
        show F.band a (i (a, p')) (u + n, 0) = F.band a (i (a, p)) (u, 0)
        rw [F.band_add_int, hi]
    intro b b' u s u' s' hu hs hu' hs' heq
    by_contra hbb
    have h1 := (hin b u hu s hs).2
    have h2 := (hin b' u' hu' s' hs').2
    simp only [mem_ofPred_eq] at h1 h2
    rw [← heq] at h2
    set x := F.core b.1 (i b) u with hx
    set y := F.core b'.1 (i b') u' with hy
    have hxy1 : infDist x (C b) ≤ dist x y :=
      infDist_le_dist_of_mem (key b' b (Ne.symm hbb) u' hu')
    have hxy2 : infDist y (C b') ≤ dist y x := infDist_le_dist_of_mem (key b b' hbb u hu)
    have h3 := dist_triangle_left x y (F.band b.1 (i b) (u, δ b u * s))
    rw [dist_comm y x] at hxy2
    linarith
  have hstrip : ∀ b I, IsOpen I → Convex ℝ I → I.Nonempty →
      IsOpen (strip b I) ∧ HasEulerChar ↥(strip b I) 1 := fun b I hI hIc hIne =>
    F.hasEulerChar_band_strip b.1 (i b) (hlt b) (hle b) (hδ b) (hδpos b) hI hIc hIne
  have hhalf : ∀ v, IsOpen (halfInterval v) ∧ Convex ℝ (halfInterval v) ∧
      (halfInterval v).Nonempty := fun v => by
    cases v <;> exact ⟨isOpen_Ioo, convex_Ioo _ _, nonempty_Ioo.2 (by norm_num)⟩
  let W : Bool × H.crossings → Set S := fun b => strip b (Ioo (-1) 1)
  let T : (Bool × H.crossings) × Bool → Set S := fun c => strip c.1 (halfInterval c.2)
  have hW := HasEulerChar.iUnion_finset W
    (fun b => (hstrip b _ isOpen_Ioo (convex_Ioo _ _) ⟨0, by norm_num⟩).1) ?_
    (fun b => (hstrip b _ isOpen_Ioo (convex_Ioo _ _) ⟨0, by norm_num⟩).2) Finset.univ
  swap
  · refine fun b b' hbb => Set.disjoint_left.2 ?_
    rintro _ ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩ ⟨⟨u', s'⟩, ⟨hu', hs'⟩, h⟩
    exact hbb (hmeet b b' u s u' s' hu (abs_lt.2 hs) hu' (abs_lt.2 hs') h.symm)
  have hT := HasEulerChar.iUnion_finset T
    (fun c => (hstrip c.1 _ (hhalf c.2).1 (hhalf c.2).2.1 (hhalf c.2).2.2).1) ?_
    (fun c => (hstrip c.1 _ (hhalf c.2).1 (hhalf c.2).2.1 (hhalf c.2).2.2).2) Finset.univ
  swap
  · rintro ⟨b, v⟩ ⟨b', v'⟩ hcc
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩ ⟨⟨u', s'⟩, ⟨hu', hs'⟩, h⟩
    rw [mem_halfInterval] at hs hs'
    obtain rfl := hmeet b b' u s u' s' hu hs.2 hu' hs'.2 h.symm
    have hw : δ b u' * s' = δ b u * s := (F.eq_of_band_eq h).1
    refine hcc (Prod.ext rfl ?_)
    have hss : 0 < s * s' := by
      refine pos_of_mul_pos_right (a := δ b u * δ b u') ?_
        (mul_pos (hδpos b u hu) (hδpos b u' hu')).le
      rw [mul_mul_mul_comm, hw, ← pow_two]
      exact pow_two_pos_of_ne_zero (mul_ne_zero (hδpos b u hu).ne'
        (right_ne_zero_of_mul hs.1.ne'))
    cases v <;> cases v' <;> simp at hs hs' ⊢ <;> nlinarith [hs.1, hs'.1]
  have hinter : H.complement ∩ ⋃ b ∈ (Finset.univ : Finset (Bool × H.crossings)), W b =
      ⋃ c ∈ (Finset.univ : Finset ((Bool × H.crossings) × Bool)), T c := by
    ext z
    simp only [mem_inter_iff, mem_iUnion, Finset.mem_univ, exists_const]
    constructor
    · rintro ⟨hz, b, ⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      have hs0 : s ≠ 0 := fun h => ((mem_complement_iff b.1).1 hz).1 (by
        simp only [h, mul_zero]
        exact F.core_mem_circleUnion _ _ u)
      obtain ⟨v, hv⟩ := exists_sgn_mul_pos hs0
      exact ⟨(b, v), (u, s), ⟨hu, mem_halfInterval.2 ⟨hv, abs_lt.2 hs⟩⟩, rfl⟩
    · rintro ⟨⟨b, v⟩, ⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      rw [mem_halfInterval] at hs
      refine ⟨F.band_mem_complement
        (mul_ne_zero (hδpos b u hu).ne' (right_ne_zero_of_mul hs.1.ne')) ?_,
        b, (u, s), ⟨hu, abs_lt.1 hs.2⟩, rfl⟩
      by_contra hav
      have h1 := (hin b u hu s hs.2).2
      simp only [mem_ofPred_eq] at h1
      have hC : F.band b.1 (i b) (u, δ b u * s) ∈ C b := Or.inl hav
      have h2 := infDist_le_dist_of_mem (x := F.core b.1 (i b) u) hC
      rw [dist_comm] at h2
      linarith [infDist_nonneg (x := F.core b.1 (i b) u) (s := C b)]
  have hcover : H.complement ∪ ⋃ b ∈ (Finset.univ : Finset (Bool × H.crossings)), W b =
      (F.finite_crossings.toFinset : Set S)ᶜ := by
    ext z
    simp only [mem_union, mem_iUnion, Finset.mem_univ, exists_const, Finite.coe_toFinset,
      mem_compl_iff]
    constructor
    · rintro (hz | ⟨b, ⟨u, s⟩, ⟨hu, hs⟩, rfl⟩) hzc
      · exact ((mem_complement_iff true).1 hz).1 ((mem_crossings_iff true).1 hzc).1
      · have h1 := (hin b u hu s (abs_lt.2 hs)).2
        simp only [mem_ofPred_eq] at h1
        have hC : F.band b.1 (i b) (u, δ b u * s) ∈ C b :=
          Or.inl fun hav => hav (Or.inl ((mem_crossings_iff b.1).1 hzc).2)
        have h2 := infDist_le_dist_of_mem (x := F.core b.1 (i b) u) hC
        rw [dist_comm] at h2
        linarith [infDist_nonneg (x := F.core b.1 (i b) u) (s := C b)]
    · intro hzc
      by_cases hz : z ∈ H.complement
      · exact Or.inl hz
      obtain ⟨a, ha⟩ := exists_circleUnion_of_notMem_complement hz
      obtain ⟨j, u, rfl⟩ := F.exists_core_eq ha
      have hu : u ∉ F.times a j := hzc
      obtain ⟨t₀, ht₀, hlt₀, hfree₀⟩ := F.exists_next (hne a j) u false
      simp only [sgn_false] at hlt₀ hfree₀
      obtain ⟨b, hb⟩ : ∃ b : Bool × H.crossings, b = (a, ⟨F.core a j t₀, ht₀⟩) := ⟨_, rfl⟩
      have hb1 : b.1 = a := by rw [hb]
      have htb : F.core b.1 (i b) (t b) = F.core a j t₀ := by rw [ht b, hb]
      obtain rfl : b.1 = a := hb1
      obtain ⟨hij, n, hn⟩ := F.eq_of_core_eq htb
      refine Or.inr ⟨b, (u - n, 0), ⟨⟨by linarith, ?_⟩, by norm_num⟩, ?_⟩
      · by_contra! hge
        have hT : t' b + n ∈ F.times b.1 j := hij ▸ (F.times_add_int n).2 (ht'T b)
        rcases eq_or_lt_of_le (show t' b + n ≤ u by linarith) with h | h
        · exact hu (h ▸ hT)
        · exact hfree₀ _ (by linarith) (by linarith [hlt b]) hT
      · show F.band b.1 (i b) (u - n, δ b (u - n) * 0) = F.band b.1 j (u, 0)
        rw [mul_zero, ← F.band_add_int b.1 (i b) (u - n) 0 n, sub_add_cancel, hij]
  have hmain := (hU.union_of_inter F.isOpen_complement
    (isOpen_biUnion fun b _ => (hstrip b _ isOpen_Ioo (convex_Ioo _ _) ⟨0, by norm_num⟩).1) hW
    (hT.of_homeomorph (Homeomorph.setCongr hinter.symm))).of_homeomorph (Homeomorph.setCongr hcover)
  have h := hmain.unique (hS.hasEulerChar_compl F.finite_crossings.toFinset)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_one] at h
  have hcard : F.finite_crossings.toFinset.card = Fintype.card H.crossings := by
    rw [F.finite_crossings.card_toFinset]
  rw [hcard] at h
  push_cast at h
  simp only [Nat.card_eq_fintype_card]
  linarith

end CurveFrame

end Floer.Heegaard.CurveSystem

end Canon

end
