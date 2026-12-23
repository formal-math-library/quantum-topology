/-
The complement of a ribbon diagram in the cube is connected.
-/
import Canon.Lemmas.Manifold.SmallImages
import Canon.Lemmas.RibbonGraph.OpenCube
import Canon.Lemmas.RibbonGraph.Surface.SquareTube
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit

/-!
# The complement of a diagram in the cube

Finitely many squares and curves do not disconnect the cube.

## Main results

* `RibbonGraphB.isPreconnected_diff_of_local`: a closed set with dense complement that nowhere
  separates locally does not separate.
* `RibbonGraphB.Diagram.dense_compl_support`: a diagram has no interior.
* `RibbonGraphB.Diagram.isPreconnected_diff_support`: an open set between the cube without a
  diagram and the cube is connected.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Topology

noncomputable section

universe v u

namespace RibbonGraphB

/-- A closed set with dense complement that near each of its points in an open connected set does
not separate does not separate this set. -/
theorem isPreconnected_diff_of_local {X : Type*} [TopologicalSpace X] {U Γ : Set X}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hΓ : IsClosed Γ) (hd : Dense Γᶜ)
    (hloc : ∀ x ∈ U ∩ Γ, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPreconnected (V \ Γ)) :
    IsPreconnected (U \ Γ) := by
  rintro u v hu hv hcov ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  by_contra hne
  have hdisj : ∀ x ∈ U \ Γ, x ∈ u → x ∉ v := fun x hx h h' => hne ⟨x, hx, h, h'⟩
  -- the sets with the points of the closed set added
  let ext : Set X → Set X := fun w =>
    w ∩ (U \ Γ) ∪ ⋃₀ {V | IsOpen V ∧ V ⊆ U ∧ V \ Γ ⊆ w}
  have hext : ∀ w, IsOpen w → IsOpen (ext w) := fun w hw =>
    (hw.inter (hU.sdiff hΓ)).union (isOpen_sUnion fun V hV => hV.1)
  have hout : ∀ w, ∀ x ∈ ext w, x ∉ Γ → x ∈ w := by
    rintro w x (hx | ⟨V, ⟨-, -, hV⟩, hx⟩) hxΓ
    exacts [hx.1, hV ⟨hx, hxΓ⟩]
  have hcov' : U ⊆ ext u ∪ ext v := by
    intro x hx
    by_cases hxΓ : x ∈ Γ
    · obtain ⟨V, hV, hxV, hVU, hVc⟩ := hloc x ⟨hx, hxΓ⟩
      have hVd : ∀ y ∈ V \ Γ, y ∈ u → y ∉ v := fun y hy => hdisj y ⟨hVU hy.1, hy.2⟩
      have hVcov : V \ Γ ⊆ u ∪ v := fun y hy => hcov ⟨hVU hy.1, hy.2⟩
      by_cases hu' : ((V \ Γ) ∩ u).Nonempty
      · refine Or.inl (Or.inr ⟨V, ⟨hV, hVU, fun y hy => (hVcov hy).resolve_right fun hyv => ?_⟩,
          hxV⟩)
        obtain ⟨z, hz, hzu, hzv⟩ := hVc u v hu hv hVcov hu' ⟨y, hy, hyv⟩
        exact hVd z hz hzu hzv
      · exact Or.inr (Or.inr ⟨V, ⟨hV, hVU, fun y hy =>
          (hVcov hy).resolve_left fun hyu => hu' ⟨y, hy, hyu⟩⟩, hxV⟩)
    · exact (hcov ⟨hx, hxΓ⟩).imp (fun h => Or.inl ⟨h, hx, hxΓ⟩) fun h => Or.inl ⟨h, hx, hxΓ⟩
  obtain ⟨x, hxU, hxu, hxv⟩ := hUc _ _ (hext u hu) (hext v hv) hcov'
    ⟨a, ha.1, Or.inl ⟨hau, ha⟩⟩ ⟨b, hb.1, Or.inl ⟨hbv, hb⟩⟩
  obtain ⟨y, ⟨⟨hyU, hyu⟩, hyv⟩, hy⟩ := hd.inter_open_nonempty (U ∩ ext u ∩ ext v)
    ((hU.inter (hext u hu)).inter (hext v hv)) ⟨x, ⟨hxU, hxu⟩, hxv⟩
  exact hdisj y ⟨hyU, hy⟩ (hout u y hyu hy) (hout v y hyv hy)

/-- An open convex set of space without countably many smooth curves is connected. -/
theorem isPreconnected_convex_diff_curves {ι : Type*} [Countable ι] {γ : ι → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (D : ι → Set ℝ) {B : Set (ℝ × ℝ × ℝ)} (hB : IsOpen B)
    (hBc : Convex ℝ B) :
    IsPreconnected (B \ ⋃ i, γ i '' D i) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hcone : Dense (⋃ k : ι × Bool, (fun q : ℝ × ℝ =>
      (if k.2 then b else a) + q.2 • (γ k.1 q.1 - (if k.2 then b else a))) '' univ)ᶜ := by
    refine Skein.dense_compl_iUnion_image_of_contDiffOn (fun _ => isOpen_univ) (fun k => ?_)
      (by simp)
    refine (ContDiff.of_le ?_ (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
    exact contDiff_const.add
      (contDiff_snd.smul (((hγ k.1).comp contDiff_fst).sub contDiff_const))
  obtain ⟨w, hwB, hw⟩ := hcone.inter_open_nonempty B hB ⟨a, ha.1⟩
  have hseg : ∀ e : Bool, segment ℝ (if e then b else a) w ⊆ B \ ⋃ i, γ i '' D i := by
    intro e p hp
    have hpe : (if e then b else a) ∈ B \ ⋃ i, γ i '' D i := by
      cases e <;> [exact ha; exact hb]
    refine ⟨hBc.segment_subset hpe.1 hwB hp, fun hpΓ => ?_⟩
    rw [segment_eq_image'] at hp
    obtain ⟨θ, ⟨hθ0, -⟩, rfl⟩ := hp
    obtain ⟨i, s, hs, e'⟩ := mem_iUnion.1 hpΓ |>.imp fun i h => h
    rcases hθ0.eq_or_lt with rfl | hθ
    · simp only [zero_smul, add_zero] at e'
      exact hpe.2 (mem_iUnion.2 ⟨i, s, hs, e'⟩)
    · refine hw (mem_iUnion.2 ⟨(i, e), (s, θ⁻¹), mem_univ _, ?_⟩)
      show (if e then b else a) + θ⁻¹ • (γ i s - (if e then b else a)) = w
      rw [e', add_sub_cancel_left, inv_smul_smul₀ hθ.ne', add_sub_cancel]
  exact ⟨segment ℝ a w ∪ segment ℝ b w, union_subset (hseg false) (hseg true),
    Or.inl (left_mem_segment ℝ a w), Or.inr (left_mem_segment ℝ b w),
    IsPreconnected.union w (right_mem_segment ℝ a w) (right_mem_segment ℝ b w)
      (convex_segment a w).isPreconnected (convex_segment b w).isPreconnected⟩

/-- The open box over the enlarged unit square without the square is connected. -/
theorem isPreconnected_box_diff_square {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (Ioo (-δ) (1 + δ) ×ˢ (Ioo (-δ) (1 + δ) ×ˢ Ioo (-δ) δ) \
      flatSquare '' unitSquare) := by
  set B : Set (ℝ × ℝ × ℝ) := Ioo (-δ) (1 + δ) ×ˢ (Ioo (-δ) (1 + δ) ×ˢ Ioo (-δ) δ) with hB
  have hBc : Convex ℝ B := (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))
  -- six convex parts
  let A : Bool → Set (ℝ × ℝ × ℝ) := fun s => B ∩ {p | if s then 0 < p.2.2 else p.2.2 < 0}
  have hA : ∀ s, Convex ℝ (A s) := fun s => hBc.inter (by
    cases s
    · exact convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    · exact convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
  let side : Fin 4 → Set (ℝ × ℝ × ℝ) := ![B ∩ {p | p.1 < 0}, B ∩ {p | 1 < p.1},
    B ∩ {p | p.2.1 < 0}, B ∩ {p | 1 < p.2.1}]
  have hside : ∀ k, Convex ℝ (side k) := fun k => by
    fin_cases k
    · exact hBc.inter (convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
    · exact hBc.inter (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 1)
    · exact hBc.inter (convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
    · exact hBc.inter (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 1)
  let pt : Fin 4 → ℝ → ℝ × ℝ × ℝ := fun k t => ![(-δ / 2, 1 / 2, t), (1 + δ / 2, 1 / 2, t),
    (1 / 2, -δ / 2, t), (1 / 2, 1 + δ / 2, t)] k
  have hpt : ∀ k t, |t| < δ → pt k t ∈ side k := by
    intro k t ht
    rw [abs_lt] at ht
    fin_cases k <;>
      · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp [pt] <;> linarith
  have hptA : ∀ k, pt k (δ / 2) ∈ A true ∧ pt k (-δ / 2) ∈ A false := fun k => by
    have h : ∀ t, |t| < δ → pt k t ∈ B := fun t ht => by
      have := hpt k t ht
      fin_cases k <;> exact this.1
    refine ⟨⟨h _ (by rw [abs_of_pos] <;> linarith), ?_⟩,
      h _ (by rw [abs_of_neg] <;> linarith), ?_⟩ <;> fin_cases k <;> simp [pt] <;> linarith
  have hstep : ∀ k, IsPreconnected (A true ∪ side k ∪ A false) := fun k =>
    IsPreconnected.union (pt k (-δ / 2))
      (Or.inr (hpt k _ (by rw [abs_of_neg] <;> linarith))) (hptA k).2
      (IsPreconnected.union (pt k (δ / 2)) (hptA k).1
        (hpt k _ (by rw [abs_of_pos] <;> linarith)) (hA true).isPreconnected
        (hside k).isPreconnected) (hA false).isPreconnected
  have e : B \ flatSquare '' unitSquare = ⋃ k, (A true ∪ side k ∪ A false) := by
    ext ⟨x, y, t⟩
    constructor
    · rintro ⟨hp, hK⟩
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact mem_iUnion.2 ⟨0, Or.inr ⟨hp, ht⟩⟩
      · by_cases h1 : x < 0
        · exact mem_iUnion.2 ⟨0, Or.inl (Or.inr ⟨hp, h1⟩)⟩
        by_cases h2 : 1 < x
        · exact mem_iUnion.2 ⟨1, Or.inl (Or.inr ⟨hp, h2⟩)⟩
        by_cases h3 : y < 0
        · exact mem_iUnion.2 ⟨2, Or.inl (Or.inr ⟨hp, h3⟩)⟩
        by_cases h4 : 1 < y
        · exact mem_iUnion.2 ⟨3, Or.inl (Or.inr ⟨hp, h4⟩)⟩
        · exact absurd ⟨(x, y), ⟨⟨le_of_not_gt h1, le_of_not_gt h2⟩, le_of_not_gt h3,
            le_of_not_gt h4⟩, rfl⟩ hK
      · exact mem_iUnion.2 ⟨0, Or.inl (Or.inl ⟨hp, ht⟩)⟩
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      have hn : ∀ q ∈ unitSquare, flatSquare q ∉ A true ∧ flatSquare q ∉ A false ∧
          ∀ k, flatSquare q ∉ side k := by
        rintro q ⟨⟨q1, q2⟩, q3, q4⟩
        refine ⟨fun h => ?_, fun h => ?_, fun k h => ?_⟩
        · simpa [A, flatSquare] using h.2
        · simpa [A, flatSquare] using h.2
        · fin_cases k <;> simp [side, flatSquare] at h <;> linarith [h.2]
      refine ⟨?_, ?_⟩
      · rcases hk with (hk | hk) | hk
        · exact hk.1
        · fin_cases k <;> exact hk.1
        · exact hk.1
      · rintro ⟨q, hq, hqe⟩
        rcases hk with (hk | hk) | hk <;> rw [← hqe] at hk
        exacts [(hn q hq).1 hk, (hn q hq).2.2 k hk, (hn q hq).2.1 hk]
  rw [e]
  exact isPreconnected_iUnion ⟨pt 0 (δ / 2), mem_iInter.2 fun k => Or.inl (Or.inl (hptA 0).1)⟩
    hstep

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B)

/-- A diagram has no interior. -/
theorem dense_compl_support : Dense (D.support)ᶜ := by
  let f : Fin D.graph.ribbons ⊕ Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ :=
    Sum.elim (fun r q => D.strand r q.1) D.plaque
  have h : Dense (⋃ i, f i '' univ)ᶜ := by
    refine Skein.dense_compl_iUnion_image_of_contDiffOn (fun _ => isOpen_univ) (fun i => ?_)
      (by simp)
    refine (ContDiff.of_le ?_ (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
    rcases i with r | c
    exacts [(D.strand_contDiff r).comp contDiff_fst, D.plaque_contDiff c]
  refine h.mono (compl_subset_compl.2 ?_)
  rintro p (hp | hp) <;> obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hp |>.imp fun i h => h
  · exact mem_iUnion.2 ⟨.inl i, (s, 0), mem_univ _, rfl⟩
  · exact mem_iUnion.2 ⟨.inr i, s, mem_univ _, rfl⟩

/-- The squares of the coupons do not disconnect the cube. -/
theorem isPreconnected_openCube_diff_plaques :
    _root_.IsPreconnected (openCube \ ⋃ c, D.plaque c '' unitSquare) := by
  have hc : ∀ c, IsCompact (D.plaque c '' unitSquare) := fun c =>
    (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous
  have hcube : Convex ℝ openCube := by
    have : openCube = Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
      ext p
      simp [openCube, openSquare, and_assoc]
    rw [this]
    exact (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))
  refine isPreconnected_diff_of_local isOpen_openCube hcube.isPreconnected
    (isClosed_iUnion_of_finite fun c => (hc c).isClosed)
    (D.dense_compl_support.mono (compl_subset_compl.2 subset_union_right)) ?_
  rintro x ⟨hx, hxc⟩
  obtain ⟨c, q₀, hq₀, rfl⟩ := mem_iUnion.1 hxc |>.imp fun c h => h
  let O : Set (ℝ × ℝ × ℝ) :=
    openCube \ ⋃ c' : {c' // c' ≠ c}, D.plaque c'.1 '' unitSquare
  have hsub : D.plaque c '' unitSquare ⊆ O := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨D.plaque_mem_openCube c q hq, fun h => ?_⟩
    obtain ⟨⟨c', hc'⟩, q', hq', e⟩ := mem_iUnion.1 h |>.imp fun c h => h
    exact hc' (D.plaque_injective c' c q' q hq' hq e).1
  obtain ⟨Φ, V, hΦ, hV, hflatV, hΦi, hΦO, hΦd, hflat⟩ := exists_squareTube (D.plaque_contDiff c)
    (D.plaque_immersion c) (fun q hq q' hq' e => (D.plaque_injective c c q q' hq hq' e).2)
    (isOpen_openCube.sdiff (isClosed_iUnion_of_finite fun c' : {c' // c' ≠ c} => (hc c'.1).isClosed)) hsub
  have hK : IsCompact (flatSquare '' unitSquare) := (isCompact_Icc.prod isCompact_Icc).image
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  obtain ⟨δ, hδ, hsubV⟩ := hK.exists_cthickening_subset_open hV (by
    rintro _ ⟨q, hq, rfl⟩
    exact hflatV q hq)
  set P : Set (ℝ × ℝ × ℝ) := Ioo (-δ) (1 + δ) ×ˢ (Ioo (-δ) (1 + δ) ×ˢ Ioo (-δ) δ) with hP
  have hPV : P ⊆ V := by
    rintro ⟨a, b, t⟩ ⟨⟨a1, a2⟩, ⟨b1, b2⟩, t1, t2⟩
    refine hsubV (mem_cthickening_of_dist_le _ (flatSquare (max 0 (min 1 a), max 0 (min 1 b))) δ _
      ⟨_, ⟨clamp_mem a, clamp_mem b⟩, rfl⟩ ?_)
    simp only [flatSquare, Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
    exact ⟨abs_sub_clamp_le hδ.le a1.le a2.le, abs_sub_clamp_le hδ.le b1.le b2.le,
      abs_le.2 ⟨t1.le, t2.le⟩⟩
  have hKP : flatSquare '' unitSquare ⊆ P := by
    rintro _ ⟨q, ⟨⟨a1, a2⟩, b1, b2⟩, rfl⟩
    simp only [hP, flatSquare, mem_prod, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, hδ⟩
  have hPo : IsOpen P := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have himg : IsOpen (Φ '' P) := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨e, hpe, hee, -⟩ := exists_localInverse_space hΦ (hΦd p (hPV hp))
    refine mem_of_superset ((e.isOpen_image_of_subset_source (hPo.inter e.open_source)
      inter_subset_right).mem_nhds ⟨p, ⟨hp, hpe⟩, hee p hpe⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.1, (hee z hz.2).symm⟩
  refine ⟨Φ '' P, himg, ⟨flatSquare q₀, hKP ⟨q₀, hq₀, rfl⟩, hflat q₀⟩,
    image_subset_iff.2 fun p hp => (hΦO (hPV hp)).1, ?_⟩
  have e : Φ '' P \ (⋃ c, D.plaque c '' unitSquare) = Φ '' (P \ flatSquare '' unitSquare) := by
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hy⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      rintro ⟨q, hq, rfl⟩
      exact hy (mem_iUnion.2 ⟨c, q, hq, (hflat q).symm⟩)
    · rintro ⟨p, ⟨hp, hpK⟩, rfl⟩
      refine ⟨mem_image_of_mem Φ hp, fun hy => ?_⟩
      obtain ⟨c', hy⟩ := mem_iUnion.1 hy
      by_cases hc' : c' = c
      · subst hc'
        obtain ⟨q, hq, e⟩ := hy
        exact hpK ⟨q, hq, hΦi (hflatV q hq) (hPV hp) ((hflat q).trans e)⟩
      · exact (hΦO (hPV hp)).2 (mem_iUnion.2 ⟨⟨c', hc'⟩, hy⟩)
  rw [e]
  exact (isPreconnected_box_diff_square hδ).image Φ hΦ.continuous.continuousOn

/-- **The complement of a diagram in the cube is connected**, and so is every set between it
and the cube. -/
theorem isPreconnected_diff_support {W : Set (ℝ × ℝ × ℝ)} (hW : openCube \ D.support ⊆ W)
    (hW' : W ⊆ openCube) : _root_.IsPreconnected W := by
  have hc : ∀ r, IsCompact (D.strand r '' Icc 0 1) := fun r =>
    isCompact_Icc.image (D.strand_contDiff r).continuous
  have hsp : IsClosed (⋃ c, D.plaque c '' unitSquare) := isClosed_iUnion_of_finite fun c =>
    ((isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous).isClosed
  have h : _root_.IsPreconnected (openCube \ D.support) := by
    have e : openCube \ D.support =
        (openCube \ ⋃ c, D.plaque c '' unitSquare) \ ⋃ r, D.strand r '' Icc 0 1 := by
      rw [Diagram.support, union_comm, ← Set.sdiff_sdiff]
    rw [e]
    refine isPreconnected_diff_of_local (isOpen_openCube.sdiff hsp)
      D.isPreconnected_openCube_diff_plaques
      (isClosed_iUnion_of_finite fun r => (hc r).isClosed)
      (D.dense_compl_support.mono (compl_subset_compl.2 subset_union_left)) ?_
    rintro x ⟨hx, -⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_openCube.sdiff hsp) x hx
    exact ⟨ball x r, isOpen_ball, mem_ball_self hr, hsub,
      isPreconnected_convex_diff_curves D.strand_contDiff _ isOpen_ball (convex_ball x r)⟩
  exact h.subset_closure hW fun x hx =>
    D.dense_compl_support.open_subset_closure_inter isOpen_openCube (hW' hx)

end Diagram

end RibbonGraphB

end
