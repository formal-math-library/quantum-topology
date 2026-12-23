/-
Surgery along given necks can always be done.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Published5.InjectiveChart
import Canon.Published5.RicciSurgery.Capped

/-!
# Existence of the manifold after surgery

* `Published5.exists_isCapped`: for disjoint necks in a three-manifold and an open part that ends at
  their middle spheres and contains their outer halves, some manifold is obtained from this part by
  gluing in balls.

The balls are placed in `ℝ³` with disjoint closures, and their union is glued to the part that is
kept along the outer halves of the necks.
-/

open Set Metric TopologicalSpace Topology Filter
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Published5

open RicciSurgery Manifold

/-- Countably many points of a non-trivial normed space have pairwise distances at least `r`. -/
theorem exists_separated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (ι : Type*) [Countable ι] (r : ℝ) : ∃ p : ι → E, Pairwise fun i j => r ≤ dist (p i) (p j) := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  obtain ⟨v, hv⟩ := exists_norm_eq E (abs_nonneg r)
  refine ⟨fun i => (f i : ℝ) • v, fun i j hij => ?_⟩
  have h1 : (1 : ℝ) ≤ |(f i : ℝ) - f j| := by
    have := Int.one_le_abs (sub_ne_zero.2 fun h => hij (hf (Int.ofNat_inj.1 h) : i = j) :
      (f i : ℤ) - f j ≠ 0)
    exact_mod_cast this
  change r ≤ dist ((f i : ℝ) • v) ((f j : ℝ) • v)
  rw [dist_eq_norm, ← sub_smul, norm_smul, hv, Real.norm_eq_abs]
  exact (le_abs_self r).trans (le_mul_of_one_le_left (abs_nonneg r) h1)

/-- Translations are diffeomorphisms. -/
def translation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E) :
    E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toEquiv := Equiv.addLeft a
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- For disjoint necks in a three-manifold and an open part that ends at their middle spheres and
contains their outer halves, some manifold is obtained from this part by gluing in balls. -/
theorem exists_isCapped {ι : Type*} [Countable ι] {ρ : ℝ} (hρ : 1 < ρ)
    {e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (het : ∀ i, (e i).target = ball 0 ρ \ closedBall 0 ρ⁻¹)
    (hd : Pairwise fun i j => Disjoint (e i).source (e j).source) {K : Opens M}
    (hK : ∀ i, ∀ x ∈ (e i).source, x ∈ K ↔ 1 < ‖e i x‖)
    (hf : frontier (K : Set M) = ⋃ i, (e i).source ∩ e i ⁻¹' sphere 0 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N) (φ : K → N)
      (c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))), IsCapped ρ e φ c := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, id, isEmptyElim,
      hρ, he, het, hd, hK, hf, (Diffeomorph.refl _ _ _).isLocalDiffeomorph, Function.injective_id,
      isEmptyElim, isEmptyElim, isEmptyElim, by rw [range_id, compl_univ, iUnion_of_empty]⟩
  obtain ⟨p, hp⟩ := exists_separated (E := EuclideanSpace ℝ (Fin 3)) ι (2 * ρ)
  have hpi {b : EuclideanSpace ℝ (Fin 3)} {i j : ι} (hi : b ∈ ball (p i) ρ)
    (hj : b ∈ ball (p j) ρ) :
      i = j := by
    by_contra hij
    have h1 := dist_triangle_left (p i) (p j) b
    rw [mem_ball] at hi hj
    linarith [hp hij]
  -- points of the outer halves, from their coordinates
  have hshell {i : ι} {y : EuclideanSpace ℝ (Fin 3)} (h1 : 1 < ‖y‖) (h2 : ‖y‖ < ρ) :
      y ∈ (e i).target := by
    rw [het]
    refine ⟨mem_ball_zero_iff.2 h2, fun hle => ?_⟩
    rw [mem_closedBall_zero_iff] at hle
    exact absurd (h1.trans_le hle) (not_lt.2 (inv_le_one_of_one_le₀ hρ.le))
  have hKmem {i : ι} {y : EuclideanSpace ℝ (Fin 3)} (h1 : 1 < ‖y‖) (h2 : ‖y‖ < ρ) :
      (e i).symm y ∈ K := by
    rw [hK i _ ((e i).map_target (hshell h1 h2)), (e i).right_inv (hshell h1 h2)]
    exact h1
  let B : Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨⋃ i, ball (p i) ρ, isOpen_iUnion fun _ => isOpen_ball⟩
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3))
    (show (0 : ℝ) ≤ (1 + ρ) / 2 by linarith)
  let k₀ : K := ⟨(e i₀).symm v, hKmem (by linarith) (by linarith)⟩
  let σ : B → K := fun b =>
    if h : ∃ i, (b : EuclideanSpace ℝ (Fin 3)) ∈ ball (p i) ρ ∧
        1 < ‖(b : EuclideanSpace ℝ (Fin 3)) - p i‖ then
      ⟨(e h.choose).symm (b - p h.choose),
        hKmem h.choose_spec.2 (mem_ball_iff_norm.1 h.choose_spec.1)⟩
    else k₀
  have hσ (b : B) (i : ι) (hb : (b : EuclideanSpace ℝ (Fin 3)) ∈ ball (p i) ρ)
      (h1 : 1 < ‖(b : EuclideanSpace ℝ (Fin 3)) - p i‖) : (σ b : M) = (e i).symm (b - p i) := by
    have h : ∃ i, (b : EuclideanSpace ℝ (Fin 3)) ∈ ball (p i) ρ ∧
        1 < ‖(b : EuclideanSpace ℝ (Fin 3)) - p i‖ := ⟨i, hb, h1⟩
    simp only [σ, dif_pos h]
    rw [hpi h.choose_spec.1 hb]
  let V : ι → Set B := fun i => {b | (b : EuclideanSpace ℝ (Fin 3)) ∈ ball (p i) ρ ∧
    1 < ‖(b : EuclideanSpace ℝ (Fin 3)) - p i‖}
  have hV (i : ι) : IsOpen (V i) := (isOpen_ball.preimage continuous_subtype_val).inter
    (isOpen_lt continuous_const (continuous_subtype_val.sub continuous_const).norm)
  let U : Opens B := ⟨⋃ i, V i, isOpen_iUnion hV⟩
  have hσt (b : B) (i : ι) (hb : b ∈ V i) :
      (b : EuclideanSpace ℝ (Fin 3)) - p i ∈ (e i).target :=
    hshell hb.2 (mem_ball_iff_norm.1 hb.1)
  have hσi : InjOn σ U := by
    intro b hb b' hb' h
    obtain ⟨i, hi⟩ := mem_iUnion.1 hb
    obtain ⟨j, hj⟩ := mem_iUnion.1 hb'
    have h' : (σ b : M) = σ b' := congrArg Subtype.val h
    rw [hσ b i hi.1 hi.2, hσ b' j hj.1 hj.2] at h'
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) ((e i).map_target (hσt b i hi))
        (h' ▸ (e j).map_target (hσt b' j hj))
    exact Subtype.ext (sub_left_injective ((e i).symm.injOn (hσt b i hi) (hσt b' i hj) h'))
  have hσl (b : B) (hb : b ∈ U) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ σ b := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hb
    refine isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val K _) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (((isLocalDiffeomorph_subtype_val B b).comp _ _
      ((translation (-p i)).isLocalDiffeomorph _)).comp _ _
        (isLocalDiffeomorphAt_chart_symm (he i) ?_)) ?_
    · change -p i + (b : EuclideanSpace ℝ (Fin 3)) ∈ (e i).target
      rw [neg_add_eq_sub]
      exact hσt b i hi
    · filter_upwards [(hV i).mem_nhds hi] with b' hb'
      exact (congrArg (e i).symm (neg_add_eq_sub _ _)).trans (hσ b' i hb'.1 hb'.2).symm
  have hBmem (i : ι) {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < ρ) : p i + y ∈ B :=
    mem_iUnion.2 ⟨i, by rwa [mem_ball_iff_norm, add_sub_cancel_left]⟩
  let b₀ : B := ⟨p i₀ + 0, hBmem i₀ (norm_zero.trans_lt (zero_lt_one.trans hρ))⟩
  have : Nonempty B := ⟨b₀⟩
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt U σ hσi hσl
  have : IsManifold (𝓡 3) ∞ D.Space := OpenGluing.isManifold hD
  have hU (b : B) : b ∈ D.U ↔ ∃ i, b ∈ V i := by
    rw [hDU]
    exact mem_iUnion
  -- a point of an outer half is glued to its coordinates
  have hout {i : ι} {y : EuclideanSpace ℝ (Fin 3)} (h1 : 1 < ‖y‖) (h2 : ‖y‖ < ρ) :
      (⟨p i + y, hBmem i h2⟩ : B) ∈ V i ∧ (σ ⟨p i + y, hBmem i h2⟩ : M) = (e i).symm y := by
    have h3 : (⟨p i + y, hBmem i h2⟩ : B) ∈ V i :=
      ⟨by rwa [mem_ball_iff_norm, add_sub_cancel_left], by rwa [add_sub_cancel_left]⟩
    refine ⟨h3, (hσ _ i h3.1 h3.2).trans ?_⟩
    rw [add_sub_cancel_left]
  have hT : T2Space D.Space := by
    refine D.t2Space fun b y hb hy => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 b.2
    have hb1 : ‖(b : EuclideanSpace ℝ (Fin 3)) - p i‖ ≤ 1 :=
      not_lt.1 fun h1 => hb ((hU b).2 ⟨i, hi, h1⟩)
    obtain ⟨r, h1r, hrρ⟩ := exists_between hρ
    have hS : IsClosed ((e i).symm '' (closedBall 0 r \ ball 0 1)) := by
      refine (((isCompact_closedBall 0 r).diff isOpen_ball).image_of_continuousOn
        ((e i).continuousOn_symm.mono fun w hw => ?_)).isClosed
      rw [het]
      refine ⟨closedBall_subset_ball hrρ hw.1, fun h => ?_⟩
      rw [mem_closedBall_zero_iff] at h
      exact hw.2 (mem_ball_zero_iff.2 (h.trans_lt (inv_lt_one_of_one_lt₀ hρ)))
    refine ⟨Subtype.val ⁻¹' ball (p i) r, Subtype.val ⁻¹'
      ((e i).symm '' (closedBall 0 r \ ball 0 1))ᶜ,
      isOpen_ball.preimage continuous_subtype_val, hS.isOpen_compl.preimage continuous_subtype_val,
      mem_ball_iff_norm.2 (hb1.trans_lt h1r), ?_, fun z hz hzU hzB => ?_⟩
    · rintro ⟨w, hw, hwy⟩
      have hwρ : ‖w‖ < ρ := (mem_closedBall_zero_iff.1 hw.1).trans_lt hrρ
      have hwt : w ∈ (e i).target := by
        rw [het]
        refine ⟨mem_ball_zero_iff.2 hwρ, fun h => ?_⟩
        rw [mem_closedBall_zero_iff] at h
        exact hw.2 (mem_ball_zero_iff.2 (h.trans_lt (inv_lt_one_of_one_lt₀ hρ)))
      have h1 := (hK i y (hwy ▸ (e i).map_target hwt)).1 y.2
      rw [← hwy, (e i).right_inv hwt] at h1
      refine hy ?_
      rw [← SetLike.mem_coe, hDV]
      exact ⟨_, mem_iUnion.2 ⟨i, (hout h1 hwρ).1⟩, Subtype.ext ((hout h1 hwρ).2.trans hwy)⟩
    · obtain ⟨j, hj⟩ := (hU z).1 hzU
      obtain rfl : i = j := hpi (ball_subset_ball hrρ.le hz) hj.1
      rw [hDσ] at hzB
      refine hzB ⟨_, ⟨?_, ?_⟩, (hσ z i hj.1 hj.2).symm⟩
      · exact mem_closedBall_zero_iff.2 (mem_ball_iff_norm.1 hz).le
      · exact fun h => (mem_ball_zero_iff.1 h).not_gt hj.2
  -- the balls in the new manifold
  let incl : EuclideanSpace ℝ (Fin 3) → B := fun y => if h : y ∈ B then ⟨y, h⟩ else b₀
  have hincl {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ B) : incl y = ⟨y, hy⟩ := dif_pos hy
  have hinclD {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ B) :
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ incl y := by
    refine isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val B _) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph y) ?_
    filter_upwards [B.isOpen.mem_nhds hy] with z hz
    exact (congrArg Subtype.val (hincl hz)).symm
  let j : ι → EuclideanSpace ℝ (Fin 3) → D.Space := fun i y => D.inl (incl (p i + y))
  have hj {i : ι} {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < ρ) :
      j i y = D.inl ⟨p i + y, hBmem i hy⟩ := congrArg D.inl (hincl _)
  have hc (i : ι) := exists_chart_of_injOn (N := D.Space) (isOpen_ball (x := 0) (ε := ρ)) (j := j i)
    (fun y => ((((translation (p i)).isLocalDiffeomorph _).comp _ _
      (hinclD (hBmem i (mem_ball_zero_iff.1 y.2)))).comp _ _
        (OpenGluing.isLocalDiffeomorphAt_inl hD _)))
    (fun y hy y' hy' h => by
      rw [hj (mem_ball_zero_iff.1 hy), hj (mem_ball_zero_iff.1 hy')] at h
      exact add_left_cancel (congrArg Subtype.val (D.inl_injective h)))
  choose c hcA hct hcs hcsymm hcj using hc
  -- a point of a closed unit ball is not in the part that is kept
  have hin {i : ι} {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) : j i y ∉ range D.inr := by
    rintro ⟨k, hk⟩
    rw [hj (hy.trans_lt hρ)] at hk
    obtain ⟨i', hi'⟩ := (hU _).1 (D.inl_eq_inr_iff.1 hk.symm).1
    obtain rfl : i' = i := hpi hi'.1 (by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      exact hy.trans_lt hρ)
    have := hi'.2
    rw [add_sub_cancel_left] at this
    exact hy.not_gt this
  refine ⟨D.Space, inferInstance, hT, inferInstance, inferInstance, D.inr, c, hρ, he, het,
    hd, hK, hf,
    OpenGluing.isLocalDiffeomorphAt_inr hD, D.inr_injective, hcA, hct, fun i x hx => ?_, ?_⟩
  · have h1 := (hK i x hx).1 x.2
    have h2 : ‖e i x‖ < ρ := by
      have := (e i).map_source hx
      rw [het] at this
      exact mem_ball_zero_iff.1 this.1
    have h3 : D.inr x = j i (e i x) := by
      rw [hj h2, ← D.inr_σ ((hU _).2 ⟨i, (hout h1 h2).1⟩), hDσ]
      exact congrArg D.inr (Subtype.ext ((hout h1 h2).2.trans ((e i).left_inv hx)).symm)
    rw [h3, hcs]
    exact ⟨mem_image_of_mem _ (mem_ball_zero_iff.2 h2), hcj i _ (mem_ball_zero_iff.2 h2)⟩
  · refine Subset.antisymm (fun q hq => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨b | k, rfl⟩ := D.surjective_proj q
      · obtain ⟨i, hi⟩ := mem_iUnion.1 b.2
        have hbU : b ∉ D.U := fun h => hq ⟨_, D.inr_σ h⟩
        have hb1 : ‖(b : EuclideanSpace ℝ (Fin 3)) - p i‖ ≤ 1 :=
          not_lt.1 fun h1 => hbU ((hU b).2 ⟨i, hi, h1⟩)
        have hbj : j i (b - p i) = D.inl b := by
          rw [hj (hb1.trans_lt hρ)]
          exact congrArg D.inl (Subtype.ext (add_sub_cancel _ _))
        have hb2 := mem_ball_zero_iff.2 (hb1.trans_lt hρ)
        refine mem_iUnion.2 ⟨i, ?_, ?_⟩
        · rw [hcs]
          exact ⟨_, hb2, hbj⟩
        · rw [mem_preimage]
          change c i (D.inl b) ∈ _
          rw [← hbj, hcj i _ hb2]
          exact mem_closedBall_zero_iff.2 hb1
      · exact absurd ⟨k, rfl⟩ hq
    · rintro q ⟨hq, hq1⟩
      rw [hcs] at hq
      obtain ⟨y, hy, rfl⟩ := hq
      rw [mem_preimage, hcj i y hy, mem_closedBall_zero_iff] at hq1
      exact hin hq1

end Published5
