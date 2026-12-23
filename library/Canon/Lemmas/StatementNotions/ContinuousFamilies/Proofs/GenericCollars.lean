import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.Collar
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Proofs.DualCells
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generic collars

Finitely many piecewise-linear functions on a compact manifold are shifted by constants.  For almost
all shifts the boundary has a collar along whose fibres it does not change which of the shifted
functions are largest: the level sets of the maximum meet the boundary transversally.

## Main results

* `PLTopology.exists_isFull_leaders`: generic collars exist.
-/

open Set Filter Topology MeasureTheory PLBlob
open scoped Manifold

noncomputable section

namespace PLTopology

section Directions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The directions in which those of the affine functions `A` that agree at `p` change alike. -/
def directions (A : Finset (E →ᵃ[ℝ] ℝ)) (p : E) : Submodule ℝ E where
  carrier := {w | ∀ a ∈ A, ∀ b ∈ A, a p = b p → a.linear w = b.linear w}
  add_mem' h h' a ha b hb hab := by
    rw [map_add, map_add, h a ha b hb hab, h' a ha b hb hab]
  zero_mem' a _ b _ _ := by rw [map_zero, map_zero]
  smul_mem' c w h a ha b hb hab := by rw [map_smul, map_smul, h a ha b hb hab]

/-- **Almost all shifts are generic.**  If the shifted values of affine functions agree at a point,
then they change independently along the directions in which the functions `A` do not separate. -/
theorem ae_forall_exists_mem_directions [Fintype ι] (A : Finset (E →ᵃ[ℝ] ℝ)) :
    ∀ᵐ θ : ι → ℝ, ∀ (p : E) (α : ι → A) (I : Set ι) (s : ℝ), (∀ i ∈ I, (α i).1 p + θ i = s) →
      ∀ c : ι → ℝ, ∃ w ∈ directions A p, ∃ t, ∀ i ∈ I, c i = (α i).1.linear w + t := by
  let R (d : Set (A × A) × (ι → A) × Set ι) : Submodule ℝ (ι → ℝ) :=
    { carrier := {c | ∃ w : E, (∀ z ∈ d.1, z.1.1.linear w = z.2.1.linear w) ∧
        ∃ t, ∀ i ∈ d.2.2, c i = (d.2.1 i).1.linear w + t}
      add_mem' := by
        rintro c c' ⟨w, hw, t, ht⟩ ⟨w', hw', t', ht'⟩
        refine ⟨w + w', fun z hz ↦ by rw [map_add, map_add, hw z hz, hw' z hz], t + t',
          fun i hi ↦ ?_⟩
        rw [Pi.add_apply, ht i hi, ht' i hi, map_add]
        ring
      zero_mem' := ⟨0, fun z _ ↦ by rw [map_zero, map_zero], 0, fun i _ ↦ by simp⟩
      smul_mem' := by
        rintro r c ⟨w, hw, t, ht⟩
        refine ⟨r • w, fun z hz ↦ by rw [map_smul, map_smul, hw z hz], r * t, fun i hi ↦ ?_⟩
        rw [Pi.smul_apply, ht i hi, map_smul, smul_eq_mul, smul_eq_mul]
        ring }
  have key (d : Set (A × A) × (ι → A) × Set ι) : ∀ᵐ θ : ι → ℝ, (∃ u : E,
      (∀ z ∈ d.1, z.1.1 u = z.2.1 u) ∧ ∃ s, ∀ i ∈ d.2.2, (d.2.1 i).1 u + θ i = s) → R d = ⊤ := by
    by_cases hR : R d = ⊤
    · exact .of_forall fun _ _ ↦ hR
    by_cases h : ∃ (θ : ι → ℝ) (u : E), (∀ z ∈ d.1, z.1.1 u = z.2.1 u) ∧
        ∃ s, ∀ i ∈ d.2.2, (d.2.1 i).1 u + θ i = s
    · obtain ⟨θ₀, u₀, hu₀, s₀, hs₀⟩ := h
      refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume (.mk' θ₀ (R d)) fun h ↦
        hR (by rw [← AffineSubspace.direction_mk' θ₀ (R d), h, AffineSubspace.direction_top]))
      intro θ hθ
      obtain ⟨⟨u, hu, s, hs⟩, -⟩ := Classical.not_imp.1 hθ
      have hl (a : E →ᵃ[ℝ] ℝ) : a.linear (u₀ - u) = a u₀ - a u := a.linearMap_vsub u₀ u
      refine (AffineSubspace.mem_mk').2 ⟨u₀ - u, fun z hz ↦ ?_, s - s₀, fun i hi ↦ ?_⟩
      · rw [hl, hl, hu z hz, hu₀ z hz]
      · rw [hl, vsub_eq_sub, Pi.sub_apply]
        linarith [hs i hi, hs₀ i hi]
    · exact .of_forall fun θ hθ ↦ absurd ⟨θ, hθ⟩ h
  filter_upwards [ae_all_iff.2 key] with θ hθ p α I s hs c
  obtain ⟨w, hw, t, ht⟩ : c ∈ R ({z | z.1.1 p = z.2.1 p}, α, I) :=
    hθ ({z | z.1.1 p = z.2.1 p}, α, I) ⟨p, fun _ hz ↦ hz, s, hs⟩ ▸ Submodule.mem_top
  exact ⟨w, fun a ha b hb hab ↦ hw (⟨a, ha⟩, ⟨b, hb⟩) hab, t, ht⟩

/-- Near a point a selection among affine functions changes linearly along these directions. -/
theorem eventually_forall_add_eq [FiniteDimensional ℝ E] {P : Set E} (hP : Convex ℝ P) {f : E → ℝ}
    (hf : ContinuousOn f P) {A : Finset (E →ᵃ[ℝ] ℝ)} (hA : ∀ u ∈ P, ∃ a ∈ A, f u = a u) {p : E}
    (hp : p ∈ P) {a : E →ᵃ[ℝ] ℝ} (ha : a ∈ A) (hpa : f p = a p) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ P, dist u p < δ → ∀ w ∈ directions A p, ‖w‖ < δ → u + w ∈ P →
      f (u + w) = f u + a.linear w := by
  have h1 : ∀ᶠ u in 𝓝[P] p, ∀ b ∈ A, f u = b u → a p = b p := by
    refine (Finset.eventually_all A).2 fun b _ ↦ ?_
    by_cases hb : a p = b p
    · exact .of_forall fun _ _ ↦ hb
    · have h := (hf p hp).sub b.continuous_of_finiteDimensional.continuousWithinAt
      filter_upwards [h.eventually_ne (sub_ne_zero.2 (hpa ▸ hb))] with u hu hub
        using absurd (sub_eq_zero.2 hub) hu
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with δ hδ u hu hup w hw hwε huw
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : u + t • w ∈ P := by
    have := hP.lineMap_mem hu huw ht
    rwa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, add_comm] at this
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      f (u + t • w) - t * a.linear w ∈ A.image fun b : E →ᵃ[ℝ] ℝ ↦ b u := by
    obtain ⟨b, hb, hfb⟩ := hA _ (hseg t ht)
    have hd : dist (u + t • w) p < ε := by
      refine (dist_triangle _ u _).trans_lt ?_
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1]
      linarith [mul_le_of_le_one_left (norm_nonneg w) ht.2, hδ.2]
    refine Finset.mem_image.2 ⟨b, hb, ?_⟩
    rw [hfb, affineMap_add_smul, hw a ha b hb (h2 ⟨hd, hseg t ht⟩ b hb hfb), add_sub_cancel_right]
  have hc : ContinuousOn (fun t : ℝ ↦ f (u + t • w) - t * a.linear w) (Icc 0 1) :=
    (hf.comp (by fun_prop) hseg).sub (by fun_prop)
  have := isPreconnected_Icc.constant_of_mapsTo (Finset.finite_toSet _).isDiscrete hc hval
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero] at this
  linarith

end Directions

/-! ### Charts along which the largest functions do not change -/

variable {k : ℕ} {V : Manifold (k + 1)} {ι T : Type*}

/-- The largest functions only depend on the differences of those among which they are. -/
theorem leaders_subset_of_eq_sub [Finite ι] {h : ι → T → ℝ} {θ : ι → ℝ} {I : Set ι} {p q : T}
    {t : ℝ} (hp : leaders h θ p ⊆ I) (hq : leaders h θ q ⊆ I) (h' : ∀ i ∈ I, h i p = h i q - t) :
    leaders h θ p ⊆ leaders h θ q := fun i hi j ↦ by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j ↦ h j q + θ j
  have h1 := hi j₀
  rw [h' i (hp hi), h' j₀ (hq hj₀)] at h1
  linarith [hj₀ j]

/-- The foot of a point of the half space on the wall. -/
def wallFoot (u : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := Fin.cons 0 (side u)

theorem wallFoot_add {u w : Fin (k + 1) → ℝ} (hw : w 0 = 0) : wallFoot (u + w) = wallFoot u + w :=
  funext fun i ↦ Fin.cases (by simp [wallFoot, hw]) (fun _ ↦ rfl) i

theorem wallFoot_of_eq_zero {u : Fin (k + 1) → ℝ} (hu : u 0 = 0) : wallFoot u = u :=
  funext fun i ↦ Fin.cases hu.symm (fun _ ↦ rfl) i

theorem isPLOn_wallFoot (s : Set (Fin (k + 1) → ℝ)) : IsPLOn wallFoot s :=
  isPLOn_pi fun i ↦ Fin.cases (isPLOn_const 0 s) (fun j ↦ isPLOn_apply j.succ s) i

theorem norm_wallFoot_le (u : Fin (k + 1) → ℝ) : ‖wallFoot u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i ↦ Fin.cases
    (by simp [wallFoot]) (fun j ↦ norm_le_pi_norm u j.succ) i

/-- Linear choices of the directions and of the common change. -/
theorem exists_linearMap_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {W : Submodule ℝ E}
    {I : Set ι} {l : ι → E →ₗ[ℝ] ℝ} (h : ∀ c : ι → ℝ, ∃ w ∈ W, ∃ t, ∀ i ∈ I, c i = l i w + t) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] E, ∀ c, L c ∈ W ∧ ∃ t, ∀ i ∈ I, c i = l i (L c) + t := by
  classical
  let Φ : W × ℝ →ₗ[ℝ] I → ℝ := LinearMap.pi fun i ↦
    (l i ∘ₗ W.subtype ∘ₗ LinearMap.fst ℝ W ℝ) + LinearMap.snd ℝ W ℝ
  obtain ⟨g, hg⟩ := Φ.exists_rightInverse_of_surjective <| LinearMap.range_eq_top.2 fun c ↦ by
    obtain ⟨w, hw, t, ht⟩ := h fun i ↦ if hi : i ∈ I then c ⟨i, hi⟩ else 0
    exact ⟨(⟨w, hw⟩, t), funext fun i ↦ by simpa [Φ] using (ht i i.2).symm⟩
  refine ⟨W.subtype ∘ₗ LinearMap.fst ℝ W ℝ ∘ₗ g ∘ₗ LinearMap.funLeft ℝ ℝ Subtype.val, fun c ↦
    ⟨Submodule.coe_mem _, (g fun i ↦ c i).2, fun i hi ↦ ?_⟩⟩
  exact (congrFun (LinearMap.congr_fun hg fun i : I ↦ c i) ⟨i, hi⟩).symm

theorem wallFoot_mem_halfBox {u : Fin (k + 1) → ℝ} (hu : u ∈ (halfBox k).carrier) :
    wallFoot u ∈ (halfBox k).carrier :=
  mem_halfBox_iff.2 ⟨le_rfl, (norm_wallFoot_le u).trans (mem_halfBox_iff.1 hu).2⟩

/-- Half boxes can be sheared such that the largest functions do not change along the fibres. -/
theorem exists_shear [Fintype ι] {F : ι → (Fin (k + 1) → ℝ) → ℝ}
    (hF : ∀ i, IsPLOn (F i) (halfBox k).carrier) :
    ∀ᵐ θ : ι → ℝ, ∀ p ∈ (halfBox k).carrier, p 0 = 0 → ‖p‖ < 1 →
      ∃ σ τ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ, IsPLOn σ (halfBox k).carrier ∧
        ContinuousOn τ (halfBox k).carrier ∧ σ p = p ∧ τ p = p ∧
        ∀ᶠ u in 𝓝[(halfBox k).carrier] p, ‖u‖ < 1 ∧ σ u ∈ (halfBox k).carrier ∧
          τ u ∈ (halfBox k).carrier ∧ τ (σ u) = u ∧ σ (τ u) = u ∧
          leaders F θ (σ u) = leaders F θ (wallFoot u) := by
  classical
  choose hc A hA using hF
  let A' : Finset ((Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) := Finset.univ.biUnion A ∪ {AffineMap.proj 0, 0}
  filter_upwards [ae_forall_exists_mem_directions (ι := ι) A'] with θ hθ p hp hp0 hp1
  choose α hα hpα using fun i ↦ hA i p hp
  have hα' (i) : α i ∈ A' := Finset.mem_union_left _
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hα i⟩)
  have hA' (i) (u) (hu : u ∈ (halfBox k).carrier) : ∃ a ∈ A', F i u = a u := by
    obtain ⟨a, ha, h⟩ := hA i u hu
    exact ⟨a, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ha⟩), h⟩
  let I : Set ι := leaders F θ p
  obtain ⟨s, hs⟩ : ∃ s, ∀ i ∈ I, α i p + θ i = s := by
    rcases I.eq_empty_or_nonempty with h | ⟨i₀, h₀⟩
    · exact ⟨0, fun i hi ↦ by simp [h] at hi⟩
    · exact ⟨α i₀ p + θ i₀, fun i hi ↦ by
        rw [← hpα, ← hpα]
        exact (h₀ i).antisymm (hi i₀)⟩
  obtain ⟨L, hL⟩ := exists_linearMap_mem (hθ p (fun i ↦ ⟨α i, hα' i⟩) I s hs)
  have hw0 {w} (hw : w ∈ directions A' p) : w 0 = 0 :=
    hw (AffineMap.proj 0) (by simp [A']) 0 (by simp [A']) hp0
  let D (u : Fin (k + 1) → ℝ) (i : ι) : ℝ := F i (wallFoot u) - F i u
  have hD : IsPLOn D (halfBox k).carrier := isPLOn_pi fun i ↦
    (IsPLOn.comp ⟨hc i, A i, hA i⟩ (isPLOn_wallFoot _) fun u hu ↦ wallFoot_mem_halfBox hu).sub
      ⟨hc i, A i, hA i⟩
  have hLD : IsPLOn (L ∘ D) (halfBox k).carrier :=
    (isPLOn_of_isLinearMap L.isLinear univ).comp hD (mapsTo_univ _ _)
  have hDp : L (D p) = 0 := by
    have : D p = 0 := funext fun i ↦ by simp [D, wallFoot_of_eq_zero hp0]
    rw [this, map_zero]
  let σ (u : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := u + L (D u)
  let τ (u : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := u - L (D u)
  have hσ : IsPLOn σ (halfBox k).carrier := (isPLOn_id _).add hLD
  have hτ : IsPLOn τ (halfBox k).carrier := (isPLOn_id _).sub hLD
  have hσp : σ p = p := by simp [σ, hDp]
  have hτp : τ p = p := by simp [τ, hDp]
  -- near the point the functions change linearly
  obtain ⟨δ, hδ, hδ0 : 0 < δ⟩ := ((Filter.eventually_all.2 fun i ↦ eventually_forall_add_eq
    (convex_Icc _ _) (hc i) (hA' i) hp (hα' i) (hpα i)).and self_mem_nhdsWithin).exists
  have hnear : ∀ᶠ u in 𝓝[(halfBox k).carrier] p, leaders F θ u ⊆ I := by
    have (i : ι) : ∀ᶠ u in 𝓝[(halfBox k).carrier] p, i ∈ leaders F θ u → i ∈ I := by
      by_cases hi : i ∈ I
      · exact .of_forall fun _ _ ↦ hi
      · obtain ⟨j, hj⟩ := not_forall.1 hi
        filter_upwards [((hc i p hp).add_const (θ i)).eventually_lt ((hc j p hp).add_const (θ j))
          (not_le.1 hj)] with u hu hui using absurd (hui j) (not_le.2 hu)
    exact (Filter.eventually_all.2 this).mono fun u hu i ↦ hu i
  have hmem {u w} (hu : u ∈ (halfBox k).carrier) (hw : w ∈ directions A' p) (h : ‖u + w‖ < 1) :
      u + w ∈ (halfBox k).carrier := mem_halfBox_iff.2
    ⟨by rw [Pi.add_apply, hw0 hw, add_zero]; exact (mem_halfBox_iff.1 hu).1, h.le⟩
  have hdist {u} (hu : dist u p < δ) : dist (wallFoot u) p < δ := by
    have h := norm_wallFoot_le (u - p)
    have h' : wallFoot (u - p) = wallFoot u - p := by
      rw [sub_eq_add_neg, wallFoot_add (by simp [hp0]), ← sub_eq_add_neg]
    rw [h', ← dist_eq_norm, ← dist_eq_norm] at h
    exact h.trans_lt hu
  -- the shear is a translation in these directions
  have hinv {u w} (hu : u ∈ (halfBox k).carrier) (hup : dist u p < δ) (hw : w ∈ directions A' p)
      (hwδ : ‖w‖ < δ) (huw : u + w ∈ (halfBox k).carrier) : D (u + w) = D u := funext fun i ↦ by
    have h1 := hδ i u hu hup w hw hwδ huw
    have h2 := hδ i (wallFoot u) (wallFoot_mem_halfBox hu) (hdist hup) w hw hwδ
      (wallFoot_add (hw0 hw) ▸ wallFoot_mem_halfBox huw)
    simp only [D]
    rw [wallFoot_add (hw0 hw), h1, h2]
    ring
  refine ⟨σ, τ, hσ, hτ.1, hσp, hτp, ?_⟩
  have hball : ∀ᶠ u in 𝓝[(halfBox k).carrier] p, ‖u‖ < 1 ∧ ‖σ u‖ < 1 ∧ ‖τ u‖ < 1 := by
    refine .and ?_ (.and ?_ ?_)
    · exact continuousWithinAt_id.norm.eventually_lt_const hp1
    · exact (hσ.1 p hp).norm.eventually_lt_const (by simpa [hσp] using hp1)
    · exact (hτ.1 p hp).norm.eventually_lt_const (by simpa [hτp] using hp1)
  have hσI : ∀ᶠ u in 𝓝[(halfBox k).carrier] p, σ u ∈ (halfBox k).carrier := by
    filter_upwards [hball, self_mem_nhdsWithin] with u hu hu' using hmem hu' (hL _).1 hu.2.1
  have hσ' : Tendsto σ (𝓝[(halfBox k).carrier] p) (𝓝[(halfBox k).carrier] p) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [ContinuousWithinAt, hσp] using hσ.1 p hp, hσI⟩
  have hfoot : Tendsto wallFoot (𝓝[(halfBox k).carrier] p) (𝓝[(halfBox k).carrier] p) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      have := (isPLOn_wallFoot (halfBox k).carrier).1 p hp
      rwa [ContinuousWithinAt, wallFoot_of_eq_zero hp0] at this,
      eventually_mem_nhdsWithin.mono fun u hu ↦ wallFoot_mem_halfBox hu⟩
  have hLδ : ∀ᶠ u in 𝓝[(halfBox k).carrier] p, ‖L (D u)‖ < δ :=
    (hLD.1 p hp).norm.eventually_lt_const (by simpa [hDp] using hδ0)
  have hpδ : ∀ᶠ u in 𝓝[(halfBox k).carrier] p, dist u p < δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ0)
  filter_upwards [hball, hσI, hσ'.eventually hnear, hfoot.eventually hnear, hLδ, hpδ,
    self_mem_nhdsWithin] with u hu huσ h1 h2 h3 h4 hP
  have hneg : -L (D u) ∈ directions A' p := neg_mem (hL _).1
  have huτ : τ u ∈ (halfBox k).carrier := by
    have := hmem hP hneg (by simpa [τ, sub_eq_add_neg] using hu.2.2)
    rwa [← sub_eq_add_neg] at this
  refine ⟨hu.1, huσ, huτ, ?_, ?_, ?_⟩
  · have : D (σ u) = D u := hinv hP h4 (hL _).1 h3 huσ
    change σ u - L (D (σ u)) = u
    rw [this]
    exact add_sub_cancel_right _ _
  · have : D (τ u) = D u := by
      have := hinv hP h4 hneg (by rwa [norm_neg]) (by rwa [← sub_eq_add_neg])
      rwa [← sub_eq_add_neg] at this
    change τ u + L (D (τ u)) = u
    rw [this]
    exact sub_add_cancel _ _
  · obtain ⟨t, ht⟩ := (hL (D u)).2
    have h5 (i) (hi : i ∈ I) : F i (σ u) = F i (wallFoot u) - t := by
      have := ht i hi
      rw [show F i (σ u) = _ from hδ i u hP h4 _ (hL _).1 h3 huσ]
      simp only [D] at this ⊢
      linarith
    refine (leaders_subset_of_eq_sub h1 h2 h5).antisymm
      (leaders_subset_of_eq_sub (t := -t) h2 h1 fun i hi ↦ ?_)
    rw [h5 i hi]
    ring

/-- **Generic charts.**  For almost all shifts the boundary points in a half box are the centres of
half boxes such that the largest functions do not change along the fibres. -/
theorem ae_forall_exists_boundaryChart [Fintype ι] (C : BoundaryChart V) {h : ι → V → ℝ}
    (hh : ∀ i, PL.IsPLMap 𝓘(ℝ, ℝ) (h i)) : ∀ᵐ θ : ι → ℝ, ∀ v ∈ V.rim, C.radius v < 1 →
      ∃ C' : BoundaryChart V, C'.radius v = 0 ∧ ∀ u u' : halfBox k, side u.1 = side u'.1 →
        leaders h θ (C'.toFun u) = leaders h θ (C'.toFun u') := by
  choose F hF using fun i ↦ exists_extension (P := (halfBox k).carrier) (Q := univ)
    fun u ↦ ⟨h i (C.toFun u), trivial⟩
  have hF' (i) : IsPLOn (F i) (halfBox k).carrier := isPLOn_of_isCompact isCompact_Icc
    ((isPL_iff_isPLOn (hF i)).1 (isPLMap_comp (hh i) C.isPL_toFun))
  filter_upwards [exists_shear hF'] with θ hθ v hv hv1
  obtain ⟨⟨p, hp⟩, rfl⟩ := C.mem_range_of_radius_ne hv1.ne
  rw [C.radius_apply] at hv1
  have hp0 : p 0 = 0 := (C.toFun_mem_rim_iff hv1).1 hv
  obtain ⟨σ, τ, hσ, hτ, hσp, hτp, hev⟩ := hθ p hp hp0 hv1
  obtain ⟨η, hη, hη'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hση : ∀ᶠ u in 𝓝[(halfBox k).carrier] p, dist u p < η ∧ dist (σ u) p < η := by
    refine .and (nhdsWithin_le_nhds (Metric.ball_mem_nhds p hη)) ?_
    have := hσ.1 p hp
    rw [ContinuousWithinAt, hσp] at this
    exact this.eventually (Metric.ball_mem_nhds p hη)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhdsWithin_iff.1 hση
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hρ (sub_pos.2 hv1))
  have hdist (u : Fin (k + 1) → ℝ) : dist (p + r • u) p = r * ‖u‖ := by
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
  have hmem (u : halfBox k) : p + r • u.1 ∈ (halfBox k).carrier := by
    obtain ⟨h0, h1⟩ := mem_halfBox_iff.1 u.2
    refine mem_halfBox_iff.2 ⟨?_, ?_⟩
    · rw [Pi.add_apply, hp0, zero_add]
      exact mul_nonneg hr.le h0
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [hr'.trans_le (min_le_right _ _)]
  have hu (u : halfBox k) := hρ' ⟨Metric.mem_ball.2 ((hdist u.1).trans_lt
    ((mul_le_of_le_one_right hr.le (mem_halfBox_iff.1 u.2).2).trans_lt
      (hr'.trans_le (min_le_left _ _)))), hmem u⟩
  have hu' (u : halfBox k) := hη' ⟨(hu u).1, hmem u⟩
  let s (u : halfBox k) : halfBox k := ⟨σ (p + r • u.1), (hu' u).2.1⟩
  have hs : IsPL s := (isPL_iff_isPLOn (f' := fun u ↦ σ (p + r • u)) fun _ ↦ rfl).2 fun u _ ↦
    ⟨_, self_mem_nhdsWithin, hσ.comp (isPLOn_affine
      (AffineMap.const ℝ _ p + (r • LinearMap.id).toAffineMap) _) fun u hu ↦ hmem ⟨u, hu⟩⟩
  have hinj : Function.Injective s := fun u u' h ↦ by
    have := congrArg τ (congrArg Subtype.val h)
    rw [(hu' u).2.2.2.1, (hu' u').2.2.2.1] at this
    exact Subtype.ext (smul_right_injective _ hr.ne' (add_left_cancel this))
  have hτ' : Continuous fun z : halfBox k ↦ τ z.1 := continuousOn_iff_continuous_domRestrict.1 hτ
  have hclosed : IsClosed {z : halfBox k | η ≤ dist z.1 p ∨ r ≤ dist (τ z.1) p} :=
    .union (isClosed_le (f := fun _ ↦ η) continuous_const (by fun_prop))
      (isClosed_le (f := fun _ ↦ r) continuous_const (hτ'.dist continuous_const))
  obtain ⟨C', hC'⟩ := exists_boundaryChart_of_isClosed (C.isPL_toFun.comp hs)
    (C.injective.comp hinj) <| by
      convert (isClosed_le continuous_const C.continuous_radius :
        IsClosed {v | 1 ≤ C.radius v}).union
          (hclosed.isCompact.image C.isPL_toFun.continuous).isClosed using 1
      ext v
      constructor
      · intro hv
        refine or_iff_not_imp_left.2 fun h1 ↦ ?_
        obtain ⟨z, rfl⟩ := C.mem_range_of_radius_ne (ne_of_lt (not_le.1 h1))
        refine ⟨z, ?_, rfl⟩
        by_contra! hz
        simp only [mem_ofPred_eq, not_or, not_le] at hz
        obtain ⟨-, -, hτz, -, hστ, -⟩ := hη' ⟨hz.1, z.2⟩
        have h2 : ‖r⁻¹ • (τ z.1 - p)‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← dist_eq_norm,
            inv_mul_lt_one₀ hr]
          exact hz.2
        have h3 : r⁻¹ • (τ z.1 - p) ∈ (halfBox k).carrier := by
          refine mem_halfBox_iff.2 ⟨?_, h2.le⟩
          simpa [hp0] using mul_nonneg (inv_nonneg.2 hr.le) (mem_halfBox_iff.1 hτz).1
        refine absurd (hv ⟨_, h3⟩ (congrArg C.toFun (Subtype.ext ?_))) (not_le.2 h2)
        simp [s, smul_smul, mul_inv_cancel₀ hr.ne', hστ]
      · rintro (hv | ⟨z, hz, rfl⟩) u huv
        · rw [← huv, mem_ofPred_eq, Function.comp_apply, C.radius_apply] at hv
          exact absurd (hη' ⟨(hu u).2, (hu' u).2.1⟩).1 (not_lt.2 hv)
        · obtain rfl := C.injective huv
          have h1 : r ≤ dist (τ (σ (p + r • u.1))) p := hz.resolve_left (not_le.2 (hu u).2)
          rw [(hu' u).2.2.2.1, hdist] at h1
          exact (le_mul_iff_one_le_right hr).1 h1
  refine ⟨C', ?_, fun u u' huu' ↦ ?_⟩
  · have h0 : (0 : Fin (k + 1) → ℝ) ∈ (halfBox k).carrier := mem_halfBox_iff.2 (by simp)
    have h1 : C'.toFun ⟨0, h0⟩ = C.toFun ⟨p, hp⟩ := by
      rw [hC']
      exact congrArg C.toFun (Subtype.ext (by simp [s, hσp]))
    rw [← h1, C'.radius_apply, norm_zero]
  · have key (u : halfBox k) : leaders h θ (C'.toFun u) =
        leaders F θ (Fin.cons 0 fun j ↦ p j.succ + r * side u.1 j) := by
      rw [hC']
      refine .trans (Set.ext fun i ↦ forall_congr' fun j ↦ ?_) (hu' u).2.2.2.2.2
      exact iff_of_eq (congrArg₂ (fun a b ↦ a + θ j ≤ b + θ i) (hF j (s u)).symm (hF i (s u)).symm)
    rw [key, key, huu']

/-- Pushing a manifold inwards along a lens does not change a function that is constant along the
fibres of the half box. -/
theorem apply_proj_lens {φ : V → T} (C : BoundaryChart V) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hφ : ∀ u u' : halfBox k, side u.1 = side u'.1 → φ (C.toFun u) = φ (C.toFun u')) (v : V) :
    φ ((C.lens hc hc1).collarEmbedding.proj v) = φ v := by
  let H := C.lens hc hc1
  have key {d d' : H.body} (h : H.proj d = H.proj d') : φ (H.incl d) = φ (H.incl d') :=
    hφ _ _ (congrArg Subtype.val h)
  rcases H.isCover.mem_or_mem v with ⟨v, rfl⟩ | ⟨d, rfl⟩
  · refine (congrArg φ (H.collarEmbedding.proj_incl v)).trans ?_
    by_cases hv : v ∈ range H.incl
    · obtain ⟨d, rfl⟩ := hv
      rw [H.push_incl]
      exact key (H.proj_move d).symm
    · rw [H.push_of_notMem hv]
  · rw [H.collarEmbedding_proj_collar, H.incl_base]
    exact key ((H.proj_foot _).trans (H.proj_move d).symm)

/-- **Collars along which a function is constant** exist if there are such half boxes. -/
theorem exists_isFull_forall_apply_proj {φ : V → T} (h : ∀ v ∈ V.rim, ∃ C : BoundaryChart V,
      C.radius v = 0 ∧ ∀ u u' : halfBox k, side u.1 = side u'.1 → φ (C.toFun u) = φ (C.toFun u')) :
    ∃ o : CollarEmbedding V V, o.IsFull ∧ (∀ b, o.top b = b) ∧ ∀ v, φ (o.proj v) = φ v := by
  choose C hC hφ using fun b : V.boundary ↦ h (V.incl b) ⟨b, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun b : V.boundary ↦ {b' | (C b).radius (V.incl b') < 1 / 2})
    (fun b ↦ isOpen_lt ((C b).continuous_radius.comp V.isPL_incl.continuous) continuous_const)
    fun b _ ↦ mem_iUnion.2 ⟨b, (hC b).trans_lt one_half_pos⟩
  let H (b : V.boundary) : HalfBicollar V := (C b).lens one_half_pos one_half_lt_one
  refine ⟨HalfBicollar.stack (t.toList.map H), HalfBicollar.isFull_stack fun b ↦ ?_,
    HalfBicollar.stack_top _, ?_⟩
  · obtain ⟨b', hb', hb⟩ := mem_iUnion₂.1 (ht (mem_univ b))
    obtain ⟨y, hy, hy'⟩ := exists_base_lens_eq (C b') one_half_pos one_half_lt_one hb
    exact ⟨_, List.mem_map.2 ⟨b', Finset.mem_toList.2 hb', rfl⟩, y, hy, hy'⟩
  · induction t.toList with
    | nil => exact fun _ ↦ rfl
    | cons b l ih => exact fun v ↦ (ih _).trans (apply_proj_lens (C b) _ _ (hφ b) v)

/-- **Generic collars.**  For almost all shifts of finitely many piecewise-linear functions there is
a collar along whose fibres it does not change which of the functions are largest. -/
theorem exists_isFull_leaders [Fintype ι] {h : ι → V → ℝ} (hh : ∀ i, PL.IsPLMap 𝓘(ℝ, ℝ) (h i)) :
    ∀ᵐ θ : ι → ℝ, ∃ o : CollarEmbedding V V, o.IsFull ∧ (∀ b, o.top b = b) ∧
      ∀ v, leaders h θ (o.proj v) = leaders h θ v := by
  choose C hC using fun b : V.boundary ↦ exists_boundaryChart (V := V) (z := V.incl b) ⟨b, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun b : V.boundary ↦ {b' | (C b).radius (V.incl b') < 1})
    (fun b ↦ isOpen_lt ((C b).continuous_radius.comp V.isPL_incl.continuous) continuous_const)
    fun b _ ↦ mem_iUnion.2 ⟨b, (hC b).trans_lt one_pos⟩
  filter_upwards [(ae_ball_iff t.countable_toSet).2 fun b _ ↦
    ae_forall_exists_boundaryChart (C b) hh] with θ hθ
  refine exists_isFull_forall_apply_proj ?_
  rintro _ ⟨b, rfl⟩
  obtain ⟨b', hb', hb⟩ := mem_iUnion₂.1 (ht (mem_univ b))
  exact hθ b' hb' _ ⟨b, rfl⟩ hb

end PLTopology

end
