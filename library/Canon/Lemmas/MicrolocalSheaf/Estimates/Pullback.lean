/-
Micro-support of an inverse image along the projection from a product with the line, also cut off
by an interval of the last coordinate.
-/
import Canon.Lemmas.MicrolocalSheaf.Estimates.Fibrewise
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The micro-support of a pulled back system

Let `A` live on `E` and `B` on `E × ℝ`, compared along the projection and bijective on sets with
interval fibres, and let `J` be an open interval. At a zero `y` of a test function `ψ` with
`y.2` in the closure of `J`, restriction from `E × J` to the part where `ψ` is negative is acyclic
on germs if `(y.1, dψ ∘ inl)` lies in an open set on which `A` is non-characteristic, or if the
derivative of `ψ` in the last coordinate is nonzero and `J` has points on the side where `ψ`
decreases.

## Main results

* `TopCat.CohomologicalSystem.restrictionAcyclicWithin_of_slices`.
* `TopCat.CohomologicalSystem.restrictionAcyclicWithin_of_transversal`.
* `TopCat.CohomologicalSystem.isNonCharacteristic_pullback`.
-/

universe v w u

open TopologicalSpace Set Function Filter Topology Microlocal.Estimates

noncomputable section

namespace TopCat.CohomologicalSystem

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : CohomologicalSystem.{w} E}
  {B : CohomologicalSystem.{v} (E × ℝ)} {φ : Comparison A B ContinuousMap.fst} {O : Opens E}
  {J : Opens ℝ}

/-- The case of a test function whose restriction to `E` has a non-characteristic differential. -/
theorem restrictionAcyclicWithin_of_slices [FiniteDimensional ℝ E] {N : ℕ∞}
    {C : Set (E × (E →L[ℝ] ℝ))} (hA : A.IsDeformationInvariant) (hC : A.IsNonCharacteristic N C)
    (hCo : IsOpen C) (hN : 1 ≤ N) (hB : B.IsContinuous) (hφ : φ.IsFibrewiseBijective O J)
    (hJc : (J : Set ℝ).OrdConnected) {W : Opens (E × ℝ)} {ψ : E × ℝ → ℝ}
    (hψ : ContDiffOn ℝ N ψ W) {y : E × ℝ} (hy : y ∈ W) (hψy : ψ y = 0) (hyO : y.1 ∈ O)
    (hyJ : y.2 ∈ closure (J : Set ℝ))
    (hCy : (y.1, (fderiv ℝ ψ y).comp (ContinuousLinearMap.inl ℝ E ℝ)) ∈ C) :
    B.RestrictionAcyclicWithin (Opens.comap ContinuousMap.snd J) (below W ψ) y := by
  intro i V hyV
  have hN' : (N : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hN).ne'
  obtain ⟨S, S', V', hS, hS', hSO, hB', hα', hβ', hbase, hle, hIJ, hbox, hneg, hyV', hV'W, hV'S',
      hV'S⟩ := StripFamily.exists_localisation hCo hN (W := (W : Set (E × ℝ)) ∩ V)
    (W.isOpen.inter V.isOpen) (hψ.mono inter_subset_left) ⟨hy, hyV⟩ hψy hCy hyO J.isOpen hJc hyJ
  obtain ⟨h₁, hb₁⟩ := resBijective_region hA hC hN' hB hφ hS hSO hIJ
  obtain ⟨h₂, hb₂⟩ := resBijective_region hA hC hN' hB hφ hS' (hB' ▸ hSO) (hα' ▸ hβ' ▸ hIJ)
  have hslab : slab S'.base S'.α S'.β = slab S.base S.α S.β := by
    rw [hbase, hα', hβ']
  have hbij : B.ResBijective hle := by
    have hb₂' : B.ResBijective (h₁.trans hle) := by
      revert hb₂
      generalize_proofs
      revert h₂
      rw [hslab]
      exact fun _ h => h
    exact hb₂'.of_trans hb₁
  let UJ : Opens (E × ℝ) := Opens.comap ContinuousMap.snd J
  have hS'V : S'.region ≤ V ⊓ UJ := fun p hp => by
    obtain ⟨hps, -⟩ := S'.mem_region.1 hp
    have hps' : p ∈ slab S.B S.α S.β := by
      obtain ⟨h₃, h₄, h₅⟩ := hps
      exact ⟨hB' ▸ h₃, by linarith, by linarith⟩
    exact ⟨(hbox ⟨hps'.1, Ioo_subset_Icc_self hps'.2⟩).2, hIJ hps'.2⟩
  have hSV : S.region ≤ V ⊓ UJ ⊓ below W ψ := fun p hp => by
    refine ⟨hS'V (hle hp), (mem_below hψ.continuousOn).2 ⟨?_, hneg p hp⟩⟩
    obtain ⟨hps, -⟩ := S.mem_region.1 hp
    exact (hbox ⟨hps.1, Ioo_subset_Icc_self hps.2⟩).1
  have hV'V : V' ≤ V := fun p hp => (hV'W hp).2
  have hV'r : V' ⊓ UJ ≤ S'.region := fun p hp => hV'S' p hp.1 hp.2
  refine ⟨fun a ha => ⟨V', hV'V, hyV', ?_⟩, fun b => ?_⟩
  · have h0 : B.res i hS'V a = 0 := (hbij i).injective <| by
      rw [B.res_res, map_zero, ← B.res_res _ hSV (inf_le_left : V ⊓ UJ ⊓ below W ψ ≤ V ⊓ UJ), ha,
        map_zero]
    rw [← B.res_res _ hV'r hS'V, h0, map_zero]
  · obtain ⟨d, hd⟩ := (hbij i).surjective (B.res i hSV b)
    refine ⟨V', hV'V, hyV', B.res i hV'r d, ?_⟩
    have hr : V' ⊓ UJ ⊓ below W ψ ≤ S.region := fun p hp =>
      hV'S p hp.1.1 hp.1.2 ((mem_below hψ.continuousOn).1 hp.2).2
    rw [B.res_res, ← B.res_res _ hr hle, hd, B.res_res]

/-- The case of a test function strictly monotone in the last coordinate. -/
theorem restrictionAcyclicWithin_of_transversal (hφ : φ.IsFibrewiseBijective O J)
    (hJc : (J : Set ℝ).OrdConnected) {W : Opens (E × ℝ)} {ψ : E × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ W) {y : E × ℝ} (hy : y ∈ W) (hψy : ψ y = 0) (hyO : y.1 ∈ O)
    (hyJ : 0 < fderiv ℝ ψ y (0, 1) ∧ (∀ e > 0, ((J : Set ℝ) ∩ Ioo (y.2 - e) y.2).Nonempty) ∨
      fderiv ℝ ψ y (0, 1) < 0 ∧ ∀ e > 0, ((J : Set ℝ) ∩ Ioo y.2 (y.2 + e)).Nonempty) :
    B.RestrictionAcyclicWithin (Opens.comap ContinuousMap.snd J) (below W ψ) y := by
  obtain ⟨x₀, u₀⟩ := y
  intro i V hyV
  -- the sign `σ` of the derivative in the last coordinate
  set a := fderiv ℝ ψ (x₀, u₀) (0, 1) with ha
  have hcont : ContinuousOn (fun p => fderiv ℝ ψ p (0, 1)) W :=
    (hψ.continuousOn_fderiv_of_isOpen W.isOpen le_rfl).clm_apply continuousOn_const
  have hane : a ≠ 0 := by rcases hyJ with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith [lt_irrefl a]
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (inter_mem
    ((hcont.isOpen_inter_preimage W.isOpen (isOpen_Ioi (a := 0)) |>.union
      (hcont.isOpen_inter_preimage W.isOpen (isOpen_Iio (a := 0)))).mem_nhds
        (hane.lt_or_gt.elim (fun h => Or.inr ⟨hy, h⟩) fun h => Or.inl ⟨hy, h⟩))
    (inter_mem (V.isOpen.mem_nhds hyV) ((O.isOpen.preimage continuous_fst).mem_nhds hyO)))
  have hball : ∀ {x u}, x ∈ Metric.ball x₀ r → |u - u₀| < r →
      ((x, u) : E × ℝ) ∈ Metric.ball (x₀, u₀) r := fun hx hu => by
    rw [← ball_prod_same]
    exact ⟨hx, by simpa [Real.dist_eq] using hu⟩
  have hW : ∀ {x u}, x ∈ Metric.ball x₀ r → |u - u₀| < r → (x, u) ∈ W ∧ (x, u) ∈ V ∧ x ∈ O :=
    fun hx hu => by
      obtain ⟨h₁, h₂, h₃⟩ := hrW (hball hx hu)
      exact ⟨h₁.elim And.left And.left, h₂, h₃⟩
  have hderiv : ∀ {x u}, x ∈ Metric.ball x₀ r → |u - u₀| < r →
      HasDerivAt (fun v => ψ (x, v)) (fderiv ℝ ψ (x, u) (0, 1)) u := fun {x u} hx hu =>
    ((hψ.differentiableOn one_ne_zero).differentiableAt
      (W.isOpen.mem_nhds (hW hx hu).1)).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_const u x).prodMk (hasDerivAt_id u))
  have hI : ∀ {u}, u ∈ Ioo (u₀ - r) (u₀ + r) → |u - u₀| < r := fun hu => by
    rw [abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hsign : ∀ {x u}, x ∈ Metric.ball x₀ r → |u - u₀| < r → fderiv ℝ ψ (x, u) (0, 1) ≠ 0 :=
    fun hx hu => (hrW (hball hx hu)).1.elim (fun h => ne_of_gt h.2) fun h => ne_of_lt h.2
  have hpos : (∀ {x u}, x ∈ Metric.ball x₀ r → |u - u₀| < r → 0 < fderiv ℝ ψ (x, u) (0, 1)) ∧
        (∀ e > 0, ((J : Set ℝ) ∩ Ioo (u₀ - e) u₀).Nonempty) ∨
      (∀ {x u}, x ∈ Metric.ball x₀ r → |u - u₀| < r → fderiv ℝ ψ (x, u) (0, 1) < 0) ∧
        (∀ e > 0, ((J : Set ℝ) ∩ Ioo u₀ (u₀ + e)).Nonempty) := by
    have hconst : ∀ {x u}, x ∈ Metric.ball x₀ r → |u - u₀| < r →
        0 < a * fderiv ℝ ψ (x, u) (0, 1) := by
      intro x u hx hu
      by_contra hle
      have hp : IsPreconnected ((fun p => fderiv ℝ ψ p (0, 1)) '' Metric.ball (x₀, u₀) r) :=
        (convex_ball _ _).isPreconnected.image _
          (hcont.mono fun p hp => (hrW hp).1.elim And.left And.left)
      have h0 : (0 : ℝ) ∈ (fun p => fderiv ℝ ψ p (0, 1)) '' Metric.ball (x₀, u₀) r := by
        rcases hane.lt_or_gt with h | h
        · exact hp.ordConnected.out ⟨_, Metric.mem_ball_self hr, rfl⟩ ⟨_, hball hx hu, rfl⟩
            ⟨h.le, by nlinarith⟩
        · exact hp.ordConnected.out ⟨_, hball hx hu, rfl⟩ ⟨_, Metric.mem_ball_self hr, rfl⟩
            ⟨by nlinarith, h.le⟩
      obtain ⟨p, hp, hp0⟩ := h0
      exact ((hrW hp).1.elim (fun h => ne_of_gt h.2) fun h => ne_of_lt h.2) hp0
    rcases hyJ with ⟨h, hJ⟩ | ⟨h, hJ⟩
    · exact Or.inl ⟨fun hx hu => pos_of_mul_pos_right (hconst hx hu) h.le, hJ⟩
    · exact Or.inr ⟨fun hx hu => by nlinarith [hconst hx hu], hJ⟩
  have hmono : ∀ x ∈ Metric.ball x₀ r, MonotoneOn (fun v => ψ (x, v)) (Ioo (u₀ - r) (u₀ + r)) ∨
      AntitoneOn (fun v => ψ (x, v)) (Ioo (u₀ - r) (u₀ + r)) := by
    intro x hx
    have hc : ContinuousOn (fun v => ψ (x, v)) (Ioo (u₀ - r) (u₀ + r)) := fun u hu =>
      (hderiv hx (hI hu)).continuousAt.continuousWithinAt
    rcases hpos with ⟨h, -⟩ | ⟨h, -⟩
    · refine Or.inl (strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc fun u hu => ?_).monotoneOn
      rw [interior_Ioo] at hu
      rw [(hderiv hx (hI hu)).deriv]
      exact h hx (hI hu)
    · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Ioo _ _) hc fun u hu => ?_).antitoneOn
      rw [interior_Ioo] at hu
      rw [(hderiv hx (hI hu)).deriv]
      exact h hx (hI hu)
  -- a point of `J` where `ψ` is negative
  obtain ⟨u₁, hu₁J, hu₁, hu₁neg⟩ :
      ∃ u₁ ∈ J, u₁ ∈ Ioo (u₀ - r) (u₀ + r) ∧ ψ (x₀, u₁) < 0 := by
    have hx₀ := Metric.mem_ball_self (x := x₀) hr
    have hc : ContinuousOn (fun v => ψ (x₀, v)) (Ioo (u₀ - r) (u₀ + r)) := fun u hu =>
      (hderiv hx₀ (hI hu)).continuousAt.continuousWithinAt
    have hu₀ : u₀ ∈ Ioo (u₀ - r) (u₀ + r) := ⟨by linarith, by linarith⟩
    rcases hpos with ⟨h, hJ⟩ | ⟨h, hJ⟩
    · obtain ⟨u, hu, hu'⟩ := hJ r hr
      have hmem : u ∈ Ioo (u₀ - r) (u₀ + r) := ⟨hu'.1, hu'.2.trans (by linarith)⟩
      refine ⟨u, hu, hmem, hψy ▸ strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc (fun v hv => ?_)
        hmem hu₀ hu'.2⟩
      rw [interior_Ioo] at hv
      rw [(hderiv hx₀ (hI hv)).deriv]
      exact h hx₀ (hI hv)
    · obtain ⟨u, hu, hu'⟩ := hJ r hr
      have hmem : u ∈ Ioo (u₀ - r) (u₀ + r) := ⟨(by linarith : u₀ - r < u₀).trans hu'.1, hu'.2⟩
      refine ⟨u, hu, hmem, hψy ▸ strictAntiOn_of_deriv_neg (convex_Ioo _ _) hc (fun v hv => ?_)
        hu₀ hmem hu'.1⟩
      rw [interior_Ioo] at hv
      rw [(hderiv hx₀ (hI hv)).deriv]
      exact h hx₀ (hI hv)
  -- the box
  have hc₁ : ContinuousOn (fun x => ψ (x, u₁)) (Metric.ball x₀ r) :=
    hψ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => (hW hx (hI hu₁)).1
  let R : Opens E := ⟨_, hc₁.isOpen_inter_preimage Metric.isOpen_ball (isOpen_Iio (a := 0))⟩
  have hR : x₀ ∈ R := ⟨Metric.mem_ball_self hr, hu₁neg⟩
  let UJ : Opens (E × ℝ) := Opens.comap ContinuousMap.snd J
  let G : Opens (E × ℝ) := slab R (u₀ - r) (u₀ + r)
  let D' : Opens (E × ℝ) := G ⊓ UJ
  let D : Opens (E × ℝ) := G ⊓ UJ ⊓ below W ψ
  have hGV : G ≤ V := fun p hp => (hW hp.1.1 (hI hp.2)).2.1
  have hbij : B.ResBijective (inf_le_left : D ≤ D') := by
    refine hφ.resBijective (hV := le_rfl)
      (fun x hx => (hW (show x ∈ R from hx).1 (u := u₀) (by simpa using hr)).2.2)
      (fun i => ⟨fun a b h => by rwa [A.res_self, A.res_self] at h,
        fun a => ⟨a, A.res_self i a⟩⟩)
      (fun p (hp : p ∈ D') => hp.1.1) (fun p (hp : p ∈ D) => hp.1.1.1) inf_le_right
      (fun x hx => ⟨u₁, ⟨hx, hu₁⟩, hu₁J⟩)
      (fun x hx => ⟨u₁, ⟨⟨hx, hu₁⟩, hu₁J⟩,
        (mem_below hψ.continuousOn).2 ⟨(hW hx.1 (hI hu₁)).1, hx.2⟩⟩)
      (fun x => ?_) (fun x => ?_) _
    · refine ⟨fun a ha b hb c hc => ⟨⟨ha.1.1, ?_⟩, hJc.out ha.2 hb.2 hc⟩⟩
      exact ordConnected_Ioo.out ha.1.2 hb.1.2 hc
    · refine ⟨fun a ha b hb c hc => ?_⟩
      have hcI : c ∈ Ioo (u₀ - r) (u₀ + r) := ordConnected_Ioo.out ha.1.1.2 hb.1.1.2 hc
      refine ⟨⟨⟨ha.1.1.1, hcI⟩, hJc.out ha.1.2 hb.1.2 hc⟩, (mem_below hψ.continuousOn).2
        ⟨(hW ha.1.1.1.1 (hI hcI)).1, ?_⟩⟩
      rcases hmono x ha.1.1.1.1 with hm | hm
      · exact (hm hcI hb.1.1.2 hc.2).trans_lt ((mem_below hψ.continuousOn).1 hb.2).2
      · exact (hm ha.1.1.2 hcI hc.1).trans_lt ((mem_below hψ.continuousOn).1 ha.2).2
  have hyG : (x₀, u₀) ∈ G := ⟨hR, by linarith, by linarith⟩
  have hDV : D ≤ V ⊓ UJ ⊓ below W ψ := inf_le_inf_right _ (inf_le_inf_right _ hGV)
  refine ⟨fun c hc => ⟨G, hGV, hyG, (hbij i).injective ?_⟩, fun b => ?_⟩
  · rw [B.res_res, map_zero, ← B.res_res _ hDV (inf_le_left : V ⊓ UJ ⊓ below W ψ ≤ V ⊓ UJ), hc,
      map_zero]
  · obtain ⟨d, hd⟩ := (hbij i).surjective (B.res i hDV b)
    exact ⟨G, hGV, hyG, d, hd⟩

/-- The inverse image is non-characteristic at the covectors over `O` whose restriction to `E` is
non-characteristic or that are nonzero on the line. -/
theorem isNonCharacteristic_pullback [FiniteDimensional ℝ E] {N : ℕ∞}
    {C : Set (E × (E →L[ℝ] ℝ))} (hA : A.IsDeformationInvariant) (hC : A.IsNonCharacteristic N C)
    (hCo : IsOpen C) (hN : 1 ≤ N) (hB : B.IsContinuous) (hφ : φ.IsFibrewiseBijective O ⊤) :
    B.IsNonCharacteristic N {p | p.1.1 ∈ O ∧
      ((p.1.1, p.2.comp (ContinuousLinearMap.inl ℝ E ℝ)) ∈ C ∨ p.2 (0, 1) ≠ 0)} := by
  intro W ψ hψ y hy hψy hd
  rw [RestrictionAcyclicAt, show (⊤ : Opens (E × ℝ)) = Opens.comap ContinuousMap.snd ⊤ from rfl]
  have hside : ∀ a b : ℝ, a < b → (((⊤ : Opens ℝ) : Set ℝ) ∩ Ioo a b).Nonempty := fun a b h => by
    simp [h]
  rcases hd with ⟨hyO, h | h⟩
  · exact restrictionAcyclicWithin_of_slices hA hC hCo hN hB hφ (by simpa using ordConnected_univ)
      hψ hy hψy hyO (by simp) h
  · refine restrictionAcyclicWithin_of_transversal hφ (by simpa using ordConnected_univ)
      (hψ.of_le (by exact_mod_cast hN)) hy hψy hyO (h.lt_or_gt.elim ?_ ?_)
    · exact fun h => Or.inr ⟨h, fun e he => hside _ _ (by linarith)⟩
    · exact fun h => Or.inl ⟨h, fun e he => hside _ _ (by linarith)⟩

end TopCat.CohomologicalSystem
