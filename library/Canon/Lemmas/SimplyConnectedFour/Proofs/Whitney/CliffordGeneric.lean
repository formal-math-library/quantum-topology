/-
Capped tori pushed into general position.
-/
import Canon.Lemmas.DiscEmbedding.Generic.Push
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordSpheres

/-!
# Pushing the caps into general position

Capped tori whose meetings with one another and with a family of discs are over a smaller cap,
apart from the point over `(1, 1)`, become a system in general position when the caps are pushed
slightly, the tori left fixed.

## Main definitions

* `SimplyConnectedFour.IsCappedSystem`: capped tori meeting over smaller caps.
* `SimplyConnectedFour.capPush`: the push of a cap.

## Main results

* `SimplyConnectedFour.IsCappedSystem.exists_generic`: the system in general position.
-/

open Set Function Filter Topology Metric Module Manifold MeasureTheory
open DiscEmbedding (push quadFeatures monomials)
open HandleCalculus.Wall (squash injective_squash norm_squash_lt isLocalDiffeomorph_squash)
open scoped Manifold ContDiff NNReal

noncomputable section

namespace SimplyConnectedFour

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] {κ : Type*}

/-- Capped tori which meet one another, and discs, only over the caps of radius `ρ` and at the
point over `(1, 1)`. -/
structure IsCappedSystem (f : κ → EuclideanSpace ℝ (Fin 2) → M) (Γ : κ → ℂ × ℂ → M) (ρ : ℝ) :
    Prop where
  isLocalDiffeomorphAt : ∀ k, ∀ w ∈ cappedTorus,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Γ k) w
  meeting : ∀ k l, ∀ w ∈ cappedTorus, ∀ w' ∈ cappedTorus, Γ k w = Γ l w' →
    (k = l ∧ w = w') ∨ (w.1 = -1 ∧ ‖w.2‖ < ρ) ∧ w'.1 = -1 ∧ ‖w'.2‖ < ρ
  smooth_disc : ∀ l, ContMDiff (𝓡 2) (𝓡∂ 4) 1 (f l)
  disc_meeting : ∀ k l a, ∀ w ∈ cappedTorus, f l a = Γ k w → w = (1, 1) ∨ w.1 = -1 ∧ ‖w.2‖ < ρ
  transverse_east : ∀ k l a, f l a = eastMap (Γ k) 0 →
    Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) (f l) (eastMap (Γ k)) a 0)

/-! ### The push -/

variable {χ : ℂ → ℝ}

/-- The push of a cap: it depends on the point of the disc alone. -/
def capPush (χ : ℂ → ℝ) (A : Fin 6 → ℂ × ℂ) (w : ℂ × ℂ) : ℂ × ℂ :=
  w + ∑ j, quadFeatures χ w.2 j • (A j).swap

theorem capPush_of_eq_zero (A : Fin 6 → ℂ × ℂ) {w : ℂ × ℂ} (h : χ w.2 = 0) :
    capPush χ A w = w := by
  simp [capPush, quadFeatures, h]

theorem capPush_zero (w : ℂ × ℂ) : capPush χ 0 w = w := by simp [capPush]

/-- The coordinates about the cap. -/
def capCoord : (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ ℂ × ℂ where
  toFun v := (v.2 - 1, v.1)
  invFun w := (w.2, w.1 + 1)
  left_inv v := by simp
  right_inv w := by simp
  contMDiff_toFun := ((contDiff_snd.sub contDiff_const).prodMk contDiff_fst).contMDiff
  contMDiff_invFun := (contDiff_snd.prodMk (contDiff_fst.add contDiff_const)).contMDiff

theorem capPush_cap (A : Fin 6 → ℂ × ℂ) (x : ℂ) :
    capPush χ A (-1, x) = capCoord (push χ A x) := by
  show _ = (((x, (0 : ℂ)) + ∑ j, quadFeatures χ x j • A j).2 - 1,
    ((x, (0 : ℂ)) + ∑ j, quadFeatures χ x j • A j).1)
  ext1
  · simp [capPush, Prod.fst_sum, Prod.snd_sum, sub_eq_neg_add]
  · simp [capPush, Prod.fst_sum, Prod.snd_sum]

theorem contDiff_capPush {n : WithTop ℕ∞} (hχ : ContDiff ℝ n χ) (A : Fin 6 → ℂ × ℂ) :
    ContDiff ℝ n (capPush χ A) :=
  contDiff_id.add (ContDiff.sum fun j _ =>
    ((contDiff_pi.1 (DiscEmbedding.contDiff_quadFeatures hχ) j).comp contDiff_snd).smul
      contDiff_const)

theorem continuous_capPush (hχ : ContDiff ℝ 1 χ) :
    Continuous fun p : (Fin 6 → ℂ × ℂ) × (ℂ × ℂ) => capPush χ p.1 p.2 := by
  have hq := fun j => (contDiff_pi.1 (DiscEmbedding.contDiff_quadFeatures hχ) j).continuous
  exact continuous_snd.add (continuous_finsetSum _ fun j _ =>
    ((hq j).comp continuous_snd.snd).smul
      (continuous_swap.comp ((continuous_apply j).comp continuous_fst)))

/-- **A small push** is injective and a local diffeomorphism. -/
theorem eventually_capPush (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) :
    ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), Injective (capPush χ A) ∧
      ∀ w, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (capPush χ A) w := by
  have hs : HasCompactSupport (quadFeatures χ) := hsupp.smul_right
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨L, hL⟩ :=
    (DiscEmbedding.contDiff_quadFeatures hχ1).lipschitzWith_of_hasCompactSupport hs one_ne_zero
  have hev : ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), (L : ℝ) * ∑ j, ‖(A j).swap‖ < 1 := by
    have hc : Continuous fun A : Fin 6 → ℂ × ℂ => (L : ℝ) * ∑ j, ‖(A j).swap‖ :=
      continuous_const.mul (continuous_finsetSum _ fun j _ =>
        (continuous_swap.comp (continuous_apply j)).norm)
    exact hc.continuousAt.eventually_lt_const (by simp)
  filter_upwards [hev] with A hA
  set K : ℝ≥0 := L * ∑ j, ‖(A j).swap‖₊ with hKdef
  have hK : (K : ℝ) < 1 := by simpa [hKdef] using hA
  set g : ℂ × ℂ → ℂ × ℂ := fun w => ∑ j, quadFeatures χ w.2 j • (A j).swap with hg
  have hlip : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun w w' => by
    rw [dist_eq_norm, dist_eq_norm, hg, hKdef, ← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, mul_right_comm]
    gcongr
    calc ‖quadFeatures χ w.2 j - quadFeatures χ w'.2 j‖
        ≤ ‖quadFeatures χ w.2 - quadFeatures χ w'.2‖ :=
          norm_le_pi_norm (quadFeatures χ w.2 - quadFeatures χ w'.2) j
      _ ≤ L * ‖w.2 - w'.2‖ := hL.norm_sub_le _ _
      _ ≤ L * ‖w - w'‖ := mul_le_mul_of_nonneg_left (norm_snd_le (w - w')) L.2
  have hgd : ContDiff ℝ ∞ g := ContDiff.sum fun j _ =>
    ((contDiff_pi.1 (DiscEmbedding.contDiff_quadFeatures hχ) j).comp contDiff_snd).smul
      contDiff_const
  refine ⟨fun w w' he => ?_, fun w => ?_⟩
  · have h := hlip.dist_le_mul w w'
    rw [dist_eq_norm, dist_eq_norm, show g w - g w' = -(w - w') by
      have he' : w + g w = w' + g w' := he
      linear_combination he', norm_neg] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (w - w')]))
  · have hd : HasFDerivAt (capPush χ A)
        (ContinuousLinearMap.id ℝ (ℂ × ℂ) + fderiv ℝ g w) w :=
      (hasFDerivAt_id w).add (hgd.differentiable (by simp) w).hasFDerivAt
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun _ => (contDiff_capPush hχ A).contDiffAt) hd ?_
    have hinj : Injective ((ContinuousLinearMap.id ℝ (ℂ × ℂ) + fderiv ℝ g w : _ →L[ℝ] _) :
        ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h1 : ‖fderiv ℝ g w v‖ ≤ K * ‖v‖ :=
        (fderiv ℝ g w).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hlip) v
      rw [show fderiv ℝ g w v = -v from eq_neg_of_add_eq_zero_right hv, norm_neg] at h1
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-! ### Crossings -/

/-- Two maps into a four-manifold with independent differentials. -/
private def Crosses {EA EB : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] (c : EA → M) (d : EB → M) (a : EA) (b : EB) :
    Prop :=
  ∀ u v, (show EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ, EA) (𝓡∂ 4) c a u) =
    mfderiv 𝓘(ℝ, EB) (𝓡∂ 4) d b v → u = 0 ∧ v = 0

variable {EA EB : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [NormedAddCommGroup EB]
  [NormedSpace ℝ EB] {c : EA → M} {d : EB → M} {a : EA} {b : EB}

private theorem Crosses.symm (h : Crosses c d a b) : Crosses d c b a :=
  fun u v e => (h v u e.symm).symm

/-- Independent differentials of two surfaces span. -/
private theorem Crosses.surjective_sumDeriv [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB]
    (h : Crosses c d a b) (hA : finrank ℝ EA = 2) (hB : finrank ℝ EB = 2) :
    Surjective (sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) (𝓡∂ 4) c d a b) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℝ (EA × EB) = finrank ℝ (EuclideanSpace ℝ (Fin 4)) by
      simp [hA, hB])).1 ((injective_iff_map_eq_zero _).2 ?_)
  rintro ⟨u, v⟩ hp
  obtain ⟨hu, hv⟩ := h u (-v) ((eq_neg_of_add_eq_zero_left hp).trans
    (map_neg (mfderiv 𝓘(ℝ, EB) (𝓡∂ 4) d b) v).symm)
  exact Prod.ext hu (neg_eq_zero.1 hv)

/-- The cap is reparametrised by the squashed plane. -/
private theorem Crosses.comp_squash {h' : ℂ → M} {z : ℂ} (h : Crosses h' d (squash 1 z) b)
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 4) h' (squash 1 z)) :
    Crosses (fun y => h' (squash 1 y)) d z b := by
  intro u v e
  have hs := (isLocalDiffeomorph_squash (E := ℂ) one_pos) z
  rw [show (fun y => h' (squash 1 y)) = h' ∘ squash 1 from rfl,
    mfderiv_comp z hd (hs.contMDiffAt.mdifferentiableAt (by simp))] at e
  obtain ⟨h1, h2⟩ := h _ v e
  exact ⟨(hs.mfderivToContinuousLinearEquiv (by simp)).injective (h1.trans (map_zero _).symm), h2⟩

/-! ### Pushing one cap -/

variable {Γ : ℂ × ℂ → M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- The pushed cap is a cap of the pushed map. -/
private theorem capMap_capPush (A : Fin 6 → ℂ × ℂ) (z : ℂ) :
    capMap (Γ ∘ capPush χ A) z = Γ (capCoord (push χ A (squash 1 z))) :=
  congrArg Γ (capPush_cap A _)

/-- Where the coordinates about the cap read the manifold. -/
private def capDomain (Γ : ℂ × ℂ → M) : Set (ℂ × ℂ) :=
  {v | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Γ ∘ capCoord) v}

private theorem isOpen_capDomain : IsOpen (capDomain Γ) := isOpen_iff_mem_nhds.2 fun v hv => by
  obtain ⟨Φ, hp, heq⟩ := hv
  exact mem_of_superset (Φ.open_source.mem_nhds hp) fun x hx => ⟨Φ, hx, heq⟩

variable [IsManifold (𝓡∂ 4) ∞ M]

omit [IsManifold (𝓡∂ 4) ∞ M] in
private theorem push_mem_capDomain {A : Fin 6 → ℂ × ℂ}
    (hA : ∀ w ∈ cappedTorus, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Γ (capPush χ A w))
    {x : ℂ} (hx : ‖x‖ ≤ 1) : push χ A x ∈ capDomain Γ := by
  have h := hA (-1, x) (Or.inr ⟨rfl, mem_closedBall_zero_iff.2 hx⟩)
  rw [capPush_cap] at h
  exact IsLocalDiffeomorphAt.comp _ _ (capCoord.isLocalDiffeomorph _) h

omit [IsManifold (𝓡∂ 4) ∞ M] in
private theorem mdifferentiableAt_push {A : Fin 6 → ℂ × ℂ} (hχ : ContDiff ℝ 1 χ) {x : ℂ}
    (hx : push χ A x ∈ capDomain Γ) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun y => Γ (capCoord (push χ A y))) x :=
  (hx.contMDiffAt.mdifferentiableAt (by simp)).comp x
    ((DiscEmbedding.contDiff_push hχ A).differentiable one_ne_zero x).mdifferentiableAt

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- The pushed cap is smooth. -/
private theorem contMDiff_capMap_capPush {A : Fin 6 → ℂ × ℂ} (hχ : ContDiff ℝ 1 χ)
    (hA : ∀ w ∈ cappedTorus, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Γ (capPush χ A w)) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) 1 (capMap (Γ ∘ capPush χ A)) := fun z => by
  rw [show capMap (Γ ∘ capPush χ A) =
    (Γ ∘ capCoord) ∘ fun y => push χ A (squash 1 y) from funext (capMap_capPush A)]
  exact ((push_mem_capDomain hA (norm_squash_lt one_pos z).le).contMDiffAt.of_le (by simp)).comp z
    ((DiscEmbedding.contDiff_push hχ A).contMDiff.comp
      ((isLocalDiffeomorph_squash one_pos).contMDiff.of_le (by simp)) z)

/-- **Almost every push** puts one cap in general position with itself. -/
private theorem ae_cap_self (hχ : ContDiff ℝ 1 χ) :
    ∀ᵐ A ∂(Measure.addHaar : Measure (Fin 6 → ℂ × ℂ)),
      (∀ w ∈ cappedTorus, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Γ (capPush χ A w)) →
      (∀ z z' : ℂ, z ≠ z' → χ (squash 1 z) ≠ 0 →
        capMap (Γ ∘ capPush χ A) z = capMap (Γ ∘ capPush χ A) z' →
        Crosses (capMap (Γ ∘ capPush χ A)) (capMap (Γ ∘ capPush χ A)) z z') ∧
      ∀ z₁ z₂ z₃ : ℂ, z₁ ≠ z₂ → z₁ ≠ z₃ → z₂ ≠ z₃ → χ (squash 1 z₁) ≠ 0 → χ (squash 1 z₂) ≠ 0 →
        capMap (Γ ∘ capPush χ A) z₁ = capMap (Γ ∘ capPush χ A) z₃ →
        capMap (Γ ∘ capPush χ A) z₂ ≠ capMap (Γ ∘ capPush χ A) z₃ := by
  have hq : ∀ v ∈ capDomain Γ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Γ ∘ capCoord) v :=
    fun v hv => hv
  filter_upwards [DiscEmbedding.ae_transverse_double isOpen_capDomain hq (by simp) hχ _,
    DiscEmbedding.ae_not_triple isOpen_capDomain hq (by simp) hχ _] with A hd ht hA
  have hm : ∀ z, push χ A (squash 1 z) ∈ capDomain Γ := fun z =>
    push_mem_capDomain hA (norm_squash_lt one_pos z).le
  have hne : ∀ {x y : ℂ}, x ≠ y → squash 1 x ≠ squash 1 y := fun h =>
    (injective_squash one_pos).ne h
  constructor
  · intro z z' h hz he
    simp only [capMap_capPush] at he
    rw [show capMap (Γ ∘ capPush χ A) = fun y => Γ (capCoord (push χ A (squash 1 y))) from
      funext (capMap_capPush A)]
    refine Crosses.comp_squash (h' := fun y => Γ (capCoord (push χ A y))) (Crosses.symm ?_)
      (mdifferentiableAt_push hχ (hm z))
    refine Crosses.comp_squash (h' := fun y => Γ (capCoord (push χ A y))) (Crosses.symm ?_)
      (mdifferentiableAt_push hχ (hm z'))
    exact hd _ _ (hne h) hz (hm z) (hm z') he
  · intro z₁ z₂ z₃ h12 h13 h23 h1 h2 he
    simp only [capMap_capPush] at he ⊢
    exact ht _ _ _ (hne h12) (hne h13) (hne h23) h1 h2 (hm _) (hm _) (hm _) he

/-- **Almost every push** makes one cap cross a given surface. -/
private theorem ae_cap_surface [FiniteDimensional ℝ EA] (hχ : ContDiff ℝ 1 χ)
    (hc : ContMDiff 𝓘(ℝ, EA) (𝓡∂ 4) 1 c) (hEA : finrank ℝ EA = 2) :
    ∀ᵐ A ∂(Measure.addHaar : Measure (Fin 6 → ℂ × ℂ)),
      (∀ w ∈ cappedTorus, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Γ (capPush χ A w)) →
      ∀ z a, χ (squash 1 z) ≠ 0 → capMap (Γ ∘ capPush χ A) z = c a →
        Crosses (capMap (Γ ∘ capPush χ A)) c z a := by
  have hq : ∀ v ∈ capDomain Γ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Γ ∘ capCoord) v :=
    fun v hv => hv
  filter_upwards [DiscEmbedding.ae_transverse_surface isOpen_capDomain hq (by simp) hχ _
    isOpen_univ hc.contMDiffOn hEA] with A ht hA z a hz he
  have hm := push_mem_capDomain hA (norm_squash_lt one_pos z).le
  rw [capMap_capPush] at he
  rw [show capMap (Γ ∘ capPush χ A) = fun y => Γ (capCoord (push χ A (squash 1 y))) from
    funext (capMap_capPush A)]
  exact Crosses.comp_squash (h' := fun y => Γ (capCoord (push χ A y)))
    (ht _ hz hm a trivial he) (mdifferentiableAt_push hχ hm)

/-! ### The system -/

variable {f : κ → EuclideanSpace ℝ (Fin 2) → M} {G : κ → ℂ × ℂ → M} {ρ r : ℝ}

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- A point of the capped torus over a disc smaller than the cap is in the cap. -/
private theorem fst_eq_of_norm_lt {w : ℂ × ℂ} (hw : w ∈ cappedTorus) (hr : r ≤ 1)
    (h : ‖w.2‖ < r) : w.1 = -1 :=
  hw.elim (fun hT => absurd (mem_sphere_zero_iff_norm.1 hT.2 ▸ h) (not_lt.2 hr)) fun hc => hc.1

variable [T2Space M]

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- Pushes are near the identity. -/
private theorem tendsto_capPush {Z : Type*} [TopologicalSpace Z] (hχ : ContDiff ℝ 1 χ)
    {P : Z → Fin 6 → ℂ × ℂ} {p : Z → ℂ × ℂ} (hP : Continuous P) (hp : Continuous p) {z₀ : Z}
    (h0 : P z₀ = 0) : Tendsto (fun z => capPush χ (P z) (p z)) (𝓝 z₀) (𝓝 (p z₀)) := by
  have hc : Continuous fun z => capPush χ (P z) (p z) := (continuous_capPush hχ).comp₂ hP hp
  exact hc.tendsto' z₀ (p z₀) (by rw [h0, capPush_zero])

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- Near one pair of points small pushes keep the meetings over smaller caps. -/
private theorem IsCappedSystem.eventually_keeps_pair (h : IsCappedSystem f G ρ)
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) (hρr : ρ < r) (hr : r ≤ 1) {k l : κ}
    {w w' : ℂ × ℂ} (hw : w ∈ cappedTorus) (hw' : w' ∈ cappedTorus) :
    ∀ᶠ z : (κ → Fin 6 → ℂ × ℂ) × ((ℂ × ℂ) × (ℂ × ℂ)) in 𝓝 (0, (w, w')),
      z.2 ∈ cappedTorus ×ˢ cappedTorus →
      G k (capPush χ (z.1 k) z.2.1) = G l (capPush χ (z.1 l) z.2.2) →
      (k = l ∧ z.2.1 = z.2.2) ∨
        (z.2.1.1 = -1 ∧ ‖z.2.1.2‖ < r) ∧ z.2.2.1 = -1 ∧ ‖z.2.2.2‖ < r := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have h1 := tendsto_capPush (Z := (κ → Fin 6 → ℂ × ℂ) × ((ℂ × ℂ) × (ℂ × ℂ))) hχ1
    (P := fun z => z.1 k) (p := fun z => z.2.1) ((continuous_apply k).comp continuous_fst)
    continuous_snd.fst (z₀ := (0, (w, w'))) rfl
  have h2 := tendsto_capPush (Z := (κ → Fin 6 → ℂ × ℂ) × ((ℂ × ℂ) × (ℂ × ℂ))) hχ1
    (P := fun z => z.1 l) (p := fun z => z.2.2) ((continuous_apply l).comp continuous_fst)
    continuous_snd.snd (z₀ := (0, (w, w'))) rfl
  have hcont : ∀ k, ∀ v ∈ cappedTorus, ContinuousAt (G k) v := fun k v hv =>
    (h.isLocalDiffeomorphAt k v hv).contMDiffAt.continuousAt
  by_cases he : G k w = G l w'
  · rcases h.meeting k l w hw w' hw' he with ⟨rfl, rfl⟩ | ⟨⟨-, hn⟩, -, hn'⟩
    · obtain ⟨φ, hwφ, hφ⟩ := h.isLocalDiffeomorphAt k w hw
      have hU := φ.open_source.mem_nhds hwφ
      have hc : Tendsto (fun z : (κ → Fin 6 → ℂ × ℂ) × ((ℂ × ℂ) × (ℂ × ℂ)) => z.1 k)
          (𝓝 (0, (w, w))) (𝓝 0) := ((continuous_apply k).comp continuous_fst).tendsto' _ _ rfl
      filter_upwards [h1.eventually hU, h2.eventually hU,
        hc.eventually (eventually_capPush hχ hsupp)] with z hz1 hz2 hz3 _ hze
      exact Or.inl ⟨rfl, hz3.1 (φ.toPartialEquiv.injOn hz1 hz2
        ((hφ hz1).symm.trans (hze.trans (hφ hz2))))⟩
    · have hn1 : ContinuousAt (fun z : (κ → Fin 6 → ℂ × ℂ) × ((ℂ × ℂ) × (ℂ × ℂ)) => ‖z.2.1.2‖)
          (0, (w, w')) := continuous_snd.fst.snd.norm.continuousAt
      have hn2 : ContinuousAt (fun z : (κ → Fin 6 → ℂ × ℂ) × ((ℂ × ℂ) × (ℂ × ℂ)) => ‖z.2.2.2‖)
          (0, (w, w')) := continuous_snd.snd.snd.norm.continuousAt
      filter_upwards [hn1.eventually_lt_const (hn.trans hρr),
        hn2.eventually_lt_const (hn'.trans hρr)] with z hz1 hz2 hzK _
      exact Or.inr ⟨⟨fst_eq_of_norm_lt hzK.1 hr hz1, hz1⟩, fst_eq_of_norm_lt hzK.2 hr hz2, hz2⟩
  · filter_upwards [(((hcont k w hw).tendsto.comp h1).prodMk_nhds
      ((hcont l w' hw').tendsto.comp h2)).eventually
        ((isClosed_diagonal (X := M)).isOpen_compl.mem_nhds he)] with z hz _ hze
    exact absurd hze hz

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- **Small pushes** keep the meetings over smaller caps. -/
private theorem IsCappedSystem.eventually_keeps [Finite κ] (h : IsCappedSystem f G ρ)
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) (hρr : ρ < r) (hr : r ≤ 1) {C : Set M}
    (hC : ∀ k, MapsTo (G k) cappedTorus (interior C)) :
    ∀ᶠ A in 𝓝 (0 : κ → Fin 6 → ℂ × ℂ),
      (∀ k, Injective (capPush χ (A k)) ∧
        (∀ w, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (capPush χ (A k)) w) ∧
        ∀ w ∈ cappedTorus, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (G k) (capPush χ (A k) w) ∧
          G k (capPush χ (A k) w) ∈ interior C) ∧
      ∀ k l, ∀ p ∈ cappedTorus ×ˢ cappedTorus,
        G k (capPush χ (A k) p.1) = G l (capPush χ (A l) p.2) →
        (k = l ∧ p.1 = p.2) ∨ (p.1.1 = -1 ∧ ‖p.1.2‖ < r) ∧ p.2.1 = -1 ∧ ‖p.2.2‖ < r := by
  have hpair : ∀ k l, ∀ᶠ A in 𝓝 (0 : κ → Fin 6 → ℂ × ℂ), ∀ p ∈ cappedTorus ×ˢ cappedTorus,
      p ∈ cappedTorus ×ˢ cappedTorus →
      G k (capPush χ (A k) p.1) = G l (capPush χ (A l) p.2) →
      (k = l ∧ p.1 = p.2) ∨ (p.1.1 = -1 ∧ ‖p.1.2‖ < r) ∧ p.2.1 = -1 ∧ ‖p.2.2‖ < r := fun k l =>
    (isCompact_cappedTorus.prod isCompact_cappedTorus).eventually_forall_of_forall_eventually
      fun p hp => h.eventually_keeps_pair hχ hsupp hρr hr hp.1 hp.2
  refine (eventually_all.2 fun k => ?_).and (eventually_all.2 fun k => eventually_all.2 fun l =>
    (hpair k l).mono fun A hA p hp => hA p hp hp)
  have hk : Tendsto (fun A : κ → Fin 6 → ℂ × ℂ => A k) (𝓝 0) (𝓝 0) :=
    (continuous_apply k).tendsto' 0 0 rfl
  filter_upwards [hk.eventually (eventually_capPush hχ hsupp),
    isCompact_cappedTorus.eventually_forall_of_forall_eventually
      (P := fun (A : κ → Fin 6 → ℂ × ℂ) w =>
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (G k) (capPush χ (A k) w) ∧
          G k (capPush χ (A k) w) ∈ interior C) fun w hw => by
      obtain ⟨φ, hwφ, hφ⟩ := h.isLocalDiffeomorphAt k w hw
      have ht := tendsto_capPush (Z := (κ → Fin 6 → ℂ × ℂ) × (ℂ × ℂ))
        (hχ.of_le (by simp)) (P := fun z => z.1 k) (p := fun z => z.2)
        ((continuous_apply k).comp continuous_fst) continuous_snd (z₀ := (0, w)) rfl
      exact ht.eventually ((show ∀ᶠ v in 𝓝 w,
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (G k) v from
        mem_of_superset (φ.open_source.mem_nhds hwφ) fun v hv => ⟨φ, hv, hφ⟩).and
          ((h.isLocalDiffeomorphAt k w hw).contMDiffAt.continuousAt.eventually_mem
            (isOpen_interior.mem_nhds (hC k hw))))] with A hA hA'
  exact ⟨hA.1, hA.2, hA'⟩

/-- **General position**: pushed caps form a system, the tori and the point over `(1, 1)` left
fixed. -/
theorem IsCappedSystem.exists_generic [Finite κ] (h : IsCappedSystem f G ρ) (hρ : ρ < 1)
    {C : Set M} (hC : ∀ k, MapsTo (G k) cappedTorus (interior C)) :
    ∃ G' : κ → ℂ × ℂ → M, IsCliffordSystem f G' ∧
      (∀ k, MapsTo (G' k) cappedTorus (interior C)) ∧
      ∀ k, eastMap (G' k) = eastMap (G k) ∧ G' k (1, 1) = G k (1, 1) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨r, hr0, hρr, hr⟩ : ∃ r, 0 < r ∧ ρ < r ∧ r < 1 :=
    ⟨(max ρ 0 + 1) / 2, by linarith [le_max_right ρ 0], by linarith [le_max_left ρ 0],
      by linarith [max_lt hρ one_pos]⟩
  let φ : ContDiffBump (0 : ℂ) := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  set χ : ℂ → ℝ := ⇑φ with hχdef
  have hχ : ContDiff ℝ ∞ χ := φ.contDiff
  have hχ1 : ContDiff ℝ 1 χ := φ.contDiff
  have hχr : ∀ x, χ x ≠ 0 ↔ ‖x‖ < r := fun x => by
    rw [← mem_support, hχdef, φ.support_eq, mem_ball_zero_iff]
  obtain ⟨ε, hε, hA⟩ := Metric.eventually_nhds_iff.1
    (h.eventually_keeps hχ φ.hasCompactSupport hρr hr.le hC)
  have hball : ∀ A : κ → Fin 6 → ℂ × ℂ, (∀ k, dist (A k) 0 < ε) → dist A 0 < ε := fun A h' =>
    (dist_pi_lt_iff hε).2 h'
  let capped : (κ → Fin 6 → ℂ × ℂ) → κ → ℂ → M := fun A k => capMap (G k ∘ capPush χ (A k))
  suffices key : ∀ s : Finset κ, ∃ A : κ → Fin 6 → ℂ × ℂ, (∀ k, dist (A k) 0 < ε) ∧ ∀ k ∈ s,
      (∀ l ∈ s, ∀ z z', (k = l → z ≠ z') → capped A k z = capped A l z' →
        Crosses (capped A k) (capped A l) z z') ∧
      (∀ z₁ z₂ z₃, z₁ ≠ z₂ → z₁ ≠ z₃ → z₂ ≠ z₃ → capped A k z₁ = capped A k z₃ →
        capped A k z₂ ≠ capped A k z₃) ∧
      ∀ l a z, capped A k z = f l a → Crosses (capped A k) (f l) z a by
    obtain ⟨A, hAε, hAk⟩ := key Finset.univ
    obtain ⟨hA1, hA2⟩ := hA (hball A hAε)
    have hfix : ∀ k (w : ℂ × ℂ), r ≤ ‖w.2‖ → capPush χ (A k) w = w := fun k w hw =>
      capPush_of_eq_zero _ (by_contra fun hn => ((hχr _).1 hn).not_ge hw)
    have heast : ∀ k, eastMap (G k ∘ capPush χ (A k)) = eastMap (G k) := fun k =>
      funext fun w => congrArg (G k) (hfix k _ (by
        rw [mem_sphere_zero_iff_norm.1 (eastBranch_zero_mem w).2]; exact hr.le))
    refine ⟨fun k => G k ∘ capPush χ (A k),
      { isLocalDiffeomorphAt := fun k w hw =>
          IsLocalDiffeomorphAt.comp _ _ ((hA1 k).2.1 w) ((hA1 k).2.2 w hw).1
        meeting := fun k l w hw w' hw' he =>
          (hA2 k l (w, w') ⟨hw, hw'⟩ he).imp_right fun ⟨⟨a, b⟩, c, d⟩ =>
            ⟨⟨a, b.trans hr⟩, c, d.trans hr⟩
        transverse := fun k l z z' hne he =>
          ((hAk k (Finset.mem_univ k)).1 l (Finset.mem_univ l) z z' hne he).surjective_sumDeriv
            Complex.finrank_real_complex Complex.finrank_real_complex
        not_triple := fun k a b c => (hAk k (Finset.mem_univ k)).2.1 a b c
        smooth_disc := h.smooth_disc
        disc_meeting := fun k l a w hw he => ?_
        transverse_cap := fun k l a z he =>
          ((hAk k (Finset.mem_univ k)).2.2 l a z he.symm).symm.surjective_sumDeriv (by simp)
            Complex.finrank_real_complex
        transverse_east := fun k l a he => ?_ },
      fun k w hw => ((hA1 k).2.2 w hw).2,
      fun k => ⟨heast k, congrArg (G k) (hfix k (1, 1) (by simpa using hr.le))⟩⟩
    · rcases lt_or_ge ‖w.2‖ r with hlt | hge
      · exact Or.inr ⟨fst_eq_of_norm_lt hw hr.le hlt, hlt.trans hr⟩
      · rw [Function.comp_apply, hfix k w hge] at he
        exact (h.disc_meeting k l a w hw he).imp_right fun hh => ⟨hh.1, hh.2.trans hρ⟩
    · rw [heast k] at he ⊢
      exact h.transverse_east k l a he
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun k => by simpa using hε, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | insert k₀ s hk₀ ih =>
    obtain ⟨A, hAε, hAs⟩ := ih
    have hLD := fun k w hw => (((hA (hball A hAε)).1 k).2.2 w hw).1
    obtain ⟨B, hB, ⟨hself, hdisc, hold⟩⟩ := DiscEmbedding.exists_of_eventually_of_ae
      (Metric.eventually_nhds_iff.2 ⟨ε, hε, fun B hB => hB⟩)
      (((ae_cap_self (Γ := G k₀) hχ1).and
        ((ae_all_iff.2 fun l => ae_cap_surface (Γ := G k₀) hχ1 (h.smooth_disc l) (by simp)).and
        (ae_all_iff.2 fun j : κ => ae_cap_surface (Γ := G k₀) hχ1
          (contMDiff_capMap_capPush hχ1 (hLD j)) Complex.finrank_real_complex))))
    set A' := Function.update A k₀ B with hA'
    have hA'ε : ∀ k, dist (A' k) 0 < ε := fun k => by
      rcases eq_or_ne k k₀ with rfl | hk
      · simpa [hA'] using hB
      · simpa [hA', hk] using hAε k
    obtain ⟨hA1, hA2⟩ := hA (hball A' hA'ε)
    have hmem : ∀ z : ℂ, ((-1 : ℂ), squash 1 z) ∈ cappedTorus := fun z =>
      Or.inr ⟨rfl, mem_closedBall_zero_iff.2 (norm_squash_lt one_pos z).le⟩
    have hmove : ∀ k l z z', (k = l → z ≠ z') → capped A' k z = capped A' l z' →
        χ (squash 1 z) ≠ 0 := fun k l z z' hne he => by
      rcases hA2 k l ((-1, squash 1 z), (-1, squash 1 z')) ⟨hmem z, hmem z'⟩
          he with ⟨hkl, hzz⟩ | ⟨⟨-, hz⟩, -⟩
      · exact absurd (injective_squash one_pos (congrArg Prod.snd hzz)) (hne hkl)
      · exact (hχr _).2 hz
    have hnew : capped A' k₀ = capMap (G k₀ ∘ capPush χ B) := by simp [capped, hA']
    have hold' : ∀ k ∈ s, capped A' k = capped A k := fun k hk => by
      simp [capped, hA', ne_of_mem_of_not_mem hk hk₀]
    have hLD₀ : ∀ w ∈ cappedTorus,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (G k₀) (capPush χ B w) := fun w hw => by
      simpa [hA'] using ((hA1 k₀).2.2 w hw).1
    refine ⟨A', hA'ε, fun k hk => ⟨fun l hl z z' hne he => ?_, ?_, fun l a z he => ?_⟩⟩
    · have hmk := hmove k l z z' hne he
      have hml := hmove l k z' z (fun e => (hne e.symm).symm) he.symm
      rcases Finset.mem_insert.1 hk with rfl | hks
      · rcases Finset.mem_insert.1 hl with rfl | hls
        · rw [hnew] at he ⊢
          exact (hself hLD₀).1 z z' (hne rfl) hmk he
        · rw [hnew, hold' l hls] at he ⊢
          exact hold l hLD₀ z z' hmk he
      · rcases Finset.mem_insert.1 hl with rfl | hls
        · rw [hnew, hold' k hks] at he ⊢
          exact (hold k hLD₀ z' z hml he.symm).symm
        · rw [hold' k hks, hold' l hls] at he ⊢
          exact (hAs k hks).1 l hls z z' hne he
    · rcases Finset.mem_insert.1 hk with rfl | hks
      · intro z₁ z₂ z₃ h12 h13 h23 he he'
        have h1 := hmove k k z₁ z₃ (fun _ => h13) he
        have h2 := hmove k k z₂ z₃ (fun _ => h23) he'
        rw [hnew] at he he'
        exact (hself hLD₀).2 z₁ z₂ z₃ h12 h13 h23 h1 h2 he he'
      · rw [hold' k hks]
        exact (hAs k hks).2.1
    · rcases Finset.mem_insert.1 hk with rfl | hks
      · rw [hnew] at he ⊢
        refine hdisc l hLD₀ z a ((hχr _).2 (not_le.1 fun hz => ?_)) he
        have hw : capPush χ B ((-1 : ℂ), squash 1 z) = (-1, squash 1 z) :=
          capPush_of_eq_zero _ (by_contra fun hn => ((hχr _).1 hn).not_ge hz)
        have he' : f l a = G k (-1, squash 1 z) :=
          he.symm.trans (congrArg (G k) hw)
        rcases h.disc_meeting k l a _ (hmem z) he' with h' | ⟨-, h'⟩
        · exact absurd (congrArg Prod.fst h') (by norm_num)
        · exact absurd (h'.trans hρr) (not_lt.2 hz)
      · rw [hold' k hks] at he ⊢
        exact (hAs k hks).2.2 l a z he

end SimplyConnectedFour
