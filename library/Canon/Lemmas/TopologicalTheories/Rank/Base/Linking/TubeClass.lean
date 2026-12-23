/-
The rational classes with compact support in an embedded open tube of a knot.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.Primitive

/-!
# Classes with compact support in the tube of a knot

The class dual to a knot spans the classes with compact support in an open tube of it, and its
value on a chain bounded by a meridian is the sign of the tube.

## Main results

* `FarTopology.Rank.Base.IsKnotPrimitive.exists_sub_smul_mem`: the class spans.
* `FarTopology.Rank.Base.curveLinkingNumber_meridianLoop`: the linking number of a meridian.
-/

open Set Metric Topology AlgebraicTopology Knot Knot.HalfSolvable
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.Rank.Base

variable {M : Type} [TopologicalSpace M] {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The closed solid torus of radius `R` of a tube, in the ambient space. -/
def tubeBall (e : C(EuclideanSpace ℝ (Fin 3), M)) (T : Tube K) (R : ℝ) : Set M :=
  e '' (T 0 '' (univ ×ˢ closedBall (0 : ℂ) R))

/-- Multiplication of the disc coordinate by a real number. -/
def scaleDisc (ρ : ℝ) : C(Circle × ℂ, Circle × ℂ) := ⟨fun p => (p.1, (ρ : ℂ) * p.2), by fun_prop⟩

/-- The open solid torus of radius `ρ` of a tube, read on the product with the plane. -/
def tubeEmbedding (e : C(EuclideanSpace ℝ (Fin 3), M)) (T : Tube K) (ρ : ℝ) : C(Circle × ℂ, M) :=
  e.comp (T.circleTubeMap.comp ((scaleDisc ρ).comp shrink))

variable (e : C(EuclideanSpace ℝ (Fin 3), M)) (T : Tube K)

/-- The points of a closed solid torus. -/
theorem mem_tubeBall_iff {R : ℝ} {x : M} :
    x ∈ tubeBall e T R ↔ ∃ p : Circle × ℂ, ‖p.2‖ ≤ R ∧ e (T.circleTubeMap p) = x := by
  constructor
  · rintro ⟨_, ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩, rfl⟩
    exact ⟨(Circle.exp t, v), mem_closedBall_zero_iff.1 hv, by rw [T.circleTubeMap_exp]⟩
  · rintro ⟨⟨u, v⟩, hv, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
    exact ⟨_, ⟨(t, v), ⟨mem_univ _, mem_closedBall_zero_iff.2 hv⟩, rfl⟩,
      by rw [T.circleTubeMap_exp]⟩

/-- A closed solid torus is the image of a product. -/
theorem tubeBall_eq (R : ℝ) :
    tubeBall e T R = (e.comp T.circleTubeMap) '' (univ ×ˢ closedBall (0 : ℂ) R) := by
  ext x
  rw [mem_tubeBall_iff]
  simp

/-- A closed solid torus is compact. -/
theorem isCompact_tubeBall (R : ℝ) : IsCompact (tubeBall e T R) := by
  rw [tubeBall_eq]
  exact (isCompact_univ.prod (isCompact_closedBall _ _)).image (ContinuousMap.continuous _)

/-- Closed solid tori grow with the radius. -/
theorem tubeBall_mono {R R' : ℝ} (h : R ≤ R') : tubeBall e T R ⊆ tubeBall e T R' :=
  image_mono (image_mono (prod_mono Subset.rfl (closedBall_subset_closedBall h)))

/-- An open set around a closed solid torus holds a larger one. -/
theorem exists_gt_tubeBall_subset {R R' : ℝ} (hR : 0 ≤ R) (hRR : R < R') {U : Set M}
    (hU : IsOpen U) (h : tubeBall e T R ⊆ U) :
    ∃ ρ, R < ρ ∧ ρ < R' ∧ tubeBall e T ρ ⊆ U := by
  rw [tubeBall_eq, image_subset_iff] at h
  obtain ⟨a, b, -, hb, hua, hcb, hab⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_closedBall (0 : ℂ) R) (hU.preimage (ContinuousMap.continuous _)) h
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) R).exists_cthickening_subset_open hb hcb
  rw [cthickening_closedBall hδ.le hR] at hsub
  refine ⟨min (R + δ) ((R + R') / 2), lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt (by linarith), ?_⟩
  rw [tubeBall_eq, image_subset_iff]
  rintro ⟨u, v⟩ ⟨-, hv⟩
  exact hab ⟨hua (mem_univ u), hsub (closedBall_subset_closedBall
    ((min_le_left _ _).trans (le_of_eq (by ring))) hv)⟩

/-- The open solid torus lies in the closed one. -/
theorem range_tubeEmbedding_subset {ρ : ℝ} (hρ : 0 < ρ) :
    range (tubeEmbedding e T ρ) ⊆ tubeBall e T ρ := by
  rintro _ ⟨p, rfl⟩
  refine (mem_tubeBall_iff e T).2 ⟨scaleDisc ρ (shrink p), ?_, rfl⟩
  show ‖(ρ : ℂ) * (shrink p).2‖ ≤ ρ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  exact mul_le_of_le_one_right hρ.le (norm_shrink_lt p).le

/-- A smaller closed solid torus lies in the open one. -/
theorem tubeBall_subset_range {R ρ : ℝ} (hR : 0 ≤ R) (h : R < ρ) :
    tubeBall e T R ⊆ range (tubeEmbedding e T ρ) := by
  intro x hx
  obtain ⟨⟨u, v⟩, hv, rfl⟩ := (mem_tubeBall_iff e T).1 hx
  have hρ : 0 < ρ := hR.trans_lt h
  have hmem : (ρ : ℂ)⁻¹ * v ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ, inv_mul_lt_iff₀ hρ, mul_one]
    exact lt_of_le_of_lt hv h
  refine ⟨(u, Homeomorph.unitBall.symm ⟨_, hmem⟩), ?_⟩
  show e (T.circleTubeMap (u, (ρ : ℂ) *
    (Homeomorph.unitBall (Homeomorph.unitBall.symm ⟨_, hmem⟩) : ℂ))) = _
  rw [Homeomorph.apply_symm_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hρ.ne')]

variable {e T}

/-- The open solid torus is openly embedded. -/
theorem isOpenEmbedding_tubeEmbedding (he : IsOpenEmbedding e) {ρ : ℝ} (hρ : 0 < ρ) :
    IsOpenEmbedding (tubeEmbedding e T ρ) := by
  refine he.comp (T.isOpenEmbedding_circleTubeMap.comp ?_)
  exact ((Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft₀ (ρ : ℂ)
    (Complex.ofReal_ne_zero.2 hρ.ne'))).isOpenEmbedding.comp isOpenEmbedding_shrink

variable [T2Space M] {O : singularChain M 3 → M → Prop} {k : ℚ}
  {l : singularCochain M ℚ 1}

/-- **The class of the knot spans.**  Every class with compact support in the open solid torus is
a multiple of the class of the knot up to a coboundary with compact support there. -/
theorem IsKnotPrimitive.exists_sub_smul_mem {r : ℝ} (hO : IsOrientation O) (hk : k ≠ 0)
    (he : IsOpenEmbedding e) (hr : 0 < r)
    (h : IsKnotPrimitive O e k K (range (tubeEmbedding e T r)) l) {φ : singularCochain M ℚ 2}
    (hφ : φ ∈ compactSupportCocycles (range (tubeEmbedding e T r)) 2) :
    ∃ a : ℚ, φ - a • singularCoboundary ℚ M ℚ 1 l ∈
      compactSupportCoboundaries (range (tubeEmbedding e T r)) 2 := by
  have hι := isOpenEmbedding_tubeEmbedding (T := T) he hr
  set ι := tubeEmbedding e T r with hιdef
  have hB := hι.isOpen_range
  have h3 : (1 : ℕ) + 2 = 3 := rfl
  set c : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => T.circleTubeMap (z, 0), by fun_prop⟩ with hcdef
  have hpair := h.pairing c (fun t => (T.circleTubeMap_exp t 0).trans (T.core 0 t))
  set core : singularCochain M ℚ 1 → ℚ :=
    fun x => Finsupp.linearCombination ℤ x (loopChain (e.comp c)) with hcore
  have hO' : IsOrientation (pullbackOrientation ι O) := hO.pullback hι.isLocalHomeomorph
  -- cocycles without value on the core pair to zero
  have hzero : ∀ x ∈ cocyclesOn (range ι) 1, core x = 0 →
      Oriented.cupPairing O (range ι) x φ = 0 := by
    intro x hx hx0
    rw [Oriented.cupPairing_pullback hι hO' hO
      (mapsOrientation_pullbackOrientation_self hO hι.injective) hB Subset.rfl h3 hx hφ]
    set ψ := singularCochainMap ℚ ℚ 1 ι x with hψdef
    have hψ : ψ ∈ singularCocyclesB ℚ (Circle × ℂ) ℚ 1 := by
      rw [← cocyclesOn_univ, show (univ : Set (Circle × ℂ)) = ι ⁻¹' range ι from
        (preimage_range _).symm]
      exact singularCochainMap_mem_cocyclesOn _ hx
    have hlong : ψ (SingularSimplex.ofPath ((Circle.loop 0 1).map longitudeMap.continuous)) =
        0 := by
      rw [apply_longitude_eq_core hψ, hψdef, linearCombination_singularCochainMap_eq (R := ℚ),
        singularChainPush, lmapDomain_loopChain, ← hx0, hcore]
      congr 2
      refine ContinuousMap.ext fun z => ?_
      show e (T.circleTubeMap (z, (r : ℂ) * (shrink (z, 0)).2)) = e (T.circleTubeMap (z, 0))
      rw [(shrink_snd_eq_zero_iff (z, (0 : ℂ))).2 rfl, mul_zero]
    have hmem := sub_smul_longitude_mem hψ
    rw [hlong, zero_smul, sub_zero, ← coboundariesOn_univ] at hmem
    exact Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO' isOpen_univ h3 hmem
      (singularCochainMap_mem_compactSupportCocycles_of_subset hι hφ)
  obtain ⟨a, ha⟩ : ∃ a : ℚ, ∀ x ∈ cocyclesOn (range ι) 1,
      Oriented.cupPairing O (range ι) x φ = a * (k * core x) := by
    by_cases hex : ∃ x₁ ∈ cocyclesOn (range ι) 1, core x₁ ≠ 0
    · obtain ⟨x₁, hx₁, hne⟩ := hex
      refine ⟨Oriented.cupPairing O (range ι) x₁ φ / (k * core x₁), fun x hx => ?_⟩
      have h0 := hzero (x - (core x / core x₁) • x₁)
        (Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hx₁)) (by
          simp only [hcore] at hne ⊢
          rw [linearCombination_sub_cochain, linearCombination_smul_cochain, smul_eq_mul,
            div_mul_cancel₀ _ hne, sub_self])
      rw [Oriented.cupPairing_sub_left hO hB h3 hx (Submodule.smul_mem _ _ hx₁) hφ,
        Oriented.cupPairing_smul_left hO hB h3 _ hx₁ hφ, sub_eq_zero] at h0
      rw [h0]
      field_simp
    · push Not at hex
      exact ⟨0, fun x hx => by rw [hzero x hx (hex x hx), zero_mul]⟩
  refine ⟨a, TopologicalFour.SolvableAlgebraic.mem_compactSupportCoboundaries_of_forall_cupPairing
    hO (by norm_num) hB h3 (Submodule.sub_mem _ hφ (Submodule.smul_mem _ a h.support))
    fun x hx => ?_⟩
  have hadd := Oriented.cupPairing_add_right hO hB h3 hx
    (Submodule.sub_mem _ hφ (Submodule.smul_mem _ a h.support))
    (Submodule.smul_mem _ a h.support)
  rw [sub_add_cancel, ha x hx, Oriented.cupPairing_smul_right hO hB h3 a hx h.support,
    hpair x hx] at hadd
  exact left_eq_add.1 ((add_comm _ _).trans hadd.symm).symm

/-- The meridian loop of radius `R` of a tube. -/
def meridianLoop (T : Tube K) (R : ℝ) : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun z => T.circleTubeMap (1, (R : ℂ) * z), by fun_prop⟩

/-- The meridian loop at an angle. -/
theorem meridianLoop_exp (T : Tube K) (R θ : ℝ) :
    meridianLoop T R (Circle.exp θ) = T 0 (0, R * Complex.exp (θ * Complex.I)) := by
  show T.circleTubeMap (1, (R : ℂ) * (Circle.exp θ : ℂ)) = _
  rw [← Circle.exp_zero, T.circleTubeMap_exp, Circle.coe_exp]

/-- The meridian loop is smooth. -/
theorem contDiff_meridianLoop (T : Tube K) (R : ℝ) :
    ContDiff ℝ 1 fun t => meridianLoop T R (Circle.exp t) := by
  rw [funext (meridianLoop_exp T R)]
  exact ((T.contDiff_apply 0).of_le ENat.LEInfty.out).comp
    (contDiff_const.prodMk (contDiff_const.mul (Tube.contDiff_cexp_mul_I.of_le ENat.LEInfty.out)))

/-- The meridian loop misses the knot. -/
theorem meridianLoop_notMem (T : Tube K) {R : ℝ} (hR : 0 < R) (z : Circle) :
    meridianLoop T R z ∉ range (K 0) := fun ⟨t, ht⟩ =>
  (T.circleTubeMap_notMem_carrier_iff (1, (R : ℂ) * z)).2
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Circle.coe_ne_zero z))
    (mem_iUnion.2 ⟨0, t, ht⟩)

/-- **A meridian links its knot by the sign of the tube.** -/
theorem curveLinkingNumber_meridianLoop (T : Tube K) {R : ℝ} (hR : 0 < R) :
    curveLinkingNumber (K 0) (fun t => meridianLoop T R (Circle.exp t)) =
      (SignType.sign (T.coreFrameDet 0) : ℤ) := by
  obtain ⟨μ, hμ, hμv⟩ := exists_linkingCocycle ((K.contDiff 0).of_le ENat.LEInfty.out)
    (K.periodic 0)
  let G : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun q => T.circleTubeMap (1, (((1 - q.1 : ℝ) * R + (q.1 : ℝ) : ℝ) : ℂ) * q.2), by fun_prop⟩
  have hG : ∀ q, G q ∈ (range (K 0))ᶜ := fun q =>
    meridianLoop_notMem T (R := (1 - q.1 : ℝ) * R + (q.1 : ℝ)) (by
      rcases q.1.2.1.eq_or_lt with h | h
      · simp [← h, hR]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 q.1.2.2) hR.le) h) q.2
  have hev := linearCombination_loopChain_eq hμ G hG (meridianLoop T R) (meridianLoop T 1)
    (fun z => by simp [G, meridianLoop]) (fun z => by simp [G, meridianLoop])
  rw [hμv _ (contDiff_meridianLoop T R) (meridianLoop_notMem T hR),
    hμv _ (contDiff_meridianLoop T 1) (meridianLoop_notMem T one_pos)] at hev
  rw [hev, show (fun t => meridianLoop T 1 (Circle.exp t)) = T.meridian 0 0 from funext fun t => by
      rw [meridianLoop_exp, Complex.ofReal_one, one_mul]
      rfl, curveLinkingNumber, T.linkingIntegral_meridian 0]
  rcases lt_or_gt_of_ne (T.coreFrameDet_ne_zero 0) with hd | hd
  · rw [Real.sign_of_neg hd, sign_neg hd, mul_div_cancel_left₀ _ (by positivity),
      show (-1 : ℝ) = ((-1 : ℤ) : ℝ) from by norm_num, round_intCast]
    rfl
  · rw [Real.sign_of_pos hd, sign_pos hd, mul_div_cancel_left₀ _ (by positivity), round_one]
    rfl

end FarTopology.Rank.Base

end
