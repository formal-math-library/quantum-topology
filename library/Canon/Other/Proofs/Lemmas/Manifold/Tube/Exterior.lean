import Canon.Other.Proofs.Lemmas.Manifold.Slope
import Canon.Other.Proofs.Lemmas.Knot.StandardTube
import Canon.Other.Proofs.Manifold.Tube

/-!
# Exteriors of tubes

A tube and its exterior are glued along the boundary torus; the exterior of the standard tube in
the 3-sphere is the complementary solid torus.
-/

noncomputable section

open Topology

namespace Canon

open SolidTorus

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

theorem meridian_eq_range_torusCurve : SolidTorus.meridian = Set.range (torusCurve 1 0) := by
  ext ⟨a, b⟩
  simp [torusCurve, SolidTorus.meridian, eq_comm]

theorem Slope.ofCoprime_isRepresentedBy {p q : ℤ} (h : IsCoprime p q) {C : Set Torus}
    (hC : C = Set.range (torusCurve p q)) : (Slope.ofCoprime p q h).IsRepresentedBy C := by
  subst hC
  exact ⟨_, rfl⟩

theorem openPart_union_range_boundaryMap :
    SolidTorus.openPart ∪ Set.range boundaryMap = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  rcases (mem_closedBall_zero_iff.1 p.2.2).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h⟩), rfl⟩

/-- The open part of the closed solid torus maps onto the image of the open unit tube. -/
theorem image_openPart_eq {Y : Type*} (f : Circle × ℂ → Y) :
    (fun p : SolidTorus => f (p.1, p.2)) '' SolidTorus.openPart =
      f '' (Set.univ ×ˢ Metric.ball 0 1) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨Set.mem_univ _, mem_ball_zero_iff.2 (show ‖(p.2 : ℂ)‖ < 1 from hp)⟩, rfl⟩
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    exact ⟨(p.1, ⟨p.2, Metric.ball_subset_closedBall hp⟩), (mem_ball_zero_iff.1 hp : ‖p.2‖ < 1),
      rfl⟩

/-- A tube meets its exterior in its boundary torus. -/
theorem IsTube.knotExterior_inter_range (h : IsTube τ) :
    knotExterior τ ∩ Set.range τ = τ '' SolidTorus.boundary := by
  ext x
  simp only [tubeExterior, Set.iUnion_const, SolidTorus.boundary]
  constructor
  · rintro ⟨hx, p, rfl⟩
    rcases (openPart_union_range_boundaryMap ▸ Set.mem_univ p :
      p ∈ SolidTorus.openPart ∪ Set.range boundaryMap) with hp | hp
    · exact absurd ⟨p, hp, rfl⟩ hx
    · exact ⟨p, hp, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨?_, Set.mem_range_self _⟩
    rintro ⟨q, hq, e⟩
    exact boundaryMap_notMem_openPart t (h.isEmbedding.injective e ▸ hq)

theorem IsTube.knotExterior_union_range (h : IsTube τ) :
    knotExterior τ ∪ Set.range τ = Set.univ := by
  refine Set.eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => ?_
  simp only [tubeExterior, Set.iUnion_const, Set.mem_compl_iff, not_not] at hx
  obtain ⟨p, -, rfl⟩ := hx
  exact Set.mem_range_self p

theorem IsTube.isClosed_knotExterior (h : IsTube τ) : IsClosed (knotExterior τ) := by
  obtain ⟨f, hf, hτ⟩ := h
  have : τ '' SolidTorus.openPart = f '' {p | ‖p.2‖ < 1} := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨(q.1, q.2), hq, (hτ q).symm⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨(z, ⟨w, mem_closedBall_zero_iff.2 (le_of_lt hw)⟩), hw, hτ _⟩
  simp only [tubeExterior, Set.iUnion_const, isClosed_compl_iff, this]
  exact hf.isOpenMap _ (isOpen_lt (by fun_prop) (by fun_prop))

theorem IsTube.notMem_tubeCore_of_mem_knotExterior {x : X} (hx : x ∈ knotExterior τ) :
    x ∉ tubeCore τ := by
  rintro ⟨z, rfl⟩
  simp only [tubeExterior, Set.iUnion_const, Set.mem_compl_iff] at hx
  exact hx ⟨core z, by simp [SolidTorus.openPart, core], rfl⟩

/-- The inclusion of the exterior in the complement of the core. -/
def knotExteriorToCompl (τ : SolidTorus → X) : C(knotExterior τ, ↥(tubeCore τ)ᶜ) :=
  ⟨fun x => ⟨x, IsTube.notMem_tubeCore_of_mem_knotExterior x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem IsTube.continuous_boundaryTorus (h : IsTube τ) :
    Continuous (h.isTubeFamily.boundaryTorus ()) :=
  (h.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk _

/-- The boundary torus of a tube, in the complement of its core. -/
def IsTube.torusInCompl (h : IsTube τ) : C(Torus, ↥(tubeCore τ)ᶜ) :=
  (knotExteriorToCompl τ).comp ⟨_, h.continuous_boundaryTorus⟩

lemma range_standardTube :
    Set.range standardTube = {q : SphereThree | 1 / 2 ≤ axisRadiusSq q} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    show _ ≤ axisRadiusSq (standardTubeMap _)
    rw [axisRadiusSq_standardTubeMap]
    have := mem_closedBall_zero_iff.1 p.2.2
    refine one_div_le_one_div_of_le (one_add_normSq_pos _) ?_
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (p.2 : ℂ)]
  · intro hq
    have hpos : 0 < axisRadiusSq q := lt_of_lt_of_le (by norm_num) hq
    obtain ⟨⟨z, w⟩, rfl⟩ := (range_standardTubeMap ▸ hpos : q ∈ Set.range standardTubeMap)
    simp only [Set.mem_ofPred_eq, axisRadiusSq_standardTubeMap] at hq
    rw [div_le_div_iff₀ two_pos (one_add_normSq_pos _), Complex.normSq_eq_norm_sq] at hq
    exact ⟨(z, ⟨w, mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg w])⟩), rfl⟩

lemma axisRadiusSq_add_planeSwap (q : SphereThree) :
    axisRadiusSq q + axisRadiusSq (planeSwap q) = 1 := by
  have := SphereThree.sq_sum_eq_one q
  simp only [axisRadiusSq, planeSwap, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
    SphereThree.mk', Matrix.cons_val]
  linarith

/-- The exterior of the standard tube is the complementary solid torus. -/
lemma knotExterior_standardTube :
    knotExterior standardTube = Set.range (planeSwap ∘ standardTube) := by
  rw [Set.range_comp, ← Homeomorph.preimage_symm, range_standardTube]
  ext q
  have hswap : planeSwap.symm q = planeSwap q := rfl
  simp only [tubeExterior, Set.iUnion_const, Set.mem_compl_iff, Set.mem_preimage, hswap,
    Set.mem_ofPred_eq]
  have hsum := axisRadiusSq_add_planeSwap q
  constructor
  · intro hq
    by_contra h
    push Not at h
    obtain ⟨p, rfl⟩ := (range_standardTube ▸ (by linarith : 1 / 2 ≤ axisRadiusSq q) :
      q ∈ Set.range standardTube)
    refine hq ⟨p, ?_, rfl⟩
    by_contra hp
    have h1 : ‖(p.2 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (not_lt.1 hp)
    have h2 : axisRadiusSq (standardTube p) = 1 / 2 := by
      show axisRadiusSq (standardTubeMap _) = _
      rw [axisRadiusSq_standardTubeMap, Complex.normSq_eq_norm_sq, h1]
      norm_num
    linarith
  · rintro hq ⟨p, hp, rfl⟩
    have h2 : 1 / 2 < axisRadiusSq (standardTube p) := by
      show _ < axisRadiusSq (standardTubeMap _)
      rw [axisRadiusSq_standardTubeMap]
      refine one_div_lt_one_div_of_lt (one_add_normSq_pos _) ?_
      rw [Complex.normSq_eq_norm_sq]
      have hp' : ‖(p.2 : ℂ)‖ < 1 := hp
      nlinarith [norm_nonneg (p.2 : ℂ)]
    linarith

lemma planeSwap_standardTube_boundaryMap (z w : Circle) :
    planeSwap (standardTube (boundaryMap (z, w))) = standardTube (boundaryMap (w, z)) := by
  ext i
  fin_cases i <;>
    simp [planeSwap, standardTube, standardTubeMap, SphereThree.mk', boundaryMap,
      Complex.normSq_eq_norm_sq, Circle.norm_coe]

theorem continuous_coe_fst_zpow (n : ℤ) :
    Continuous fun p : SolidTorus => ((p.1 ^ n : Circle) : ℂ) := by
  have h : Continuous fun p : SolidTorus => p.1 ^ n := continuous_fst.zpow n
  exact continuous_subtype_val.comp h

/-- Twisting the complementary solid torus `n` times along its meridian disc. -/
def solidTorusTwist (n : ℤ) : SolidTorus ≃ₜ SolidTorus where
  toFun p := (p.1, ⟨((p.1 ^ n : Circle) : ℂ) * p.2, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 p.2.2⟩)
  invFun p := (p.1, ⟨((p.1 ^ (-n) : Circle) : ℂ) * p.2, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 p.2.2⟩)
  left_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    show ((p.1 ^ (-n) : Circle) : ℂ) * (((p.1 ^ n : Circle) : ℂ) * p.2) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
      one_mul]
  right_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    show ((p.1 ^ n : Circle) : ℂ) * (((p.1 ^ (-n) : Circle) : ℂ) * p.2) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
      one_mul]
  continuous_toFun :=
    continuous_fst.prodMk
      (((continuous_coe_fst_zpow n).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  continuous_invFun :=
    continuous_fst.prodMk
      (((continuous_coe_fst_zpow (-n)).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

/-- The induced twist of the boundary torus, in the coordinates of the standard tube. -/
def torusTwist (n : ℤ) : Torus ≃ₜ Torus where
  toFun t := (t.2 ^ n * t.1, t.2)
  invFun t := (t.2 ^ (-n) * t.1, t.2)
  left_inv t := by simp [← mul_assoc]
  right_inv t := by simp [← mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Canon
