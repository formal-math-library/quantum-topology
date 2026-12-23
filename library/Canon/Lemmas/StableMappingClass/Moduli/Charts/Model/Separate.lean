/-
Test points that separate finitely many automorphisms.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.TestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Coordinates

/-!
# Test points that separate the automorphisms

Two automorphisms differ on an open set, hence at a point which is, with its image, no centre of
a disc.  Dividing the coordinates of the discs by a small positive number keeps the normalised
cover and removes finitely many such points from the discs, so the test points separate finitely
many automorphisms.

## Main definitions

* `CoverDiscs.shrink`: the discs with coordinates divided by a positive number at most one.

## Main results

* `CoverDiscs.Normalises.shrink`, `CoverDiscs.Normalises.exists_separate`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- An open set around a point of a Riemann surface is infinite. -/
theorem infinite_of_isOpen_mem {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {O : Set X}
    (hO : IsOpen O) {x : X} (hx : x ∈ O) : O.Infinite := fun hfin =>
  infinite_of_mem_nhds (chartAt ℂ x x)
    ((chartAt ℂ x).map_nhds_eq (mem_chart_source ℂ x) ▸ image_mem_map (hO.mem_nhds hx))
    (hfin.image _)

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ}

/-- The coordinates divided by `t`. -/
def scaledCoord {t : ℝ} (ht : 0 < t) (s : Cut F.crit C.nodes ⊕ Fin n) :
    OpenPartialHomeomorph C.carrier ℂ :=
  (F.coord s).transHomeomorph
    (affineHomeomorph 0 (inv_ne_zero (Complex.ofReal_ne_zero.2 ht.ne')))

/-- The inverse of division by `t` is multiplication by it. -/
theorem affineHomeomorph_inv_symm_apply {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (affineHomeomorph 0 (inv_ne_zero (Complex.ofReal_ne_zero.2 ht.ne'))).symm z = t * z := by
  rw [Homeomorph.symm_apply_eq]
  show z = 0 + (t : ℂ)⁻¹ * (t * z)
  rw [zero_add, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 ht.ne')]

/-- Their inverses. -/
theorem scaledCoord_symm_apply {t : ℝ} (ht : 0 < t) (s : Cut F.crit C.nodes ⊕ Fin n) (z : ℂ) :
    (F.scaledCoord ht s).symm z = (F.coord s).symm (t * z) := by
  simp [scaledCoord, affineHomeomorph_inv_symm_apply ht]

/-- A multiple by at most one of a point of the disc lies in it. -/
theorem norm_mul_le_two {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖(t : ℂ) * z‖ ≤ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  nlinarith [norm_nonneg z]

/-- The scaled discs lie in the discs. -/
theorem scaledCoord_image_subset {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (s : Cut F.crit C.nodes ⊕ Fin n) :
    (F.scaledCoord ht s).symm '' closedBall 0 2 ⊆ (F.coord s).symm '' closedBall 0 2 := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨t * z, mem_closedBall_zero_iff.2 (norm_mul_le_two ht ht1 (mem_closedBall_zero_iff.1 hz)),
    (F.scaledCoord_symm_apply ht s z).symm⟩

/-- **The discs with coordinates divided by `t`.** -/
def shrink {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : CoverDiscs C where
  crit := F.crit
  crit_pos := F.crit_pos
  coord := F.scaledCoord ht
  coord_mem s := transHomeomorph_affine_mem_maximalAtlas (F.coord_mem s) 0 _
  closedBall_subset s z hz := by
    have h := F.closedBall_subset s
      (mem_closedBall_zero_iff.2 (norm_mul_le_two ht ht1 (mem_closedBall_zero_iff.1 hz)))
    simpa [scaledCoord, affineHomeomorph_inv_symm_apply ht] using h
  coord_branch k b := by rw [scaledCoord_symm_apply, mul_zero, F.coord_branch]
  coord_mark i := by rw [scaledCoord_symm_apply, mul_zero, F.coord_mark]
  pairwise_disjoint s s' hs := (F.pairwise_disjoint hs).mono (F.scaledCoord_image_subset ht ht1 s)
    (F.scaledCoord_image_subset ht ht1 s')

variable {F}

/-- The shrunk discs have the same centres. -/
theorem center_shrink {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (s : Cut F.crit C.nodes ⊕ Fin n) :
    (F.shrink ht ht1).center s = F.center s := by
  show (F.scaledCoord ht s).symm 0 = (F.coord s).symm 0
  rw [scaledCoord_symm_apply, mul_zero]

/-- **The shrunk discs normalise the same cover.** -/
theorem Normalises.shrink (hF : F.Normalises f P r) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (F.shrink ht ht1).Normalises f P (r * t) where
  scale_ne_zero := mul_ne_zero hF.scale_ne_zero (Complex.ofReal_ne_zero.2 ht.ne')
  mdifferentiableAt := hF.mdifferentiableAt
  order_pole := hF.order_pole
  node_eq := hF.node_eq
  pole_notMem p hp s h := hF.pole_notMem p hp s (F.scaledCoord_image_subset ht ht1 s h)
  crit_eq j z hz := by
    refine (congrArg f (F.scaledCoord_symm_apply ht _ z)).trans
      ((hF.crit_eq j _ (norm_mul_le_two ht ht1 hz)).trans ?_)
    rw [mul_pow, mul_pow, mul_assoc]
    exact congrArg (f · + _) (center_shrink ht ht1 _).symm
  branch_eq p z hz := by
    refine (congrArg f (F.scaledCoord_symm_apply ht _ z)).trans
      ((hF.branch_eq p _ (norm_mul_le_two ht ht1 hz)).trans ?_)
    rw [mul_assoc]
    exact congrArg (f · + _) (center_shrink ht ht1 _).symm
  mark_eq i z hz := by
    refine (congrArg f (F.scaledCoord_symm_apply ht _ z)).trans
      ((hF.mark_eq i _ (norm_mul_le_two ht ht1 hz)).trans ?_)
    rw [mul_assoc]
    exact congrArg (f · + _) (center_shrink ht ht1 _).symm
  regular x hx hj := hF.regular x hx fun j h => hj j (h.trans (center_shrink ht ht1 _).symm)

/-- Small scaled discs avoid a point which is not their centre. -/
theorem eventually_notMem_scaledDisc {a : C.carrier} {s : Cut F.crit C.nodes ⊕ Fin n}
    (ha : a ≠ F.center s) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ht : 0 < t, a ∉ (F.scaledCoord ht s).symm '' closedBall 0 2 := by
  have h0 : (0 : ℂ) ∈ (F.coord s).target := F.closedBall_subset s (by simp)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    (((F.coord s).continuousAt_symm h0).preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds (Ne.symm ha)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hε))] with t ht' ht
  rintro ⟨z, hz, he⟩
  rw [scaledCoord_symm_apply] at he
  refine hsub (mem_ball_zero_iff.2 ?_) he
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  rw [mem_Iio] at ht'
  nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z]

/-- **A shrinking whose test points separate the automorphisms.** -/
theorem Normalises.exists_separate [Finite (automorphisms C)] (hF : F.Normalises f P r) :
    ∃ (F' : CoverDiscs C) (r' : ℂ), F'.Normalises f P r' ∧
      ∀ γ ∈ automorphisms C, ∀ δ ∈ automorphisms C, γ ≠ δ →
        ∃ x ∈ F'.testSet (3 / 2), γ x ∈ F'.testSet (3 / 2) ∧ γ x ≠ δ x := by
  classical
  have hx : ∀ q : {q : automorphisms C × automorphisms C // q.1 ≠ q.2},
      ∃ x : C.carrier, x ∉ range F.center ∧
        (q.1.1 : Equiv.Perm C.carrier) x ∉ range F.center ∧
        (q.1.1 : Equiv.Perm C.carrier) x ≠ (q.1.2 : Equiv.Perm C.carrier) x := by
    rintro ⟨⟨⟨γ, hγ⟩, ⟨δ, hδ⟩⟩, hne⟩
    obtain ⟨e, -, rfl⟩ := mem_automorphisms.1 hγ
    obtain ⟨e', -, rfl⟩ := mem_automorphisms.1 hδ
    obtain ⟨x₀, hx₀⟩ : ∃ x, e.toEquiv x ≠ e'.toEquiv x := by
      by_contra h
      push Not at h
      exact hne (Subtype.ext (Equiv.ext h))
    obtain ⟨x, ⟨hxne, hx⟩⟩ := ((infinite_of_isOpen_mem
      (isOpen_ne_fun e.mdifferentiable_toFun.continuous e'.mdifferentiable_toFun.continuous)
      (x := x₀) hx₀).sdiff ((finite_range F.center).union
        ((finite_range F.center).preimage e.toEquiv.injective.injOn))).nonempty
    exact ⟨x, fun h => hx (Or.inl h), fun h => hx (Or.inr h), hxne⟩
  choose x hx using hx
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ (s : Cut F.crit C.nodes ⊕ Fin n)
        (q : {q : automorphisms C × automorphisms C // q.1 ≠ q.2}) (ht : 0 < t),
        x q ∉ (F.scaledCoord ht s).symm '' closedBall 0 2 ∧
          (q.1.1 : Equiv.Perm C.carrier) (x q) ∉ (F.scaledCoord ht s).symm '' closedBall 0 2 := by
    refine eventually_all.2 fun s => eventually_all.2 fun q => ?_
    filter_upwards [eventually_notMem_scaledDisc (s := s) fun h => (hx q).1 ⟨s, h.symm⟩,
      eventually_notMem_scaledDisc (s := s) fun h => (hx q).2.1 ⟨s, h.symm⟩] with t h₁ h₂ ht
    exact ⟨h₁ ht, h₂ ht⟩
  obtain ⟨t, ⟨ht, ht1⟩, ht'⟩ :=
    ((eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun (t : ℝ) (h : t ∈ Ioc 0 1) => h).and
      hev).exists
  refine ⟨F.shrink ht ht1, r * t, hF.shrink ht ht1, fun γ hγ δ hδ hne => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : {q : automorphisms C × automorphisms C // q.1 ≠ q.2},
      q.1 = (⟨γ, hγ⟩, ⟨δ, hδ⟩) := ⟨⟨_, fun h => hne (congrArg Subtype.val h)⟩, rfl⟩
  have h32 : closedBall (0 : ℂ) (3 / 2) ⊆ closedBall 0 2 :=
    closedBall_subset_closedBall (by norm_num)
  have h₁ := fun s => (ht' s q ht).1
  have h₂ := fun s => (ht' s q ht).2
  have h₃ := (hx q).2.2
  rw [hq] at h₂ h₃
  exact ⟨x q, fun s h => h₁ s (image_mono h32 h), fun s h => h₂ s (image_mono h32 h), h₃⟩

end CoverDiscs

end StableMappingClass.Moduli
