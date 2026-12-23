import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Straight
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Transport of straight surfaces

A homeomorphism of exteriors that on the boundary tori is `x ↦ x ^ ε` for `ε = ±1` carries a
straight surface to one of the same slope, number of circles and Euler characteristic, and keeps
injectivity on fundamental groups and boundary injectivity.

## Main results

* `Canon.CableSurface.StraightSurface.map`
* `Canon.CableSurface.StraightSurface.isPi1Injective_map`
* `Canon.CableSurface.StraightSurface.IsBoundaryInjective.map`
-/

noncomputable section

open Set Topology

namespace Canon.CableSurface.StraightSurface

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {τ : SolidTorus → X}
  {τ' : SolidTorus → Y} {hτ : IsTube τ} {hτ' : IsTube τ'} {a : ℤ} (S : StraightSurface hτ a)
  (e : knotExterior τ ≃ₜ knotExterior τ') {ε : ℤ} (hε : ε * ε = 1)

theorem lineAngle_zpow (x : Torus) (n : ℤ) : lineAngle a (x ^ n) = lineAngle a x ^ n := by
  simp only [lineAngle, ContinuousMap.coe_mk, Prod.pow_fst, Prod.pow_snd, mul_zpow, ← zpow_mul]
  rw [mul_comm n]

/-- The image of a straight surface. -/
def map (hτ' : IsTube τ') (he : ∀ x, e (hτ.isTubeFamily.boundaryTorus () x) =
    hτ'.isTubeFamily.boundaryTorus () (x ^ ε)) : StraightSurface hτ' a where
  carrier := e '' S.carrier
  numCircles := S.numCircles
  numCircles_pos := S.numCircles_pos
  numCircles_le := S.numCircles_le
  value := S.value ^ ε
  collar y := e (S.collar (y.1 ^ ε, y.2))
  isOpenEmbedding_collar := by
    have h : IsOpenEmbedding fun x : Torus => x ^ ε := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with rfl | rfl
      · simp only [zpow_one]
        exact IsOpenEmbedding.id
      · simp only [zpow_neg_one]
        exact (Homeomorph.inv Torus).isOpenEmbedding
    exact e.isOpenEmbedding.comp (S.isOpenEmbedding_collar.comp (h.prodMap .id))
  collar_zero x := by rw [S.collar_zero, he, ← zpow_mul, hε, zpow_one]
  collar_mem_iff x r := by
    rw [e.injective.mem_set_image, S.collar_mem_iff, lineAngle_zpow, ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    constructor
    · intro h
      rw [← h, ← zpow_mul, hε, zpow_one]
    · intro h
      rw [h, ← zpow_mul, hε, zpow_one]
  width y := e (S.width ((e.image S.carrier).symm y.1, y.2))
  isOpenEmbedding_width := e.isOpenEmbedding.comp (S.isOpenEmbedding_width.comp
    ((e.image S.carrier).symm.isOpenEmbedding.prodMap .id))
  width_zero x := by
    rw [S.width_zero]
    exact congrArg Subtype.val ((e.image S.carrier).apply_symm_apply x)
  side z := ε * S.side (z ^ ε)
  side_eq z hz := by
    have h := S.side_eq (z ^ ε) (by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz, ← zpow_mul, hε,
        zpow_one])
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with rfl | rfl <;> rcases h with h | h <;>
      simp_all
  side_ne z z' hz hz' hne := by
    have hpow : ∀ {w : Circle}, w ^ S.numCircles = S.value ^ ε →
        (w ^ ε) ^ S.numCircles = S.value := fun {w} hw => by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw, ← zpow_mul, hε,
        zpow_one]
    rw [S.side_ne (z ^ ε) (z' ^ ε) (hpow hz) (hpow hz') fun h => hne ?_, mul_neg]
    rw [← zpow_one z, ← zpow_one z', ← hε, zpow_mul, zpow_mul, h]
  drift := S.drift
  width_collar x r t h := by
    have h' : lineAngle a (x ^ ε) ^ S.numCircles = S.value := by
      rw [lineAngle_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h,
        ← zpow_mul, hε, zpow_one]
    have hw : (e.image S.carrier).symm ⟨e (S.collar (x ^ ε, r)),
        mem_image_of_mem e ((S.collar_mem_iff _ _).2 h')⟩ =
          ⟨S.collar (x ^ ε, r), (S.collar_mem_iff _ _).2 h'⟩ :=
      (e.image S.carrier).symm_apply_eq.2 (Subtype.ext rfl)
    rw [hw, S.width_collar _ _ _ h']
    simp only [lineAngle_zpow]
    refine congrArg (fun y => e (S.collar (y, r))) (Prod.ext ?_ ?_) <;>
    · simp only [Prod.pow_fst, Prod.pow_snd, mul_zpow, ← Circle.exp_intCast_mul]
      congr 2
      ring_nf
      rw [show (ε : ℝ) ^ 2 = 1 by rw [sq]; exact_mod_cast hε]
      ring
  isClosed_carrier := e.isClosedMap _ S.isClosed_carrier
  isConnected_carrier := S.isConnected_carrier.image _ e.continuous.continuousOn
  isSurface := S.isSurface.of_homeomorph (e.image S.carrier)
  euler := S.euler
  hasEulerChar := S.hasEulerChar.of_homeomorph (e.image S.carrier)

variable {S e} {he : ∀ x, e (hτ.isTubeFamily.boundaryTorus () x) =
    hτ'.isTubeFamily.boundaryTorus () (x ^ ε)}

/-- The image is injective on fundamental groups when the surface is. -/
theorem isPi1Injective_map (h : IsPi1Injective S.carrier) :
    IsPi1Injective (S.map e hε hτ' he).carrier :=
  h.image e

/-- The image is boundary injective when the surface is. -/
theorem IsBoundaryInjective.map (h : S.IsBoundaryInjective) :
    (S.map e hε hτ' he).IsBoundaryInjective := by
  intro x y α β hβ hαβ
  let i := e.image S.carrier
  have hrange : ∀ z, e z ∈ range (hτ'.isTubeFamily.boundaryTorus ()) ↔
      z ∈ range (hτ.isTubeFamily.boundaryTorus ()) := fun z => by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u ^ ε, e.injective ?_⟩
      rw [he, ← zpow_mul, hε, zpow_one, hu]
    · rintro ⟨u, rfl⟩
      exact ⟨u ^ ε, (he u).symm⟩
  obtain ⟨γ, hγ, hH⟩ := h (i.symm x) (i.symm y) (α.map i.symm.continuous)
    (β.map e.symm.continuous) (fun t => (hrange _).1 (by
      show e (e.symm (β t)) ∈ _
      rw [e.apply_symm_apply]
      exact hβ t))
    (hαβ.map ⟨e.symm, e.symm.continuous⟩)
  refine ⟨(γ.map i.continuous).cast (i.apply_symm_apply x).symm (i.apply_symm_apply y).symm,
    fun t => (hrange _).2 (hγ t), ?_⟩
  obtain ⟨H⟩ := hH
  exact ⟨{
    toFun := fun u => i (H u)
    continuous_toFun := i.continuous.comp (map_continuous H)
    map_zero_left := fun t => (congrArg i (H.apply_zero t)).trans (i.apply_symm_apply _)
    map_one_left := fun t => congrArg i (H.apply_one t)
    prop' := fun s t ht => (congrArg i (H.prop' s t ht)).trans (i.apply_symm_apply _) }⟩

end Canon.CableSurface.StraightSurface

end
