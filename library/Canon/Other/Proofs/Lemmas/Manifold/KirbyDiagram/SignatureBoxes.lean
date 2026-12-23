import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TurnDisc
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Boxes in the handles of a Kirby diagram

A box is four-space mapped to a handle: the last pair of coordinates about the centre, shrunk into
the open unit disc, gives the first handle coordinate, and the first pair, conjugated when a sign
is positive, the second. So the box misses the dotted ball, its core lies over the core of the
handle and its cocore is the cocore.

## Main definitions

* `Canon.Link.boxMap`, `Canon.SpatialFramedLink.IsHandlebodyEmbedding.handleBox`

## Main results

* `Canon.Link.range_boxMap`, `Canon.Link.planeTurns_snd_comp_boxMap`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Topology

namespace Canon

open BoxCochain

namespace Link

/-- Four-space in the pairs `(a, z)` with `‖a‖ < 1`: `a` is the last pair of coordinates about the
centre shrunk into the disc, `z` the first pair with the second coordinate times `-e`. -/
def boxMap (e : ℝ) : C(Fin 4 → ℝ, ℂ × ℂ) :=
  ⟨fun w => ((Homeomorph.unitBall (offCocorePair w) : ℂ),
      ((w 0 - 1 / 2 : ℝ) : ℂ) + ((-e * (w 1 - 1 / 2) : ℝ) : ℂ) * Complex.I), by fun_prop⟩

/-- The first entry of a box point is the last pair, squeezed into the open unit disc. -/
theorem boxMap_fst (e : ℝ) (w : Fin 4 → ℝ) :
    (boxMap e w).1 = (√(1 + ‖offCocorePair w‖ ^ 2))⁻¹ • offCocorePair w := by
  show ((Homeomorph.unitBall (offCocorePair w) : ball (0 : ℂ) 1) : ℂ) = _
  rfl

/-- The first entry of a box point is in the open unit disc. -/
theorem norm_boxMap_fst_lt (e : ℝ) (w : Fin 4 → ℝ) : ‖(boxMap e w).1‖ < 1 :=
  mem_ball_zero_iff.1 (Homeomorph.unitBall (offCocorePair w)).2

/-- The first entry of a box point vanishes exactly on the cocore plane. -/
theorem boxMap_fst_eq_zero_iff {e : ℝ} {w : Fin 4 → ℝ} :
    (boxMap e w).1 = 0 ↔ offCocorePair w = 0 := by
  rw [boxMap_fst, smul_eq_zero, or_iff_right (by positivity)]

/-- The second entry of a box point vanishes exactly on the core plane. -/
theorem boxMap_snd_eq_zero_iff {e : ℝ} (he : e = 1 ∨ e = -1) {w : Fin 4 → ℝ} :
    (boxMap e w).2 = 0 ↔ offCorePair w = 0 := by
  rcases he with rfl | rfl <;>
    simp [boxMap, offCorePair, centredPair, Complex.ext_iff, sub_eq_zero, eq_comm (a := (2 : ℝ)⁻¹)]

/-- A box with a non-zero sign is openly embedded in the handle. -/
theorem isOpenEmbedding_boxMap {e : ℝ} (he : e ≠ 0) : IsOpenEmbedding (boxMap e) := by
  let Φ : (Fin 4 → ℝ) ≃ₜ ℂ × ℂ :=
    { toFun := fun w => (⟨w 2 - 1 / 2, w 3 - 1 / 2⟩, ⟨w 0 - 1 / 2, -e * (w 1 - 1 / 2)⟩)
      invFun := fun p => ![p.2.re + 1 / 2, -p.2.im / e + 1 / 2, p.1.re + 1 / 2, p.1.im + 1 / 2]
      left_inv := fun w => by ext i; fin_cases i <;> simp <;> field_simp <;> ring
      right_inv := fun p => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> field_simp
      continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun w : Fin 4 → ℝ => (w 2 - 1 / 2, w 3 - 1 / 2))).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun w : Fin 4 → ℝ => (w 0 - 1 / 2, -e * (w 1 - 1 / 2))))
      continuous_invFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop }
  have h : IsOpenEmbedding ((fun q : ↥(ball (0 : ℂ) 1) × ℂ => ((q.1 : ℂ), q.2)) ∘
      (Prod.map (Homeomorph.unitBall : ℂ → ball (0 : ℂ) 1) id) ∘ Φ) :=
    ((isOpen_ball.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id).comp
      ((Homeomorph.unitBall.isOpenEmbedding.prodMap IsOpenEmbedding.id).comp Φ.isOpenEmbedding)
  convert h using 1
  ext w
  · simp [boxMap, Φ, offCocorePair, centredPair]
  · apply Complex.ext <;> simp [boxMap, Φ]

/-- A box with a non-zero sign fills the open unit disc times the plane. -/
theorem range_boxMap {e : ℝ} (he : e ≠ 0) : range (boxMap e) = ball 0 1 ×ˢ univ := by
  refine Subset.antisymm (range_subset_iff.2 fun w => ⟨(Homeomorph.unitBall _).2, trivial⟩) ?_
  rintro ⟨a, z⟩ ⟨ha, -⟩
  refine ⟨![z.re + 1 / 2, -z.im / e + 1 / 2, (Homeomorph.unitBall.symm ⟨a, ha⟩).re + 1 / 2,
    (Homeomorph.unitBall.symm ⟨a, ha⟩).im + 1 / 2], Prod.ext ?_ (Complex.ext ?_ ?_)⟩
  · show ((Homeomorph.unitBall _ : ball (0 : ℂ) 1) : ℂ) = a
    have : offCocorePair ![z.re + 1 / 2, -z.im / e + 1 / 2,
        (Homeomorph.unitBall.symm ⟨a, ha⟩).re + 1 / 2,
        (Homeomorph.unitBall.symm ⟨a, ha⟩).im + 1 / 2] = Homeomorph.unitBall.symm ⟨a, ha⟩ := by
      apply Complex.ext <;> simp [offCocorePair, centredPair]
    rw [this, Homeomorph.apply_symm_apply]
  · simp [boxMap]
  · simp [boxMap]; field_simp

/-- The turns of the first entry of a box are those of the last pair. -/
theorem planeTurns_fst_comp_boxMap (e : ℝ) (c : SingularSimplex (Fin 4 → ℝ) 1) :
    planeTurns ContinuousMap.fst ((boxMap e).comp c) = planeTurns offCocorePair c := by
  by_cases h : ∀ t, offCocorePair (c t) ≠ 0
  · exact planeTurns_congr h fun t => ⟨_, by positivity, boxMap_fst e (c t)⟩
  · rw [planeTurns, planeTurns, dif_neg h, dif_neg]
    exact fun h' => h fun t ht => h' t ((boxMap_fst_eq_zero_iff (e := e) (w := c t)).2 ht)

/-- The turns of the second entry of a box are those of the first pair times `-e`. -/
theorem planeTurns_snd_comp_boxMap {e : ℝ} (he : e = 1 ∨ e = -1)
    (c : SingularSimplex (Fin 4 → ℝ) 1) :
    planeTurns ContinuousMap.snd ((boxMap e).comp c) = -e * planeTurns offCorePair c := by
  by_cases h : ∀ t, offCorePair (c t) ≠ 0
  · rcases he with rfl | rfl
    · rw [planeTurns_conj (a := offCorePair) (e := c) one_ne_zero h fun t => by
        apply Complex.ext <;> simp [boxMap, offCorePair, centredPair]]
      ring
    · rw [planeTurns_congr (a := offCorePair) (e := c) h fun t => ⟨1, one_pos, by
        apply Complex.ext <;> simp [boxMap, offCorePair, centredPair]⟩]
      ring
  · rw [planeTurns, planeTurns, dif_neg h, dif_neg, mul_zero]
    exact fun h' => h fun t ht => h' t ((boxMap_snd_eq_zero_iff he (w := c t)).2 ht)

end Link

namespace SpatialFramedLink.IsHandlebodyEmbedding

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] {F : SpatialFramedLink} {S : Finset (Fin F.numComponents)}
  {o : ManifoldOrientation (𝓡 4) W}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : EuclideanSpace ℝ (Fin 4) → W} {σ : {i // i ∉ S} → ℂ × ℂ → W}

/-- The handle `j` as a continuous map. -/
def handleMap (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) (j : {i // i ∉ S}) : C(ℂ × ℂ, W) :=
  ⟨σ j, (h.isOpenEmbedding_handle j).continuous⟩

/-- The box of the handle `j` for the sign `e`. -/
def handleBox (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) (e : {i // i ∉ S} → ℝ)
    (j : {i // i ∉ S}) : C(Fin 4 → ℝ, W) :=
  (h.handleMap j).comp (Link.boxMap (e j))

/-- The box of a handle is openly embedded in the manifold. -/
theorem isOpenEmbedding_handleBox (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ)
    {e : {i // i ∉ S} → ℝ} (j : {i // i ∉ S}) (he : e j ≠ 0) :
    IsOpenEmbedding (h.handleBox e j) :=
  (h.isOpenEmbedding_handle j).comp (Link.isOpenEmbedding_boxMap he)

end SpatialFramedLink.IsHandlebodyEmbedding

end Canon

end
