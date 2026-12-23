import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.WallPhase

/-!
# A change of phase is an isotopy

Two phased twists differ by a rotation of space about the vertical axis whose angle depends on
the second coordinate alone, so a change of phase is made by an isotopy, fixed where the phases
agree.

## Main results

* `Canon.CircleSurgery.exists_ambientIsotopy_phasedTwist`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Complex Real Canon.SphereThree

namespace Canon.CircleSurgery

/-- A rotation about the vertical axis keeps the second coordinate. -/
lemma wCoord_toSphereThree_rotateVertical (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (toSphereThree (rotateVertical θ p)).wCoord = (toSphereThree p).wCoord := by
  simp only [wCoord_toSphereThree_coords, sqLength, rotateVertical_radius,
    rotateVertical_apply_two]

/-- The second coordinate is a smooth function on space. -/
lemma contDiff_wCoord_toSphereThree :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (toSphereThree p).wCoord := by
  rw [show (fun p : EuclideanSpace ℝ (Fin 3) => (toSphereThree p).wCoord) = fun p =>
      Complex.equivRealProdCLM.symm ((toSphereThree p).1 2, (toSphereThree p).1 3) from
    funext fun p => by simp [wCoord, Complex.ext_iff]]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp contDiff_coe_toSphereThree).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp contDiff_coe_toSphereThree))

/-- At infinity the second coordinate tends to `i`. -/
lemma tendsto_wCoord_toSphereThree :
    Tendsto (fun p : EuclideanSpace ℝ (Fin 3) => (toSphereThree p).wCoord)
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 I) :=
  (continuous_wCoord.tendsto' northPole I
    (by simp [northPole, wCoord, mk', Complex.ext_iff])).comp tendsto_toSphereThree_cocompact

/-- A phased twist whose phase undoes the twist near `i` fixes the north pole. -/
lemma phasedTwist_northPole (b : Bool) {α : ℂ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hN : ∀ᶠ w in 𝓝 I, w / (‖w‖ : ℂ) * Complex.exp (α w * I) = 1) :
    phasedTwist b hα northPole = northPole := by
  have hw : northPole.wCoord = I := by simp [northPole, wCoord, mk', Complex.ext_iff]
  apply Subtype.ext
  rw [← ofPair_coords (phasedTwist b hα _), coords_phasedTwist b hα (by simp [hw]), hw,
    hN.self_of_nhds]
  conv_rhs => rw [← ofPair_coords northPole]
  cases b <;> simp [conjIf, hw]

/-- Two phased twists differ by the end of an isotopy with compact support, which is fixed where
the second coordinate lies in an open set on which the phases agree. -/
theorem exists_ambientIsotopy_phasedTwist (b : Bool) {α α' : ℂ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hα' : ContDiff ℝ ∞ α') {V : Set ℂ} (hV : IsOpen V) (hI : I ∈ V)
    (heq : ∀ w ∈ V, α' w = α w) :
    ∃ φ : AmbientIsotopy,
      (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)), ∀ s, φ.toFun s x = x) ∧
      (∀ x, (toSphereThree x).wCoord ∈ V → ∀ s, φ.toFun s x = x) ∧
      ∀ p q, (toSphereThree p).wCoord ≠ 0 →
        phasedTwist b hα' (toSphereThree p) = toSphereThree q →
        phasedTwist b hα (toSphereThree p) = toSphereThree (φ.toFun 1 q) := by
  let θ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    (if b then -1 else 1) * (α (toSphereThree x).wCoord - α' (toSphereThree x).wCoord)
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.mul ((hα.comp contDiff_wCoord_toSphereThree).sub
      (hα'.comp contDiff_wCoord_toSphereThree))
  have hinv : ∀ c x, θ (rotateVertical c x) = θ x := fun c x => by
    simp only [θ, wCoord_toSphereThree_rotateVertical]
  have hfix : ∀ x, (toSphereThree x).wCoord ∈ V → θ x = 0 := fun x hx => by
    simp only [θ, heq _ hx, sub_self, mul_zero]
  have hsmooth : ∀ {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => rotateVertical (f q) q.2 := fun hf => by
    have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp
    · exact ((Real.contDiff_cos.comp hf).mul (h 0)).sub ((Real.contDiff_sin.comp hf).mul (h 1))
    · exact ((Real.contDiff_sin.comp hf).mul (h 0)).add ((Real.contDiff_cos.comp hf).mul (h 1))
    · exact h 2
  refine ⟨
    { toFun := fun s x => rotateVertical (s * θ x) x
      invFun := fun s x => rotateVertical (-(s * θ x)) x
      smooth := hsmooth (contDiff_fst.mul (hθ.comp contDiff_snd))
      smooth_inv := hsmooth (contDiff_fst.mul (hθ.comp contDiff_snd)).neg
      left_inv := fun s x => by rw [rotateVertical_rotateVertical, hinv]; simp
      right_inv := fun s x => by rw [rotateVertical_rotateVertical, hinv]; simp
      map_zero := fun x => by simp }, ?_, fun x hx s => ?_, fun p q hp h => ?_⟩
  · filter_upwards [tendsto_wCoord_toSphereThree.eventually (hV.mem_nhds hI)] with x hx s
    simp [hfix x hx]
  · simp [hfix x hx]
  · show _ = toSphereThree (rotateVertical (1 * θ q) q)
    have hc : ((toSphereThree q).zCoord, (toSphereThree q).wCoord) = _ :=
      h ▸ coords_phasedTwist b hα' hp
    apply Subtype.ext
    rw [← ofPair_coords (phasedTwist b hα _), coords_phasedTwist b hα hp,
      ← ofPair_coords (toSphereThree (rotateVertical _ _)), zCoord_toSphereThree_rotateVertical,
      wCoord_toSphereThree_rotateVertical]
    simp only [Prod.mk.injEq] at hc
    congr 1
    refine Prod.ext ?_ hc.2.symm
    simp only [θ, hc.1, hc.2, one_mul]
    rw [mul_left_comm]
    congr 1
    cases b <;> simp [conjIf, ← Complex.exp_conj] <;>
      rw [mul_left_comm, ← Complex.exp_add] <;> ring_nf

end Canon.CircleSurgery

end
