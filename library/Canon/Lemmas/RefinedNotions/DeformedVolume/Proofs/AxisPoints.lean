/-
Points near the axes of a cone metric.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.FarVolume
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.ConeCells

/-!
# Points near the axes

In a cone metric with compact singular locus the points near the singular set can be replaced by
points of the axes, equivariantly.  Neighbouring points then go to one axis, so their images under
the developing map lie on one line.

## Main results

* `RefinedNotions.exists_axisPoint`: **points near the axes can be moved to the axes**.
-/

noncomputable section

open Set Metric Topology
open UniformSpace (Completion)
open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace
open Canon.UpperHalfSpace3 (lorentzPoint formAction formAction_lorentzPoint lorentzPoint_eq)
open Hyperbolic.UpperHalfSpace (toOther)
open scoped MatrixGroups

namespace RefinedNotions

/-- Three points of a line are linearly dependent in the hyperboloid model. -/
theorem not_linearIndependent_lorentzPoint
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (t : Fin 3 → ℝ) :
    ¬ LinearIndependent ℝ fun i => lorentzPoint (toOther (g (ConeModel.fermiPolar 0 0 (t i)))) := by
  intro hi
  let M : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := Matrix.mulVecLin !![1, 0; 0, 1; 0, 0; 0, 0]
  let w : Fin 3 → Fin 2 → ℝ := fun i => ![Real.exp (t i), (Real.exp (t i))⁻¹]
  have h1 : ∀ i, M (w i) = lorentzPoint (toOther (ConeModel.fermiPolar 0 0 (t i))) := fun i => by
    have e1 : (toOther (ConeModel.fermiPolar 0 0 (t i))).base = 0 := by
      show (ConeModel.fermiPolar 0 0 (t i)).z = 0
      simp [ConeModel.fermiPolar_z]
    have e2 : (toOther (ConeModel.fermiPolar 0 0 (t i))).height = Real.exp (t i) := by
      show (ConeModel.fermiPolar 0 0 (t i)).t = _
      simp [ConeModel.fermiPolar_t]
    rw [lorentzPoint_eq, e1, e2]
    ext j
    fin_cases j <;> simp [M, w, Matrix.mulVec, dotProduct, pow_two]
  have h2 : LinearIndependent ℝ w := by
    refine LinearIndependent.of_comp
      ((formAction (toOther.symm.trans (g.trans toOther)) : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) ∘ₗ M) ?_
    convert hi using 2 with i
    exact (congrArg (formAction (toOther.symm.trans (g.trans toOther))) (h1 i)).trans
      (formAction_lorentzPoint _ _)
  have h3 := h2.fintype_card_le_finrank
  simp at h3

variable {N : Type*} [MetricSpace N] [CompleteSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {h : IsLiftCover (coverMap S)} {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}

/-- **Points near the axes can be moved to the axes**, equivariantly, so that the images of three
neighbouring ones under the developing map lie on a line. -/
theorem exists_axisPoint (hK : IsCompact K) (hne : K.Nonempty)
    (hS : ∀ y ∈ K, ∃ C : AxisChart N K y, MeridianFree C (coverMap S))
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
      dist (dev q) (dev q') = dist (coverMap S q) (coverMap S q')) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ a : LiftedSpace h → Hyperbolic.UpperHalfSpace,
      (∀ (γ : S.Γ) (A : SL(2, ℂ)), (∀ p, dev (γ.1 p) = moebius A (dev p)) →
        ∀ p, a (γ • p) = moebius A (a p)) ∧
      (∀ p, r ≤ depth h p → a p = dev p) ∧ (∀ p, dist (a p) (dev p) ≤ r) ∧
      ∀ u : Fin 3 → LiftedSpace h, (∀ i, depth h (u i) < r) → (∀ i j, dist (u i) (u j) ≤ r) →
        ¬ LinearIndependent ℝ fun i => lorentzPoint (toOther (a (u i))) := by
  classical
  have hrange := range_coverMap S
  have hne' := nonempty_singularSet (h := h) hrange hS hne
  obtain ⟨δ, hδ, hsep, -, -⟩ := exists_uniform_separation hrange hS h hK
  refine ⟨δ / 3, by positivity, fun r ⟨hr, hrδ⟩ => ?_⟩
  let _ : MulAction S.Γ (Completion (LiftedSpace h)) :=
    { smul := fun γ x => deckAction h (coverDeck γ) x
      one_smul := fun x => by
        show deckAction h (coverDeck 1) x = x
        rw [show coverDeck (1 : S.Γ) = 1 from rfl, map_one]
        rfl
      mul_smul := fun γ γ' x => by
        show deckAction h (coverDeck (γ * γ')) x = _
        rw [show coverDeck (γ * γ') = coverDeck γ * coverDeck γ' from rfl, map_mul]
        rfl }
  have hdepth : ∀ (γ : S.Γ) (p : LiftedSpace h), depth h (γ • p) = depth h p := fun γ p =>
    (congrArg (infDist · _) (deckAction_coverPoint γ p)).symm.trans
      (infDist_deckAction hrange (coverDeck γ) _)
  obtain ⟨x, hx, hxr⟩ := EquivariantChain.exists_equivariant_section (G := S.Γ)
    (fun (p : LiftedSpace h) (x : Completion (LiftedSpace h)) =>
      depth h p < r → x ∈ singularSet h ∧ dist (p : Completion (LiftedSpace h)) x < r)
    (fun γ p x hpx hγ => by
      obtain ⟨h1, h2⟩ := hpx ((hdepth γ p).symm.trans_lt hγ)
      refine ⟨?_, ?_⟩
      · rw [← image_deckAction_singularSet hrange (coverDeck γ)]
        exact mem_image_of_mem _ h1
      · exact (congrArg (dist · _) (deckAction_coverPoint γ p)).symm.trans_lt
          (((deckAction h (coverDeck γ)).dist_eq _ _).trans_lt h2))
    fun p => by
      have hfree : ∀ γ : S.Γ, γ • p = p → γ = 1 := fun γ hγ => Subtype.ext (S.free _ γ.2 p hγ)
      by_cases hp : depth h p < r
      · obtain ⟨x, hx, hpx⟩ := (infDist_lt_iff hne').1 hp
        exact ⟨x, fun _ => ⟨hx, hpx⟩, fun γ hγ => by rw [hfree γ hγ, one_smul]⟩
      · exact ⟨hne'.some, fun h1 => absurd h1 hp, fun γ hγ => by rw [hfree γ hγ, one_smul]⟩
  have hdevX := isDeveloping_extension (h := h) hdev
  refine ⟨fun p => if depth h p < r then extend dev (x p) else dev p, fun γ A hA p => ?_,
    fun p hp => if_neg hp.not_gt, fun p => ?_, fun u hu hur => ?_⟩
  · have key : ∀ z : Completion (LiftedSpace h),
        extend dev (γ • z) = moebius A (extend dev z) := congrFun <| Completion.ext
      (hdevX.lipschitz.continuous.comp (deckAction h (coverDeck γ)).continuous)
      ((moebius A).continuous.comp hdevX.lipschitz.continuous) fun q => by
        refine (congrArg (extend dev) (deckAction_coverPoint γ q)).trans ?_
        rw [extend_coe hdev]
        exact (extend_coe hdev _).trans (hA q)
    simp only [hdepth, hx]
    split_ifs
    exacts [key _, hA p]
  · dsimp only
    split_ifs with hp
    · have h1 := hdevX.lipschitz.dist_le_mul (x p) p
      rw [extend_coe hdev, NNReal.coe_one, one_mul, dist_comm (x p)] at h1
      exact h1.trans (hxr p hp).2.le
    · rw [dist_self]
      exact hr.le
  · have hmem : ∀ i, x (u i) ∈ connectedComponentIn (singularSet h) (x (u 0)) := fun i => by
      obtain ⟨h1, h2⟩ := hxr _ (hu i)
      obtain ⟨h3, h4⟩ := hxr _ (hu 0)
      rw [← hsep _ h3 _ h1]
      · exact mem_connectedComponentIn h1
      · rw [dist_comm] at h4
        have h5 := dist_triangle4 (x (u 0)) (u 0) (u i) (x (u i))
        rw [Completion.dist_eq] at h5
        linarith [hur 0 i]
    obtain ⟨Ψ, r', g, M⟩ := exists_isAxisModel hrange hS hdev _ (hxr _ (hu 0)).1
    have himg := image_component (isHypBall_completion hrange hS) isOpen_range_coe.isClosed_compl
      (exists_isAxisModel hrange hS hdev) M
    have hline : ∀ i, ∃ t, g (ConeModel.fermiPolar 0 0 t) = extend dev (x (u i)) := fun i =>
      himg.subset (mem_image_of_mem _ (hmem i))
    choose t ht using hline
    simp only [if_pos (hu _), ← ht]
    exact not_linearIndependent_lorentzPoint g t

end RefinedNotions
