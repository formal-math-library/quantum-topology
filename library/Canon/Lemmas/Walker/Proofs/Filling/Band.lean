/-
Bands of a Heegaard surface whose twists act on one handle of a marking.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Realisation
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.BandExistence

/-!
# Bands whose twists are conjugate to the twist of the model

On an oriented surface of genus `g` with one boundary circle there is a band whose twist acts on the
fundamental group as the first twist of the model.  Moved by the diffeomorphisms of the surface it
gives bands for all conjugates of this twist by automorphisms that fix the boundary.

## Main results

* `ComparisonTheorems.Walker.exists_circleBand`: the band, parametrised by the annulus.
* `ComparisonTheorems.Walker.exists_band_conj`: the bands of the conjugates.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff
open StableMappingClass
open Surface (diffeoGroup surfaceRelator)
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace ComparisonTheorems.Walker

section Band

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S} {g : ℕ} [NeZero g]
  {hx₀ : x₀ ∈ (𝓡∂ 2).boundary S} {μ : FundamentalGroup S x₀ ≃* Torelli.HandleFree g}

/-- The band of the first curve of the model, read on the circle. -/
theorem exists_circleBand (B : BaseBand o hx₀ μ) :
    ∃ b : Circle × Icc (0 : ℝ) 1 → S, Continuous b ∧ Injective b ∧
      (∀ p, (B.twist : S ≃ₜ S) (b p) = b (Surface.AnnulusTwist.twist ((B.sign : ℤ) : ℝ) p)) ∧
      ∀ x ∉ range b, (B.twist : S ≃ₜ S) x = x := by
  have hB := B.isAnnularBand
  let b : Circle × Icc (0 : ℝ) 1 → S := fun p =>
    B.band (Complex.arg (p.1 : ℂ) / (2 * Real.pi), 3 * ((p.2 : ℝ) - 1 / 2))
  have hb : ∀ (x : ℝ) (t : Icc (0 : ℝ) 1),
      b (Circle.exp (2 * Real.pi * x), t) = B.band (x, 3 * ((t : ℝ) - 1 / 2)) := fun x t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * x)))
    show B.band (Complex.arg (Circle.exp (2 * Real.pi * x) : ℂ) / (2 * Real.pi), _) = _
    rw [hm]
    convert hB.apply_add_int x _ m using 3
    field_simp
  have hsur : ∀ p : Circle × Icc (0 : ℝ) 1, ∃ x : ℝ, p = (Circle.exp (2 * Real.pi * x), p.2) :=
    fun p => by
      obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
      exact ⟨t / (2 * Real.pi), Prod.ext (by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ht]) rfl⟩
  refine ⟨b, ?_, fun p q h => ?_, fun p => ?_, fun x hx => ?_⟩
  · let π : ℝ × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 :=
      fun q => (Circle.exp (2 * Real.pi * q.1), q.2)
    have ho : IsOpenMap fun x : ℝ => Circle.exp (2 * Real.pi * x) :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
        (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap
    have hπ : IsQuotientMap π := (ho.prodMap IsOpenMap.id).isQuotientMap (by fun_prop) fun p =>
      let ⟨x, hx⟩ := hsur p
      ⟨(x, p.2), hx.symm⟩
    refine hπ.continuous_iff.2 ?_
    refine (hB.contMDiff.continuous.comp (?_ : Continuous fun q : ℝ × Icc (0 : ℝ) 1 =>
      (q.1, 3 * ((q.2 : ℝ) - 1 / 2)))).congr fun q => (hb q.1 q.2).symm
    fun_prop
  · obtain ⟨x, hx⟩ := hsur p
    obtain ⟨y, hy⟩ := hsur q
    rw [hx, hy, hb, hb] at h
    obtain ⟨h2, m, hm⟩ := hB.injective_mod _ _ h
    rw [hx, hy]
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨-m, ?_⟩) (Subtype.ext (by simpa using h2))
    simp only at hm ⊢
    rw [hm]
    push_cast
    ring
  · obtain ⟨x, hx⟩ := hsur p
    rw [hx, hb, B.twist_eq, Canon.Band.twist_apply hB, Surface.AnnulusTwist.twist_apply,
      ← Circle.exp_add]
    simp only
    rw [show 2 * Real.pi * x + 2 * Real.pi * ((B.sign : ℤ) : ℝ) *
      Surface.AnnulusTwist.profile p.2 = 2 * Real.pi *
        (x + ((B.sign : ℤ) : ℝ) * Surface.AnnulusTwist.profile p.2) by ring, hb]
    have hstep : Canon.Band.step (3 * ((p.2 : ℝ) - 1 / 2)) = Surface.AnnulusTwist.profile p.2 :=
      congrArg Real.smoothTransition (by ring)
    rw [← hstep]
    rfl
  · rw [B.twist_eq]
    by_cases hxr : x ∈ range B.band
    · obtain ⟨q, rfl⟩ := hxr
      refine Canon.Band.twist_apply_of_notMem_Icc hB _ fun hq => hx ?_
      refine ⟨(Circle.exp (2 * Real.pi * q.1), ⟨q.2 / 3 + 1 / 2, by
        constructor <;> linarith [hq.1, hq.2]⟩), (hb _ _).trans ?_⟩
      congr 1
      exact Prod.ext rfl (by simp; ring)
    · exact Canon.Band.twist_of_notMem hxr _

omit [NeZero g] in
/-- The marked action in another marking is conjugate. -/
theorem markedAction_eq_conj (μ' : FundamentalGroup S x₀ ≃* Torelli.HandleFree g)
    (φ : Surface.Mod o (∅ : Set S)) :
    markedAction hx₀ μ' φ = (μ.symm.trans μ' : MulAut (Torelli.HandleFree g)) *
      markedAction hx₀ μ φ * (μ.symm.trans μ' : MulAut (Torelli.HandleFree g))⁻¹ := by
  refine MulEquiv.ext fun a => ?_
  show μ' (boundaryAction hx₀ φ (μ'.symm a)) =
    μ' (μ.symm (μ (boundaryAction hx₀ φ (μ.symm (μ (μ'.symm a))))))
  rw [μ.symm_apply_apply, μ.symm_apply_apply]

/-- **Bands of conjugate twists.**  In a marking which takes the boundary circle to the surface
word, every conjugate of the twist about the first curve is the action of the twist along some
band. -/
theorem exists_band_conj (hS : Surface.IsOfType S g 1 0) (B : BaseBand o hx₀ μ) {c : C(Circle, S)}
    (hc : c 1 = x₀) (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
      surfaceRelator g) (μ' : FundamentalGroup S x₀ ≃* Torelli.HandleFree g)
    (hμ' : μ' (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
      surfaceRelator g) (x : wordStabilizer g) :
    ∃ (b : Circle × Icc (0 : ℝ) 1 → S) (f : S ≃ₜ S) (hf : f x₀ = x₀) (k : ℤˣ),
      Continuous b ∧ Injective b ∧
      (∀ p, f (b p) = b (Surface.AnnulusTwist.twist ((k : ℤ) : ℝ) p)) ∧ (∀ y ∉ range b, f y = y) ∧
      ∀ a, μ' (mapOfEq (f : C(S, S)) hf a) = (x * Twists.chainTwist g 0 * x⁻¹).1 (μ' a) := by
  obtain ⟨b, hb, hbi, hbt, hbo⟩ := exists_circleBand B
  let δ : MulAut (Torelli.HandleFree g) := μ.symm.trans μ'
  have hδ : δ ∈ wordStabilizer g := by
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
    show μ' (μ.symm (surfaceRelator g)) = surfaceRelator g
    rw [← hμ, μ.symm_apply_apply, hμ', hμ]
  obtain ⟨φ, hφ⟩ := exists_nearFixing_markedAction_eq (o := o) hS (NeZero.pos g) hx₀ μ' c hc hci hcr
    (ε := 1) (by rw [hμ']; simp) (mul_mem x.2 (inv_mem hδ))
  let φ' : diffeoGroup o (∅ : Set S) := ⟨φ, nearFixing_le φ.2⟩
  let f : diffeoGroup o (∅ : Set S) := φ' * B.twist * φ'⁻¹
  have hact : markedAction hx₀ μ' (QuotientGroup.mk f) = (x * Twists.chainTwist g 0 * x⁻¹).1 := by
    have h1 : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) =
      QuotientGroup.mk φ' * QuotientGroup.mk B.twist * (QuotientGroup.mk φ')⁻¹ := rfl
    rw [h1, map_mul, map_mul, map_inv, hφ,
      markedAction_eq_conj (μ := μ) μ' (QuotientGroup.mk B.twist), B.markedAction_twist]
    show x.1 * δ⁻¹ * (δ * (Twists.chainTwist g 0).1 * δ⁻¹) * (x.1 * δ⁻¹)⁻¹ =
      x.1 * (Twists.chainTwist g 0).1 * x.1⁻¹
    group
  refine ⟨(φ' : S ≃ₜ S) ∘ b, f, f.2.1.2 x₀ hx₀, B.sign, (φ' : S ≃ₜ S).continuous.comp hb,
    (φ' : S ≃ₜ S).injective.comp hbi, fun p => ?_, fun y hy => ?_, fun a => ?_⟩
  · show (φ' : S ≃ₜ S) ((B.twist : S ≃ₜ S) ((φ' : S ≃ₜ S).symm ((φ' : S ≃ₜ S) (b p)))) = _
    rw [Homeomorph.symm_apply_apply, hbt]
    rfl
  · show (φ' : S ≃ₜ S) ((B.twist : S ≃ₜ S) ((φ' : S ≃ₜ S).symm y)) = y
    rw [hbo, Homeomorph.apply_symm_apply]
    rintro ⟨p, hp⟩
    exact hy ⟨p, by rw [comp_apply, hp, Homeomorph.apply_symm_apply]⟩
  · rw [← hact, markedAction_mk_apply]

end Band

end ComparisonTheorems.Walker
