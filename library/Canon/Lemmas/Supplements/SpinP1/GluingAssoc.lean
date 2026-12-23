/-
Gluing spin bordisms with p₁-structure is associative.
-/
import Canon.Lemmas.Supplements.SpinP1.Gluing

/-!
# Associativity of gluing spin bordisms with `p₁`-structure

Let `Z` be glued of a gluing of `W₁` and `W₂` and of `W₃`.  After a change of marks that fixes the
frames of its ends the spin structure of `Z` restricts exactly to the first of the two pieces, and
then `Z` is glued of `W₁` and of any gluing of `W₂` and `W₃`.

## Main results

* `Supplements.SpinP1.exists_isPullback_univ_left`: the change of marks.
* `Supplements.SpinP1.equiv_of_isGluing_assoc`: associativity.
-/

open BordismB Set Function Manifold Manifold.OrientedFrameBundle Module
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.SpinP1

section Spin

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- **A glued spin structure restricts exactly to the first piece** after a change of marks that
fixes the frames of the ends. -/
theorem exists_isPullback_univ_left (h : BordismB.IsGluing W₁ W₂ X j₁ j₂)
    {q₁ : RigidSpinStructure W₁.orientation} {q₂ : RigidSpinStructure W₂.orientation}
    {q : RigidSpinStructure X.orientation}
    (hin : ∃ σ, W₁.IsSpinRestriction W₁.inCollar 1 q₁ σ)
    (hq₁ : q₁.IsPullback j₁ q W₁.endFrames) (hq₂ : q₂.IsPullback j₂ q W₂.endFrames) :
    ∃ q' : RigidSpinStructure X.orientation, q'.IsPullback id q X.endFrames ∧
      q₁.IsPullback j₁ q' univ ∧ q₂.IsPullback j₂ q' W₂.endFrames := by
  obtain ⟨oT, hS⟩ := h.exists_isSeamCover
  obtain ⟨a₂, hin₂, ha⟩ := h.exists_inFrame hS (by simp)
  have hinj : Injective (push hS.preserves₁ hS.contMDiff₁) :=
    (isEmbedding_push hS.preserves₁ hS.contMDiff₁ hS.isClosedEmbedding₁.isEmbedding).injective
  obtain ⟨u, hu, e⟩ := (RigidSpinStructure.isPullback_iff hS.preserves₁ hS.contMDiff₁).1 hq₁
  let g : OrientedFrameBundle X.orientation → ℤˣ :=
    extend (push hS.preserves₁ hS.contMDiff₁) u fun _ => 1
  have hg : ∀ a, g (push hS.preserves₁ hS.contMDiff₁ a) = u a := fun a => hinj.extend_apply _ _ _
  have hseam : ∀ (a : OrientedFrameBundle W₁.orientation) (b : OrientedFrameBundle W₂.orientation),
      b ∈ W₂.endFrames → push hS.preserves₁ hS.contMDiff₁ a = push hS.preserves₂ hS.contMDiff₂ b →
      u a = 1 := by
    intro a b hb hab
    obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 (congrArg OrientedFrameBundle.proj hab)
    rcases hb with ⟨p, hp⟩ | ⟨p, hp⟩
    · rw [hp.eq (hin₂ p), ← ha] at hab
      exact hu a (Or.inr ⟨p, hinj hab ▸ W₁.isEndFrame_outFrame _ p⟩)
    · exact (W₂.inCollar_ne_outCollar _ _ (hy.symm.trans hp.1)).elim
  have hg₂ : ∀ b ∈ W₂.endFrames, g (push hS.preserves₂ hS.contMDiff₂ b) = 1 := by
    intro b hb
    by_cases hr : ∃ a, push hS.preserves₁ hS.contMDiff₁ a = push hS.preserves₂ hS.contMDiff₂ b
    · obtain ⟨a, hab⟩ := hr
      rw [← hab, hg]
      exact hseam a b hb hab
    · exact extend_apply' _ _ _ hr
  refine ⟨q.gauge g, RigidSpinStructure.isPullback_id_iff.2 ⟨g, ?_, rfl⟩,
    (RigidSpinStructure.isPullback_iff hS.preserves₁ hS.contMDiff₁).2 ⟨fun _ => 1,
      fun _ _ => rfl, ?_⟩, hq₂.gauge_right hS.preserves₂ hS.contMDiff₂ hg₂⟩
  · rintro b (⟨p, hp⟩ | ⟨p, hp⟩)
    · obtain ⟨_, hσ⟩ := hin
      obtain ⟨a, _, γ, hγ, -⟩ := hσ p p (Path.refl p)
      have hb : W₁.IsEndFrame W₁.inCollar 1 p a := by simpa using hγ 0
      rw [hp.eq (hb.push hS.preserves₁ hS.contMDiff₁ W₁.isLocalDiffeomorph_inCollar.contMDiff
        h.exists_inCollar), hg]
      exact hu a (Or.inl ⟨p, hb⟩)
    · by_cases hr : ∃ a, push hS.preserves₁ hS.contMDiff₁ a = b
      · obtain ⟨a, rfl⟩ := hr
        obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 (hp.1.trans (h.outCollar_zero _).symm)
        exact (W₂.inCollar_ne_outCollar _ _ hy.symm).elim
      · exact extend_apply' _ _ _ hr
  · rw [e, RigidSpinStructure.transport_gauge, PathTransport.comap_gauge, PathTransport.gauge_gauge]
    refine congrArg₂ PathTransport.gauge rfl (funext fun a => ?_)
    simp only [comp_apply, hg, mul_one]

end Spin

variable {S₀ S₁ S₂ S₃ : SpinP1Surface} {W₁ : SpinP1Bordism S₀ S₁} {W₂ : SpinP1Bordism S₁ S₂}
  {W₃ : SpinP1Bordism S₂ S₃} {X₁₂ : SpinP1Bordism S₀ S₂} {X₂₃ : SpinP1Bordism S₁ S₃}
  {Z Z' : SpinP1Bordism S₀ S₃}

/-- **Associativity**: the two ways to glue three spin bordisms with `p₁`-structure have equivalent
results. -/
theorem equiv_of_isGluing_assoc {i₁ i₂ l₂ l₃ k₁₂ k₃ k₁ k₂₃} (h₁₂ : W₁.IsGluing W₂ X₁₂ i₁ i₂)
    (h : X₁₂.IsGluing W₃ Z k₁₂ k₃) (h₂₃ : W₂.IsGluing W₃ X₂₃ l₂ l₃)
    (h' : W₁.IsGluing X₂₃ Z' k₁ k₂₃) : Z.Equiv Z' := by
  have hp := (SpinP1Bordism.isGluing_iff.1 h₁₂).1.assoc (SpinP1Bordism.isGluing_iff.1 h₂₃).1
    (SpinP1Bordism.isGluing_iff.1 h).1
  have g₁₂ := h₁₂.1.1
  have g₂₃ := h₂₃.1.1
  have g := h.1.1
  have hA := g₁₂.assoc g₂₃ g
  obtain ⟨q, hq, hl, hr⟩ := exists_isPullback_univ_left g ⟨_, X₁₂.spin_inCollar⟩ h.1.2.1 h.1.2.2
  obtain ⟨n₀, n₁, n₂, n₃, hZ⟩ := exists_equiv_of_homotopic Z
    (P1Lift.homotopic_equivalence.refl Z.p1Structure) hq
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hs₁ : W₁.spin.IsPullback (k₁₂ ∘ i₁) q W₁.bordism.endFrames :=
    h₁₂.1.2.1.comp g₁₂.preserves_left g.preserves_left hA.preserves_left
      (g₁₂.contMDiff_left.of_le (by simp)) (g.contMDiff_left.of_le (by simp)) hl fun _ _ => trivial
  have hs₂ : W₂.spin.IsPullback (k₁₂ ∘ i₂) q W₂.bordism.endFrames :=
    h₁₂.1.2.2.comp g₁₂.preserves_right g.preserves_left (g.preserves_left.comp g₁₂.preserves_right
      (g.contMDiff_left.mdifferentiable h1) (g₁₂.contMDiff_right.mdifferentiable h1))
      (g₁₂.contMDiff_right.of_le (by simp)) (g.contMDiff_left.of_le (by simp)) hl fun _ _ => trivial
  have e₂ : g₂₃.desc (k₁₂ ∘ i₂) k₃ ∘ l₂ = k₁₂ ∘ i₂ := funext (g₁₂.assocMap_left g₂₃ g)
  have e₃ : g₂₃.desc (k₁₂ ∘ i₂) k₃ ∘ l₃ = k₃ := funext (g₁₂.assocMap_right g₂₃ g)
  have hd := hA.preserves_right
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 (g₂₃.desc (k₁₂ ∘ i₂) k₃) :=
    hA.contMDiff_right.of_le (by simp)
  have hs₂₃ : X₂₃.spin.IsPullback (g₂₃.desc (k₁₂ ∘ i₂) k₃) q X₂₃.bordism.endFrames :=
    (isPullback_id_of_pieces two_pos g₂₃ ⟨_, W₂.spin_inCollar⟩ ⟨_, W₃.spin_outCollar⟩
      (isPullback_comap_right g₂₃.preserves_left hd (g₂₃.contMDiff_left.of_le (by simp)) hc
        (by rwa [e₂]))
      (isPullback_comap_right g₂₃.preserves_right hd (g₂₃.contMDiff_right.of_le (by simp)) hc
        (by rwa [e₃])) h₂₃.1.2.1 h₂₃.1.2.2).comp (Orientation.Preserves.id _) hd hd contMDiff_id hc
      (RigidSpinStructure.isPullback_comap hd hc q) fun _ _ => trivial
  exact equiv_trans (equiv_symm hZ) (equiv_of_isGluing (W₁ := W₁) (W₂ := X₂₃)
    (SpinP1Bordism.isGluing_iff.2 ⟨hp, hA, hs₁, hs₂₃⟩) h' (equiv_refl _) (equiv_refl _))

end Supplements.SpinP1
