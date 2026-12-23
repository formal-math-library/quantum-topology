import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SphereGluing
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Basic
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph

/-!
# A connected sum as a gluing along a sphere

The connected sum by two discs is glued from the two summands without the balls of half the
radius, along their boundary spheres.

## Main results

* `Canon.IsOrientedConnectedSumBy.isGlued_pair`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {P Q S : ClosedOrientedManifold 3} {i₁ : E → P.carrier} {i₂ : E → Q.carrier}
  {ψ₁ : puncturedAt (𝓡 3) (i₁ 0) → S.carrier} {ψ₂ : puncturedAt (𝓡 3) (i₂ 0) → S.carrier}

/-- A connected sum is glued from the summands along the spheres of radius one half of the
discs. -/
theorem IsOrientedConnectedSumBy.isGlued_pair
    (h : IsOrientedConnectedSumBy P.orientation Q.orientation S.orientation i₁ i₂ ψ₁ ψ₂)
    {i : E → P.carrier} {j : E → Q.carrier} (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (oi : IsTopologicallyOrientationPreserving (standardOrientation 3) P.orientation i)
    (oj : IsTopologicallyOrientationPreserving (standardOrientation 3) (-Q.orientation) j)
    (hi₁ : ∀ v, i₁ v = i ((2 : ℝ) • v)) (hi₂ : ∀ v, i₂ v = j ((2 : ℝ) • v)) :
    (SphereGluingData.pair P Q i j hi hj oi oj).IsGlued S := by
  set D := SphereGluingData.pair P Q i j hi hj oi oj
  have hball : ∀ {A : Type} (g g' : E → A), (∀ v, g' v = g ((2 : ℝ) • v)) → ∀ x,
      x ∈ g' '' ball 0 (1 / 2) ↔ ∃ v, ‖v‖ < 1 ∧ g v = x := fun g g' hg x => by
    simp only [mem_image, mem_ball_zero_iff, hg]
    constructor
    · rintro ⟨v, hv, e⟩
      exact ⟨_, by rw [norm_smul, Real.norm_two]; linarith, e⟩
    · rintro ⟨v, hv, e⟩
      exact ⟨(1 / 2 : ℝ) • v, by rw [norm_smul]; norm_num; linarith,
        by rw [smul_smul]; norm_num [e]⟩
  have hext₁ : ∀ x : P.carrier,
      (⟨true, x⟩ : D.Parts) ∈ D.exterior ↔ x ∉ i₁ '' ball 0 (1 / 2) := fun x => by
    rw [SphereGluingData.mem_exterior_iff, hball i i₁ hi₁]
    refine ⟨fun hx ⟨v, hv, e⟩ => hx () true v hv
      (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) true) e.symm), fun hx s b v hv e => ?_⟩
    obtain rfl : true = b := congrArg Sigma.fst e
    exact hx ⟨v, hv, (eq_of_heq (Sigma.mk.inj e).2).symm⟩
  have hext₂ : ∀ x : Q.carrier,
      (⟨false, x⟩ : D.Parts) ∈ D.exterior ↔ x ∉ i₂ '' ball 0 (1 / 2) := fun x => by
    rw [SphereGluingData.mem_exterior_iff, hball j i₂ hi₂]
    refine ⟨fun hx ⟨v, hv, e⟩ => hx () false v hv
      (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) false) e.symm),
      fun hx s b v hv e => ?_⟩
    obtain rfl : false = b := congrArg Sigma.fst e
    exact hx ⟨v, hv, (eq_of_heq (Sigma.mk.inj e).2).symm⟩
  have hne₁ : ∀ {x}, x ∉ i₁ '' ball 0 (1 / 2) → x ∈ puncturedAt (𝓡 3) (i₁ 0) :=
    fun hx e => hx (e ▸ mem_image_of_mem i₁ (mem_ball_self (by norm_num)))
  have hne₂ : ∀ {x}, x ∉ i₂ '' ball 0 (1 / 2) → x ∈ puncturedAt (𝓡 3) (i₂ 0) :=
    fun hx e => hx (e ▸ mem_image_of_mem i₂ (mem_ball_self (by norm_num)))
  have : Nonempty S.carrier := ⟨ψ₁ ⟨i₁ (EuclideanSpace.single 0 1), fun e => one_ne_zero
    ((PiLp.single_eq_zero_iff _ _).1 (h.disc₁.isOpenEmbedding.injective e))⟩⟩
  let G₁ : P.carrier → S.carrier := extend Subtype.val ψ₁ fun _ => Classical.arbitrary S.carrier
  let G₂ : Q.carrier → S.carrier := extend Subtype.val ψ₂ fun _ => Classical.arbitrary S.carrier
  let f : ∀ a, (D.part a).carrier → S.carrier := fun a => match a with
    | true => G₁
    | false => G₂
  have hf₁ : ∀ p : puncturedAt (𝓡 3) (i₁ 0), G₁ p = ψ₁ p := Subtype.val_injective.extend_apply _ _
  have hf₂ : ∀ q : puncturedAt (𝓡 3) (i₂ 0), G₂ q = ψ₂ q := Subtype.val_injective.extend_apply _ _
  have hG₁ : ∀ x, x ∈ puncturedAt (𝓡 3) (i₁ 0) → MDifferentiableAt (𝓡 3) (𝓡 3) G₁ x ∧
      PreservesOrientationAt P.orientation S.orientation G₁ x := fun x hx => by
    have hv := (puncturedAt (𝓡 3) (i₁ 0)).isLocalDiffeomorph_val (I := 𝓡 3) (n := ∞) ⟨x, hx⟩
    have he : G₁ ∘ Subtype.val = ψ₁ := funext hf₁
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G₁ x :=
      hv.of_comp_right (h := G₁) (he ▸ h.isLocalDiffeomorph₁ _)
    exact ⟨hl.mdifferentiableAt (by simp), PreservesOrientationAt.of_comp_right (g := G₁)
      (x := (⟨x, hx⟩ : puncturedAt (𝓡 3) (i₁ 0)))
      (P.orientation.isOrientationPreserving_restrict _ _) (he ▸ h.orientation₁ _)
      (hl.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))⟩
  have hG₂ : ∀ x, x ∈ puncturedAt (𝓡 3) (i₂ 0) → MDifferentiableAt (𝓡 3) (𝓡 3) G₂ x ∧
      PreservesOrientationAt Q.orientation S.orientation G₂ x := fun x hx => by
    have hv := (puncturedAt (𝓡 3) (i₂ 0)).isLocalDiffeomorph_val (I := 𝓡 3) (n := ∞) ⟨x, hx⟩
    have he : G₂ ∘ Subtype.val = ψ₂ := funext hf₂
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G₂ x :=
      hv.of_comp_right (h := G₂) (he ▸ h.isLocalDiffeomorph₂ _)
    exact ⟨hl.mdifferentiableAt (by simp), PreservesOrientationAt.of_comp_right (g := G₂)
      (x := (⟨x, hx⟩ : puncturedAt (𝓡 3) (i₂ 0)))
      (Q.orientation.isOrientationPreserving_restrict _ _) (he ▸ h.orientation₂ _)
      (hl.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))⟩
  have hgood : ∀ a (x : (D.part a).carrier), (⟨a, x⟩ : D.Parts) ∈ D.exterior →
      MDifferentiableAt (𝓡 3) (𝓡 3) (f a) x ∧
        PreservesOrientationAt (D.part a).orientation S.orientation (f a) x := by
    intro a x hx
    cases a
    · exact hG₂ x (hne₂ ((hext₂ x).1 hx))
    · exact hG₁ x (hne₁ ((hext₁ x).1 hx))
  have hsphere : ∀ (x : P.carrier) (y : Q.carrier),
      (⟨true, x⟩ : D.Parts) ∈ D.exterior → (⟨false, y⟩ : D.Parts) ∈ D.exterior →
      (G₁ x = G₂ y ↔ ∃ v ∈ sphere (0 : E) 1, i v = x ∧ j v = y) := fun x y hx hy => by
    rw [hf₁ ⟨x, hne₁ ((hext₁ x).1 hx)⟩, hf₂ ⟨y, hne₂ ((hext₂ y).1 hy)⟩,
      h.eq_iff_of_notMem ((hext₁ x).1 hx) ((hext₂ y).1 hy)]
    constructor
    · rintro ⟨v, hv, e, e'⟩
      rw [mem_sphere_zero_iff_norm] at hv
      exact ⟨(2 : ℝ) • v, by rw [mem_sphere_zero_iff_norm, norm_smul, hv]; norm_num,
        (hi₁ v).symm.trans e.symm, (hi₂ v).symm.trans e'.symm⟩
    · rintro ⟨v, hv, e, e'⟩
      rw [mem_sphere_zero_iff_norm] at hv
      refine ⟨(1 / 2 : ℝ) • v, by rw [mem_sphere_zero_iff_norm, norm_smul, hv]; norm_num, ?_, ?_⟩
      · show x = _
        rw [hi₁, smul_smul]; norm_num [e]
      · show y = _
        rw [hi₂, smul_smul]; norm_num [e']
  refine ⟨f, fun x hx => ?_, fun y _ => ?_, fun x hx y hy => ⟨fun e => ?_, ?_⟩, fun a => ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨a, x⟩ := x
    refine (IsOpenEmbedding.sigmaMk (σ := fun a => (D.part a).carrier)
      (i := a)).continuousAt_iff.1 ?_
    exact (continuous_sigmaMk (σ := fun _ : Unit => S.carrier) (i := ())).continuousAt.comp
      (hgood a x hx).1.continuousAt
  · obtain ⟨⟨⟩, y⟩ := y
    rcases h.image_union_image.ge (mem_univ y) with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨⟨true, p.1⟩, (hext₁ _).2 hp,
        congrArg (Sigma.mk (β := fun _ : Unit => S.carrier) ()) (hf₁ p)⟩
    · exact ⟨⟨false, q.1⟩, (hext₂ _).2 hq,
        congrArg (Sigma.mk (β := fun _ : Unit => S.carrier) ()) (hf₂ q)⟩
  · have e' : f x.1 x.2 = f y.1 y.2 := eq_of_heq (Sigma.mk.inj e).2
    obtain ⟨_ | _, x⟩ := x <;> obtain ⟨_ | _, y⟩ := y
    · refine .inl (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) false) ?_)
      exact congrArg Subtype.val (h.injective₂ ((hf₂ ⟨x, hne₂ ((hext₂ x).1 hx)⟩).symm.trans
        (e'.trans (hf₂ ⟨y, hne₂ ((hext₂ y).1 hy)⟩))))
    · obtain ⟨v, hv, rfl, rfl⟩ := (hsphere y x hy hx).1 e'.symm
      exact .inr ⟨(), false, v, hv, rfl, rfl⟩
    · obtain ⟨v, hv, rfl, rfl⟩ := (hsphere x y hx hy).1 e'
      exact .inr ⟨(), true, v, hv, rfl, rfl⟩
    · refine .inl (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) true) ?_)
      exact congrArg Subtype.val (h.injective₁ ((hf₁ ⟨x, hne₁ ((hext₁ x).1 hx)⟩).symm.trans
        (e'.trans (hf₁ ⟨y, hne₁ ((hext₁ y).1 hy)⟩))))
  · rintro (rfl | ⟨_, _ | _, v, hv, rfl, rfl⟩)
    · rfl
    · exact congrArg (Sigma.mk (β := fun _ : Unit => S.carrier) ())
        ((hsphere _ _ hy hx).2 ⟨v, hv, rfl, rfl⟩).symm
    · exact congrArg (Sigma.mk (β := fun _ : Unit => S.carrier) ())
        ((hsphere _ _ hx hy).2 ⟨v, hv, rfl, rfl⟩)
  · have hint : ∀ x : D.interior a, (⟨a, x.1⟩ : D.Parts) ∈ D.exterior := fun x =>
      SphereGluingData.mk_mem_exterior_of_mem_interior x.2
    exact isTopologicallyOrientationPreserving_of_mdifferentiable
      (fun x => (hgood a x.1 (hint x)).1.comp x
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero x))
      fun x => PreservesOrientationAt.comp (hgood a x.1 (hint x)).2
        (ManifoldOrientation.isOrientationPreserving_restrict (D.part a).orientation
          (D.interior a) x)
        (hgood a x.1 (hint x)).1
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero x)

end Canon

end
