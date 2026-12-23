/-
The meridional closings of the two sides of a crossing have coherent signs.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.TwistTurn
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings.Signs
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TwistClosing

/-!
# Meridional closings and twists

A closing of the complement of a link is meridional when it is that by the solid tori of the tube,
up to a diffeomorphism.  Filling a component back gives meridional closings; so do those of the
two sides of a crossing, and the closings of the circle of the crossing that they give, by the
identity and by the twist of the box, have one sign.

## Main definitions

* `SeibergWitten.TorsionSide.IsMeridional`: meridional closings.

## Main results

* `SeibergWitten.TorsionSide.IsMeridional.ofTube`, `SeibergWitten.TorsionSide.IsMeridional.refill`:
  the meridional closing, and refilling.
* `SeibergWitten.TorsionSide.TubeTurn.meridional_sign_eq`: the two sides of a twist.
* `SeibergWitten.TorsionSide.TubeTurn.meridional_sign_eq_twice`: those of a double twist.
* `SeibergWitten.TorsionSide.thinDisc_spec`: the disc coordinate of the tube of a crossing circle.
-/

open scoped Manifold ContDiff
open Set Function Manifold Knot Kirby.CrossingCircle

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- A diffeomorphism carries the closing to that by the solid tori of the tube. -/
def IsMeridional {L : Link (𝓡 3) M n} (T : Tube L) (κ : (linkPiece T o).Closing) : Prop :=
  ∃ Ψ : κ.space.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (closedPiece o).carrier,
    κ.space.orientation.Preserves (closedPiece o).orientation Ψ ∧
      (∀ x, Ψ (κ.incl x) = x.1) ∧ ∀ i p, Ψ (κ.tubes.tube i p) = solidMap T i p

/-- The closing by the solid tori of the tube is meridional. -/
theorem IsMeridional.ofTube {L : Link (𝓡 3) M n} (T : Tube L) :
    IsMeridional T (TorusManifold.Closing.ofTube T o) :=
  ⟨Diffeomorph.refl (𝓡 3) M ∞, fun x => o.preservesAt_id x, fun _ => rfl, fun _ _ => rfl⟩

variable {L : Link (𝓡 3) M (n + 1)} {T : Tube L}

namespace TubeTurn

variable {q : ℤ} {F : M → M} (h : TubeTurn T o q F)

/-- A filling by a turn followed by a meridional closing, in the closed piece. -/
private theorem comp_meridional {κ : (linkPiece h.tube o).Closing}
    {Ψ : κ.space.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (closedPiece o).carrier}
    (hincl : ∀ x, Ψ (κ.incl x) = x.1) (htube : ∀ i p, Ψ (κ.tubes.tube i p) = solidMap h.tube i p)
    (hf : h.filling.IsLinear) :
    (∀ x, Ψ ((κ.comp h.filling hf).incl x) = F x.1) ∧
      (∀ (i : Fin n) p, Ψ ((κ.comp h.filling hf).tubes.tube i.castSucc p) =
        F (solidMap T i.castSucc p)) ∧
      ∀ p, Ψ ((κ.comp h.filling hf).tubes.tube (Fin.last n) p) = solidMap T (Fin.last n) p := by
  refine ⟨fun x => hincl _, fun i p => ?_, fun p => ?_⟩
  · have hne : i.castSucc ≠ h.filling.slot := (Fin.castSucc_lt_last i).ne
    refine (congrArg Ψ (κ.comp_tube_of_ne h.filling hf hne p)).trans ((htube _ p).trans ?_)
    have he : h.filling.endEquiv ⟨i.castSucc, hne⟩ = i :=
      (finSuccAboveEquiv_symm_apply_last _).trans (Fin.castLT_castSucc i _)
    exact congrArg (fun j => solidMap h.tube j p) he
  · exact (congrArg Ψ (κ.comp_tube_slot h.filling hf p)).trans (hincl _)

end TubeTurn

/-- **Refilling gives meridional closings.** -/
theorem IsMeridional.refill {κ : (linkPiece (TubeTurn.id T o).tube o).Closing}
    (hκ : IsMeridional (TubeTurn.id T o).tube κ) (hf : (TubeTurn.id T o).filling.IsLinear) :
    IsMeridional T (κ.comp (TubeTurn.id T o).filling hf) := by
  obtain ⟨Ψ, hΨ, hincl, htube⟩ := hκ
  obtain ⟨h1, h2, h3⟩ := (TubeTurn.id T o).comp_meridional hincl htube hf
  refine ⟨Ψ, hΨ, h1, fun i p => ?_⟩
  cases i using Fin.lastCases with
  | last => exact h3 p
  | cast i => exact h2 i p

/-- The disc coordinate of the tube of a crossing circle, thinned and perhaps conjugated, is a
change of disc coordinate. -/
theorem thinDisc_spec {ε : ℝ} (hε : 0 < ε) (q : ℤ) :
    let φ : ℂ → ℂ := fun w =>
      ε • Clasper.discShrink (if q = 1 then w else (starRingEnd ℂ) w)
    ContDiff ℝ ∞ φ ∧ Injective φ ∧ (∀ w, Injective (fderiv ℝ φ w)) ∧ φ 0 = 0 := by
  intro φ
  let A : ℂ ≃L[ℝ] ℂ := if q = 1 then ContinuousLinearEquiv.refl ℝ ℂ else Complex.conjCLE
  have hA : φ = fun w => ε • Clasper.discShrink (A w) := by
    funext w
    simp only [φ, A]
    split_ifs <;> rfl
  have hd : ∀ w, HasFDerivAt φ
      (ε • (fderiv ℝ Clasper.discShrink (A w)).comp (A : ℂ →L[ℝ] ℂ)) w := fun w => by
    rw [hA]
    exact (((Clasper.contDiff_discShrink.differentiable (by simp) (A w)).hasFDerivAt.comp w
      A.hasFDerivAt).const_smul ε)
  refine ⟨hA ▸ ((Clasper.contDiff_discShrink.comp A.contDiff).const_smul ε), fun a b hab => ?_,
    fun w a b hab => ?_, ?_⟩
  · rw [hA] at hab
    exact A.injective (Clasper.discShrink_injective (smul_right_injective ℂ hε.ne' hab))
  · rw [(hd w).fderiv] at hab
    exact A.injective (Clasper.injective_fderiv_discShrink _ (smul_right_injective ℂ hε.ne' hab))
  · simp [φ, Clasper.discShrink_zero]

/-- The two sides of a turn which keeps parities have one sign. -/
theorem TubeTurn.meridional_sign_eq_of_keepsParity {q : ℤ} {F : M → M} (h : TubeTurn T o q F)
    (hF : ∀ c : ℂ → ℝ, ContDiff ℝ ∞ c → c 0 = 1 → (∀ w, 0 ≤ c w) → KeepsParity T o F c)
    {κ₀ : (linkPiece (TubeTurn.id T o).tube o).Closing} {κ₁ : (linkPiece h.tube o).Closing}
    (hκ₀ : IsMeridional (TubeTurn.id T o).tube κ₀) (hκ₁ : IsMeridional h.tube κ₁)
    (hf₀ : (TubeTurn.id T o).filling.IsLinear) (hf₁ : h.filling.IsLinear) :
    (κ₀.comp (TubeTurn.id T o).filling hf₀).sign = (κ₁.comp h.filling hf₁).sign := by
  obtain ⟨Ψ, hΨ, hincl, htube⟩ := hκ₀.refill hf₀
  obtain ⟨Ψ', hΨ', hincl₁, htube₁⟩ := hκ₁
  obtain ⟨h1, h2, h3⟩ := h.comp_meridional hincl₁ htube₁ hf₁
  exact h.closing_sign_eq Ψ Ψ' hincl htube h1 h2 h3 hΨ hΨ' hF

section Box

variable {m : ℕ} {L₁ : Link (𝓡 3) M m} {a b : Fin m} {Φ : ℝ × ℂ → M}
  (hbox : IsBox L₁ a b Φ)
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {φ : ℂ → ℂ}
  (hφ : ContDiff ℝ ∞ φ) (hinj : Injective φ) (hd : ∀ w, Injective (fderiv ℝ φ w))
  (hφ0 : φ 0 = 0) (hT : ∀ t w, T (Fin.last n) (t, w) = Φ (tubeCoord (t, φ w)))
  (hexc : ∀ {Y Y' : TorusManifold}, Y.numEnds = 0 → Y'.numEnds = 0 →
    ∀ (G : Y.carrier → Y'.carrier) (U K : Set Y.carrier), IsOpen U → InjOn G U →
    (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) →
    (∀ x ∈ U, Y.orientation.PreservesAt Y'.orientation G x) → IsCompact K → K ⊆ U →
    ∀ (X₁ X₂ : Y.Field) (X₁' X₂' : Y'.Field),
    (∀ X ∈ [X₁, X₂], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, X x ≠ 0) →
    (∀ X ∈ [X₁', X₂'], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y'.carrier)) ∧ ∀ x, X x ≠ 0) →
    (∀ x ∉ K, X₁ x = X₂ x) → (∀ y ∉ G '' K, X₁' y = X₂' y) →
    (∀ x ∈ U, mfderiv (𝓡 3) (𝓡 3) G x (X₁ x) = X₁' (G x) ∧
      mfderiv (𝓡 3) (𝓡 3) G x (X₂ x) = X₂' (G x)) →
    Y.closedParity X₁ * Y.closedParity X₂ = Y'.closedParity X₁' * Y'.closedParity X₂')
include hbox he hφ hinj hd hφ0 hT hexc

/-- The twist keeps parities, when parities obey excision. -/
theorem TubeTurn.keepsParity_twistMap {q : ℤ} (h : TubeTurn T o q (twistMap Φ)) {c : ℂ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hc0 : c 0 = 1) (hc1 : ∀ w, 0 ≤ c w) :
    KeepsParity T o (twistMap Φ) c := fun _ _ hXs hX's hX0 hX'0 hX hX' hXX' =>
  let ⟨_, hYs, hY0, hY, hline⟩ := exists_twistTubeField hbox he hφ hinj hd hφ0 hT hc hc0 hc1
  h.closedParity_eq hexc hXs hX's hYs hX0 hX'0 hY0 hX hX' hY hXX' hline

/-- **The two sides of a twist have one sign**, when parities obey excision. -/
theorem TubeTurn.meridional_sign_eq {q : ℤ} (h : TubeTurn T o q (twistMap Φ))
    {κ₀ : (linkPiece (TubeTurn.id T o).tube o).Closing} {κ₁ : (linkPiece h.tube o).Closing}
    (hκ₀ : IsMeridional (TubeTurn.id T o).tube κ₀) (hκ₁ : IsMeridional h.tube κ₁)
    (hf₀ : (TubeTurn.id T o).filling.IsLinear) (hf₁ : h.filling.IsLinear) :
    (κ₀.comp (TubeTurn.id T o).filling hf₀).sign = (κ₁.comp h.filling hf₁).sign :=
  h.meridional_sign_eq_of_keepsParity
    (fun _ hc hc0 hc1 => h.keepsParity_twistMap hbox he hφ hinj hd hφ0 hT hexc hc hc0 hc1)
    hκ₀ hκ₁ hf₀ hf₁

/-- **The two sides of a double twist have one sign.** -/
theorem TubeTurn.meridional_sign_eq_twice {q : ℤ} (h : TubeTurn T o q (twistMap Φ))
    {κ₀ : (linkPiece (TubeTurn.id T o).tube o).Closing}
    {κ₂ : (linkPiece (h.comp h).tube o).Closing}
    (hκ₀ : IsMeridional (TubeTurn.id T o).tube κ₀) (hκ₂ : IsMeridional (h.comp h).tube κ₂)
    (hf₀ : (TubeTurn.id T o).filling.IsLinear) (hf₂ : (h.comp h).filling.IsLinear) :
    (κ₀.comp (TubeTurn.id T o).filling hf₀).sign = (κ₂.comp (h.comp h).filling hf₂).sign :=
  (h.comp h).meridional_sign_eq_of_keepsParity
    (fun _ hc hc0 hc1 =>
      have hP := h.keepsParity_twistMap hbox he hφ hinj hd hφ0 hT hexc hc hc0 hc1
      h.keepsParity_comp h hP hP)
    hκ₀ hκ₂ hf₀ hf₂

end Box

end SeibergWitten.TorsionSide

end
