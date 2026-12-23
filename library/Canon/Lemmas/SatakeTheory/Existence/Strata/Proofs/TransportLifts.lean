import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelledSpace
import Canon.Lemmas.SatakeTheory.Existence.Strata.LocusLifts

/-!
# Transport of points lifts to left fibrations

Let the points of a space over the operations move along a map of operations.  The points of a left
fibration over this space then move over them.  If the fibres move by weak equivalences, this is a
base change, and it is an equivalence onto the part over the preimage when the points below move by
an equivalence onto a part.

## Main definitions and results

* `SatakeTheory.TransportsFibres`: transport along a path is a weak equivalence of fibres.
* `SatakeTheory.exists_transport_over`: transport lifts.
* `SatakeTheory.exists_transport_of_leftFibrations`: transport onto a part lifts.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet LanglandsSpectral

namespace SatakeTheory

/-- The transports of the fibres of a left fibration along a path in its base are weak
equivalences. -/
def TransportsFibres {K M S : SSet.{u}} (g : M ⟶ S) (t : K ⊗ Δ[1] ⟶ S) : Prop :=
  ∀ ⦃P₀ P₁ : SSet.{u}⦄ ⦃m₀ : P₀ ⟶ M⦄ ⦃d₀ : P₀ ⟶ K⦄ ⦃m₁ : P₁ ⟶ M⦄ ⦃d₁ : P₁ ⟶ K⦄,
    IsPullback m₀ d₀ g (ι₀ ≫ t) → IsPullback m₁ d₁ g (ι₁ ≫ t) → ∀ ⦃J : P₀ ⊗ Δ[1] ⟶ M⦄,
      ι₀ ≫ J = m₀ → J ≫ g = d₀ ▷ Δ[1] ≫ t → ∀ ⦃c : P₀ ⟶ P₁⦄, c ≫ m₁ = ι₁ ≫ J →
        ∀ (h : c ≫ d₁ = d₀) (y : K _⦋0⦌),
          HigherCat.IsWeakEquivalence (pullbackFibreMap c h (SSet.const (X := Δ[0]) y))

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {V M : SSet.{u + 1}} {ω : V ⟶ nerve (Operation π)} {a : V ⟶ animatedAlgebras k}
  {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k} {g : M ⟶ V}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hV : leftFibrations (lift ω a))
  (hM : leftFibrations (lift ω' a')) {ρ σ : Operation π} {f : ρ ⟶ σ}
  {S : Set ((operationPrestack ω a hV σ).points _⦋0⦌)} {hS : ∀ x y, SSet.Edge x y → x ∈ S → y ∈ S}
  {h : operationPrestack ω a hV ρ ⟶ operationPrestack ω a hV σ}
  {w : operationPrestack ω a hV ρ ⟶ Prestack.subprestack (operationPrestack ω a hV σ) hS}

/-- **Transport of points lifts to left fibrations**, and it is a base change when the fibres move
by weak equivalences. -/
theorem exists_transport_over (hg : leftFibrations g) (hh : IsPointTransport hV f h) :
    ∃ h' : operationPrestack ω' a' hM ρ ⟶ operationPrestack ω' a' hM σ, IsPointTransport hM f h' ∧
      h' ≫ operationPrestackMap hω ha hV hM σ = operationPrestackMap hω ha hV hM ρ ≫ h ∧
        ((∀ t : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ V,
            t ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge →
              t ≫ a = fst _ _ ≫ operationPoints.base ω a ρ → TransportsFibres g t) →
          ∃ (D : Prestack k) (d : D ⟶ _) (m : D ⟶ _) (c : _ ⟶ D),
            IsPullback (Prestack.Hom.points d) (Prestack.Hom.points m) (Prestack.Hom.points h)
              (Prestack.Hom.points (operationPrestackMap hω ha hV hM σ)) ∧
                Prestack.IsPointwiseEquivalence c ∧ c ≫ d = operationPrestackMap hω ha hV hM ρ ∧
                  c ≫ m = h') := by
  obtain ⟨L, hLω, hLa, h₀, h₁⟩ := hh
  subst hω ha
  let p := fun τ => operationPointsMap (g := g) (ω := ω) rfl τ
  have hp := fun τ => isPullback_operationPointsMap (g := g) (ω := ω) rfl τ
  -- the path lifts
  obtain ⟨L', hL', h₀'⟩ := exists_lift_ι₀ hg (pullback.snd _ _) (p ρ ▷ Δ[1] ≫ L)
    (by rw [ι₀_comp_assoc, h₀]; exact (hp ρ).w)
  have hq : (ι₁ ≫ L') ≫ g = (p ρ ≫ Prestack.Hom.points h) ≫ pullback.snd _ _ := by
    rw [Category.assoc, hL', ι₁_comp_assoc, h₁]
    exact (Category.assoc _ _ _).symm
  let q := (hp σ).lift _ _ hq
  have hqL : q ≫ pullback.snd _ _ = ι₁ ≫ L' := (hp σ).lift_fst _ _ _
  have hqp : q ≫ p σ = p ρ ≫ Prestack.Hom.points h := (hp σ).lift_snd _ _ _
  have hL'ω : L' ≫ g ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
    rw [reassoc_of% hL', hLω, whiskerRight_snd_assoc]
  have hL'a : L' ≫ g ≫ a = fst _ _ ≫ operationPoints.base (g ≫ ω) (g ≫ a) ρ := by
    rw [reassoc_of% hL', hLa, whiskerRight_fst_assoc, operationPointsMap_base rfl rfl ρ]
  refine ⟨ObjectProperty.homMk (Over.homMk q (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hqL).trans ?_)
      rw [Category.assoc, hL'a, ι₁_fst_assoc]
      rfl)), ⟨L', hL'ω, hL'a, h₀', hqL.symm⟩,
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hqp), fun hf => ?_⟩
  have sq := IsPullback.of_hasPullback (Prestack.Hom.points h) (p σ)
  have sq₀ : IsPullback (pullback.snd _ _) (p ρ) g (ι₀ ≫ L) := h₀ ▸ hp ρ
  have sq₁ : IsPullback (pullback.snd _ (p σ) ≫ pullback.snd _ _)
      (pullback.fst (Prestack.Hom.points h) (p σ)) g (ι₁ ≫ L) :=
    h₁ ▸ sq.flip.paste_horiz (hp σ)
  have hv := leftFibrations_operationPrestackMap (g := g) rfl rfl hV hM hg
  exact exists_pullback_of_fibres (hv σ) (hv ρ) sq (c := pullback.lift (p ρ) q hqp.symm)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (hf L hLω hLa sq₀ sq₁ h₀' hL'
      ((pullback.lift_snd_assoc _ _ _ _).trans hqL) (pullback.lift_fst _ _ _))

/-- **Transport onto a part lifts to left fibrations** whose fibres it transports by weak
equivalences. -/
theorem exists_transport_of_leftFibrations (hg : leftFibrations g) (hh : IsPointTransport hV f h)
    (hw : Prestack.IsPointwiseEquivalence w) (hwh : w ≫ Prestack.subprestackMap _ hS = h)
    (hf : ∀ t : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ V,
      t ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge →
        t ≫ a = fst _ _ ≫ operationPoints.base ω a ρ → TransportsFibres g t) :
    ∃ (h' : operationPrestack ω' a' hM ρ ⟶ operationPrestack ω' a' hM σ)
      (w' : operationPrestack ω' a' hM ρ ⟶ Prestack.subprestack (operationPrestack ω' a' hM σ)
        (Prestack.subprestack.preimage_closed hS (operationPrestackMap hω ha hV hM σ))),
      IsPointTransport hM f h' ∧ Prestack.IsPointwiseEquivalence w' ∧
        w' ≫ Prestack.subprestackMap _ _ = h' := by
  obtain ⟨h', hh', -, hD⟩ := exists_transport_over hω ha hV hM hg hh
  obtain ⟨D, d, m, c, sq, hc, -, rfl⟩ := hD hf
  obtain ⟨φ, hφ, rfl⟩ := exists_isPointwiseEquivalence_of_isPullback _ hw hwh
    (leftFibrations_operationPrestackMap hω ha hV hM hg σ) sq
  exact ⟨_, c ≫ φ, hh', hc.comp hφ, Category.assoc _ _ _⟩

end SatakeTheory

end
