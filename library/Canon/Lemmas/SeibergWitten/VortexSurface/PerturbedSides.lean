/-
The complex structures which exchange two copies, along isometries for other perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedCopies

/-!
# Exchanges along turns of the sections

Isometries of pairs belong to data with perturbations, and these do not matter for the complex
structures which exchange two copies. We show that such turns of the sections carry the complex
structures into each other, also if the perturbations are other ones.

## Main definition

* `SeibergWitten.VortexSurface.ExchangeSide.IsTurnedAlong`: the turn of the sections which comes
  from an isometry of pairs.

## Main result

* `SeibergWitten.VortexSurface.ExchangeSide.AreSides.exchange_comp_of_isTurnedAlong`: **the complex
  structures correspond.**
-/

open FloerAnalysis MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open UniformSpace
open scoped Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.ExchangeSide

variable {D D' M M' : SliceDatum} {g : ℕ} {Z : StripSize g} {B : Bool → Matrix (Fin g) (Fin g) ℝ}
  {E : ExchangeSide D.Slice g} {E' : ExchangeSide D'.Slice g} {G : ExchangeSide M.Slice g}
  {G' : ExchangeSide M'.Slice g} {w : D.Slice → Fin 3 → ℝ} {w' : D'.Slice → Fin 3 → ℝ}
  {u : M.Slice → Fin 3 → ℝ} {u' : M'.Slice → Fin 3 → ℝ} {F : PairIso D.Slice M.Slice}
  {F' : PairIso D'.Slice M'.Slice}

/-- The sides do not depend on the perturbations. -/
private theorem AreSides.perturb {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    {q' : MonopoleFloer.Field D'.Slice → MonopoleFloer.Field D'.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) (hq' : IsTame D'.isLocalFrameOn D'.field q')
    (h : AreSides D D' Z B E E') : AreSides (D.perturb hq) (D'.perturb hq') Z B E E' :=
  ⟨h.exists_isStripExchange, h.lt, h.sine₁_eq_zero, ⟨h.areCores.source_eq, h.areCores.disjoint,
    h.areCores.disjoint', h.areCores.isFrameIdentification, h.areCores.contMDiff,
    h.areCores.contMDiff', h.areCores.tsupport_subset, h.areCores.tsupport_subset',
    h.areCores.apply_eq⟩, h.isSmooth, h.isSmooth', h.eq⟩

/-- **The turn `V` of the sections** over `D` to those over `M`, which comes from the isometry `F`
of pairs. Before it the unit field of `E` is turned from `w`, and after it that of `G` to `u`. -/
def IsTurnedAlong (E : ExchangeSide D.Slice g) (w : D.Slice → Fin 3 → ℝ)
    (G : ExchangeSide M.Slice g) (u : M.Slice → Fin 3 → ℝ) (F : PairIso D.Slice M.Slice)
    (q : D.Slice → ℍ[ℝ]) (p : M.Slice → ℍ[ℝ])
    (V : Completion (SmoothSection D.pairs) → Completion (SmoothSection M.pairs)) : Prop :=
  ∃ (q₀ : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
    (q₁ : MonopoleFloer.Field M.Slice → MonopoleFloer.Field M.Slice)
    (h₀ : IsTame D.isLocalFrameOn D.field q₀) (h₁ : IsTame M.isLocalFrameOn M.field q₁)
    (hF : F.CarriesGradient D.isLocalFrameOn D.field q₀ M.isLocalFrameOn M.field q₁)
    (hi : PairIso.IsIsometry (D := D.perturb h₀) (D' := M.perturb h₁) F)
    (Q : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)) (P : C(M.Slice, SpinorPair →L[ℝ] SpinorPair)),
    IsTurnedBy { E with v := w } E.v Q q ∧ G.IsTurnedBy u P p ∧
      ∀ x, V x = M.fieldTerm P (PairIso.sectionIso (D := D.perturb h₀) (D' := M.perturb h₁) hF hi
        (D.fieldTerm Q x))

set_option maxHeartbeats 400000 in -- the types of the sections are long
/-- **The complex structures correspond to each other** if both copies are first turned, then
carried by isometries, and then turned again. -/
theorem AreSides.exchange_comp_of_isTurnedAlong (h : AreSides D D' Z B E E')
    (h₁ : AreSides D D' Z B { E with v := w } { E' with v := w' }) (k : AreSides M M' Z B G G')
    (k₁ : AreSides M M' Z B { G with v := u } { G' with v := u' })
    (hE : IsCarried F { E with v := w } { G with v := u })
    (hE' : IsCarried F' { E' with v := w' } { G' with v := u' })
    (hZ : G.unit = E.unit ∧ G.cosine₁ = E.cosine₁ ∧ G.sine₁ = E.sine₁)
    (hB : ∀ s i, ∀ p ∈ (G'.handle i s).source, G'.cosine (G'.handle i s p) ≠ 0 →
      ∃ q ∈ (E'.handle i s).source, F'.map (G'.handle i s p) = E'.handle i s q ∧ ∀ j, B s j i ≠ 0 →
        F.map (G.handle j s p) = E.handle j s q ∧
          F.value (G.handle j s p) = F'.value (G'.handle i s p))
    {q : D.Slice → ℍ[ℝ]} {q' : D'.Slice → ℍ[ℝ]} {p : M.Slice → ℍ[ℝ]} {p' : M'.Slice → ℍ[ℝ]}
    (hq : ∀ {s : Bool} {i j : Fin g}, B s i j ≠ 0 → ∀ {x}, x ∈ (E.handle i s).source →
      E.cosine (E.handle i s x) ≠ 0 → q' (E'.handle j s x) = q (E.handle i s x))
    (hp : ∀ {s : Bool} {i j : Fin g}, B s i j ≠ 0 → ∀ {x}, x ∈ (G.handle i s).source →
      G.cosine (G.handle i s x) ≠ 0 → p' (G'.handle j s x) = p (G.handle i s x))
    {V : Completion (SmoothSection D.pairs) ≃L[ℝ] Completion (SmoothSection M.pairs)}
    {V' : Completion (SmoothSection D'.pairs) ≃L[ℝ] Completion (SmoothSection M'.pairs)}
    (hV : E.IsTurnedAlong w G u F q p V) (hV' : E'.IsTurnedAlong w' G' u' F' q' p' V') :
    let X := copiesEquiv (IntervalFunctions g Z.α Z.β) (IntervalFunctions g Z.α Z.β) V V'
    k.exchange ∘L X.toContinuousLinearMap = X.toContinuousLinearMap ∘L h.exchange := by
  refine hV.elim fun q₀ h2 => h2.elim fun q₁ h2 => h2.elim fun t₀ h2 => h2.elim fun t₁ h2 =>
    h2.elim fun hF h2 => h2.elim fun hi h2 => h2.elim fun Q h2 => h2.elim fun P h2 => ?_
  refine hV'.elim fun q₀' h3 => h3.elim fun q₁' h3 => h3.elim fun t₀' h3 => h3.elim fun t₁' h3 =>
    h3.elim fun hF' h3 => h3.elim fun hi' h3 => h3.elim fun Q' h3 => h3.elim fun P' h3 => ?_
  exact exchange_comp_copiesEquiv (D := D.perturb t₀) (D' := D'.perturb t₀') (M := M.perturb t₁)
    (M' := M'.perturb t₁') hF hi hF' hi' (h.perturb t₀ t₀') (h₁.perturb t₀ t₀') (k.perturb t₁ t₁')
    (k₁.perturb t₁ t₁') hE hE' hZ hB h2.1 h3.1 hq h2.2.1 h3.2.1 hp h2.2.2 h3.2.2

end SeibergWitten.VortexSurface.ExchangeSide
