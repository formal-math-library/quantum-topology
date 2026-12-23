/-
Ends along the copies in one turn about a handle.
-/
import Canon.Lemmas.MonopoleFloer.Copies.CopiedLimits
import Canon.Lemmas.MonopoleFloer.Copies.PhasedFamilies
import Canon.Lemmas.MonopoleFloer.Copies.SectionEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedLastEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopyDirections

/-!
# The ends along the copies in one turn about a handle

The last field of the way which turns about a handle is a copy of an earlier one, and so are the
fields between them.  Isometries of pairs belong to these copies.  They take a monopole of the first
field to monopoles of all fields between, and the end of the first monopole to the ends of the
others.  The end of the last one, whose terms turn to the direction of the aligned field, is thus
carried from that of the first.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.exists_isCarriedEnd`: **the ends are carried**
  along the copies.
-/

open Manifold MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

section Data

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {γ : ℝ → V}
  {a : unitInterval → Y → Fin 3 → ℝ} {I : ℝ → PairIso Y Y}

/-- The limits and the ends along copies. -/
private theorem exists_limits_ends (hγ : ContDiff ℝ ∞ γ)
    (hq : ∀ v : unitInterval, IsTame (Q.datum (γ v)).isLocalFrameOn (Q.datum (γ v)).field
      fun _ => (a v, 0))
    (hg : ∀ v : unitInterval, (I v).CarriesGradient (Q.isLocalFrameOn (γ 0)) (Q.datum (γ 0)).field
      (fun _ => (a 0, 0)) (Q.isLocalFrameOn (γ v)) (Q.datum (γ v)).field fun _ => (a v, 0))
    (hi : ∀ v : unitInterval, PairIso.IsIsometry (D := (Q.datum (γ 0)).perturb (hq 0))
      (D' := (Q.datum (γ v)).perturb (hq v)) (I v))
    (hI0 : ∀ z, (I 0).pair z = z)
    (hIs : ∀ z, IsSmoothField z → IsSmoothFamily fun v => (I v).pair z)
    (hc : ∀ x, Continuous fun v : unitInterval => Q.sliceChange (γ v) (γ 0) (PairIso.sectionIso
      (D := (Q.datum (γ 0)).perturb (hq 0)) (D' := (Q.datum (γ v)).perturb (hq v)) (hg v) (hi v) x))
    (hc' : ∀ x, Continuous fun v : unitInterval => (PairIso.sectionIso
      (D := (Q.datum (γ 0)).perturb (hq 0)) (D' := (Q.datum (γ v)).perturb (hq v)) (hg v)
        (hi v)).symm (Q.sliceChange (γ 0) (γ v) x))
    {β : ∀ v : unitInterval, (Q.datum (γ v)).Limit}
    (hβ : Q.IsMovingLimit (fun v : unitInterval => γ v) β)
    (hβs : ∀ v, (β v).term.toLinearMap.IsSymmetric) {k f n : ℝ → Y → Fin 3 → ℝ}
    (hk : IsSmoothFunctionFamily k) (hf : IsSmoothFunctionFamily f)
    (hn : IsSmoothFunctionFamily n) {κ : ℝ} (hκ : 0 < κ)
    (hkn : ∀ v q, κ ≤ 1 + f v q ⬝ᵥ k v q ∧ κ ≤ 1 + n v q ⬝ᵥ f v q)
    (h₀₁ : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ y, k v y = n v y ∨ f v y = n v y)
    {z : MonopoleFloer.Field Y} {x₀ : (Q.datum (γ 0)).Limit}
    (hx₀ : (Q.datum (γ 0)).IsLimitAt (a 0) z x₀) {H₁ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {s : MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
    (hs : ∀ T₀ : C(Y, SpinorPair →L[ℝ] SpinorPair), x₀.term = (Q.datum (γ 0)).fieldTerm T₀ →
      ∀ θ : unitInterval, ∃ T' : C(Y, SpinorPair →L[ℝ] SpinorPair),
        s.terms θ = (β 0).term - (Q.datum (γ 0)).fieldTerm T' ∧
          ∀ y, T' y = (Q.datum (γ 0)).turnedPart (k 0) (n 0) T₀ θ y) :
    ∃ (x : ∀ v : unitInterval, (Q.datum (γ v)).Limit)
      (T : C(unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair)))
      (U : ∀ v : unitInterval, unitInterval →
        Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃L[ℝ]
          Completion (SmoothSection (Q.datum (γ v)).pairs))
      (e : ∀ v : unitInterval, MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ v)).pairs))),
      (x 0 = x₀ ∧ (∀ v : unitInterval, (Q.datum (γ v)).IsLimitAt (a v) ((I v).pair z) (x v)) ∧
        Q.IsMovingLimit (fun v : unitInterval => γ v) x ∧
          ∀ v : unitInterval, (x v).term = (Q.datum (γ v)).fieldTerm (T v)) ∧
      e 0 = s ∧ CarriesEnds (fun v : unitInterval => Q.sliceChange (γ v) 0)
        (fun v => -(Q.datum (γ v)).green (β v).term) (fun v => v) U e ∧
      (∀ v, (e v).start = (β v).term - (x v).term) ∧
      (∀ θ : unitInterval, ∃ T' : C(Y, SpinorPair →L[ℝ] SpinorPair),
        (e 1).terms θ = (β 1).term - (Q.datum (γ 1)).fieldTerm T' ∧
          ∀ y, T' y = (Q.datum (γ 1)).turnedPart (k 1) (n 1) (T 1) θ y) ∧
      ∀ v : unitInterval, ∃ M₀ M₁ : C(Y, SpinorPair →L[ℝ] SpinorPair),
        (∀ y, M₀ y = formMul (VortexSurface.turnPath (k 0 y) (n 0 y) 1)) ∧
        (∀ y, M₁ y = formMul (star (VortexSurface.turnPath (f v y) (n v y) 1 *
          VortexSurface.turnPath (k v y) (f v y) 1))) ∧
        ∀ x, U v 1 x = (Q.datum (γ v)).fieldTerm M₁ (PairIso.sectionIso
          (D := (Q.datum (γ 0)).perturb (hq 0)) (D' := (Q.datum (γ v)).perturb (hq v)) (hg v)
            (hi v) ((Q.datum (γ 0)).fieldTerm M₀ x)) := by
  have h1 : ∃ (x : ∀ v : unitInterval, (Q.datum (γ v)).Limit)
      (T : C(unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair))),
      x 0 = x₀ ∧ (∀ v : unitInterval, (Q.datum (γ v)).IsLimitAt (a v) ((I v).pair z) (x v)) ∧
        Q.IsMovingLimit (fun v : unitInterval => γ v) x ∧
          ∀ v : unitInterval, (x v).term = (Q.datum (γ v)).fieldTerm (T v) :=
    DataPath.exists_isMovingLimit_of_isLimitAt (γ := fun v : unitInterval => γ v) hq hg hi hI0
      hIs (β := fun v => (β v).term) (fun v => (β v).isInvertible_line) hx₀
  obtain ⟨x, T, hx⟩ := h1
  obtain ⟨hx0, hxl, hxm, hxT⟩ := hx
  have h2 : x₀.term = (Q.datum (γ 0)).fieldTerm (T 0) := by
    rw [← hx0]
    exact hxT 0
  refine (DataPath.exists_carriesEnds_sectionIso hγ hq hg hi hI0 hc hc' hβ hβs hk hf hn hκ
    (fun v _ q => (hkn v q).1) (fun v _ q => (hkn v q).2) h₀₁ hxl hxT (hs (T 0) h2)).elim
      fun U hU => hU.elim fun e he => ?_
  exact ⟨x, T, U, e, ⟨hx0, hxl, hxm, hxT⟩, he⟩

end Data

variable {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {ι : S → Y} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ}
  {j : Fin g ⊕ Fin g} {ζ : ℝ} {G₀ Z₀ Z₁ : ExactField o} {Θ : Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {K K' : ℝ × ℝ → ExactField o}

/-- The ends along the copies, with the isometries `I` of these copies. -/
private theorem AlignedField.IsTurnWay.exists_isCarriedEnd_of_isCopied
    (h : N.IsTurnWay y x j ζ G₀ Z₀ Z₁ Θ K K') (h₁ : N.HasBentNecks Z₁)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hH : H.core < B) (hB' : 1 / 10 < B) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ₁ : ∀ v, ψ v ∈ Icc (0 : ℝ) 1) (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1) {r : ℝ} {X : DataPath Y}
    (hX : ∀ v, (X.frame v = fun k q => -(K (3 + ψ v, 0)).frame k q) ∧
      X.form v = r • (K (3 + ψ v, 0)).field) {Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (hΦ : X.IsCopied Φ)
    {I : ℝ → PairIso Y Y}
    (hI : ∀ v, (I v).CarriesGradient (X.isLocalFrameOn 0) (X.datum 0).field
      (X.datum 0).perturbation (X.isLocalFrameOn v) (X.datum v).field (X.datum v).perturbation)
    (hI0 : ∀ z, (I 0).pair z = z)
    (hIs : ∀ z, IsSmoothField z → IsSmoothFamily fun v => (I v).pair z) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} (hQ : Q.direction = X.direction)
    {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ) (hf : ∀ v, Q.frame (γ v) = X.frame v)
    {β : ∀ v : unitInterval, (Q.datum (γ v)).Limit}
    (hβ : Q.IsMovingLimit (fun v : unitInterval => γ v) β)
    (hβs : ∀ v, (β v).term.toLinearMap.IsSymmetric)
    (hq : ∀ v : unitInterval, IsTame (Q.datum (γ v)).isLocalFrameOn (Q.datum (γ v)).field
      fun _ => (X.form v, 0))
    (hg : ∀ v : unitInterval, (I v).CarriesGradient (Q.isLocalFrameOn (γ 0)) (Q.datum (γ 0)).field
      (fun _ => (X.form 0, 0)) (Q.isLocalFrameOn (γ v)) (Q.datum (γ v)).field
        fun _ => (X.form v, 0))
    (hi : ∀ v : unitInterval, PairIso.IsIsometry (D := (Q.datum (γ 0)).perturb (hq 0))
      (D' := (Q.datum (γ v)).perturb (hq v)) (I v))
    (hc : ∀ x, Continuous fun v : unitInterval => Q.sliceChange (γ v) (γ 0) (PairIso.sectionIso
      (D := (Q.datum (γ 0)).perturb (hq 0)) (D' := (Q.datum (γ v)).perturb (hq v)) (hg v) (hi v) x))
    (hc' : ∀ x, Continuous fun v : unitInterval => (PairIso.sectionIso
      (D := (Q.datum (γ 0)).perturb (hq 0)) (D' := (Q.datum (γ v)).perturb (hq v)) (hg v)
        (hi v)).symm (Q.sliceChange (γ 0) (γ v) x))
    {R : FrameTurn Y} (hR : ∀ V r, R.pair V r = fun q => (I 1).value q (V r ((I 1).map q)))
    (hR' : ∀ (z : MonopoleFloer.Field Y) q, imQ ((oppositeField ((I 1).pair z)).1 q) =
        R.form (fun _ q => imQ ((oppositeField z).1 q)) 0 q ∧
      (oppositeField ((I 1).pair z)).2 q = R.spinor (fun _ => (oppositeField z).2) 0 q)
    {z₀ : MonopoleFloer.Field Y} {x₀ : (Q.datum (γ 0)).Limit} {H₁ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {a₀ : MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
    (ha₀ : N.IsOwnEnd X.direction r (K (3 + ψ 0, 0)) (β 0).term z₀ x₀ a₀) :
    ∃ (z : ℝ → MonopoleFloer.Field Y) (x : ∀ v : unitInterval, (Q.datum (γ v)).Limit)
      (e : ∀ v : unitInterval, MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ v)).pairs)))
      (U : ∀ v : unitInterval, unitInterval →
        Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃L[ℝ]
          Completion (SmoothSection (Q.datum (γ v)).pairs)),
      z 0 = reverseField (fun _ => z₀) 0 ∧ x 0 = x₀ ∧ e 0 = a₀ ∧
      N.IsCarriedEnd X.direction r R (fun v => K (3 + ψ v, 0)) (γ := fun v => γ v)
        (fun v => (β v).term) z x a₀ (e 1) ∧
      (∀ v, (e v).start = (β v).term - (x v).term) ∧
      CarriesEnds (fun v : unitInterval => Q.sliceChange (γ v) 0)
        (fun v => -(Q.datum (γ v)).green (β v).term) (fun v => v) U e ∧
      ∀ v : unitInterval, N.IsCopiedTurn (K (3 + ψ 0, 0)) (K (3 + ψ v, 0)) (I v)
        (U v 1 : Completion (SmoothSection (Q.datum (γ 0)).pairs) →L[ℝ]
          Completion (SmoothSection (Q.datum (γ v)).pairs)) := by
  have hx₀ : (Q.datum (γ 0)).IsLimitAt (X.form 0) (reverseField (fun _ => z₀) 0) x₀ := by
    rw [(hX 0).2]
    exact ha₀.isLimitAt
  obtain ⟨⟨hk, hf', hn⟩, h₀₁, κ, hκ, hkn, hkn'⟩ :=
    h.exists_copyDirections h₁ hB hH hB' hψ hψ₁ hψ0 hψ1
  refine (exists_limits_ends hγ hq hg hi hI0 hIs hc hc' hβ hβs
    (k := fun v => N.exchangeUnit (K (3 + ψ v, 0)).field)
    (f := fun v => N.exchangeUnit (F.inFrame (K (3 + ψ v, 0))).field)
    (n := fun v => N.exchangeUnit (N.inFrame (K (3 + ψ v, 0))).field) hk hf' hn hκ hkn h₀₁ hx₀
    fun T₀ hT₀ => ha₀.exists_terms_eq hQ (β 0).isInvertible_line (hk.contMDiff 0) (hn.contMDiff 0)
      hκ (hkn' 0 (.inl rfl)) hT₀).elim fun x hx => hx.elim fun T hT => hT.elim fun U hU =>
        hU.elim fun e he => ?_
  obtain ⟨⟨hx0, hxl, hxm, hxT⟩, he0, hCE, hstart, hterms, hM⟩ := he
  have hturn (v : unitInterval) : N.IsCopiedTurn (K (3 + ψ 0, 0)) (K (3 + ψ v, 0)) (I v)
      (U v 1 : Completion (SmoothSection (Q.datum (γ 0)).pairs) →L[ℝ]
        Completion (SmoothSection (Q.datum (γ v)).pairs)) := by
    obtain ⟨M₀, M₁, hM₀, hM₁, h8⟩ := hM v
    exact ⟨_, _, hq 0, hq v, hg v, hi v, M₀, M₁, hM₀, hM₁, h8⟩
  refine ⟨fun v => (I v).pair (reverseField (fun _ => z₀) 0), x, e, U, hI0 _, hx0, he0, ?_, hstart,
    hCE, hturn⟩
  subst he0
  refine AlignedField.isCarriedEnd_of_carriesEnd (K := fun v => K (3 + ψ v, 0))
    (γ := fun v : unitInterval => γ v) (β := fun v => (β v).term) rfl (fun v _ => hX v) hΦ hI hI0
    hIs hR hR' hQ ((hf 1).trans (hX 1).1) (β 1).isInvertible_line (fun v => ?_) hxm (hxT 1)
    (hCE.carriesEnd 1) (hstart 1) hterms (hturn 1) hk.contMDiff hn.contMDiff hκ hkn'
    (fun q => hκ.trans_le (hkn 1 q).2) (h₀₁ 1 (.inr rfl))
  rw [← (hX v).2]
  exact hxl v

/-- **The ends are carried** along the copies in the turn about the handle `j`, from the time `3` to
the time `4` of the way.  Isometries `I` of pairs belong to these copies, with the phase `ξ`.  For
each monopole `z₀` of the first field with the end `a₀`, they give monopoles `z v` of the copies,
whose limits are `x v`, and their ends `e v`.  The last one is the end of the last monopole, for any
turn of frames `R` which is that of `I 1`. -/
theorem AlignedField.IsTurnWay.exists_isCarriedEnd (h : N.IsTurnWay y x j ζ G₀ Z₀ Z₁ Θ K K')
    (h₁ : N.HasBentNecks Z₁)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hH : H.core < B) (hB' : 1 / 10 < B) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ q, m q ⬝ᵥ m q = 1) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} (hQ : Q.direction = m) {γ : ℝ → V}
    (hγ : ContDiff ℝ ∞ γ) {β : ∀ v : unitInterval, (Q.datum (γ v)).Limit}
    (hβ : Q.IsMovingLimit (fun v : unitInterval => γ v) β)
    (hβs : ∀ v, (β v).term.toLinearMap.IsSymmetric) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ₁ : ∀ v, ψ v ∈ Icc (0 : ℝ) 1) (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1)
    (hf : ∀ v, Q.frame (γ v) = fun k q => -(K (3 + ψ v, 0)).frame k q) {ξ : ℝ → Y → ℝ}
    (hξ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => ξ p.1 p.2) (hξ0 : ∀ q, ξ 0 q = 0)
    (r : ℝ) : ∃ I : ℝ → PairIso Y Y,
      IsPhasedFamily m (fun v => Q.frame (γ v)) (copyTurn (Θ 0) ψ) ξ I ∧
      (∃ q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y, (∀ z, (q z).2 = 0) ∧
        (∀ z, (q' z).2 = 0) ∧ (I 1).CarriesGradient (Q.isLocalFrameOn (γ 0)) (Q.datum (γ 0)).field q
          (Q.isLocalFrameOn (γ 1)) (Q.datum (γ 1)).field q') ∧
      ∀ {R : FrameTurn Y} (_ : ∀ V r, R.pair V r = fun q => (I 1).value q (V r ((I 1).map q)))
        (_ : ∀ (z : MonopoleFloer.Field Y) q, imQ ((oppositeField ((I 1).pair z)).1 q) =
            R.form (fun _ q => imQ ((oppositeField z).1 q)) 0 q ∧
          (oppositeField ((I 1).pair z)).2 q = R.spinor (fun _ => (oppositeField z).2) 0 q)
        {z₀ : MonopoleFloer.Field Y} {x₀ : (Q.datum (γ 0)).Limit} {H₁ : Type}
        [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
        {a₀ : MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
        (_ : N.IsOwnEnd m r (K (3, 0)) (β 0).term z₀ x₀ a₀),
      ∃ (z : ℝ → MonopoleFloer.Field Y) (x : ∀ v : unitInterval, (Q.datum (γ v)).Limit)
        (e : ∀ v : unitInterval, MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ v)).pairs)))
        (U : ∀ v : unitInterval, unitInterval →
          Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃L[ℝ]
            Completion (SmoothSection (Q.datum (γ v)).pairs)),
        z 0 = reverseField (fun _ => z₀) 0 ∧ x 0 = x₀ ∧ e 0 = a₀ ∧
        N.IsCarriedEnd m r R (fun v => K (3 + ψ v, 0)) (γ := fun v => γ v) (fun v => (β v).term) z x
          a₀ (e 1) ∧
        (∀ v, (e v).start = (β v).term - (x v).term) ∧
        CarriesEnds (fun v : unitInterval => Q.sliceChange (γ v) 0)
          (fun v => -(Q.datum (γ v)).green (β v).term) (fun v => v) U e ∧
        ∀ v : unitInterval, N.IsCopiedTurn (K (3, 0)) (K (3 + ψ v, 0)) (I v)
          (U v 1 : Completion (SmoothSection (Q.datum (γ 0)).pairs) →L[ℝ]
            Completion (SmoothSection (Q.datum (γ v)).pairs)) := by
  have hm0 (q : Y) : m q ≠ 0 := fun h0 => by simpa [h0] using hm1 q
  refine (h.isCopyWay.exists_isCopied h.isVariantFamily hm hm0 hψ hψ0 hψ₁ r).elim fun X hX => ?_
  obtain ⟨rfl, hX, hX'⟩ := hX
  have hf' (v : ℝ) : Q.frame (γ v) = X.frame v := (hf v).trans (hX v).1.symm
  obtain ⟨I, hg, hi, R', hmap, hder, hform, hspin, hI0, hIs, -, -, hR', -⟩ :=
    hX'.exists_sectionIso hm1 hξ hξ0
  have hI : IsPhasedFamily X.direction (fun v => Q.frame (γ v)) (copyTurn (Θ 0) ψ) ξ I := by
    refine ⟨hmap, R', hR', fun v q i => ?_, hform, hspin⟩
    simp only [hf']
    exact hder v q i
  refine (hX'.exists_sectionIso_over hg hi hmap hIs hQ (γ := fun v : unitInterval => γ v)
    (hγ.continuous.comp continuous_subtype_val) fun v => hf' v).elim fun hq hq' => ?_
  obtain ⟨hg', hi', hc, hc'⟩ := hq'
  refine ⟨I, hI, ⟨_, _, fun _ => rfl, fun _ => rfl, hg' 1⟩,
    @fun R hR hR' z₀ x₀ H₁ _ _ _ a₀ ha₀ => ?_⟩
  have h0 : K (3 + ψ 0, 0) = K (3, 0) := by rw [hψ0, add_zero]
  rw [← h0] at ha₀ ⊢
  exact h.exists_isCarriedEnd_of_isCopied h₁ hB hH hB' hψ hψ₁ hψ0 hψ1 hX hX' hg hI0 hIs hQ hγ hf' hβ
    hβs hq hg' hi' hc hc' hR hR' ha₀

end SeibergWitten.HeegaardPlug
