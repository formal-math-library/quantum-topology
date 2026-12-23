/-
Official signs of two copies, compared with signs which agree with complex ones.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSigns
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyRatios

/-!
# Official signs of two copies

Operators on a strip stand beside the linearised monopole equations of one of two data, which are
read backwards.  The equations have official signs, and on both copies there are signs which agree
with complex ones.  Numbers of pairs of ends compare them.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.AreOfficialRatios`: numbers which compare the signs of
  two copies with official signs.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_areOfficialRatios`: **they exist.**
-/

open ContinuousLinearMap UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot

variable {H S S' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] [CompleteSpace S'] {σ : ℝ} {hσ : σ * σ = 1} {𝓛 𝓜 𝓜' Γ Γ' : Type*}
  {R : PathOperator H} {g : PathOperator S} {g' : PathOperator S'} {b : 𝓛 → H →L[ℝ] H}
  {β : 𝓜 → S →L[ℝ] S} {β' : 𝓜' → S' →L[ℝ] S'}
  {υ : Option 𝓛 → Option 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} {t : 𝓜} {t' : 𝓜'}

/-- Signs of pairs which compare all signs with the properties `P` and `P'` with complex ones. -/
private theorem AreLinearSigns.exists_isCopiesRatio_of_forall {J C f}
    (hf : AreLinearSigns hσ (copiesGreen R (adjoint g) R (adjoint g')) J C 0 f)
    (hJ : IsComplexFor (copiesGreen R (adjoint g) R (adjoint g')) J C)
    (hυ : IsGreenLine hσ R (fun l : Option 𝓛 => l.elim 0 b) υ) (ht : β t = 0) (ht' : β' t' = 0)
    {e : ℤ} (he : e * e = 1) {P : Γ → Prop} {P' : Γ' → Prop} {Q Q' : Prop}
    {o : Γ → 𝓜 → 𝓜 → BorderFunction (SquarePaths S) (SquarePaths S)}
    {o' : Γ' → 𝓜' → 𝓜' → BorderFunction (SquarePaths S') (SquarePaths S')}
    (hP : Q ∧ ∃ ρ, P ρ) (hP' : Q' ∧ ∃ ρ, P' ρ) (ho : ∀ ρ, P ρ → IsGreenLine hσ g β (o ρ))
    (ho' : ∀ ρ, P' ρ → IsGreenLine hσ g' β' (o' ρ))
    (hu : ∀ ρ ς, P ρ → P ς → ∀ s, IsMultiple 1 (greenHull σ g (β t) (β s)) (o ρ t s) (o ς t s))
    (hu' : ∀ ρ ς, P' ρ → P' ς → ∀ s,
      IsMultiple 1 (greenHull σ g' (β' t') (β' s)) (o' ρ t' s) (o' ς t' s)) :
    ∃ τ₀ τ₀' τ E,
      (Q ∧ ∃ ρ, P ρ ∧ AreAdjointSums hσ R g (fun l : 𝓛 × 𝓜 => b l.1) (fun l => β l.2)
        (fun l m => υ (some l.1) (some m.1)) (fun l m => o ρ l.2 m.2) τ₀) ∧
      (Q' ∧ ∃ ρ, P' ρ ∧ AreAdjointSums hσ R g' (fun l : 𝓛 × 𝓜' => b l.1) (fun l => β' l.2)
        (fun l m => υ (some l.1) (some m.1)) (fun l m => o' ρ l.2 m.2) τ₀') ∧
      ArePairSigns hσ (greenSum R (adjoint g)) (greenSum R (adjoint g')) J C
        (fun l : 𝓛 × 𝓜 => termSum (b l.1) (adjoint (β l.2)))
        (fun l : 𝓛 × 𝓜' => termSum (b l.1) (adjoint (β' l.2))) τ₀ τ₀' τ E ∧
      ∀ p p', ArePartnerPaths (greenSum R (adjoint g)) (greenSum R (adjoint g')) J C
        p.1.2 p'.1.2 → ∀ ρ ρ', P ρ → P' ρ' →
          IsCopiesRatio σ R g R g' (b p.1.1.1) (β p.1.1.2) (b p'.1.1.1) (β' p'.1.1.2)
            (υ none p.1.1.1) (o ρ t p.1.1.2) (υ none p'.1.1.1) (o' ρ' t' p'.1.1.2)
              (f (besidePath J C p.1.2 p'.1.2)) (e * E p p') := by
  obtain ⟨hQ, ρ, hρ⟩ := hP
  obtain ⟨hQ', ρ', hρ'⟩ := hP'
  obtain ⟨τ₀, τ₀', τ, E, h1, h2, h3, h4⟩ :=
    hf.exists_isCopiesRatio hJ hυ (ho ρ hρ) hυ (ho' ρ' hρ') ht ht' he
  exact ⟨τ₀, τ₀', τ, E, ⟨hQ, ρ, hρ, h1⟩, ⟨hQ', ρ', hρ', h2⟩, h3, fun p p' hp ς ς' hς hς' =>
    h4 p p' hp _ _ (ht ▸ hu ρ ς hρ hς _) (ht' ▸ hu' ρ' ς' hρ' hς' _)⟩

end InstantonKnot

namespace MonopoleKnot.SliceDatum

open InstantonKnot hiding LimitPath

/-- The values of two strips, each beside the official values of one of the data `D` and `D'`. -/
abbrev StripCopies (D D' : SliceDatum) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Type _ :=
  Copies H (Completion (SmoothSection D.pairs)) H (Completion (SmoothSection D'.pairs))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Operators on a strip beside the adjoints of the official ones, read backwards. -/
abbrev besideGreen (D : SliceDatum) (R : PathOperator H) (β : D.ZeroTerm) :
    PathOperator (WithLp 2 (H × Completion (SmoothSection D.pairs))) :=
  greenSum R (adjoint (oppositeOperator (D.green β)))

/-- Their limits: a limit on the strip and an official one. -/
abbrev besideTerm (D : SliceDatum) (β : D.ZeroTerm) {𝓛 : Type*} (b : 𝓛 → H →L[ℝ] H)
    (l : 𝓛 × D.Limit) : WithLp 2 (H × Completion (SmoothSection D.pairs)) →L[ℝ]
      WithLp 2 (H × Completion (SmoothSection D.pairs)) :=
  termSum (b l.1) (adjoint (β - l.2.term))

variable [CompleteSpace H] {D D' : SliceDatum} {𝓛 : Type*} {O : OfficialLines} {R : PathOperator H}
  {b : 𝓛 → H →L[ℝ] H}
  {υ : Option 𝓛 → Option 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} {t : D.Limit}
  {t' : D'.Limit} {e : ℤ} {J C : StripCopies D D' H →L[ℝ] StripCopies D D' H}
  {f : (unitInterval → StripCopies D D' H →L[ℝ] StripCopies D D' H) →
    BorderFunction (SquarePaths (StripCopies D D' H)) (SquarePaths (StripCopies D D' H))}

variable (O R b υ t t' e J C f) in
/-- **The signs `f` of operators on both copies** are `e` times the numbers `E` of pairs of paths,
seen from the official signs and from the signs `υ` on the strips.  The references `t` and `t'` have
the limit zero. -/
def AreOfficialRatios (E : InstantonKnot.LimitPath (D.besideTerm t.term b) →
    InstantonKnot.LimitPath (D'.besideTerm t'.term b) → ℤ) : Prop :=
  ∀ p p', ArePartnerPaths (D.besideGreen R t.term) (D'.besideGreen R t'.term) J C p.1.2 p'.1.2 →
    ∀ σ σ', IsPathLine t.term (O.line D) σ → IsPathLine t'.term (O.line D') σ' →
      IsCopiesRatio 1 R (oppositeOperator (D.green t.term)) R (oppositeOperator (D'.green t'.term))
        (b p.1.1.1) (t.term - p.1.1.2.term) (b p'.1.1.1) (t'.term - p'.1.1.2.term) (υ none p.1.1.1)
          (oppositeSigns σ t p.1.1.2) (υ none p'.1.1.1) (oppositeSigns σ' t' p'.1.1.2)
            (f (besidePath J C p.1.2 p'.1.2)) (e * E p p')

/-- **There are signs of pairs** which compare official signs with signs that agree with complex
ones. -/
theorem exists_areOfficialRatios
    (hυ : IsGreenLine (one_mul (1 : ℝ)) R (fun l : Option 𝓛 => l.elim 0 b) υ)
    (hJ : IsComplexFor (greenSum (D.besideGreen R t.term) (D'.besideGreen R t'.term)) J C)
    (hf : AreLinearSigns (one_mul (1 : ℝ))
      (greenSum (D.besideGreen R t.term) (D'.besideGreen R t'.term)) J C 0 f) (he : e * e = 1) :
    ∃ (τ₀ : _) (τ₀' : _) (τ : _) (E : _),
      D.AreEndSigns t.term (O.line D) R b (fun l l' => υ (some l) (some l')) τ₀ ∧
      D'.AreEndSigns t'.term (O.line D') R b (fun l l' => υ (some l) (some l')) τ₀' ∧
      ArePairSigns (one_mul (1 : ℝ)) (D.besideGreen R t.term) (D'.besideGreen R t'.term) J C
        (D.besideTerm t.term b) (D'.besideTerm t'.term b) τ₀ τ₀' τ E ∧
      AreOfficialRatios O R b υ t t' e J C f E :=
  AreLinearSigns.exists_isCopiesRatio_of_forall (g := oppositeOperator (D.green t.term))
    (g' := oppositeOperator (D'.green t'.term)) (β := fun s : D.Limit => t.term - s.term)
    (β' := fun s : D'.Limit => t'.term - s.term) (t := t) (t' := t') (o := oppositeSigns)
    (o' := oppositeSigns) hf hJ hυ (sub_self _) (sub_self _) he
    ⟨t.isInvertible_line, (O.isLimitLine D).exists_isPathLine t.isInvertible_line⟩
    ⟨t'.isInvertible_line, (O.isLimitLine D').exists_isPathLine t'.isInvertible_line⟩
    (fun _ h => h.opposite) (fun _ h => h.opposite)
    (fun _ _ h h' _ _ _ _ hS hi =>
      (h'.oppositeSigns_eq t.isInvertible_line h hS hi).trans (one_mul _).symm)
    (fun _ _ h h' _ _ _ _ hS hi =>
      (h'.oppositeSigns_eq t'.isInvertible_line h hS hi).trans (one_mul _).symm)

end MonopoleKnot.SliceDatum

end FurtherProofs
