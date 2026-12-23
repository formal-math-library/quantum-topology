/-
Lemmas only: corners of exchanges of the upper circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SideCorners
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.LabelledPoints
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.DoubleExchange

/-!
# Corners of exchanges

Let lower families of circles be given with upper ones of two handlebodies.  Then torsion generators
of two upper families of different handlebodies can stand in a corner of signed triangles between
generators with one label, and in a corner of rectangles with a change of the lower or of the upper
circles.

## Main results

* `RefinedNotions.SignedNaturality.isUpperCorner_exchange`: triangles.
* `RefinedNotions.SignedNaturality.isRectangleSetting_first`,
  `RefinedNotions.SignedNaturality.isRectangleSetting_second`,
  `RefinedNotions.SignedNaturality.isRectangleSetting_exchange`: rectangles with a change of circles.
* `RefinedNotions.SignedNaturality.isRectangleSetting_double`: rectangles of two exchanges.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {T T' T'' T''' : Set (Fin N)}
  {i i' j j' l l' o : Fin N}

section Exchange

variable {S : ∀ a b : Fin N, Set (D.Generator a b)} (H : IsExchangeSetting D m f T T' T'' S)
include H

/-- **Triangles of an exchange** when the generators of the second pair have one label. -/
theorem isUpperCorner_exchange {κ : H1 D.Surface} (Δ : MultiAnalyticData D) (hi : i ∈ T)
    (hj : j ∈ T') (hl : l ∈ T'') (hS : S i l ⊆ labelGenerators D m κ i l) :
    IsUpperCorner D m (S i j) (S i l) where
  product := isProductSetting_hat_of (H.product Δ hi hj hl)
  joined hv hv' hy ψ ψ' hx := joinedPoints_of_hasLabel H.fst.one (H.snd.ne i hi l hl)
    (H.span i hi j hj l hl) hx hy (hS hv) (hS hv') ψ ψ'

/-- **Rectangles of an exchange** after a change of the first upper circles. -/
theorem isRectangleSetting_first (hi : i ∈ T) (hj : j ∈ T') (hj' : j' ∈ T') (hl : l ∈ T'')
    (hjj' : j ≠ j') : IsRectangleSetting D (S i j) (torsionGenerators D m j j')
      (torsionGenerators D m j' l) (S i j') (torsionGenerators D m j l) (S i l) where
  one := H.fst.one
  closed₁ := H.fst.closed i hi j hj
  closed₂ := isClassClosed_torsionGenerators m
  closed₃ := isClassClosed_torsionGenerators m
  closed := H.snd.closed i hi l hl
  mem {x y _ _ p} hx hy _ _ ψ _ := (H.fst.mem_upper i hi j hj j' hj' hjj' y hy x p ⟨ψ⟩).1 hx
  mem' {_ y z _ q} _ hy hz _ ψ _ := (H.turn.mem_lower j hj j' hj' l hl hjj' y hy z q ⟨ψ⟩).1 hz
  antichain _ hy hz hv := (H.guard i hi l hl).hasRectangleAntichain hv
    (differByLoops_of_span_upper H.fst.one m (H.fst.ne i hi j hj) hjj' (H.turn.ne j' hj' l hl)
      (H.snd.ne i hi l hl) (H.fst.ne i hi j' hj') (H.turn.ne j hj l hl)
      ((blockDomains_pair_le (.inl hj) (.inl hj')).trans le_sup_right)
      ((blockDomains_pair_le (.inl hj') (.inr hl)).trans le_sup_right) hy hz
      (inf_le_left.trans (H.fst.upper.isBlock j hj j' hj').le) (H.span i hi j' hj' l hl))

/-- **Rectangles of an exchange** before a change of the second upper circles. -/
theorem isRectangleSetting_second (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T'') (hl' : l' ∈ T'')
    (hll' : l ≠ l') : IsRectangleSetting D (S i j) (torsionGenerators D m j l)
      (torsionGenerators D m l l') (S i l) (torsionGenerators D m j l') (S i l') where
  one := H.fst.one
  closed₁ := H.fst.closed i hi j hj
  closed₂ := isClassClosed_torsionGenerators m
  closed₃ := isClassClosed_torsionGenerators m
  closed := H.snd.closed i hi l' hl'
  mem {_ _ z v p} _ _ hz hv _ ψ := (H.snd.mem_upper i hi l hl l' hl' hll' z hz p v ⟨ψ⟩).2 hv
  mem' {_ y z _ q} _ hy hz _ ψ _ := (H.turn.mem_upper j hj l hl l' hl' hll' z hz y q ⟨ψ⟩).1 hy
  antichain _ hy hz hv :=
    have hspan := H.snd.upper.isBlock l hl l' hl'
    (H.guard i hi l' hl').hasRectangleAntichain hv (differByLoops_of_span_upper H.fst.one m
      (H.fst.ne i hi j hj) (H.turn.ne j hj l hl) hll' (H.snd.ne i hi l' hl') (H.snd.ne i hi l hl)
      (H.turn.ne j hj l' hl') ((blockDomains_pair_le (.inl hj) (.inr hl)).trans le_sup_right)
      ((blockDomains_pair_le (.inr hl) (.inr hl')).trans le_sup_right) hy hz
      ((inf_le_inf_left _ (sup_le le_sup_right (sup_le le_sup_left
        (hspan.ge.trans le_sup_right)))).trans (H.span i hi j hj l hl))
      (inf_le_left.trans hspan.le))

/-- **Rectangles of an exchange** and a change of the lower circles. -/
theorem isRectangleSetting_exchange (hi : i ∈ T) (hi' : i' ∈ T) (hj : j ∈ T') (hl : l ∈ T'')
    (hii' : i ≠ i') : IsRectangleSetting D (torsionGenerators D m i i') (S i' j)
      (torsionGenerators D m j l) (S i j) (S i' l) (S i l) where
  one := H.fst.one
  closed₁ := isClassClosed_torsionGenerators m
  closed₂ := H.fst.closed i' hi' j hj
  closed₃ := isClassClosed_torsionGenerators m
  closed := H.snd.closed i hi l hl
  mem {x y _ _ p} hx hy _ _ ψ _ := (H.fst.mem_lower i hi i' hi' j hj hii' x hx y p ⟨ψ⟩).1 hy
  mem' {x _ _ v q} hx _ _ hv _ ψ := (H.snd.mem_lower i hi i' hi' l hl hii' x hx q v ⟨ψ⟩).2 hv
  antichain hx _ hz hv := (H.guard i hi l hl).hasRectangleAntichain hv
    (differByLoops_of_span_outer H.fst.one m hii' (H.fst.ne i' hi' j hj) (H.turn.ne j hj l hl)
      (H.snd.ne i hi l hl) (H.fst.ne i hi j hj) (H.snd.ne i' hi' l hl)
      ((blockDomains_pair_le hi hi').trans le_sup_left)
      ((blockDomains_pair_le (.inl hj) (.inr hl)).trans le_sup_right) hx hz
      (inf_le_left.trans (H.fst.lower.isBlock i' hi' i hi).le) (H.span i hi j hj l hl))

end Exchange

/-- **Rectangles of two exchanges.** -/
theorem isRectangleSetting_double {S : ∀ a b : Fin N, Set (D.Generator a b)}
    (H : IsDoubleExchange D m f T T' T'' T''' S) (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T'')
    (ho : o ∈ T''') : IsRectangleSetting D (S i j) (torsionGenerators D m j l)
      (torsionGenerators D m l o) (S i l) (torsionGenerators D m j o) (S i o) where
  one := H.fst.fst.one
  closed₁ := H.fst.fst.closed i hi j hj
  closed₂ := isClassClosed_torsionGenerators m
  closed₃ := isClassClosed_torsionGenerators m
  closed := H.snd.snd.closed i hi o ho
  mem {_ _ z v p} _ _ hz hv _ ψ := H.mem i hi l hl o ho (H.snd.turn.ne l hl o ho) z hz p v hv ⟨ψ⟩
  mem' {_ y z _ q} _ hy hz _ ψ _ := H.mem_turn hj hl ho y hy z hz q ⟨ψ⟩
  antichain _ hy hz hv := ((H.guard i hi o ho).mono le_rfl (empty_subset _)
    subset_rfl).hasRectangleAntichain hv (differByLoops_of_span_upper H.fst.fst.one m
      (H.fst.fst.ne i hi j hj) (H.fst.turn.ne j hj l hl) (H.snd.turn.ne l hl o ho)
      (H.snd.snd.ne i hi o ho) (H.fst.snd.ne i hi l hl) (H.both.turn.ne j hj o ho)
      (blockDomains_pair_le (.inl (.inl hj)) (.inl (.inr hl)))
      (blockDomains_pair_le (.inl (.inr hl)) (.inr ho)) hy hz (H.inf_sup_le hi hj hl ho)
      (H.snd.span i hi l hl o ho))

end RefinedNotions.SignedNaturality
