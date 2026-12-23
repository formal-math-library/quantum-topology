/-
Invariance of a state sum under moves of the second of two simple diagrams.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Sweep
import Canon.Lemmas.MarkedSurface.Moves.Chain
import Canon.Lemmas.MarkedSurface.Moves.ConeAssembly
import Canon.Lemmas.MarkedSurface.Moves.ConeLemma
import Canon.Lemmas.MarkedSurface.Moves.DiscLemma
import Canon.Lemmas.MarkedSurface.Moves.Fragmentation
import Canon.Lemmas.MarkedSurface.Moves.GeneralPosition
import Canon.Lemmas.MarkedSurface.Moves.Main

/-!
# Invariance of a state sum under moves of the second of two simple diagrams

Let `N` be a state sum on the curve diagrams of a Hausdorff space `S` with a finite set `M` of
marked points, and let `K`, `L` be simple diagrams in general position.  The value `N (K ∪ L)`
does not change when `L` is moved, `K` staying where it is, as long as the moved diagram is again
in general position with `K`.

An ambient isotopy of `L` is cut into one homeomorphism supported near the marked points and a
chain of crosscut moves, each of which changes the diagram inside one disc.  Near a marked point
the homeomorphism is replaced by a cone move, which straightens the moved diagram in a chart,
followed by crosscut moves; a cone move is undone by sweeps of arcs across lenses at the marked
point.  A crosscut move whose disc is in general position with `K` is two sweeps, and along a
chain the diagram `K` is first moved into general position with all the discs.

## Main results

* `MarkedSurface.IsStateSum.union_eq_of_isCrosscutMove`: the disc lemma.  One crosscut move of
  `L`, in a disc whose boundary circle is in general position with `K` and passes through no
  point of `K ∩ L`, does not change `N (K ∪ L)`.
* `MarkedSurface.IsStateSum.union_eq_of_chain`: the chain lemma.  Along a chain of crosscut moves
  of `L` the value at the end is the value at the start, if `K` is in general position with the
  two ends; the diagrams between need not be in general position with `K`.
* `MarkedSurface.IsStateSum.exists_isOpen_forall_chain_union_eq`: a homeomorphism supported
  near the marked points, followed by a suitable chain of crosscut moves, does not change
  `N (K ∪ L)`.
* `MarkedSurface.IsStateSum.union_eq_of_simple`: on a compact space, `N (K ∪ L) = N (K ∪ L')`
  for simple diagrams `L`, `L'` which are ambient isotopic and both in general position with `K`.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S} {N : Set S → StateModule M}

/-- **The disc lemma.**  A state sum does not change when the second of two simple diagrams in
general position is changed by a crosscut move, in a disc whose boundary circle is in general
position with the first diagram and passes through no common point of the two. -/
theorem IsStateSum.union_eq_of_isCrosscutMove (hM : M.Finite) (hN : IsStateSum M N)
    {K L L' B C : Set S} (hK : IsSimpleDiagram M K) (hL : IsSimpleDiagram M L)
    (hL' : IsSimpleDiagram M L') (hmove : IsCrosscutMove M B C L L')
    (hKL : InGeneralPosition M K L) (hKL' : InGeneralPosition M K L')
    (hKC : InGeneralPosition M K C) (hKLC : K ∩ L ∩ C = ∅) :
    N (K ∪ L) = N (K ∪ L') :=
  union_eq_of_isCrosscutMove_of (fun _ _ _ _ _ _ h ha hb => hN.sweep hM h ha hb) hK.1 hL.1 hL'.1
    hmove hKL hKL' hKC hKLC

/-- **The chain lemma.**  A state sum does not change along a chain of crosscut moves of the
second of two simple diagrams, if the first diagram is in general position with the two ends of
the chain. -/
theorem IsStateSum.union_eq_of_chain (hM : M.Finite) (hN : IsStateSum M N) {K : Set S}
    (hK : IsSimpleDiagram M K) {n : ℕ} {Λ : ℕ → Set S} (hΛ : IsSimpleDiagram M (Λ 0))
    (hchain : ∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1)))
    (h0 : InGeneralPosition M K (Λ 0)) (hn : InGeneralPosition M K (Λ n)) :
    N (K ∪ Λ 0) = N (K ∪ Λ n) :=
  union_eq_of_chain_of hM
    (fun hK _ _ hXs hXss hPs hP _ _ _ hF hFU hU hUM _ hQU hgen =>
      exists_chain_inGeneralPosition hK hXs hXss hPs hP hF hFU hU hUM hQU hgen)
    (fun hK hL hL' hmove hKL hKL' hKC hKLC =>
      hN.union_eq_of_isCrosscutMove hM hK hL hL' hmove hKL hKL' hKC hKLC)
    hK hΛ hchain h0 hn

/-- **Invariance near the marked points.**  For simple diagrams `K`, `L` in general position
there is an open set `W` around the marked points such that, for every homeomorphism `G` which
fixes the marked points, is supported in a compact subset of `W`, and maps `L` to a set in
general position with `K` near the marked points, a chain of crosscut moves leads from `G '' L`
to a diagram in general position with `K` on which, together with `K`, a state sum takes the
same value as on `K ∪ L`. -/
theorem IsStateSum.exists_isOpen_forall_chain_union_eq (hM : M.Finite) (hN : IsStateSum M N)
    {K L : Set S} (hK : IsSimpleDiagram M K) (hL : IsSimpleDiagram M L)
    (hKL : InGeneralPosition M K L) :
    ∃ W : Set S, IsOpen W ∧ M ⊆ W ∧ ∀ G : S ≃ₜ S, (∀ x ∈ M, G x = x) →
      (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) →
      (∃ O : Set S, IsOpen O ∧ M ⊆ O ∧ ∀ x ∈ G '' L, x ∈ O → IsGeneralAt M (G '' L) K x) →
      ∃ (n : ℕ) (Λ : ℕ → Set S), Λ 0 = G '' L ∧
        (∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1))) ∧
        InGeneralPosition M K (Λ n) ∧ N (K ∪ L) = N (K ∪ Λ n) :=
  exists_isOpen_forall_chain_union_eq_of hM
    (fun hK _ _ hXs hXss hPs hP _ _ _ hF hFU hU hUM _ hQU hgen =>
      exists_chain_inGeneralPosition hK hXs hXss hPs hP hF hFU hU hUM hQU hgen)
    (fun hK _ hL' hmove hKL hKL' => hN.union_eq_of_isConeMove hM hK hL' hmove hKL hKL')
    hK hL hKL

/-- **Invariance of a state sum under an ambient isotopy of the second of two simple diagrams
in general position.**  On a compact Hausdorff space with finitely many marked points, let `K`,
`L`, `L'` be simple diagrams with `L'` ambient isotopic to `L` and both in general position with
`K`.  Then a state sum takes the same value on `K ∪ L` and on `K ∪ L'`. -/
theorem IsStateSum.union_eq_of_simple [CompactSpace S] (hM : M.Finite) (hN : IsStateSum M N)
    {K L L' : Set S} (hK : IsSimpleDiagram M K) (hL : IsSimpleDiagram M L)
    (hLL' : AmbientIsotopic M L L') (hKL : InGeneralPosition M K L)
    (hKL' : InGeneralPosition M K L') : N (K ∪ L) = N (K ∪ L') :=
  union_eq_of_simple_of
    (fun hL h hc h0 hfix _ hW hMW => exists_chain_isCrosscutMove hM hL h hc h0 hfix hW hMW)
    (fun hK hL hKL => hN.exists_isOpen_forall_chain_union_eq hM hK hL hKL)
    (fun hK _ _ hΛ hchain h0 hn => hN.union_eq_of_chain hM hK hΛ hchain h0 hn)
    hK hL hLL' hKL hKL'

end MarkedSurface
