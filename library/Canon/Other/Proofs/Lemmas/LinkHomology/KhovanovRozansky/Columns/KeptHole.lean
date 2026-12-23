import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.RadialPiece
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.RefinedHole

/-!
# A hole that is one small disc

Diagrams cut round a small disc and, more coarsely, along holes one of which is that disc, all
other holes being cut alike, differ over that hole only. The replacement at the hole collapses
outside onto the markings filled along both levels, as the one round the disc does, the boundary
points of the hole kept by the further marks there. So a chain map over the hole gives one over
the disc that induces the same maps in homology.

## Main results

* `FilledMarking.exists_collapsesOutside_kept`;
* `DiscCut.exists_isChainMap_replacement_of_kept`.
-/

noncomputable section

open Function

namespace Canon.LinkHomology.KhovanovRozansky

open ArcCode BarNatan CutMarking

/-- A kept hole collapses outside, all of it inside and its boundary points kept by the further
marks. -/
lemma FilledMarking.exists_collapsesOutside_kept {d b : ℕ} {k' : Fin d → ℕ} {E : ArcCode k' b}
    {S S' : ∀ j, VirtualTangleDiagram (k' j)} {T T' : VirtualTangleDiagram b} {cE : Cut E S T}
    {cE' : Cut E S' T'} {hE : E.IsDirected (fun j => (S j).isInward) T.isInward}
    {hE' : E.IsDirected (fun j => (S' j).isInward) T'.isInward} (hd : d = 1)
    (hsize : ∀ j, k' j = b) (harc : ∀ j o, E.arc (.inl ⟨j, o⟩) = .inr (Fin.cast (hsize j) o))
    (hfree : E.numFreeCircles = 0) {ρ : ∀ j, Marking (S j)} {ρ' : ∀ j, Marking (S' j)}
    (hρ : ∀ j, ρ j = Marking.minimal (S j)) (hρ' : ∀ j, ρ' j = Marking.minimal (S' j))
    (F : FilledMarking cE hE ρ) (F' : FilledMarking cE' hE' ρ') {μ : Marking T} {μ' : Marking T'}
    (hμ : μ = Marking.minimal T) (hμ' : μ' = Marking.minimal T')
    (hin : ∀ j, (S' j).isInward = (S j).isInward) (hinT : T'.isInward = T.isInward)
    {M : ∀ j, MarkingMatching (ρ j) (ρ' j)} (hM : ∀ j, M j = ⊥) :
    ∃ (C : Marking.Collapse μ F.marking) (C' : Marking.Collapse μ' F'.marking) (P : _) (P' : _),
      MarkingMatching.CollapsesOutside C C' P P' ⊥ (F.lift F' hin hinT M) := by
  subst hd hμ hμ'
  obtain rfl : k' = fun _ => b := funext hsize
  obtain rfl : E = ArcCode.radial b := ArcCode.eq_radial (fun o => by
    have e := harc 0 o
    rw [Fin.cast_eq_self] at e
    rw [← e, E.arc_arc]) hfree
  obtain ⟨S₀, rfl⟩ : ∃ S₀, S = fun _ => S₀ :=
    ⟨S 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
  obtain ⟨S₀', rfl⟩ : ∃ S₀', S' = fun _ => S₀' :=
    ⟨S' 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
  obtain rfl : ρ = fun _ => Marking.minimal S₀ := funext hρ
  obtain rfl : ρ' = fun _ => Marking.minimal S₀' := funext hρ'
  obtain rfl : M = fun _ => ⊥ := funext hM
  obtain ⟨R⟩ := RadialCarried.nonempty_minimal cE hE
  obtain ⟨R'⟩ := RadialCarried.nonempty_minimal cE' hE'
  exact ⟨_, _, _, _, collapsesOutside_radial F R F' R' (hin 0) hinT⟩

namespace DiscCut

variable {N N₁ : ℕ} {k : Fin (1 + N) → ℕ} {k₁ : Fin (1 + N₁) → ℕ} {A : ArcCode k 0}
  {A₁ : ArcCode k₁ 0} {D D' : LinkDiagram} {C : DiscCut A D} {C' : DiscCut A D'}
  {C₁ : DiscCut A₁ D} {C₁' : DiscCut A₁ D'} {x : Fin (1 + N)}
  (h : C.SharesPiecesOff C' x) (h₁ : C₁.SharesPieces C₁')
  {q : Fin (1 + N) → ℕ} {ξ : ∀ i, Fin (q i) → Fin (1 + N₁)}
  {hbij : Bijective fun p : Fin (∑ i, q i) =>
    ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2}
  {E : ∀ i, ArcCode (fun j => k₁ (ξ i j)) (k i)}
  {cE : ∀ i, Cut (E i) (fun j => C₁.tangle (ξ i j)) (C.tangle i)}
  {cE' : ∀ i, Cut (E i) (fun j => C₁'.tangle (ξ i j)) (C'.tangle i)}
  {cC : Cut (A.comp E) (flatPieces fun i j => C₁.tangle (ξ i j))
    (VirtualTangleDiagram.ofLinkDiagram D)}
  {cC' : Cut (A.comp E) (flatPieces fun i j => C₁'.tangle (ξ i j))
    (VirtualTangleDiagram.ofLinkDiagram D')}
  {R : ArcCode.Reindexing (Equiv.ofBijective _ hbij) (A.comp E) A₁}
  (hR : Cut.IsReindexing (T := C₁.tangle) R cC C₁.cut)
  (hR' : Cut.IsReindexing (T := C₁'.tangle) R cC' C₁'.cut)
  (href : Cut.IsRefinement C.cut cE cC) (href' : Cut.IsRefinement C'.cut cE' cC')
  (hE : ∀ i, (E i).IsDirected (fun j => (C₁.tangle (ξ i j)).isInward) (C.tangle i).isInward)
  (hkeep : ∀ i, i ≠ x → ∀ j, ξ i j ≠ Fin.castAdd N₁ 0)
  (hcut : ∀ i, i ≠ x → HEq (cE i) (cE' i))
  (hone : q x = 1) (hdisc : ∀ j, ξ x j = Fin.castAdd N₁ 0) (hsize : ∀ j, k₁ (ξ x j) = k x)
  (harc : ∀ j o, (E x).arc (.inl ⟨j, o⟩) = .inr (Fin.cast (hsize j) o))
  (hfree : (E x).numFreeCircles = 0)
  (hplanar : ∀ z, (C₁.tangle z).IsPlanar) (hplanar' : ∀ z, (C₁'.tangle z).IsPlanar)
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

include hR hR' href href' hE hkeep hcut hone hdisc hsize harc hfree hplanar hplanar' hD hD' in
/-- **A hole that is one small disc**: a chain map over the hole gives one over the disc that
induces the same maps in homology. -/
theorem exists_isChainMap_replacement_of_kept {n : ℕ} {p : ZMod 2} {s : ℤ}
    {g : (holeReplacement h).marking.Chain →ₗ[ℚ] (holeReplacement h).marking'.Chain}
    (hg : (holeReplacement h).IsChainMap n p s g)
    (hp : resolutionParity D + p = resolutionParity D') {φ : GradedMap n D D'}
    (hφ : (holeReplacement h).Induces n s g φ) :
    ∃ f, (replacement h₁).IsChainMap n p s f ∧ (replacement h₁).Induces n s f φ := by
  classical
  have hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
      (VirtualTangleDiagram.ofLinkDiagram D).isInward := funext fun o => o.elim0
  have hE' : ∀ i, (E i).IsDirected (fun j => (C₁'.tangle (ξ i j)).isInward)
      (C'.tangle i).isInward := fun i => by
    rw [h.isInward_tangle_eq i]
    simp only [h₁.isInward_tangle_eq]
    exact hE i
  let ρ : ∀ i j, Marking (C₁.tangle (ξ i j)) := fun i j => C₁.pieceMarkings (ξ i j)
  let ρ' : ∀ i j, Marking (C₁'.tangle (ξ i j)) := fun i j => C₁'.pieceMarkings (ξ i j)
  let Mi : ∀ i j, MarkingMatching (ρ i j) (ρ' i j) := fun i j => pieceMatchings h₁ (ξ i j)
  obtain ⟨G⟩ := nonempty_filledMarking cC (isDirected_comp_of_reindexing R C₁.isDirected)
    (Nested.flatMarkings ρ) fun p f => circleMarks_pieceMarkings (C := C₁) _ f
  obtain ⟨G'⟩ := nonempty_filledMarking cC' (isDirected_comp_of_reindexing R C₁'.isDirected)
    (Nested.flatMarkings ρ') fun p f => circleMarks_pieceMarkings (C := C₁') _ f
  let reidx := FilledMarking.reindexOutsideCollapse G G' C₁.filling C₁'.filling
    hR hplanar hD h₁.isInward_tangle_eq hl (pieceMatchings h₁) hR' hplanar' hD'
  have hsurj : Surjective reidx.left.arc := by
    have e := (FilledMarking.reindexArc (ν := C₁.pieceMarkings) G C₁.filling R).surjective
    exact e
  let Fi : ∀ i, FilledMarking (cE i) (hE i) (ρ i) := fun i =>
    (nonempty_filledMarking (cE i) (hE i) (ρ i)
      fun j f => circleMarks_pieceMarkings (C := C₁) _ f).some
  have hlevel : ∀ i, ∃ (Fi' : FilledMarking (cE' i) (hE' i) (ρ' i))
      (K : Marking.Collapse (C.pieceMarkings i) (Fi i).marking)
      (K' : Marking.Collapse (C'.pieceMarkings i) Fi'.marking) (P : _) (P' : _),
      MarkingMatching.CollapsesOutside K K' P P' (holeMatchings h i)
        ((Fi i).lift Fi' (fun j => h₁.isInward_tangle_eq (ξ i j)) (h.isInward_tangle_eq i)
          (Mi i)) := by
    intro i
    by_cases hi : i = x
    · obtain ⟨Fi'⟩ := nonempty_filledMarking (cE' i) (hE' i) (ρ' i)
        fun j f => circleMarks_pieceMarkings (C := C₁') _ f
      subst hi
      rw [holeMatchings_self]
      exact ⟨Fi', FilledMarking.exists_collapsesOutside_kept hone hsize harc hfree
        (fun j => pieceMarkings_eq C₁ _) (fun j => pieceMarkings_eq C₁' _) (Fi i) Fi'
        (pieceMarkings_eq C i) (pieceMarkings_eq C' i) _ _
        fun j => pieceMatchings_eq_bot h₁ (hdisc j)⟩
    · have hS : (fun j => C₁'.tangle (ξ i j)) = fun j => C₁.tangle (ξ i j) :=
        funext fun j => h₁.sharesPiecesOff.1 _ (hkeep i hi j)
      have hρ : HEq (ρ' i) (ρ i) := Function.hfunext rfl fun j j' e => by
        obtain rfl := eq_of_heq e
        refine (heq_of_eq (pieceMarkings_eq C₁' _)).trans (HEq.trans ?_
          (heq_of_eq (pieceMarkings_eq C₁ _).symm))
        rw [show C₁'.tangle (ξ i j) = C₁.tangle (ξ i j) from congrFun hS j]
      have hμ : HEq (C'.pieceMarkings i) (C.pieceMarkings i) := by
        refine (heq_of_eq (pieceMarkings_eq C' i)).trans (HEq.trans ?_
          (heq_of_eq (pieceMarkings_eq C i).symm))
        rw [h.1 i hi]
      obtain ⟨K⟩ := exists_collapse_pieceMarkings i (Fi i).circleMarks_pos
      obtain ⟨Fi', K', hK⟩ := FilledMarking.exists_collapsesOutside_of_heq (hE' := hE' i) hS
        (h.1 i hi) (hcut i hi).symm hρ (fun j => pieceMatchings_heq h₁ (hkeep i hi j)) (Fi i) hμ K
        (holeMatchings_heq h hi) (fun j => h₁.isInward_tangle_eq (ξ i j))
        (h.isInward_tangle_eq i)
      exact ⟨Fi', K, K', _, _, hK.1⟩
  choose Fi' K K' P P' hM using hlevel
  obtain ⟨F⟩ := nonempty_filledMarking C.cut C.isDirected (fun i => (Fi i).marking)
    fun i => (Fi i).circleMarks_pos
  obtain ⟨F'⟩ := nonempty_filledMarking C'.cut C'.isDirected (fun i => (Fi' i).marking)
    fun i => (Fi' i).circleMarks_pos
  let nested := Nested.outsideCollapse Fi Fi' F F' G G'
    (fun i j => h₁.isInward_tangle_eq (ξ i j)) h.isInward_tangle_eq Mi href href'
    (fun i j => hplanar _) (fun i j => hplanar' _) hD hD'
  let down := FilledMarking.outsideCollapse C.filling F K C'.filling F' K' h.isInward_tangle_eq hl
    hM
  obtain ⟨g₁, hg₁, -, hind₁, -⟩ := down.exists_up hg hp
  obtain ⟨f, hf, -, hind, -⟩ :=
    ((reidx.inverse hsurj).trans nested).exists_down (g := g₁) hg₁ hp
  exact ⟨f, hf, hind φ ((hind₁ φ).2 hφ)⟩

end DiscCut

end Canon.LinkHomology.KhovanovRozansky

end
