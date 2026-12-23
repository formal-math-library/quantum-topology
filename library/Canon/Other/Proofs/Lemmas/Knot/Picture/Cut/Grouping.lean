import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.OuterPicture

/-!
# The holes of an outer picture in groups

An outer picture is regrouped when some of its holes are gathered into discs apart from the first
one: each hole of the coarser picture is refined by those it gathers, and the first is kept. The
refined piece and the finer one differ by a reindexing that is the same for all links that agree
outside the first disc.

## Main definitions

* `OuterPicture.Grouping`: holes gathered, with the cuts of the coarser fillings;
* `OuterPicture.Grouping.Fits`: the grouping is that of a link.

## Main results

* `OuterPicture.Grouping.isRefinedPiece`;
* `OuterPicture.Grouping.exists_reindexing`;
* `OuterPicture.Grouping.Fits.of_agreesOn`.
-/

noncomputable section

open Set Function

namespace Canon

open BarNatan

namespace Link

variable {L L' : Link} {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ}
  {k' : ∀ i, Fin (d' i) → ℕ} {hole' : ∀ i j, Fin (k' i j) → PictureEnd}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {S : Finset (ArcCode.GluePlace k l fun i => Σ j, Fin (k' i j))}

/-- A set of places through which one component passes, and no other, has the same circle in a
link of which that component is one. -/
theorem loopCircle_eq_of_range_eq {i : Fin L.numComponents} {j : Fin L'.numComponents}
    (hj : range (L'.curve j) = range (L.curve i))
    (heq : L.loopCircle hole' hole rim S = range (L.curve i))
    (hmem : ∀ z ∈ S, ∃ j, (glueEnd hole' hole rim z).1 ∈ range (L.curve j)) :
    L'.loopCircle hole' hole rim S = range (L.curve i) := by
  have hon : ∀ z ∈ S, (glueEnd hole' hole rim z).1 ∈ range (L.curve i) := fun z hz => by
    obtain ⟨m, hm⟩ := hmem z hz
    exact heq.subset (mem_iUnion₂.2 ⟨m, ⟨z, hz, hm⟩, hm⟩)
  obtain ⟨m, ⟨z, hz, -⟩, -⟩ : ∃ m, (∃ z ∈ S, (glueEnd hole' hole rim z).1 ∈
      range (L.curve m)) ∧ L.curve i 0 ∈ range (L.curve m) := by
    simpa [Link.loopCircle] using heq.symm.subset ⟨0, rfl⟩
  refine subset_antisymm (iUnion₂_subset fun m hm => ?_) fun x hx =>
    mem_iUnion₂.2 ⟨j, ⟨z, hz, hj.symm ▸ hon z hz⟩, hj.symm ▸ hx⟩
  obtain ⟨z', hz', t, ht⟩ := hm
  obtain ⟨u, hu⟩ := hj.symm ▸ hon z' hz'
  rw [(L'.eq_imp m j t u (ht.trans hu.symm)).1, hj]

/-- A set of places through which one component over an open part passes, and no other, has the
same circle in both links. -/
theorem AgreesOn.loopCircle_eq {Ω : Set (ℝ × ℝ)} (h : L.AgreesOn L' Ω) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) {i : Fin L.numComponents} (hi : ∀ s, L.shadow i s ∈ U)
    (heq : L.loopCircle hole' hole rim S = range (L.curve i))
    (hmem : ∀ z ∈ S, ∃ j, (glueEnd hole' hole rim z).1 ∈ range (L.curve j)) :
    L'.loopCircle hole' hole rim S = range (L.curve i) :=
  loopCircle_eq_of_range_eq (h.exists_range_eq hU hUΩ hi).choose_spec heq hmem

end Link

namespace OuterPicture

variable {n : ℕ}

/-- The other holes of `P` gathered into those of `Q`, with the cuts of the fillings of `Q`. -/
structure Grouping (P Q : OuterPicture n) where
  /-- The number of holes gathered into each. -/
  part : Fin Q.numHoles → ℕ
  /-- The holes gathered into each. -/
  incl : ∀ i, Fin (part i) → Fin P.numHoles
  bijective : Bijective fun p : Σ i, Fin (part i) => incl p.1 p.2
  /-- The arc diagrams of the gathering holes. -/
  code : ∀ i, ArcCode (fun j => P.size (incl i j)) (Q.size i)
  /-- Their circles. -/
  circle : ∀ i, Fin (code i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  /-- The cuts of the coarser fillings. -/
  cut : ∀ i, Cut (code i) (fun j => P.tangle (incl i j)) (Q.tangle i)
  crossingPoint_cut : ∀ i j x, Q.point i ((cut i).crossing ⟨j, x⟩) = P.point (incl i j) x

namespace Grouping

variable {P Q : OuterPicture n} (G : Grouping P Q)

/-- The number of holes in each hole, the first included. -/
abbrev count : Fin (Q.numHoles + 1) → ℕ :=
  Fin.cons 1 G.part

/-- The holes of `P` in each hole of `Q`, the first kept. -/
abbrev index : ∀ i, Fin (G.count i) → Fin (P.numHoles + 1) :=
  Fin.cases (motive := fun i => Fin (G.count i) → Fin (P.numHoles + 1)) (fun _ => 0)
    fun i j => (G.incl i j).succ

/-- The numbers of ends of the gathered holes. -/
abbrev inSize (i : Fin (Q.numHoles + 1)) (j : Fin (G.count i)) : ℕ :=
  Fin.cons (α := fun _ => ℕ) n P.size (G.index i j)

/-- The arc diagrams, the first radial. -/
abbrev allCodes : ∀ i, ArcCode (G.inSize i) (Fin.cons (α := fun _ => ℕ) n Q.size i) :=
  Fin.cases (motive := fun i => ArcCode (G.inSize i) (Fin.cons (α := fun _ => ℕ) n Q.size i))
    (ArcCode.radial n) G.code

/-- Their circles. -/
abbrev allCircles : ∀ i, Fin (G.allCodes i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)) :=
  Fin.cases
    (motive := fun i => Fin (G.allCodes i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)))
    (fun a => (Fin.cast rfl a : Fin 0).elim0) G.circle

/-- The gathered holes, listed level by level, as the holes of `P`. -/
def flatten : Fin (∑ i, G.count i) ≃ Fin (P.numHoles + 1) :=
  Equiv.ofBijective
    (fun p => G.index (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) <| by
    refine (show Bijective fun q : Σ i, Fin (G.count i) => G.index q.1 q.2 from
      ⟨?_, ?_⟩).comp finSigmaFinEquiv.symm.bijective
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      revert j j' h
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i' <;>
        intro j j' h
      · rw [Subsingleton.elim (α := Fin 1) j j']
      · exact absurd h.symm (Fin.succ_ne_zero _)
      · exact absurd h (Fin.succ_ne_zero _)
      · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1
          (G.bijective.1 (a₁ := ⟨i, j⟩) (a₂ := ⟨i', j'⟩) (Fin.succ_injective _ h))
        rw [eq_of_heq h']
    · intro p
      refine Fin.cases ?_ (fun p => ?_) p
      · exact ⟨⟨0, (0 : Fin 1)⟩, rfl⟩
      · obtain ⟨⟨i, j⟩, hij⟩ := G.bijective.2 p
        exact ⟨⟨i.succ, j⟩, congrArg Fin.succ hij⟩

variable {L L' : Link} {c : ℝ × ℝ} {r ρ : ℝ}

/-- The gathered holes refine those of `Q` in the link. -/
structure Fits (L : Link) : Prop where
  refines : ∀ i, L.RefinesHole (Q.place i) (Q.ends i) (fun j => P.place (G.incl i j))
    (fun j => P.ends (G.incl i j)) (G.circle i) (G.code i).arc
  circle_cut : ∀ i z, Q.innerCircle i ((G.cut i).circle z) =
    L.filledCircle (fun j => P.crossingEnds (G.incl i j)) (fun j => P.ends (G.incl i j)) (Q.ends i)
      (G.circle i) (fun j => P.innerCircle (G.incl i j)) (Equiv.sumAssoc _ _ _ z)

variable {G}

/-- The pieces of the two levels form a refined piece, the first hole kept. -/
theorem isRefinedPiece (hG : G.Fits L) (hQ : Q.Fits L c r ρ) (hrim : P.rim = Q.rim) :
    L.IsRefinedPiece ⟨(0, 0), ρ, Q.holes c r⟩ Q.code Q.lists (fun o => o.elim0) Q.circle
      (fun i j => P.holes c r (G.index i j)) G.allCodes (fun i j => P.lists (G.index i j))
      G.allCircles := by
  refine ⟨hQ.isPiece, Fin.cases ?_ fun i => hG.refines i⟩
  refine .inr ⟨⟨rfl, fun _ => rfl, fun _ => rfl, fun _ x => ?_, fun j x => ?_⟩, rfl⟩
  · exact congrFun hrim x
  · rfl

/-- The composite differs from `P` by a reindexing, the same for all links that agree outside the
first disc. -/
theorem exists_reindexing (hG : G.Fits L) (hP : P.Fits L c r ρ) (hQ : Q.Fits L c r ρ)
    (hrim : P.rim = Q.rim) :
    ∃ h : ArcCode.Reindexing (k := Fin.cons n P.size) G.flatten (Q.code.comp G.allCodes) P.code,
      ∀ L' : Link, L.AgreesOn L' (openRoundDisc c r)ᶜ → ∀ a, P.circle (h.free a) =
        L'.refinedCircle (fun i j => P.lists (G.index i j)) Q.lists (fun o : Fin 0 => o.elim0)
          Q.circle G.allCircles
          ((Q.code.compFreeEquiv G.allCodes).trans (Equiv.sumAssoc _ _ _) a) := by
  have hr := isRefinedPiece hG hQ hrim
  obtain ⟨h, hfree⟩ := hP.isPiece.exists_reindexing (π := G.flatten)
    (A₁ := Q.code.comp G.allCodes)
    (hr.isPiece_comp ((Q.code.compFreeEquiv G.allCodes).trans (Equiv.sumAssoc _ _ _)))
  refine ⟨h, fun L' hag a => (hfree a).trans ?_⟩
  rw [Function.comp_apply]
  generalize (Q.code.compFreeEquiv G.allCodes).trans (Equiv.sumAssoc _ _ _) a = q
  rcases q with q | ⟨i, q⟩ | ⟨S, hS⟩
  · rfl
  · rfl
  · obtain ⟨z, hz, i, u, he⟩ := hr.exists_loop_component hS
    have hX := hr.loopCircle_eq hS hz ⟨u, (congrArg Prod.fst he).symm⟩
    refine hX.trans (hag.loopCircle_eq (PictureRegion.isOpen_interior _) (fun Q' hQ' hmem => ?_)
      (hr.loop_inside hS hz he) hX fun z' _ => ?_).symm
    · have key : ∀ q : Σ i, Fin (G.count i), q = ⟨0, (0 : Fin 1)⟩ →
          Q' ∈ (P.holes c r (G.index q.1 q.2)).carrier := by
        rintro _ rfl
        exact le_of_lt (α := ℝ) hmem
      exact hQ'.2 (mem_iUnion.2 ⟨finSigmaFinEquiv ⟨0, (0 : Fin 1)⟩,
        key _ (Equiv.symm_apply_apply _ _)⟩)
    · obtain ⟨i, hi, -⟩ := hr.exists_mem_range_step z'
      exact ⟨i, hi⟩

/-- A link that agrees outside the first disc has the same grouping. -/
theorem Fits.of_agreesOn (hG : G.Fits L) (hP : P.Fits L c r ρ) (hQ : Q.Fits L c r ρ)
    (hag : L.AgreesOn L' (openRoundDisc c r)ᶜ) : G.Fits L' := by
  have hoff : ∀ i, (Q.place i).carrier ⊆ (openRoundDisc c r)ᶜ := fun i _ hQ' hopen =>
    disjoint_left.1 (hQ.place_disjoint i) hQ' (le_of_lt (α := ℝ) hopen)
  refine ⟨fun i => (hG.refines i).imp_left fun ⟨c', r', hH, hp⟩ =>
    ⟨c', r', hH, hag.isPiece hp fun _ hmem _ => hoff i (hH ▸ hmem)⟩, fun i z => ?_⟩
  rw [hG.circle_cut i z]
  have hX := hG.circle_cut i z
  revert hX
  generalize Equiv.sumAssoc _ _ _ z = q
  intro hX
  rcases q with a | ⟨j, a⟩ | S
  · rfl
  · rfl
  rcases (hQ.isFilling i).refines with ⟨c', r', hH, hp⟩ | ⟨-, h0⟩
  swap
  · exact absurd ((G.cut i).circle z).isLt (by omega)
  obtain ⟨m, hm, hin⟩ := (Set.ext_iff.1 hp.range_circle _).1 ⟨_, rfl⟩
  refine hX.symm.trans (hm.trans (hag.loopCircle_eq
    (U := (show PictureRegion _ from ⟨c', r', fun x => .crossing (Q.point i x)⟩).interior)
    (PictureRegion.isOpen_interior _)
    (fun _ hmem => hoff i (hH ▸ le_of_lt (α := ℝ) hmem.1)) hin (hX.symm.trans hm) ?_).symm)
  rintro (⟨j, ⟨x, o⟩ | o⟩ | ⟨j, o⟩ | o) -
  · rcases (hP.isFilling (G.incl i j)).refines with ⟨_, _, -, hp'⟩ | ⟨hk, -⟩
    · exact (hp'.isHoleList x).mem_image o
    · show ∃ m, (P.crossingEnds (G.incl i j) x o).1 ∈ range (L.curve m)
      rw [hk.end_eq x o]
      exact (hP.isPiece.isHoleList (G.incl i j).succ).mem_image _
  · exact (hP.isPiece.isHoleList (G.incl i j).succ).mem_image o
  · exact (hP.isPiece.isHoleList (G.incl i j).succ).mem_image o
  · exact (hQ.isPiece.isHoleList i.succ).mem_image o

end Grouping

end OuterPicture

end Canon

end
