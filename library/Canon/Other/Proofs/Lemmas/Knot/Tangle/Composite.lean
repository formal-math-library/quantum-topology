import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RegionGluing

/-!
# Existence and uniqueness of composites of planar arc diagrams

Placing planar arc diagrams into the holes of another gives one planar arc diagram up to isotopy,
and one oriented one if all are oriented.
-/

namespace Canon.RegionTree

open Function

variable {H H' : Type} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']

/-- A tree is carried along by a bijection that intertwines pairings and rotations. -/
theorem IsTree.transport {α σ : H → H} {α' σ' : H' → H'} (φ : H ≃ H')
    (hα : ∀ x, φ (α x) = α' (φ x)) (hσ : ∀ x, φ (σ x) = σ' (φ x)) {c R : ℕ}
    {region : H → Fin R} {z : Fin c → Bool → Fin R} (h : IsTree α σ c region z) :
    IsTree α' σ' c (fun y => region (φ.symm y)) z := by
  obtain ⟨hface, hcount, hconn⟩ := h
  refine ⟨fun y => ?_, ?_, fun F hF hz => hconn F (fun x => ?_) hz⟩
  · obtain ⟨x, rfl⟩ := φ.surjective y
    simp [← hα, ← hσ, hface]
  · rwa [numFaces, numPieces, ← numClassesUnder_congr φ hα hσ,
      ← numClassesUnder_congr (f := fun x => σ (α x)) (g := id) (f' := fun y => σ' (α' y))
        (g' := id) φ (fun x => (hσ _).trans (congrArg σ' (hα x))) fun _ => rfl]
  · simpa [← hσ] using hF (φ x)

/-- Only the unordered pair of sides of each closed arc enters the conditions of a tree. -/
theorem IsTree.congr_sides {α σ : H → H} {c R : ℕ} {region : H → Fin R}
    {z z' : Fin c → Bool → Fin R} (hz : ∀ i, s(z i false, z i true) = s(z' i false, z' i true))
    (h : IsTree α σ c region z) : IsTree α σ c region z' :=
  ⟨h.1, h.2.1, fun F hF hF' => h.2.2 F hF fun i => by
    rcases Sym2.eq_iff.1 (hz i) with ⟨p, q⟩ | ⟨p, q⟩
    · rw [p, q]; exact hF' i
    · rw [p, q]; exact (hF' i).symm⟩

end Canon.RegionTree

namespace Canon.ArcCode

open Function Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i))

/-- The rotation round the holes of the parts. -/
abbrev innerTurn (k' : ∀ i, Fin (d' i) → ℕ) (i : Fin d) (a : Σ j, Fin (k' i j)) :
    Σ j, Fin (k' i j) :=
  ⟨a.1, finRotate _ a.2⟩

theorem innerTurn_injective (i : Fin d) : Injective (innerTurn k' i) :=
  (Equiv.sigmaCongrRight fun j => finRotate (k' i j)).injective

theorem pieceTurn_innerTurn (i : Fin d) :
    pieceTurn (k := k) (innerTurn k') i = turn (k' i) (k i) := by
  funext x
  rcases x with ⟨j, r⟩ | o <;> rfl

theorem compPointEquiv_symm_turn (x : Point (compHoles k') l) :
    (compPointEquiv k' l).symm (turn _ l x) =
      gluedTurn (innerTurn k') ((compPointEquiv k' l).symm x) := by
  rcases x with ⟨p, r⟩ | o <;> rfl

theorem comp_piece (i : Fin d) (g : (Σ j, Fin (k' i j)) ⊕ Fin (k i) → ZMod 2)
    (hg : ∀ x, g ((E i).arc x) = g x)
    (hin : ∀ u, ∑ a : Σ j, Fin (k' i j) with a.1 = u, g (inl a) = 0)
    (hrim : ∑ j, g (inr j) = 0) :
    ∃ F : (Σ j, Fin (k' i j)) ⊕ Fin (k i) → ZMod 2,
      (∀ a, F (inl (innerTurn k' i a)) = F (inl a) + g (inl a)) ∧
      (∀ j, F (inr ((finRotate (k i)).symm j)) = F (inr j) + g (inr j)) ∧
      ∀ x, F ((E i).arc x) = F x + g x := by
  obtain ⟨F, hF, hF'⟩ := (E i).exists_faceFunction hg (fun j => by
    have h := hin j
    rw [Finset.sum_filter, Fintype.sum_sigma,
      Finset.sum_eq_single j (fun j' _ hj => Finset.sum_eq_zero fun a _ => if_neg hj)
        (by simp)] at h
    simpa using h) hrim
  exact ⟨F, fun a => hF (inl a), fun j => hF (inr j), hF'⟩

/-- The kinds of closed arcs of a composite. -/
noncomputable def compClosedArcEquiv :
    Fin D.numFreeCircles ⊕ (Σ i, Fin (E i).numFreeCircles) ⊕
        {S // S ∈ D.loops fun i => (E i).arc} ≃ Fin (D.comp E).numFreeCircles :=
  ((Equiv.refl _).sumCongr ((finSigmaFinEquiv.sumCongr (Finset.equivFin _)).trans
    finSumFinEquiv)).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc _ _ _).symm))

/-- A loop passes through a point of a hole. -/
theorem exists_mem_gluedLoop {S : Finset (GluePlace k l fun i => Σ j, Fin (k' i j))}
    (hS : S ∈ D.loops fun i => (E i).arc) : ∃ i j, inr (inl ⟨i, j⟩) ∈ S := by
  have he : ∀ i x, (E i).arc ((E i).arc x) = x := fun i => (E i).arc_arc
  obtain ⟨x, hx⟩ := D.loops_nonempty he hS
  have hfree : ∀ a, remainingIncl k a ∉ S := ((@Finset.mem_filter _ _ (_) _ _).1 hS).2
  rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o
  · exact absurd hx (hfree (inl ⟨i, a⟩))
  · exact ⟨i, j, (D.mem_loop_iff he hS hx).2 (.rel _ _ (.inr rfl))⟩
  · exact ⟨i, j, hx⟩
  · exact absurd hx (hfree (inr o))

/-- A chosen point on each loop, on a hole. -/
noncomputable def gluedLoopPoint (S : {S // S ∈ D.loops fun i => (E i).arc}) :
    GluePlace k l fun i => Σ j, Fin (k' i j) :=
  inr (inl ⟨(D.exists_mem_gluedLoop E S.2).choose,
    (D.exists_mem_gluedLoop E S.2).choose_spec.choose⟩)

theorem gluedLoopPoint_mem (S : {S // S ∈ D.loops fun i => (E i).arc}) :
    D.gluedLoopPoint E S ∈ S.1 :=
  (D.exists_mem_gluedLoop E S.2).choose_spec.choose_spec

variable {D E} (u : D.Regions) (v : ∀ i, (E i).Regions)

theorem comp_tree (i : Fin d) :
    RegionTree.IsTree (E i).arc (pieceTurn (k := k) (innerTurn k') i) (E i).numFreeCircles
      (v i).region (v i).circleRegion := by
  rw [pieceTurn_innerTurn]
  exact (v i).isTree

/-- The unordered sides that a composite gives to its closed arcs. -/
noncomputable def compSides {R : ℕ} (π : Fin u.numRegions → Fin R)
    (π' : ∀ i, Fin (v i).numRegions → Fin R)
    (x : Fin D.numFreeCircles ⊕ (Σ i, Fin (E i).numFreeCircles) ⊕
      {S // S ∈ D.loops fun i => (E i).arc}) : Sym2 (Fin R) :=
  let z := gluedCircle (τ := innerTurn k') u.region u.circleRegion (fun i => (v i).region)
    (fun i => (v i).circleRegion) π π' D (D.gluedLoopPoint E) x
  s(z false, z true)

theorem compatible_iff {R : ℕ} (π : Fin u.numRegions → Fin R)
    (π' : ∀ i, Fin (v i).numRegions → Fin R) :
    Compatible (A := fun i => Σ j, Fin (k' i j)) u.region (fun i h => u.emptyRegion ⟨some i, h⟩)
        (fun i => (v i).region) (fun i h => (v i).emptyRegion ⟨none, h⟩) π π' ↔
      (∀ i j, π' i ((v i).region (inr ((finRotate (k i)).symm j))) = π (u.region (inl ⟨i, j⟩))) ∧
        ∀ i (h : k i = 0), π' i ((v i).emptyRegion ⟨none, h⟩) = π (u.emptyRegion ⟨some i, h⟩) :=
  Iff.rfl

/-- The sides at any glued point of a loop are those of the loop. -/
theorem compSides_loop {R : ℕ} {π : Fin u.numRegions → Fin R}
    {π' : ∀ i, Fin (v i).numRegions → Fin R}
    (hπ : Compatible (A := fun i => Σ j, Fin (k' i j)) u.region
      (fun i h => u.emptyRegion ⟨some i, h⟩) (fun i => (v i).region)
      (fun i h => (v i).emptyRegion ⟨none, h⟩) π π')
    (S : {S // S ∈ D.loops fun i => (E i).arc}) {i : Fin d} {j : Fin (k i)}
    (h : inr (inl ⟨i, j⟩) ∈ S.1) :
    compSides u v π π' (inr (inr S)) =
      s(π (u.region (inl ⟨i, j⟩)), π (u.region (inl ⟨i, finRotate (k i) j⟩))) :=
  sidesOf_of_glueSetoid (τ := innerTurn k') D (fun i => (E i).arc_arc) u.isTree.1
    (fun i => (comp_tree v i).1) hπ
    ((D.mem_loop_iff (fun i => (E i).arc_arc) S.2 (D.gluedLoopPoint_mem E S)).1 h)

/-- The trees of the parts glue to a tree of the composite with any sides that fit. -/
theorem exists_isGluing :
    ∃ (R : ℕ) (π : Fin u.numRegions → Fin R) (π' : ∀ i, Fin (v i).numRegions → Fin R),
      Compatible (A := fun i => Σ j, Fin (k' i j)) u.region
        (fun i h => u.emptyRegion ⟨some i, h⟩) (fun i => (v i).region)
        (fun i h => (v i).emptyRegion ⟨none, h⟩) π π' ∧
      ∀ z : Fin (D.comp E).numFreeCircles → Bool → Fin R,
        (∀ x, s(z (D.compClosedArcEquiv E x) false, z (D.compClosedArcEquiv E x) true) =
          compSides u v π π' x) →
        ∃ t : (D.comp E).Regions, ∃ (h : t.numRegions = R),
          IsGluing t u v (fun a => Fin.cast h.symm (π a)) (fun i a => Fin.cast h.symm (π' i a)) ∧
            ∀ i b, t.circleRegion i b = Fin.cast h.symm (z i b) := by
  have ht := D.isTree_joined (r₀ := u.region) (q₀ := fun i h => u.emptyRegion ⟨some i, h⟩)
    (r₁ := fun i => (v i).region) (q₁ := fun i h => (v i).emptyRegion ⟨none, h⟩)
    (fun i => (E i).arc_arc) (fun i => (E i).arc_ne) innerTurn_injective
    (w := fun i => Sigma.fst) (fun _ _ => rfl) (comp_piece E) u.isTree (comp_tree v)
    (D.compClosedArcEquiv E) (D.gluedLoopPoint E) (D.gluedLoopPoint_mem E)
  refine ⟨_, _, _, compatible_joined, fun z hz => ?_⟩
  let q := compPointEquiv k' l
  have hq : ∀ x, q (gluedTurn (innerTurn k') x) = turn _ l (q x) := fun x => by
    apply q.symm.injective
    simp [q, compPointEquiv_symm_turn]
  have htree := ((ht.transport q (α' := (D.comp E).arc) (σ' := turn _ l)
    (fun x => (D.compArc_apply E x).symm) hq).congr_sides (z' := z) fun i => by
      obtain ⟨x, rfl⟩ := (D.compClosedArcEquiv E).surjective i
      rw [hz, Equiv.symm_apply_apply]
      rfl)
  refine ⟨RegionTree.mk _ _
    (fun b => match b with
      | ⟨none, h⟩ => joined _ _ _ _ (inl (u.emptyRegion ⟨none, h⟩))
      | ⟨some p, h⟩ => joined _ _ _ _ (inr ⟨(finSigmaFinEquiv.symm p).1,
          (v _).emptyRegion ⟨some (finSigmaFinEquiv.symm p).2, h⟩⟩))
    z htree, rfl,
    ⟨compatible_joined.1, compatible_joined.2, fun i j r => ?_, fun o => rfl, fun p h => rfl,
      fun h => rfl⟩, fun i b => rfl⟩
  refine Eq.trans (congrArg (gluedRegion u.region (fun i => (v i).region) (innerTurn k') _ _)
    (q.symm_apply_apply _)) ?_
  rfl

/-- A composite tree as a tree for the glued drawing. -/
theorem IsGluing.isTree_glued {t : (D.comp E).Regions}
    {π : Fin u.numRegions → Fin t.numRegions} {π' : ∀ i, Fin (v i).numRegions → Fin t.numRegions}
    (h : IsGluing t u v π π') :
    RegionTree.IsTree (D.pathPartner (e := fun i => (E i).arc) (fun i => (E i).arc_arc)
      fun i => (E i).arc_ne) (gluedTurn (innerTurn k')) (D.comp E).numFreeCircles
      (gluedRegion (τ := innerTurn k') u.region (fun i => (v i).region) π π')
      t.circleRegion := by
  let q := compPointEquiv k' l
  have hq : ∀ x, q.symm (turn _ l x) = gluedTurn (innerTurn k') (q.symm x) :=
    compPointEquiv_symm_turn
  have harc : ∀ x, q.symm ((D.comp E).arc x) =
      D.pathPartner (e := fun i => (E i).arc) (fun i => (E i).arc_arc) (fun i => (E i).arc_ne)
        (q.symm x) := fun x => by
    obtain ⟨y, rfl⟩ := q.surjective x
    rw [show (D.comp E).arc (q y) = q _ from D.compArc_apply E y, q.symm_apply_apply,
      q.symm_apply_apply]
  have ht := t.isTree.transport q.symm harc hq
  simp only [Equiv.symm_symm] at ht
  convert ht using 2 with a
  rcases a with ⟨i, ⟨j, r⟩⟩ | o
  exacts [(h.2.2.1 i j r).symm, (h.2.2.2.1 o).symm]

/-- Compatible maps of the regions of the parts factor through a composite in exactly one way. -/
theorem IsGluing.existsUnique_factor {t : (D.comp E).Regions}
    {π : Fin u.numRegions → Fin t.numRegions} {π' : ∀ i, Fin (v i).numRegions → Fin t.numRegions}
    (h : IsGluing t u v π π')
    (e : Fin D.numFreeCircles ⊕ (Σ i, Fin (E i).numFreeCircles) ⊕
      {S // S ∈ D.loops fun i => (E i).arc} ≃ Fin (D.comp E).numFreeCircles)
    (hz : ∀ x, t.circleSides (e x) = compSides u v π π' x) {X : Type*}
    {η : Fin u.numRegions → X} {η' : ∀ i, Fin (v i).numRegions → X}
    (hη : Compatible (A := fun i => Σ j, Fin (k' i j)) u.region
      (fun i h => u.emptyRegion ⟨some i, h⟩) (fun i => (v i).region)
      (fun i h => (v i).emptyRegion ⟨none, h⟩) η η') :
    ∃! f : Fin t.numRegions → X, (∀ a, f (π a) = η a) ∧ ∀ i a, f (π' i a) = η' i a := by
  let r₀ := u.region
  let q₀ := fun i h => u.emptyRegion ⟨some i, h⟩
  let r₁ := fun i => (v i).region
  let q₁ := fun i h => (v i).emptyRegion ⟨none, h⟩
  let pick := D.gluedLoopPoint E
  let ι := D.compClosedArcEquiv E
  let π₀ := fun a => joined r₀ q₀ r₁ q₁ (inl a)
  let π₁ := fun i a => joined r₀ q₀ r₁ q₁ (inr ⟨i, a⟩)
  let z := fun i => D.gluedCircle r₀ u.circleRegion r₁ (fun i => (v i).circleRegion)
    (innerTurn k') π₀ π₁ pick (ι.symm i)
  obtain ⟨ρ, ⟨h₀, h₁⟩, -⟩ := D.existsUnique_relabelling (r₀ := r₀) (q₀ := q₀) (r₁ := r₁) (q₁ := q₁)
    (fun i => (E i).arc_arc) (fun i => (E i).arc_ne) innerTurn_injective (w := fun i => Sigma.fst)
    (fun _ _ => rfl) (comp_piece E) u.isTree (comp_tree v) (z := z) ι e pick
    (D.gluedLoopPoint_mem E) (compatible_joined) ((compatible_iff u v π π').2 ⟨h.1, h.2.1⟩)
    (fun i => by simp only [z, ι, Equiv.symm_apply_apply]; rfl) hz
    (D.isTree_joined (fun i => (E i).arc_arc) (fun i => (E i).arc_ne) innerTurn_injective
      (w := fun i => Sigma.fst) (fun _ _ => rfl) (comp_piece E) u.isTree (comp_tree v) ι pick
      (D.gluedLoopPoint_mem E)) h.isTree_glued
  let w := Sum.elim η (fun y : Σ i, Fin (v i).numRegions => η' y.1 y.2)
  let f := fun r => w (surjInv joined_surjective (ρ.symm r))
  refine ⟨f, ⟨fun a => ?_, fun i a => ?_⟩, fun g hg => funext fun r => ?_⟩
  · show w _ = _
    rw [h₀ a, Equiv.symm_apply_apply]
    exact elim_eq_of_joined_eq hη (surjInv_eq joined_surjective (π₀ a))
  · show w _ = _
    rw [h₁ i a, Equiv.symm_apply_apply]
    exact elim_eq_of_joined_eq hη (surjInv_eq joined_surjective (π₁ i a))
  · obtain ⟨x, rfl⟩ := ρ.surjective r
    obtain ⟨a | ⟨i, a⟩, rfl⟩ := joined_surjective x
    · rw [← h₀ a, hg.1]
      show _ = w _
      rw [h₀ a, Equiv.symm_apply_apply]
      exact (elim_eq_of_joined_eq hη (surjInv_eq joined_surjective (π₀ a))).symm
    · rw [← h₁ i a, hg.2]
      show _ = w _
      rw [h₁ i a, Equiv.symm_apply_apply]
      exact (elim_eq_of_joined_eq hη (surjInv_eq joined_surjective (π₁ i a))).symm

/-- Two composites of the same trees differ by a renumbering of the regions. -/
theorem IsGluing.exists_relabelling {t t' : (D.comp E).Regions}
    {π : Fin u.numRegions → Fin t.numRegions} {π' : ∀ i, Fin (v i).numRegions → Fin t.numRegions}
    {ψ : Fin u.numRegions → Fin t'.numRegions}
    {ψ' : ∀ i, Fin (v i).numRegions → Fin t'.numRegions}
    (hπ : IsGluing t u v π π') (hψ : IsGluing t' u v ψ ψ')
    (e e' : Fin D.numFreeCircles ⊕ (Σ i, Fin (E i).numFreeCircles) ⊕
      {S // S ∈ D.loops fun i => (E i).arc} ≃ Fin (D.comp E).numFreeCircles)
    (hz : ∀ x, t.circleSides (e x) = compSides u v π π' x)
    (hz' : ∀ x, t'.circleSides (e' x) = compSides u v ψ ψ' x) :
    ∃ ρ : Fin t.numRegions ≃ Fin t'.numRegions, (∀ a, ψ a = ρ (π a)) ∧
      (∀ i a, ψ' i a = ρ (π' i a)) ∧ (∀ x, t'.region x = ρ (t.region x)) ∧
      ∀ b, t'.emptyRegion b = ρ (t.emptyRegion b) := by
  let q := compPointEquiv k' l
  obtain ⟨ρ, ⟨h₀, h₁⟩, -⟩ := D.existsUnique_relabelling (fun i => (E i).arc_arc)
    (fun i => (E i).arc_ne) innerTurn_injective (w := fun i => Sigma.fst) (fun _ _ => rfl)
    (comp_piece E) u.isTree (comp_tree v) e e' (D.gluedLoopPoint E) (D.gluedLoopPoint_mem E)
    ((compatible_iff u v π π').2 ⟨hπ.1, hπ.2.1⟩) ((compatible_iff u v ψ ψ').2 ⟨hψ.1, hψ.2.1⟩)
    hz hz' hπ.isTree_glued hψ.isTree_glued
  refine ⟨ρ, h₀, h₁, fun x => ?_, fun b => ?_⟩
  · obtain ⟨⟨i, ⟨j, r⟩⟩ | o, rfl⟩ := q.surjective x
    · rw [hψ.2.2.1, hπ.2.2.1, h₁]
    · show t'.region (inr o) = ρ (t.region (inr o))
      rw [hψ.2.2.2.1, hπ.2.2.2.1, h₀]
  · rcases b with ⟨_ | p, h⟩
    · rw [hψ.2.2.2.2.2 h, hπ.2.2.2.2.2 h, h₀]
    · rw [hψ.2.2.2.2.1 p h, hπ.2.2.2.2.1 p h, h₁]

/-- Trees that differ from the given ones by renumberings glue to the same composite trees. -/
theorem IsGluing.relabel {t : (D.comp E).Regions} {u' : D.Regions} {v' : ∀ i, (E i).Regions}
    {π : Fin u'.numRegions → Fin t.numRegions}
    {π' : ∀ i, Fin (v' i).numRegions → Fin t.numRegions} (h : IsGluing t u' v' π π')
    {ρ : Fin u.numRegions ≃ Fin u'.numRegions} {σ flip}
    (hu : u.IsRelabelling u' ρ σ flip)
    {ρ' : ∀ i, Fin (v i).numRegions ≃ Fin (v' i).numRegions}
    {σ' : ∀ i, Fin (E i).numFreeCircles ≃ Fin (E i).numFreeCircles}
    {flip' : ∀ i, Fin (E i).numFreeCircles → Bool}
    (hv : ∀ i, (v i).IsRelabelling (v' i) (ρ' i) (σ' i) (flip' i)) :
    IsGluing t u v (π ∘ ρ) fun i => π' i ∘ ρ' i := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨fun i j => ?_, fun i hi => ?_, fun i j r => ?_, fun o => ?_, fun p hp => ?_,
    fun hl => ?_⟩ <;> simp only [comp_apply]
  · rw [← (hv i).1, ← hu.1]; exact h₁ i j
  · rw [← (hv i).2.1, ← hu.2.1]; exact h₂ i hi
  · rw [← (hv i).1]; exact h₃ i j r
  · rw [← hu.1]; exact h₄ o
  · rw [← (hv _).2.1]; exact h₅ p hp
  · rw [← hu.2.1]; exact h₆ hl

/-- Chosen trees of the parts have a composite tree. -/
theorem exists_composite_tree {D : ArcCode k l} {E : ∀ i, ArcCode (k' i) (k i)}
    (u : D.Regions) (v : ∀ i, (E i).Regions) :
    ∃ (t : (D.comp E).Regions) (π : Fin u.numRegions → Fin t.numRegions)
      (π' : ∀ i, Fin (v i).numRegions → Fin t.numRegions),
      IsGluing t u v π π' ∧
      ∀ x, t.circleSides (D.compClosedArcEquiv E x) = compSides u v π π' x := by
  obtain ⟨R, π, π', -, h⟩ := exists_isGluing u v
  let z := fun i => (compSides u v π π' ((D.compClosedArcEquiv E).symm i)).out
  obtain ⟨t, rfl, ht, htz⟩ := h (fun i b => if b then (z i).2 else (z i).1) fun x => by
    simp only [z, Equiv.symm_apply_apply, Bool.false_eq_true, if_false, if_true]
    exact Quot.out_eq _
  refine ⟨t, π, π', ht, fun x => ?_⟩
  simp only [RegionTree.circleSides, htz, z, Equiv.symm_apply_apply, Bool.false_eq_true,
    if_false, if_true, Fin.cast_eq_self]
  exact Quot.out_eq _

end Canon.ArcCode

namespace Canon.PlanarArcDiagram

open Function Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

/-- The diagram drawn with a composite tree is a composite. -/
theorem isComposite_ofRegions {D : PlanarArcDiagram k l}
    {E : ∀ i, PlanarArcDiagram (k' i) (k i)} {u : D.toArcCode.Regions}
    {v : ∀ i, (E i).toArcCode.Regions} (hu : D.IsDrawnWith u) (hv : ∀ i, (E i).IsDrawnWith (v i))
    {t : (D.toArcCode.comp fun i => (E i).toArcCode).Regions}
    {π : Fin u.numRegions → Fin t.numRegions}
    {π' : ∀ i, Fin (v i).numRegions → Fin t.numRegions} (hg : ArcCode.IsGluing t u v π π')
    (hz : ∀ x, t.circleSides (D.toArcCode.compClosedArcEquiv (fun i => (E i).toArcCode) x) =
      ArcCode.compSides u v π π' x) :
    (ofRegions _ t).IsComposite D E :=
  ⟨rfl, t, u, v, rfl, hu, hv, π, π', _, hg, fun _ => hz _, fun _ _ => hz _,
    fun S _ _ hj => (hz _).trans (ArcCode.compSides_loop u v ⟨hg.1, hg.2.1⟩ S hj)⟩

/-- Composites exist. -/
theorem exists_isComposite (D : PlanarArcDiagram k l) (E : ∀ i, PlanarArcDiagram (k' i) (k i)) :
    ∃ C : PlanarArcDiagram (ArcCode.compHoles k') l, C.IsComposite D E := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep D.2
  choose v hv using fun i => Quotient.exists_rep (E i).2
  obtain ⟨t, π, π', hg, hz⟩ := ArcCode.exists_composite_tree u v
  exact ⟨_, isComposite_ofRegions hu hv hg hz⟩

/-- Composites are unique. -/
theorem IsComposite.unique {C C' : PlanarArcDiagram (ArcCode.compHoles k') l}
    {D : PlanarArcDiagram k l} {E : ∀ i, PlanarArcDiagram (k' i) (k i)}
    (h : C.IsComposite D E) (h' : C'.IsComposite D E) : C = C' := by
  obtain ⟨C, qC⟩ := C
  obtain ⟨C', qC'⟩ := C'
  obtain ⟨rfl, t, u, v, ht, hu, hv, π, π', e, hg, hz⟩ := h
  obtain ⟨rfl, t', u', v', ht', hu', hv', ψ, ψ', e', hg', hz'⟩ := h'
  obtain ⟨ρu, σu, fu, hru⟩ := Quotient.exact (hu.trans hu'.symm)
  choose ρv σv fv hrv using fun i => Quotient.exact ((hv i).trans (hv' i).symm)
  have key : ∀ x, t.circleSides (e x) = ArcCode.compSides u v π π' x := by
    rintro (i | ⟨i, c⟩ | S)
    · exact (hz.1 i).trans rfl
    · exact (hz.2.1 i c).trans rfl
    · obtain ⟨i, j, hj⟩ := D.toArcCode.exists_mem_gluedLoop _ S.2
      exact (hz.2.2 S i j hj).trans (ArcCode.compSides_loop u v ⟨hg.1, hg.2.1⟩ S hj).symm
  have hg'' := hg'.relabel u v hru hrv
  let e'' := ((σu.sumCongr ((Equiv.sigmaCongrRight σv).sumCongr (Equiv.refl _)))).trans e'
  have key' : ∀ x, t'.circleSides (e'' x) =
      ArcCode.compSides u v (ψ ∘ ρu) (fun i => ψ' i ∘ ρv i) x := by
    rintro (i | ⟨i, c⟩ | S)
    · refine (hz'.1 (σu i)).trans ?_
      show Sym2.map ψ s(u'.circleRegion (σu i) false, u'.circleRegion (σu i) true) = _
      rw [hru.2.2, hru.2.2]
      cases fu i
      · rfl
      · exact Sym2.eq_swap
    · refine (hz'.2.1 i (σv i c)).trans ?_
      show Sym2.map (ψ' i)
        s((v' i).circleRegion (σv i c) false, (v' i).circleRegion (σv i c) true) = _
      rw [(hrv i).2.2, (hrv i).2.2]
      cases fv i c
      · rfl
      · exact Sym2.eq_swap
    · obtain ⟨i, j, hj⟩ := D.toArcCode.exists_mem_gluedLoop _ S.2
      refine (hz'.2.2 S i j hj).trans
        (Eq.trans ?_ (ArcCode.compSides_loop u v ⟨hg''.1, hg''.2.1⟩ S hj).symm)
      simp only [comp_apply, hru.1]
  obtain ⟨ρ, h₀, h₁, hr, he⟩ := hg.exists_relabelling u v hg'' e e'' key key'
  refine congrArg (Sigma.mk _) (Eq.trans ht.symm (Eq.trans (Quotient.sound ?_) ht'))
  let σ := e.symm.trans e''
  have hpair : ∀ i, s(t'.circleRegion (σ i) false, t'.circleRegion (σ i) true) =
      s(ρ (t.circleRegion i false), ρ (t.circleRegion i true)) := by
    intro i
    obtain ⟨x, rfl⟩ := e.surjective i
    refine ((congrArg t'.circleSides (congrArg e'' (e.symm_apply_apply x))).trans (key' x)).trans ?_
    refine Eq.trans ?_ (congrArg (Sym2.map ρ) (key x)).symm
    rcases x with i | ⟨i, c⟩ | S
    · show s((ψ ∘ ρu) _, (ψ ∘ ρu) _) = _
      rw [h₀, h₀]; rfl
    · show s((ψ' i ∘ ρv i) _, (ψ' i ∘ ρv i) _) = _
      rw [h₁, h₁]; rfl
    · obtain ⟨i, j, hj⟩ := D.toArcCode.exists_mem_gluedLoop _ S.2
      rw [ArcCode.compSides_loop u v ⟨hg.1, hg.2.1⟩ S hj,
        ArcCode.compSides_loop u v ⟨hg''.1, hg''.2.1⟩ S hj, h₀, h₀]
      rfl
  refine ⟨ρ, σ, fun i => decide (t'.circleRegion (σ i) false ≠ ρ (t.circleRegion i false)), hr, he,
    fun i b => ?_⟩
  by_cases hf : t'.circleRegion (σ i) false = ρ (t.circleRegion i false)
  · have hT : t'.circleRegion (σ i) true = ρ (t.circleRegion i true) := by
      rcases Sym2.eq_iff.1 (hpair i) with ⟨-, q⟩ | ⟨p, q⟩
      · exact q
      · exact q.trans (hf.symm.trans p)
    cases b <;> simp [hf, hT]
  · rcases Sym2.eq_iff.1 (hpair i) with ⟨p, -⟩ | ⟨p, q⟩
    · exact absurd p hf
    · have hne : t.circleRegion i true ≠ t.circleRegion i false := fun e' => hf (by rw [p, e'])
      cases b <;> simp [p, q, hne]

end Canon.PlanarArcDiagram

namespace Canon.OrientedPlanarArcDiagram

open Function Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool} {s' : ∀ i j, Fin (k' i j) → Bool}

/-- Whether a strand leaves the part at a glue point. -/
def glueOut (s : ∀ i, Fin (k i) → Bool) (t : Fin l → Bool) (s' : ∀ i j, Fin (k' i j) → Bool) :
    ArcCode.GluePlace k l (fun i => Σ j, Fin (k' i j)) → Bool :=
  Sum.elim (fun x => Sum.elim (fun a => !s' x.1 a.1 a.2) (s x.1) x.2)
    (Sum.elim (fun y => !s y.1 y.2) t)

/-- The composite of the codes of directed diagrams is directed. -/
theorem isDirected_comp (D : OrientedPlanarArcDiagram s t)
    (E : ∀ i, OrientedPlanarArcDiagram (s' i) (s i)) :
    (D.toArcCode.comp fun i => (E i).toArcCode).IsDirected
      (fun p => s' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) t := by
  intro x
  let q := ArcCode.compPointEquiv k' l
  have hout : ∀ y, Sum.elim (fun z => !s' (finSigmaFinEquiv.symm z.1).1
      (finSigmaFinEquiv.symm z.1).2 z.2) t (q y) =
        glueOut s t s' (ArcCode.remainingIncl k y) := by
    intro y
    obtain ⟨x, rfl⟩ := q.symm.surjective y
    rw [q.apply_symm_apply]
    rcases x with ⟨p, r⟩ | o <;> rfl
  obtain ⟨y, rfl⟩ := q.surjective x
  have hb : ∀ a b : Bool, (if a = true then (1 : ZMod 2) else 0) =
      (if b = true then 1 else 0) + 1 ↔ a = !b := by decide
  have key := D.toArcCode.apply_pathPartner (e := fun i => (E i).toArcCode.arc)
    (fun i => (E i).toArcCode.arc_arc) (fun i => (E i).toArcCode.arc_ne) y
    (fun z => if glueOut s t s' z then 1 else 0) 1
    (fun z _ => by
      rcases z with ⟨i, z⟩ | z
      · exact (hb _ _).2 ((E i).isDirected z)
      · exact (hb _ _).2 (D.isDirected z))
    (fun z _ hz => by
      rcases z with ⟨i, a | j⟩ | ⟨i, j⟩ | o
      · exact absurd rfl hz
      · exact (hb _ _).2 rfl
      · exact (hb _ _).2 (Bool.not_not _).symm
      · exact absurd rfl hz)
  rw [show (D.toArcCode.comp fun i => (E i).toArcCode).arc (q y) = q _ from
    D.toArcCode.compArc_apply _ y]
  exact ((hout _).trans ((hb _ _).1 key)).trans (congrArg not (hout y)).symm

/-- The region at side `b` of a strand, left for `true`, from the regions at the two corners of one
of its places: the second is on the left where the strand leaves. -/
def orientedSide {X : Type*} (out : Bool) (S : X × X) (b : Bool) : X :=
  if b = out then S.2 else S.1

theorem map_orientedSide {X Y : Type*} (f : X → Y) (out : Bool) (S : X × X) (b : Bool) :
    f (orientedSide out S b) = orientedSide out (f S.1, f S.2) b :=
  apply_ite f _ _ _

theorem mk_orientedSide {X : Type*} (out : Bool) (S : X × X) :
    s(orientedSide out S false, orientedSide out S true) = s(S.1, S.2) := by
  cases out
  exacts [Sym2.eq_swap, rfl]

/-- Along a path or loop of directed parts each side keeps its region. -/
theorem orientedSide_of_glueSetoid {D : ArcCode k l} (hD : D.IsDirected s t)
    {E : ∀ i, ArcCode (k' i) (k i)} (hE : ∀ i, (E i).IsDirected (s' i) (s i)) {u : D.Regions}
    {v : ∀ i, (E i).Regions} {R : ℕ} {π : Fin u.numRegions → Fin R}
    {π' : ∀ i, Fin (v i).numRegions → Fin R}
    (hπ : ArcCode.Compatible (A := fun i => Σ j, Fin (k' i j)) u.region
      (fun i h => u.emptyRegion ⟨some i, h⟩) (fun i => (v i).region)
      (fun i h => (v i).emptyRegion ⟨none, h⟩) π π')
    {x y : ArcCode.GluePlace k l fun i => Σ j, Fin (k' i j)}
    (hxy : D.glueSetoid (fun i => (E i).arc) x y) (b : Bool) :
    let S := ArcCode.sidesOf (τ := ArcCode.innerTurn k') u.region (fun i => (v i).region) π π'
    orientedSide (glueOut s t s' x) (S x) b = orientedSide (glueOut s t s' y) (S y) b := by
  intro S
  have key : ∀ (o : Bool) (P : Fin R × Fin R),
      orientedSide (!o) P.swap b = orientedSide o P b := by
    intro o P
    cases o <;> cases b <;> rfl
  induction hxy with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · rw [show glueOut s t s' (D.glueArc (fun i => (E i).arc) x) = !glueOut s t s' x by
          rcases x with ⟨i, z⟩ | z
          exacts [hE i z, hD z],
        show S (D.glueArc (fun i => (E i).arc) x) = _ from ArcCode.sidesOf_glueArc D
          (fun i => (E i).arc_arc) u.isTree.1 (fun i => (ArcCode.comp_tree v i).1) x, key]
    · by_cases hx : ArcCode.glueSwap x = x
      · rw [hx]
      · rw [show glueOut s t s' (ArcCode.glueSwap x) = !glueOut s t s' x by
            rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o
            exacts [absurd rfl hx, rfl, (Bool.not_not _).symm, absurd rfl hx],
          show S (ArcCode.glueSwap x) = _ from ArcCode.sidesOf_glueSwap hπ x hx, key]
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Chosen trees of directed parts have a composite tree with each closed arc's sides in order. -/
theorem exists_composite_tree (D : OrientedPlanarArcDiagram s t)
    (E : ∀ i, OrientedPlanarArcDiagram (s' i) (s i)) {u : D.toArcCode.Regions}
    {v : ∀ i, (E i).toArcCode.Regions} (hu : D.IsDrawnWith u) (hv : ∀ i, (E i).IsDrawnWith (v i)) :
    ∃ (T : (D.toArcCode.comp fun i => (E i).toArcCode).Regions)
      (π : Fin u.numRegions → Fin T.numRegions)
      (π' : ∀ i, Fin (v i).numRegions → Fin T.numRegions),
      IsComposite (ofRegions _ (isDirected_comp D E) T) D E ∧ ArcCode.IsGluing T u v π π' ∧
      (∀ x, T.circleSides (D.toArcCode.compClosedArcEquiv (fun i => (E i).toArcCode) x) =
        ArcCode.compSides u v π π' x) ∧
      (∀ i b, T.circleRegion (D.toArcCode.compClosedArcEquiv _ (inl i)) b =
        π (u.circleRegion i b)) ∧
      (∀ i c b, T.circleRegion (D.toArcCode.compClosedArcEquiv _ (inr (inl ⟨i, c⟩))) b =
        π' i ((v i).circleRegion c b)) ∧
      ∀ S z b, z ∈ S.1 → T.circleRegion (D.toArcCode.compClosedArcEquiv _ (inr (inr S))) b =
        orientedSide (glueOut s t s' z)
          (ArcCode.sidesOf (τ := ArcCode.innerTurn k') u.region (fun i => (v i).region) π π' z) b := by
  obtain ⟨R, π, π', hπ, h⟩ := ArcCode.exists_isGluing u v
  let S₀ := ArcCode.sidesOf (τ := ArcCode.innerTurn k') u.region (fun i => (v i).region) π π'
  let ι := D.toArcCode.compClosedArcEquiv fun i => (E i).toArcCode
  let zc := Sum.elim (fun i b => π (u.circleRegion i b))
    (Sum.elim (fun (x : Σ i, Fin (E i).toArcCode.numFreeCircles) b =>
      π' x.1 ((v x.1).circleRegion x.2 b))
      fun (S : {S // S ∈ D.toArcCode.loops fun i => (E i).toArcCode.arc}) b =>
        orientedSide (glueOut s t s' (D.toArcCode.gluedLoopPoint (fun i => (E i).toArcCode) S))
          (S₀ (D.toArcCode.gluedLoopPoint (fun i => (E i).toArcCode) S)) b)
  have hzc : ∀ x, s(zc x false, zc x true) = ArcCode.compSides u v π π' x := by
    rintro (i | ⟨i, c⟩ | S)
    · rfl
    · rfl
    · exact mk_orientedSide _ _
  obtain ⟨T, rfl, hT, hTz⟩ := h (fun i => zc (ι.symm i)) fun x => by
    simp only [ι, Equiv.symm_apply_apply]
    exact hzc x
  have hval : ∀ x b, T.circleRegion (ι x) b = zc x b := fun x b => by
    simp [hTz]
  have hloop : ∀ S z b, z ∈ S.1 → T.circleRegion (ι (inr (inr S))) b =
      orientedSide (glueOut s t s' z) (S₀ z) b := fun S z b hz => by
    refine (hval _ b).trans (orientedSide_of_glueSetoid D.isDirected (fun i => (E i).isDirected)
      hπ ((D.toArcCode.mem_loop_iff (fun i => (E i).toArcCode.arc_arc) S.2
        (D.toArcCode.gluedLoopPoint_mem _ S)).1 hz) b)
  refine ⟨T, π, π', ⟨rfl, T, u, v, rfl, hu, hv, π, π', ι, hT, fun i b => hval _ b,
    fun i c b => hval _ b, fun S i j b hj => (hloop S _ b hj).trans ?_⟩, hT, fun x => ?_,
    fun i b => hval _ b, fun i c b => hval _ b, hloop⟩
  · simp only [S₀, glueOut, ArcCode.sidesOf, Sum.elim_inr, Sum.elim_inl, orientedSide]
    cases b <;> rcases Bool.eq_false_or_eq_true (s i j) with hs | hs <;>
      simp [hs, -finRotate_apply] <;> rfl
  · exact (congrArg₂ (fun a b => s(a, b)) (hval x false) (hval x true)).trans (hzc x)

/-- Oriented composites exist. -/
theorem exists_isComposite (D : OrientedPlanarArcDiagram s t)
    (E : ∀ i, OrientedPlanarArcDiagram (s' i) (s i)) :
    ∃ C : OrientedPlanarArcDiagram (k := ArcCode.compHoles k')
      (fun p => s' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) t,
      IsComposite C D E := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep D.2
  choose v hv using fun i => Quotient.exists_rep (E i).2
  obtain ⟨T, -, -, hT, -⟩ := exists_composite_tree D E hu hv
  exact ⟨_, hT⟩

/-- Oriented composites are unique. -/
theorem IsComposite.unique
    {C C' : OrientedPlanarArcDiagram (k := ArcCode.compHoles k')
      (fun p => s' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) t}
    {D : OrientedPlanarArcDiagram s t} {E : ∀ i, OrientedPlanarArcDiagram (s' i) (s i)}
    (h : IsComposite C D E) (h' : IsComposite C' D E) : C = C' := by
  obtain ⟨⟨C, hC⟩, qC⟩ := C
  obtain ⟨⟨C', hC'⟩, qC'⟩ := C'
  obtain ⟨rfl, T, u, v, ht, hu, hv, π, π', e, hg, hz⟩ := h
  obtain ⟨rfl, T', u', v', ht', hu', hv', ψ, ψ', e', hg', hz'⟩ := h'
  obtain ⟨ρu, σu, hru⟩ := Quotient.exact (hu.trans hu'.symm)
  choose ρv σv hrv using fun i => Quotient.exact ((hv i).trans (hv' i).symm)
  have hg'' := hg'.relabel u v hru hrv
  let e'' := ((σu.sumCongr ((Equiv.sigmaCongrRight σv).sumCongr (Equiv.refl _)))).trans e'
  -- the ordered sides
  let sides := fun {R : ℕ} (η : Fin u.numRegions → Fin R)
      (η' : ∀ i, Fin (v i).numRegions → Fin R)
      (x : Fin D.toArcCode.numFreeCircles ⊕ (Σ i, Fin (E i).toArcCode.numFreeCircles) ⊕
        {S // S ∈ D.toArcCode.loops fun i => (E i).toArcCode.arc}) (b : Bool) (a : Fin R) =>
    Sum.elim (fun i => a = η (u.circleRegion i b))
      (Sum.elim (fun y : Σ i, Fin (E i).toArcCode.numFreeCircles =>
        a = η' y.1 ((v y.1).circleRegion y.2 b)) fun S =>
        ∀ i j, inr (inl ⟨i, j⟩) ∈ S.1 →
          a = η (u.region (inl ⟨i, if b = s i j then j else finRotate (k i) j⟩))) x
  have hs : ∀ x b, sides π π' x b (T.circleRegion (e x) b) := by
    rintro (i | ⟨i, c⟩ | S) b
    exacts [hz.1 i b, hz.2.1 i c b, fun i j hj => hz.2.2 S i j b hj]
  have hs' : ∀ x b, sides (ψ ∘ ρu) (fun i => ψ' i ∘ ρv i) x b (T'.circleRegion (e'' x) b) := by
    rintro (i | ⟨i, c⟩ | S) b
    · show _ = ψ (ρu _)
      have := hru.2.2 i b
      rw [Bool.xor_false] at this
      rw [← this]
      exact hz'.1 (σu i) b
    · show _ = ψ' i (ρv i _)
      have := (hrv i).2.2 c b
      rw [Bool.xor_false] at this
      rw [← this]
      exact hz'.2.1 i (σv i c) b
    · intro i j hj
      show _ = ψ (ρu _)
      rw [← hru.1]
      exact hz'.2.2 S i j b hj
  have pairs : ∀ {R : ℕ} {η : Fin u.numRegions → Fin R} {η' : ∀ i, Fin (v i).numRegions → Fin R},
      ArcCode.Compatible (A := fun i => Σ j, Fin (k' i j)) u.region
        (fun i h => u.emptyRegion ⟨some i, h⟩) (fun i => (v i).region)
        (fun i h => (v i).emptyRegion ⟨none, h⟩) η η' →
      ∀ x (f : Bool → Fin R), (∀ b, sides η η' x b (f b)) →
        s(f false, f true) = ArcCode.compSides u v η η' x := by
    intro R η η' hη x f hf
    rcases x with i | ⟨i, c⟩ | S
    · rw [show f false = _ from hf false, show f true = _ from hf true]; rfl
    · rw [show f false = _ from hf false, show f true = _ from hf true]; rfl
    · obtain ⟨i, j, hj⟩ := D.toArcCode.exists_mem_gluedLoop _ S.2
      rw [hf false i j hj, hf true i j hj, ArcCode.compSides_loop u v hη S hj]
      cases s i j
      · rfl
      · exact Sym2.eq_swap
  obtain ⟨ρ, h₀, h₁, hr, he⟩ := hg.exists_relabelling u v hg'' e e''
    (fun x => pairs ⟨hg.1, hg.2.1⟩ x (fun b => T.circleRegion (e x) b) (hs x))
    fun x => pairs ⟨hg''.1, hg''.2.1⟩ x (fun b => T'.circleRegion (e'' x) b) (hs' x)
  refine congrArg (Sigma.mk _) (Eq.trans ht.symm (Eq.trans (Quotient.sound ?_) ht'))
  refine ⟨ρ, e.symm.trans e'', hr, he, fun i b => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective i
  rw [Bool.xor_false, Equiv.trans_apply, Equiv.symm_apply_apply]
  have h1 := hs x b
  have h2 := hs' x b
  rcases x with i | ⟨i, c⟩ | S
  · exact h2.trans ((h₀ _).trans (congrArg ρ h1.symm))
  · exact h2.trans ((h₁ i _).trans (congrArg ρ h1.symm))
  · obtain ⟨i, j, hj⟩ := D.toArcCode.exists_mem_gluedLoop _ S.2
    exact (h2 i j hj).trans ((h₀ _).trans (congrArg ρ (h1 i j hj).symm))

end Canon.OrientedPlanarArcDiagram
