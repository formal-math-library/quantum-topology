/-
Transitions between boundary triangles that measure the classes of rims.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Manifold3.Hierarchy.Proofs.First.RimDefs
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscPattern
import Mathlib.Topology.Subpath

/-!
# Transitions that measure the classes of rims

The boundary of a triangulated piecewise-linear three-manifold gives changes from each boundary
triangle to the next, in the product of its fundamental groups at all points: the path from a
corner of the first through a common point to a corner of the second. With these changes the rims
of a pattern have a potential when they lie in a set whose loops are null in the boundary, and
conversely the potential of the pattern of a disc makes every loop of its rim null there.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_rimTransition`

This file contains lemmas and an auxiliary definition only.
-/

open Set Topology Filter Geometry Canon Canon.Triangulation
open scoped unitInterval

noncomputable section

namespace NormalSurfaces.Haken.Hierarchy

section PathValue

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {Z : Set E} {G : Type}
  [Group G]

/-- Values of paths in a set, which multiply along paths, are trivial only on null loops and
on a path in a star convex subset are those of its end points. -/
private structure IsPathValue (Φ : ∀ ⦃a b : Z⦄, Path a b → G) (e : E → E → G) : Prop where
  map_trans : ∀ {a b c : Z} (p : Path a b) (q : Path b c), Φ (p.trans q) = Φ p * Φ q
  eq_of_homotopic : ∀ {a b : Z} {p q : Path a b}, p.Homotopic q → Φ p = Φ q
  homotopic_refl : ∀ {a : Z} (p : Path a a), Φ p = 1 → p.Homotopic (Path.refl a)
  eq_of_starConvex : ∀ {W : Set E}, W ⊆ Z → ∀ {a b : Z} (p : Path a b),
    StarConvex ℝ (a : E) W → (∀ t, (p t : E) ∈ W) → Φ p = e a b

variable [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- Paths with the same ends in a star convex subset are homotopic. -/
private theorem homotopic_of_starConvex {W : Set E} {c : E} (hW : StarConvex ℝ c W) (hWZ : W ⊆ Z)
    {a b : Z} (p q : Path a b) (hp : ∀ t, (p t : E) ∈ W) (hq : ∀ t, (q t : E) ∈ W) :
    p.Homotopic q := by
  have ha : (a : E) ∈ W := p.source ▸ hp 0
  have hb : (b : E) ∈ W := p.target ▸ hp 1
  have : ContractibleSpace W := hW.contractibleSpace ⟨a, ha⟩
  let lift : ∀ r : Path a b, (∀ t, (r t : E) ∈ W) → Path (⟨a, ha⟩ : W) ⟨b, hb⟩ := fun r hr =>
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := (continuous_subtype_val.comp r.continuous).subtype_mk _
      source' := Subtype.ext (show (r 0 : E) = a from congrArg Subtype.val r.source)
      target' := Subtype.ext (show (r 1 : E) = b from congrArg Subtype.val r.target) }
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨inclusion hWZ, continuous_inclusion hWZ⟩

/-- A segment inside the set as a path of it. -/
private theorem exists_segment_path {a b : Z} (h : segment ℝ (a : E) b ⊆ Z) :
    ∃ p : Path a b, ∀ t, (p t : E) ∈ segment ℝ (a : E) b := by
  have hp : ∀ t, Path.segment (a : E) b t ∈ segment ℝ (a : E) b := fun t =>
    (Path.range_segment (a : E) b).subset (mem_range_self t)
  exact ⟨{ toFun := fun t => ⟨Path.segment (a : E) b t, h (hp t)⟩
           continuous_toFun := (Path.segment (a : E) b).continuous.subtype_mk _
           source' := Subtype.ext (Path.segment (a : E) b).source
           target' := Subtype.ext (Path.segment (a : E) b).target }, hp⟩

open Path.Homotopic.Quotient in
open scoped Classical in
/-- The paths of a set have values in the product of its fundamental groups. -/
private theorem exists_pathValue (Z : Set E) :
    ∃ (Φ : ∀ ⦃a b : Z⦄, Path a b → (∀ x : Z, FundamentalGroup Z x))
      (e : E → E → ∀ x : Z, FundamentalGroup Z x), IsPathValue Φ e := by
  let Φ : ∀ ⦃a b : Z⦄, Path a b → (∀ x : Z, FundamentalGroup Z x) := fun a b p x =>
    if h : Joined x a then
      (FundamentalGroup.fromPath ((mk h.somePath).trans
        ((mk p).trans (symm (mk (h.trans ⟨p⟩).somePath)))))⁻¹
    else 1
  have hhom : ∀ {a b : Z} {p q : Path a b}, p.Homotopic q → Φ p = Φ q := fun {a b p q} hpq => by
    funext x
    simp only [Φ, Path.Homotopic.Quotient.eq.2 hpq]
  let e : E → E → ∀ x : Z, FundamentalGroup Z x := fun y y' =>
    if h : ∃ a b : Z, (a : E) = y ∧ (b : E) = y' ∧
        ∃ p : Path a b, ∀ t, (p t : E) ∈ segment ℝ (a : E) b
    then Φ h.choose_spec.choose_spec.2.2.choose else 1
  refine ⟨Φ, e, ?_, hhom, fun {a} p hp => ?_, fun {W} hWZ {a b} p hW hp => ?_⟩
  · intro a b c p q
    funext x
    by_cases h : Joined x a
    · simp only [Φ, Pi.mul_apply, dif_pos h, dif_pos (show Joined x b from h.trans ⟨p⟩),
        ← mul_inv_rev, FundamentalGroup.mul_def, Path.Homotopic.Quotient.mk_trans]
      congr 2
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (symm _) (mk _),
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    · simp only [Φ, Pi.mul_apply, dif_neg h,
        dif_neg (show ¬ Joined x b from fun h' => h (h'.trans ⟨p.symm⟩)), one_mul]
  · have ha := congrFun hp a
    simp only [Φ, dif_pos (Joined.refl a), Pi.one_apply, inv_eq_one] at ha
    refine Path.Homotopic.Quotient.eq.1 ?_
    have hc := congrArg (fun z => (symm (mk (Joined.refl a).somePath)).trans
      (z.trans (mk (Joined.refl a).somePath))) (show _ = Path.Homotopic.Quotient.refl a from ha)
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at hc
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at hc
    exact hc
  · have hb : (b : E) ∈ W := p.target ▸ hp 1
    have hseg : segment ℝ (a : E) b ⊆ W := hW.segment_subset hb
    have h : ∃ a' b' : Z, (a' : E) = a ∧ (b' : E) = b ∧
        ∃ q : Path a' b', ∀ t, (q t : E) ∈ segment ℝ (a' : E) b' :=
      ⟨a, b, rfl, rfl, exists_segment_path (hseg.trans hWZ)⟩
    have key : ∀ (a' b' : Z) (q : Path a' b'), (a' : E) = a → (b' : E) = b →
        (∀ t, (q t : E) ∈ segment ℝ (a' : E) b') → Φ p = Φ q := by
      rintro a' b' q e₁ e₂ hq
      obtain rfl := Subtype.ext e₁
      obtain rfl := Subtype.ext e₂
      exact hhom (homotopic_of_starConvex hW hWZ p q hp fun t => hseg (hq t))
    simp only [e, dif_pos h]
    exact key _ _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
      h.choose_spec.choose_spec.2.2.choose_spec

namespace IsPathValue

variable {Φ : ∀ ⦃a b : Z⦄, Path a b → G} {e : E → E → G} (hΦ : IsPathValue Φ e) {W : Set E}
include hΦ

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- A constant path has trivial value. -/
private theorem map_refl (a : Z) : Φ (Path.refl a) = 1 := by
  have h := hΦ.eq_of_homotopic (Path.Homotopic.refl_trans (Path.refl a))
  rw [hΦ.map_trans] at h
  exact mul_eq_left.1 h

/-- The values of end points multiply in a convex subset. -/
private theorem mul_eq (hW : Convex ℝ W) (hWZ : W ⊆ Z) {x y z : E} (hx : x ∈ W) (hy : y ∈ W)
    (hz : z ∈ W) : e x y * e y z = e x z := by
  obtain ⟨p, hp⟩ := exists_segment_path (a := ⟨x, hWZ hx⟩) (b := ⟨y, hWZ hy⟩)
    ((hW.segment_subset hx hy).trans hWZ)
  obtain ⟨q, hq⟩ := exists_segment_path (a := ⟨y, hWZ hy⟩) (b := ⟨z, hWZ hz⟩)
    ((hW.segment_subset hy hz).trans hWZ)
  have hp' : ∀ t, (p t : E) ∈ W := fun t => hW.segment_subset hx hy (hp t)
  have hq' : ∀ t, (q t : E) ∈ W := fun t => hW.segment_subset hy hz (hq t)
  rw [← hΦ.eq_of_starConvex hWZ p (hW.starConvex hx) hp',
    ← hΦ.eq_of_starConvex hWZ q (hW.starConvex hy) hq', ← hΦ.map_trans]
  refine hΦ.eq_of_starConvex hWZ _ (hW.starConvex hx) fun t => ?_
  rw [Path.trans_apply]
  split_ifs
  exacts [hp' _, hq' _]

/-- A point has trivial value. -/
private theorem self_eq (hW : Convex ℝ W) (hWZ : W ⊆ Z) {x : E} (hx : x ∈ W) : e x x = 1 :=
  mul_eq_left.1 (hΦ.mul_eq hW hWZ hx hx hx)

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- The value does not see how the ends are named. -/
private theorem map_cast {a b a' b' : Z} (p : Path a b) (h : a' = a) (h' : b' = b) :
    Φ (p.cast h h') = Φ p := by
  subst h h'
  exact hΦ.eq_of_homotopic (Path.Homotopic.refl p)

end IsPathValue

end PathValue

variable {M : Type*} [TopologicalSpace M] {T : Canon.Triangulation M}

/-- An incidence at a boundary triangle is on a boundary edge. -/
private theorem isBoundaryEdge_of_incidence {P : T.tetraComplex.Pattern}
    {F : Finset (Fin T.numVertices)} {x : Finset (Fin T.numVertices) × ℤ}
    (hF : T.tetraComplex.IsBoundaryTriangle F) (hi : P.IsIncidence F x) :
    T.tetraComplex.IsBoundaryEdge x.1 := ⟨F, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, hF⟩

variable {G : Type} [Group G]
  {Φ : ∀ ⦃a b : plBoundary 3 T.geometricComplex.space⦄, Path a b → G}
  {e : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ) → G}
  {u : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → G}
  {c : Finset (Fin T.numVertices) → Fin T.numVertices → ℝ}

section Transition

variable (hX : IsPLManifoldSet 3 T.geometricComplex.space) (hΦ : IsPathValue Φ e)
  (hc : ∀ F, T.tetraComplex.IsBoundaryTriangle F → c F ∈ closedSimplex F)
  (hu : ∀ F F', T.tetraComplex.IsBoundaryTriangle F → T.tetraComplex.IsBoundaryTriangle F' →
    ∀ p ∈ closedSimplex F ∩ closedSimplex F', u F F' = e (c F) p * e p (c F'))

include hX hΦ hc hu

open scoped Classical in
/-- Rims in a set whose loops are null in the boundary have a potential. -/
private theorem hasRimPotential_of_null (P : T.tetraComplex.Pattern)
    {pos : Finset (Fin T.numVertices) × ℤ → Fin T.numVertices → ℝ}
    {S : Set (plBoundary 3 T.geometricComplex.space)}
    (hpos : ∀ x ∈ P.pts, T.tetraComplex.IsBoundaryEdge x.1 → pos x ∈ closedSimplex x.1)
    (harc : ∀ F x, T.tetraComplex.IsBoundaryTriangle F → P.IsIncidence F x →
      JoinedIn (closedSimplex F ∩ Subtype.val '' S) (pos x) (pos (P.partner F x)))
    (hnull : ∀ (x : S) (γ : Path x x),
      (γ.map continuous_subtype_val).Homotopic (Path.refl x.1)) :
    HasRimPotential P u := by
  let root : S → S := fun q => (Quotient.mk (pathSetoid S) q).out
  let A : S → G := fun q =>
    Φ ((Quotient.mk_out (s := pathSetoid S) q : Joined (root q) q).somePath.map
      continuous_subtype_val)
  have hsame : ∀ {r r' q q' : S} (ξ : Path q q') (p : Path r q) (p' : Path r' q'), r = r' →
      Φ (p'.map continuous_subtype_val) =
        Φ (p.map continuous_subtype_val) * Φ (ξ.map continuous_subtype_val) := by
    intro r r' q q' ξ p p' hr
    subst hr
    have h₁ := hΦ.eq_of_homotopic (hnull r ((p.trans ξ).trans p'.symm))
    have h₂ := hΦ.eq_of_homotopic (hnull r (p'.trans p'.symm))
    simp only [Path.map_trans, hΦ.map_trans, hΦ.map_refl] at h₁ h₂
    exact (mul_right_cancel (h₁.trans h₂.symm)).symm
  let A' : (Fin T.numVertices → ℝ) → G := fun y =>
    if h : ∃ s : S, ((s : plBoundary 3 T.geometricComplex.space) : Fin T.numVertices → ℝ) = y
    then A h.choose else 1
  have hA' : ∀ s : S, A' (s : plBoundary 3 T.geometricComplex.space) = A s := fun s => by
    have h : ∃ s' : S, ((s' : plBoundary 3 T.geometricComplex.space) : Fin T.numVertices → ℝ) =
        (s : plBoundary 3 T.geometricComplex.space) := ⟨s, rfl⟩
    simp only [A', dif_pos h]
    exact congrArg A (Subtype.ext (Subtype.ext h.choose_spec))
  -- an arc in a triangle has the value of its ends
  have hstep : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ y y',
      JoinedIn (closedSimplex F ∩ Subtype.val '' S) y y' → A' y' = A' y * e y y' := by
    intro F hF y y' hy
    obtain ⟨p, hp⟩ := hy
    have hpB : ∀ t, p t ∈ plBoundary 3 T.geometricComplex.space := fun t =>
      closedSimplex_subset_plBoundary hX hF (hp t).1
    have hpS : ∀ t, (⟨p t, hpB t⟩ : plBoundary 3 T.geometricComplex.space) ∈ S := fun t => by
      obtain ⟨s, hs, hst⟩ := (hp t).2
      rwa [show (⟨p t, hpB t⟩ : plBoundary 3 T.geometricComplex.space) = s from
        Subtype.ext hst.symm]
    let ξ : Path (⟨⟨p 0, hpB 0⟩, hpS 0⟩ : S) ⟨⟨p 1, hpB 1⟩, hpS 1⟩ :=
      { toFun := fun t => ⟨⟨p t, hpB t⟩, hpS t⟩
        continuous_toFun := (p.continuous.subtype_mk _).subtype_mk _
        source' := rfl
        target' := rfl }
    have h := hsame ξ (Quotient.mk_out (s := pathSetoid S) _ : Joined (root _) _).somePath
      (Quotient.mk_out (s := pathSetoid S) _ : Joined (root _) _).somePath
      (congrArg Quotient.out (Quotient.sound (⟨ξ⟩ : Joined _ _)))
    rw [hΦ.eq_of_starConvex (closedSimplex_subset_plBoundary hX hF) (ξ.map continuous_subtype_val)
      ((convex_closedSimplex F).starConvex (hp 0).1) fun t => (hp t).1] at h
    have h₀ := hA' ⟨⟨p 0, hpB 0⟩, hpS 0⟩
    have h₁ := hA' ⟨⟨p 1, hpB 1⟩, hpS 1⟩
    have key : A' (p 1) = A' (p 0) * e (p 0) (p 1) := by
      rw [h₀, h₁]
      exact h
    simpa only [p.source, p.target] using key
  refine ⟨fun F x => A' (pos x) * e (pos x) (c F), fun F x hF hi => ?_,
    fun F F' x hF hF' _ hi hi' => ?_⟩
  · have hsub := closedSimplex_subset_plBoundary hX hF
    obtain ⟨p, hp⟩ := harc F x hF hi
    have hy : pos x ∈ closedSimplex F := p.source ▸ (hp 0).1
    have hy' : pos (P.partner F x) ∈ closedSimplex F := p.target ▸ (hp 1).1
    simp only
    rw [hstep F hF _ _ ⟨p, hp⟩, mul_assoc,
      hΦ.mul_eq (convex_closedSimplex F) hsub hy hy' (hc F hF)]
  · have hx := hpos x hi.2.1 (isBoundaryEdge_of_incidence hF hi)
    have hy := closedSimplex_mono hi.2.2 hx
    have hy' := closedSimplex_mono hi'.2.2 hx
    have hsub := closedSimplex_subset_plBoundary hX hF
    simp only
    rw [hu F F' hF hF' _ ⟨hy, hy'⟩, mul_assoc, ← mul_assoc (e (pos x) (c F)),
      hΦ.mul_eq (convex_closedSimplex F) hsub hy (hc F hF) hy,
      hΦ.self_eq (convex_closedSimplex F) hsub hy, one_mul]

variable {K' : SimplicialComplex ℝ (Fin T.numVertices → ℝ)}
  {h : (Fin T.numVertices → ℝ) → ℝ} {D : Set (Fin T.numVertices → ℝ)} (C : T.IsDiscCut K' h D)

/-- A potential gives the rim of a disc labels that change along a segment by the value of
its ends. -/
private theorem exists_rimLabel (hpot : HasRimPotential C.pattern u) :
    ∃ Λ : (Fin T.numVertices → ℝ) → G, ∀ {F τ y y'}, T.tetraComplex.IsBoundaryTriangle F →
      τ ∈ C.links F → y ∈ zeroCell K' h τ → y' ∈ zeroCell K' h τ → Λ y' = Λ y * e y y' := by
  classical
  obtain ⟨U, hU, hU'⟩ := hpot
  let HasEnd : Finset (Fin T.numVertices) → Finset (Fin T.numVertices → ℝ) → Prop := fun F τ =>
    ∃ r, T.carrier r ≠ F ∧ ∃ b, b ⊆ τ ∧ C.Joined F b r
  let lab : Finset (Fin T.numVertices) → Finset (Fin T.numVertices → ℝ) → G := fun F τ =>
    if h : HasEnd F τ then U F (C.pointOf h.choose) else 1
  have hinc : ∀ {F a}, T.tetraComplex.IsBoundaryTriangle F → a ∈ C.nodes F → T.carrier a ≠ F →
      C.pattern.IsIncidence F (C.pointOf a) := fun hF ha hne =>
    ⟨hF.1, C.pointOf_mem_edgePoints hF.1 ha hne, (C.mem_nodes.1 ha).2.2⟩
  have hlab : ∀ {F τ b r}, T.tetraComplex.IsBoundaryTriangle F → τ ∈ C.links F → b ⊆ τ →
      C.Joined F b r → T.carrier r ≠ F → lab F τ = U F (C.pointOf r) := by
    intro F τ b r hF hτ hbτ hbr hr
    have hend : HasEnd F τ := ⟨r, hr, b, hbτ, hbr⟩
    simp only [lab, dif_pos hend]
    obtain ⟨hr₀, b₀, hb₀τ, hbr₀⟩ := hend.choose_spec
    have hj := C.joined_trans (C.joined_symm hbr)
      (C.joined_trans (C.joined_of_link hτ hbτ hb₀τ hbr.1 hbr₀.1) hbr₀)
    rcases C.eq_or_eq_endAt hF.1 hr hr₀ hj with e₀ | e₀
    · rw [e₀]
    · have hp : C.pattern.partner F (C.pointOf r) = C.pointOf (C.endAt F r) := by
        show C.pointOf (C.endAt F (C.cellOf (C.pointOf r))) = _
        rw [C.cellOf_pointOf (C.mem_nodes.1 hbr.2.1).1 (C.mem_nodes.1 hbr.2.1).2.1
          (C.card_carrier_of_rim hF.1 hbr.2.1 hr)]
      rw [e₀, ← hp]
      exact hU F _ hF (hinc hF hbr.2.1 hr)
  -- segments with a common point agree there
  have hmeet : ∀ {F F' τ τ' y}, T.tetraComplex.IsBoundaryTriangle F →
      T.tetraComplex.IsBoundaryTriangle F' → τ ∈ C.links F → τ' ∈ C.links F' →
      y ∈ zeroCell K' h τ → y ∈ zeroCell K' h τ' →
      lab F τ * e (c F) y = lab F' τ' * e (c F') y := by
    intro F F' τ τ' y hF hF' hτ hτ' hy hy'
    by_cases hFF : F = F'
    · subst hFF
      refine congrArg (· * _) ?_
      obtain ⟨b, hbτ, hb₂, hbc⟩ := (C.piece.mem_faces.1 (C.mem_links.1 hτ).1).2.1.exists_edge
      obtain ⟨b', hbτ', hb₂', hbc'⟩ := (C.piece.mem_faces.1 (C.mem_links.1 hτ').1).2.1.exists_edge
      have hb := C.mem_nodes_of_link hτ hbτ hb₂ hbc
      have hb' := C.mem_nodes_of_link hτ' hbτ' hb₂' hbc'
      have hbb := C.joined_of_meet hτ hτ' hy hy' hb hbτ hb' hbτ'
      by_cases hend : HasEnd F τ
      · obtain ⟨r, hr, b₁, hb₁τ, hj⟩ := hend
        rw [hlab hF hτ hb₁τ hj hr, hlab hF hτ' hbτ' (C.joined_trans (C.joined_symm hbb)
          (C.joined_trans (C.joined_of_link hτ hbτ hb₁τ hb hj.1) hj)) hr]
      · have hend' : ¬ HasEnd F τ' := fun ⟨r, hr, b₁, hb₁τ', hj⟩ => hend ⟨r, hr, b, hbτ,
          C.joined_trans hbb (C.joined_trans (C.joined_of_link hτ' hbτ' hb₁τ' hb' hj.1) hj)⟩
        simp only [lab, dif_neg hend, dif_neg hend']
    · obtain ⟨ν, hν, hν', hνne, hνne', hντ, hντ', -⟩ :=
        C.exists_rim_of_meet hF.1 hF'.1 hFF hτ hτ' hy hy'
      have hsub := closedSimplex_subset_plBoundary hX hF'
      have hyF := C.convexHull_subset_of_carrier_subset
        (C.piece.mem_faces.1 (C.mem_links.1 hτ).1).1 (C.mem_links.1 hτ).2.2.subset hy.1
      have hyF' := C.convexHull_subset_of_carrier_subset
        (C.piece.mem_faces.1 (C.mem_links.1 hτ').1).1 (C.mem_links.1 hτ').2.2.subset hy'.1
      rw [hlab hF' hτ' hντ' (C.joined_refl hν') hνne', hlab hF hτ hντ (C.joined_refl hν) hνne,
        hU' F F' _ hF hF' hFF (hinc hF hν hνne) (hinc hF' hν' hνne'),
        hu F F' hF hF' y ⟨hyF, hyF'⟩, mul_assoc (U F (C.pointOf ν)), mul_assoc (e (c F) y),
        hΦ.mul_eq (convex_closedSimplex F') hsub hyF' (hc F' hF') hyF',
        hΦ.self_eq (convex_closedSimplex F') hsub hyF', mul_one]
  let Λ : (Fin T.numVertices → ℝ) → G := fun y =>
    if h' : ∃ F τ, T.tetraComplex.IsBoundaryTriangle F ∧ τ ∈ C.links F ∧ y ∈ zeroCell K' h τ
    then lab h'.choose h'.choose_spec.choose * e (c h'.choose) y else 1
  have hΛ : ∀ {F τ y}, T.tetraComplex.IsBoundaryTriangle F → τ ∈ C.links F →
      y ∈ zeroCell K' h τ → Λ y = lab F τ * e (c F) y := by
    intro F τ y hF hτ hy
    have h' : ∃ F τ, T.tetraComplex.IsBoundaryTriangle F ∧ τ ∈ C.links F ∧ y ∈ zeroCell K' h τ :=
      ⟨F, τ, hF, hτ, hy⟩
    obtain ⟨hF', hτ', hy'⟩ := h'.choose_spec.choose_spec
    simp only [Λ, dif_pos h']
    exact hmeet hF' hF hτ' hτ hy' hy
  refine ⟨Λ, fun {F τ y y'} hF hτ hy hy' => ?_⟩
  have hmem : ∀ {z}, z ∈ zeroCell K' h τ → z ∈ closedSimplex F := fun hz =>
    C.convexHull_subset_of_carrier_subset (C.piece.mem_faces.1 (C.mem_links.1 hτ).1).1
      (C.mem_links.1 hτ).2.2.subset hz.1
  rw [hΛ hF hτ hy', hΛ hF hτ hy, mul_assoc, hΦ.mul_eq (convex_closedSimplex F)
    (closedSimplex_subset_plBoundary hX hF) (hc F hF) (hmem hy) (hmem hy')]

omit hc hu in
/-- Along a path in the rim the value follows the labels. -/
private theorem eq_inv_mul_of_rimLabel {Λ : (Fin T.numVertices → ℝ) → G}
    (hstep : ∀ {F τ y y'}, T.tetraComplex.IsBoundaryTriangle F → τ ∈ C.links F →
      y ∈ zeroCell K' h τ → y' ∈ zeroCell K' h τ → Λ y' = Λ y * e y y')
    {a b : plBoundary 3 T.geometricComplex.space} (p : Path a b)
    (hpD : ∀ t, (p t : Fin T.numVertices → ℝ) ∈ D) : Φ p = (Λ a)⁻¹ * Λ b := by
  let Q : I → G := fun t => Φ (p.subpath 0 t) * (Λ (p t))⁻¹
  have hQ : IsLocallyConstant Q := (IsLocallyConstant.iff_eventually_eq Q).2 fun t => by
    let y : Fin T.numVertices → ℝ := p t
    have hcont : Continuous fun s => (p s : Fin T.numVertices → ℝ) :=
      continuous_subtype_val.comp p.continuous
    have h₁ : ∀ᶠ s in 𝓝 t, ∀ F ∈ T.tetraComplex.triangles,
        (p s : Fin T.numVertices → ℝ) ∈ closedSimplex F → y ∈ closedSimplex F := by
      refine (eventually_all_finset _).2 fun F _ => ?_
      by_cases hyF : y ∈ closedSimplex F
      · exact .of_forall fun _ _ => hyF
      · filter_upwards [((isClosed_closedSimplex F).preimage hcont).isOpen_compl.mem_nhds hyF]
          with s hs h using absurd h hs
    have h₂ : ∀ᶠ s in 𝓝 t, ∀ τ ∈ C.piece.faces,
        (p s : Fin T.numVertices → ℝ) ∈ zeroCell K' h τ → y ∈ zeroCell K' h τ := by
      refine (eventually_all_finset _).2 fun τ hτ => ?_
      by_cases hyτ : y ∈ zeroCell K' h τ
      · exact .of_forall fun _ _ => hyτ
      · filter_upwards [((isClosed_zeroCell C.piece.finite
          (C.piece.mem_faces.1 hτ).1).preimage hcont).isOpen_compl.mem_nhds hyτ]
          with s hs h using absurd h hs
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (h₁.and h₂)
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    have hnear : ∀ r ∈ uIcc t s, r ∈ Metric.ball t δ := fun r hr => by
      have hr' : (r : ℝ) ∈ uIcc (t : ℝ) s := by
        rcases Set.mem_uIcc.1 hr with h' | h'
        exacts [Set.mem_uIcc.2 (.inl h'), Set.mem_uIcc.2 (.inr h')]
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs ⊢
      exact (abs_sub_left_of_mem_uIcc hr').trans_lt hs
    let W : Set (Fin T.numVertices → ℝ) :=
      ⋃ F ∈ {F | T.tetraComplex.IsBoundaryTriangle F ∧ y ∈ closedSimplex F}, closedSimplex F
    have hW : StarConvex ℝ y W := starConvex_iUnion fun F => starConvex_iUnion fun hF =>
      (convex_closedSimplex F).starConvex hF.2
    have hWB : W ⊆ plBoundary 3 T.geometricComplex.space :=
      iUnion₂_subset fun F hF => closedSimplex_subset_plBoundary hX hF.1
    have hin : ∀ r ∈ Metric.ball t δ, (p r : Fin T.numVertices → ℝ) ∈ W := fun r hr => by
      obtain ⟨τ, ⟨F, hF, hτ⟩, hrτ⟩ := C.mem_rim_iff.1 ⟨hpD r, (p r).2⟩
      have hrF := C.convexHull_subset_of_carrier_subset
        (C.piece.mem_faces.1 (C.mem_links.1 hτ).1).1 (C.mem_links.1 hτ).2.2.subset hrτ.1
      exact mem_iUnion₂.2 ⟨F, ⟨hF, (hball hr).1 F hF.1 hrF⟩, hrF⟩
    have hval : Φ (p.subpath t s) = e y (p s) :=
      hΦ.eq_of_starConvex hWB _ hW fun r => by
        obtain ⟨r', hr', he⟩ := (p.range_subpath t s).subset (mem_range_self r)
        exact he ▸ hin r' (hnear r' hr')
    obtain ⟨τ, ⟨F, hF, hτ⟩, hsτ⟩ := C.mem_rim_iff.1 ⟨hpD s, (p s).2⟩
    have hyτ : y ∈ zeroCell K' h τ := (hball hs).2 τ (C.mem_links.1 hτ).1 hsτ
    show Φ (p.subpath 0 s) * (Λ (p s))⁻¹ = Φ (p.subpath 0 t) * (Λ y)⁻¹
    rw [← hΦ.eq_of_homotopic ⟨Path.Homotopy.subpathTransSubpath p 0 t s⟩, hΦ.map_trans, hval,
      hstep hF hτ hyτ hsτ, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  have h01 : Q 1 = Q 0 := hQ.apply_eq_of_preconnectedSpace 1 0
  simp only [Q, Path.subpath_self, hΦ.map_refl, Path.subpath_zero_one, hΦ.map_cast,
    p.source, p.target, one_mul] at h01
  exact mul_inv_eq_iff_eq_mul.1 h01

/-- A potential of the pattern of a disc makes the loops of its rim null in the boundary. -/
private theorem nullhomotopic_of_hasRimPotential (hpot : HasRimPotential C.pattern u)
    (γ : C(Circle, plBoundary 3 T.geometricComplex.space))
    (hγ : ∀ z, (γ z : Fin T.numVertices → ℝ) ∈ D) : γ.Nullhomotopic := by
  obtain ⟨Λ, hΛ⟩ := exists_rimLabel hX hΦ hc hu C hpot
  refine (FundamentalGroup.circleLoop_homotopic_refl_iff γ).1 (hΦ.homotopic_refl _ ?_)
  rw [eq_inv_mul_of_rimLabel hX hΦ C hΛ _ fun t => hγ _, inv_mul_cancel]

end Transition

variable (T)

open scoped Classical in
/-- The boundary of a triangulated piecewise-linear three-manifold has transitions between its
triangles, in a group, for which the rims of a pattern have a potential when they lie in a set
with loops null in the boundary, and a potential of the pattern of a disc makes the loops of its
rim null there. -/
theorem exists_rimTransition (hX : IsPLManifoldSet 3 T.geometricComplex.space) :
    ∃ (G : Type) (_ : Group G) (u : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → G),
      (∀ F F', u F F' * u F' F = 1) ∧
      (∀ (P : T.tetraComplex.Pattern) (pos : Finset (Fin T.numVertices) × ℤ → Fin T.numVertices → ℝ)
        (S : Set (plBoundary 3 T.geometricComplex.space)),
        (∀ x ∈ P.pts, T.tetraComplex.IsBoundaryEdge x.1 → pos x ∈ closedSimplex x.1) →
        (∀ F x, T.tetraComplex.IsBoundaryTriangle F → P.IsIncidence F x →
          JoinedIn (closedSimplex F ∩ Subtype.val '' S) (pos x) (pos (P.partner F x))) →
        (∀ (x : S) (γ : Path x x), (γ.map continuous_subtype_val).Homotopic (Path.refl x.1)) →
        HasRimPotential P u) ∧
      ∀ (K' : Geometry.SimplicialComplex ℝ (Fin T.numVertices → ℝ))
        (h : (Fin T.numVertices → ℝ) → ℝ) (D : Set (Fin T.numVertices → ℝ))
        (C : T.IsDiscCut K' h D), HasRimPotential C.pattern u →
        ∀ γ : C(Circle, plBoundary 3 T.geometricComplex.space),
          (∀ z, (γ z : Fin T.numVertices → ℝ) ∈ D) → γ.Nullhomotopic := by
  obtain ⟨Φ, e, hΦ⟩ := exists_pathValue (plBoundary 3 T.geometricComplex.space)
  let c : Finset (Fin T.numVertices) → Fin T.numVertices → ℝ := fun F =>
    if h : F.Nonempty then unitVertex h.choose else 0
  have hc : ∀ F, T.tetraComplex.IsBoundaryTriangle F → c F ∈ closedSimplex F := fun F hF => by
    have hne : F.Nonempty :=
      Finset.card_pos.1 (by rw [TetraComplex.card_of_mem_triangles hF.1]; omega)
    simp only [c, dif_pos hne]
    exact unitVertex_mem hne.choose_spec
  let u : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) →
      (∀ x : plBoundary 3 T.geometricComplex.space,
        FundamentalGroup (plBoundary 3 T.geometricComplex.space) x) := fun F F' =>
    if h : T.tetraComplex.IsBoundaryTriangle F ∧ T.tetraComplex.IsBoundaryTriangle F' ∧
        (closedSimplex F ∩ closedSimplex F').Nonempty
    then e (c F) h.2.2.choose * e h.2.2.choose (c F') else 1
  have hu : ∀ F F', T.tetraComplex.IsBoundaryTriangle F → T.tetraComplex.IsBoundaryTriangle F' →
      ∀ p ∈ closedSimplex F ∩ closedSimplex F', u F F' = e (c F) p * e p (c F') := by
    intro F F' hF hF' p hp
    have h : T.tetraComplex.IsBoundaryTriangle F ∧ T.tetraComplex.IsBoundaryTriangle F' ∧
        (closedSimplex F ∩ closedSimplex F').Nonempty := ⟨hF, hF', p, hp⟩
    simp only [u, dif_pos h]
    obtain ⟨hq, hq'⟩ := h.2.2.choose_spec
    rw [← hΦ.mul_eq (convex_closedSimplex F) (closedSimplex_subset_plBoundary hX hF) (hc F hF)
        hp.1 hq, mul_assoc, hΦ.mul_eq (convex_closedSimplex F')
        (closedSimplex_subset_plBoundary hX hF') hp.2 hq' (hc F' hF')]
  refine ⟨_, inferInstance, u, fun F F' => ?_,
    fun P pos S => hasRimPotential_of_null hX hΦ hc hu P,
    fun K' h D C => nullhomotopic_of_hasRimPotential hX hΦ hc hu C⟩
  by_cases h : T.tetraComplex.IsBoundaryTriangle F ∧ T.tetraComplex.IsBoundaryTriangle F' ∧
      (closedSimplex F ∩ closedSimplex F').Nonempty
  · obtain ⟨hF, hF', p, hp, hp'⟩ := h
    have hsub' := closedSimplex_subset_plBoundary hX hF'
    rw [hu F F' hF hF' p ⟨hp, hp'⟩, hu F' F hF' hF p ⟨hp', hp⟩, mul_assoc (e (c F) p),
      ← mul_assoc (e p (c F')), hΦ.mul_eq (convex_closedSimplex F') hsub' hp' (hc F' hF') hp',
      hΦ.self_eq (convex_closedSimplex F') hsub' hp', one_mul,
      hΦ.mul_eq (convex_closedSimplex F) (closedSimplex_subset_plBoundary hX hF) (hc F hF) hp
        (hc F hF),
      hΦ.self_eq (convex_closedSimplex F) (closedSimplex_subset_plBoundary hX hF) (hc F hF)]
  · have h' : ¬ (T.tetraComplex.IsBoundaryTriangle F' ∧ T.tetraComplex.IsBoundaryTriangle F ∧
        (closedSimplex F' ∩ closedSimplex F).Nonempty) := fun ⟨a, b, hn⟩ =>
      h ⟨b, a, inter_comm _ _ ▸ hn⟩
    simp only [u, dif_neg h, dif_neg h', one_mul]

end NormalSurfaces.Haken.Hierarchy

end
