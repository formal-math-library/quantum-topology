/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.EarContract
import Canon.Lemmas.Skein.Closure.EndNumbering
import Canon.Lemmas.Skein.MullerBasisProof.Class.Closed
import Canon.Lemmas.Skein.MullerBasisProof.Class.Closing
import Canon.Lemmas.Skein.MullerBasisProof.Class.Crossings

/-!
# The class of a vertical diagram is read off the curves which close it

Let `P` be a closure pattern of a labelling of the sides of finitely many ideal triangles, with
glued space `S`, and `s` states of the strands.  One linear map `Φ` from the skein algebra of the
thickened closure to the stated skein module of `S` sends the class of the curves which close a
vertical diagram `T` of `S` in the fans (`Surface.ClosurePattern.IsClosing`) to the class of `T`,
when the ends of `T` on every boundary side are numbered by decreasing height and have the
states `s` of their strands.  So the class of `T` depends only on `P`, `s` and the class of these
curves.

The map `Φ` is the passage from the skein algebra to the stated skein module, followed by the
cut map along the wall of the fans and the contraction of the fans by the ear forms of `s`.  The
vertical bands over the closing curves, at heights which order the ends on every side of a
triangle of a fan as the strands, are cut into the diagram, up to the heights, and into words of
corner generators, on which the ear forms keep only the states `s`.

## Main statements

* `Surface.ClosurePattern.IsClosing.preimage_proj`: the bands over the closing curves cut
  along the wall.
* `Surface.ClosurePattern.exists_linearMap_forall_mk_eq_apply_curveClass`: the map `Φ`.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [hs₀ : Fact (SideLeTwo side₀)]
  {P : ClosurePattern side₀} {n m N : ℕ} {e : Fin m × Bool ≃ P.End}
  {δ : Fin n → ℝ → IdealRealization side₀} {α : Fin m → ℝ → IdealRealization side₀}
  {γ : Fin N → ℝ → IdealRealization P.side} {β : P.StrandArc → ℝ → ModelTriangle.{u}}

namespace IsClosing

/-- A point of the surface over the closing curves, in the bands of given heights. -/
theorem mem_bandSystemSet_incl (hC : P.IsClosing e δ α γ β) (g : IdealRealization P.side → ℝ)
    (p : IdealRealization side₀ × ℝ) :
    p ∈ bandSystemSet (fun i => verticalBand (δ i) ((g ∘ P.incl) ∘ δ i) 1)
        (fun k => verticalBand (α k) ((g ∘ P.incl) ∘ α k) 1) ↔
      P.incl p.1 ∈ ⋃ i, range (γ i) ∧ |p.2 - g (P.incl p.1)| ≤ 1 := by
  rw [bandSystemSet, Set.mem_union, mem_bandSet_verticalBand_comp,
    mem_arcBandSet_verticalBand_comp, ← or_and_right, ← Set.mem_union, ← hC.preimage_incl]
  rfl

/-- A point of a triangle of a fan over the closing curves, in the bands of given heights. -/
theorem mem_bandSystemSet_ear (hC : P.IsClosing e δ α γ β) (g : IdealRealization P.side → ℝ)
    (y : P.Ear) (p : ModelTriangle.{u} × ℝ) :
    p ∈ bandSystemSet (fun i : Fin 0 => i.elim0)
        (fun k => verticalBand (β ⟨y, P.strandEquiv y k⟩)
          ((g ∘ P.proj ∘ P.earMap y) ∘ β ⟨y, P.strandEquiv y k⟩) 1) ↔
      P.proj (P.earMap y p.1) ∈ ⋃ i, range (γ i) ∧ |p.2 - g (P.proj (P.earMap y p.1))| ≤ 1 := by
  rw [bandSystemSet_elim0, mem_arcBandSet_verticalBand_comp, ← hC.preimage_ear y]
  rfl

/-- **The bands over the closing curves, cut along the wall.**  A tangle of the cut closure
whose part in the surface consists of the bands over `δ` and `α` and whose parts in the triangles
of the fans are the bands over `β`, all at the heights read off `g`, sweeps out the preimage of
the bands over the closing curves at these heights. -/
theorem preimage_proj (hC : P.IsClosing e δ α γ β) (g : IdealRealization P.side → ℝ)
    (U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side))
    (hU : U.1.1 = {p | p.1 ∈ ⋃ i, range (γ i) ∧ |p.2 - g p.1| ≤ 1})
    {B : Set (IdealRealization P.cutSide × ℝ)}
    (hB₀ : Prod.map P.cutIncl (id : ℝ → ℝ) ⁻¹' B =
      bandSystemSet (fun i => verticalBand (δ i) ((g ∘ P.incl) ∘ δ i) 1)
        fun k => verticalBand (α k) ((g ∘ P.incl) ∘ α k) 1)
    (hBE : ∀ y, Prod.map (P.earMap y) (id : ℝ → ℝ) ⁻¹' B =
      bandSystemSet (fun i : Fin 0 => i.elim0) fun k => verticalBand (β ⟨y, P.strandEquiv y k⟩)
        ((g ∘ P.proj ∘ P.earMap y) ∘ β ⟨y, P.strandEquiv y k⟩) 1) :
    B = Prod.map P.proj id ⁻¹' U.1.1 := by
  ext ⟨z, h⟩
  rw [hU]
  rcases P.mem_range_cutIncl_or z with ⟨w, rfl⟩ | ⟨y, w, rfl⟩
  · have h1 : (P.cutIncl w, h) ∈ B ↔ _ := (Set.ext_iff.1 hB₀ (w, h)).trans
      (hC.mem_bandSystemSet_incl g (w, h))
    rw [h1]
    simp only [mem_preimage, Prod.map, id, mem_ofPred_eq, P.proj_cutIncl]
  · have h1 : (P.earMap y w, h) ∈ B ↔ _ := (Set.ext_iff.1 (hBE y) (w, h)).trans
      (hC.mem_bandSystemSet_ear g y (w, h))
    rw [h1]
    rfl

/-- The bands over the strands of a triangle of a fan, at heights with the levels of their
crossings at the ends, form a boundary tangle. -/
theorem isTangleParam_ear (hC : P.IsClosing e δ α γ β) {g : IdealRealization P.side → ℝ}
    (hg : ∀ q, g (P.proj (P.endBase α β q)) = P.crossingLevel (P.endCrossing e q)) (y : P.Ear)
    (hgsm : ∀ k, ContDiffOn ℝ ∞ ((g ∘ P.proj ∘ P.earMap y) ∘ β ⟨y, P.strandEquiv y k⟩)
      (Icc 0 1)) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u}) (fun i : Fin 0 => i.elim0)
      fun k => verticalBand (β ⟨y, P.strandEquiv y k⟩)
        ((g ∘ P.proj ∘ P.earMap y) ∘ β ⟨y, P.strandEquiv y k⟩) 1 := by
  have hS := hC.isLoopArcSystem_ear y
  refine isTangleParam_verticalBand_of_ends one_pos hS.contMDiffOn hS.mfderivWithin_ne_zero
    hgsm hS.eq_imp hS.mem_boundary_iff hS.end_mem fun p q hpq hc => ?_
  have hv : ∀ p : Fin (P.num y.1 - (y.2 : ℕ)) × Bool,
      ((g ∘ P.proj ∘ P.earMap y) ∘ β ⟨y, P.strandEquiv y p.1⟩) (endParam p.2) =
        P.crossingLevel (P.endCrossing e (Sum.inr ⟨y, P.strandEquiv y p.1⟩, p.2)) :=
    fun p => hg (Sum.inr ⟨y, P.strandEquiv y p.1⟩, p.2)
  have hside : P.strandSide (⟨y, P.strandEquiv y p.1⟩, p.2) =
      P.strandSide (⟨y, P.strandEquiv y q.1⟩, q.2) := hC.strandSide_eq_of_component hc
  rw [hv, hv]
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · have h1 := crossingLevel_lt_of_side_eq (e := e) hside hlt
    rw [abs_of_neg (by linarith)]
    linarith
  · refine absurd (Prod.ext heq ?_) hpq
    rw [heq] at hside
    revert hside
    generalize p.2 = b
    generalize q.2 = b'
    cases b <;> cases b' <;> simp only [strandSide, Bool.false_eq_true, if_true, if_false] <;>
      intro h <;>
      first
      | rfl
      | trivial
      | (split_ifs at h <;> exact absurd h (by decide))
  · have h1 := crossingLevel_lt_of_side_eq (e := e) hside.symm hgt
    rw [abs_of_pos (by linarith)]
    linarith

end IsClosing

variable (P) [Finite F]

/-- **The class of a vertical diagram is read off the class of the closing curves.**  Let `P` be
a closure pattern and `s` states of its strands.  There is a linear map `Φ` from the skein
algebra of the thickened closure to the stated skein module of the surface such that: if the
curves `γ` close the closed curves `δ` and arcs `α` of the surface in the fans of `P`, and `T`
is a boundary tangle of vertical bands over `δ` and `α` in which on every boundary side the ends
are numbered by decreasing height and the end `q` has the state `s (e q)`, then the class of `T`
is `Φ` of the class of the curves `γ`. -/
theorem exists_linearMap_forall_mk_eq_apply_curveClass [T2Space (IdealRealization P.side)]
    (hsurj : ∀ e, ∃ f k, side₀ f k = e) (R : Type*) [CommRing R] (r : Rˣ) (s : P.End → ℤˣ) :
    ∃ Φ : SkeinModule (thickenedOrientation (orientation (side := P.side))) R (r ^ 2) →ₗ[R]
        StatedSkein (orientation (side := side₀)) R r,
      ∀ {n m N : ℕ} {e : Fin m × Bool ≃ P.End} {δ : Fin n → ℝ → IdealRealization side₀}
        {α : Fin m → ℝ → IdealRealization side₀} {γ : Fin N → ℝ → IdealRealization P.side}
        {β : P.StrandArc → ℝ → ModelTriangle.{u}}, P.IsClosing e δ α γ β →
      ∀ {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ}, 0 < ρ →
        (∀ i, ContDiff ℝ ∞ (ζ i)) → (∀ i, Function.Periodic (ζ i) 1) →
        (∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1)) →
      ∀ h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
          (fun i => verticalBand (δ i) (ζ i) ρ) (fun k => verticalBand (α k) (η k) ρ),
        (∀ q q' : Fin m × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
          η q'.1 (endParam q'.2) < η q.1 (endParam q.2)) →
        StatedSkein.mk (orientation (side := side₀)) R r
            (StatedTangle.ofParam h fun k b => s (e (k, b))) =
          Φ (curveClass (orientation (side := P.side)) R (r ^ 2) (⋃ i, range (γ i))) := by
  classical
  have := Fintype.ofFinite (BoundarySide side₀)
  have := Fintype.ofFinite P.Ear
  have := (P.triangulation hsurj).secondCountableTopology
  have := (P.cutTriangulation hsurj).t2Space
  have := ModelTriangle.triangulation.{u}.t2Space
  have : BoundarylessManifold (𝓡∂ 2) (IdealRealization P.side) :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 P.boundary_eq_empty
  obtain ⟨r₀, hincl⟩ := P.exists_isSummand_cutIncl
  choose rE hear using P.exists_isSummand_earMap
  obtain ⟨θ, hθ, -⟩ := (P.isWallCut hsurj).existsUnique_linearMap_finsum_lifts (R := R) (r := r)
  obtain ⟨ψ, hψ⟩ := exists_isCornerArcPresentation.{u} R r
  obtain ⟨Λ, hΛ⟩ := P.exists_earForms R r ψ s
  obtain ⟨Cm, hCm⟩ := StatedSkein.exists_linearMap_smul_boundaryPart
    (orientation (side := P.cutSide)) (orientation (side := side₀))
    ModelTriangle.orientation.{u} R r hincl hear P.mem_range_cutIncl_or
    P.disjoint_range_cutIncl_earMap (fun y y' hyy' => P.disjoint_range_earMap hyy') Λ
  obtain ⟨Ψ, hΨ⟩ :=
    Skein.exists_linearMap_forall_mk_eq_apply_curveClass (orientation (side := P.side)) R r
  refine ⟨Cm ∘ₗ θ ∘ₗ Ψ, fun {n m N e δ α γ β} hC {ζ η ρ} hρ hζ hζp hη h hheight => ?_⟩
  obtain ⟨g, hg, hgv⟩ := hC.exists_contMDiff_crossingLevel hsurj
  have hγ := hC.isCurveSystem
  -- the bands over the closing curves
  have hb := isBandFamily_verticalBand_comp hγ.contMDiff hγ.periodic hγ.mfderiv_ne_zero hγ.eq_imp
    hg 1
  have hUpar := isTangleParam_of_isBandFamily (X := (𝓡∂ 2).boundary (IdealRealization P.side))
    hb (fun j : Fin 0 => j.elim0)
  obtain ⟨U, hU⟩ : ∃ U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side),
      U.1.1 = {p | p.1 ∈ ⋃ i, range (γ i) ∧ |p.2 - g p.1| ≤ 1} := by
    refine ⟨StatedTangle.ofParam hUpar fun j _ => j.elim0, ?_⟩
    change bandSystemSet _ _ = _
    rw [bandSystemSet_fin_zero_right]
    have he : (fun i => verticalBand (γ i) (fun t => 1 * g (γ i t)) 1) =
        fun i => verticalBand (γ i) (g ∘ γ i) 1 := by
      funext i
      simp [Function.comp_def]
    rw [he]
    ext p
    exact mem_bandSet_verticalBand_comp
  -- the parts in the surface and in the fans
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ P.incl := by
    have h1 : P.incl = P.proj ∘ P.cutIncl := funext fun z => (P.proj_cutIncl z).symm
    rw [h1]
    exact (P.isWallCut hsurj).isCutMap.contMDiff.comp hincl.contMDiff
  have hsmE : ∀ y, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (P.proj ∘ P.earMap y) := fun y =>
    (P.isWallCut hsurj).isCutMap.contMDiff.comp (hear y).contMDiff
  have hζ₁ : ∀ i, ContDiff ℝ ∞ ((g ∘ P.incl) ∘ δ i) := fun i =>
    contMDiff_iff_contDiff.1 ((hg.comp hsm).comp (hC.isLoopArcSystem.isCurveSystem.contMDiff i))
  have hζp₁ : ∀ i, Function.Periodic ((g ∘ P.incl) ∘ δ i) 1 := fun i t => by
    simp only [Function.comp_apply, hC.isLoopArcSystem.isCurveSystem.periodic i t]
  have hη₁ : ∀ k, ContDiffOn ℝ ∞ ((g ∘ P.incl) ∘ α k) (Icc 0 1) := fun k =>
    contMDiffOn_iff_contDiffOn.1
      ((hg.comp hsm).comp_contMDiffOn (hC.isLoopArcSystem.contMDiffOn k))
  have hηE : ∀ y k, ContDiffOn ℝ ∞ ((g ∘ P.proj ∘ P.earMap y) ∘ β ⟨y, P.strandEquiv y k⟩)
      (Icc 0 1) := fun y k =>
    contMDiffOn_iff_contDiffOn.1
      ((hg.comp (hsmE y)).comp_contMDiffOn ((hC.isLoopArcSystem_ear y).contMDiffOn k))
  have hlevel : ∀ q : Fin m × Bool,
      ((g ∘ P.incl) ∘ α q.1) (endParam q.2) = -3 * ((e q).2 : ℕ) := by
    intro q
    have h1 := hgv (Sum.inl q.1, q.2)
    simp only [endBase, P.proj_cutIncl] at h1
    exact h1
  have hnum : ∀ q q' : Fin m × Bool, q ≠ q' →
      connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀)) (α q.1 (endParam q.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀))
          (α q'.1 (endParam q'.2)) →
      (e q).1 = (e q').1 ∧ ((e q).2 : ℕ) ≠ (e q').2 := by
    intro q q' hne hc
    rw [connectedComponentIn_boundary_eq_sideSet hsurj (hC.mem_sideSet q),
      connectedComponentIn_boundary_eq_sideSet hsurj (hC.mem_sideSet q')] at hc
    have hb' : (e q).1 = (e q').1 := eq_of_mem_sideSet (hC.mem_sideSet q) (hc ▸ hC.mem_sideSet q)
    exact ⟨hb', fun h2 => hne (e.injective (end_ext hb' h2))⟩
  have hS₁ := hC.isLoopArcSystem.isTangleParam one_pos hζ₁ hζp₁ hη₁ fun q q' hne hc => by
    obtain ⟨-, h2⟩ := hnum q q' hne hc
    rw [hlevel, hlevel]
    rcases lt_or_gt_of_ne h2 with hlt | hlt
    · have : ((e q).2 : ℝ) + 1 ≤ ((e q').2 : ℕ) := by exact_mod_cast hlt
      rw [abs_of_pos (by linarith)]
      linarith
    · have : ((e q').2 : ℝ) + 1 ≤ ((e q).2 : ℕ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith
  have hE₁ := fun y => hC.isTangleParam_ear hgv y (hηE y)
  obtain ⟨n', m', c', a', h', Φ₁, hA, hB, hparts⟩ :=
    hincl.exists_isTangleParam_sigma (L := ℤˣ) hear P.disjoint_range_cutIncl_earMap
      (fun y y' hyy' => P.disjoint_range_earMap hyy') hS₁ hE₁
  -- the rectangles, numbered by the arcs and the strands
  obtain ⟨Ξ, hΞl, hΞr⟩ : ∃ Ξ : Fin m' ≃ Fin m ⊕ P.StrandArc,
      (∀ k, Ξ (Φ₁.symm (Sum.inl k)) = Sum.inl k) ∧
      ∀ y k, Ξ (Φ₁.symm (Sum.inr ⟨y, k⟩)) = Sum.inr ⟨y, P.strandEquiv y k⟩ :=
    ⟨Φ₁.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight P.strandEquiv)),
      fun k => by simp, fun y k => by simp⟩
  have hend : ∀ q : Fin m' × Bool, (a' q.1 (endParam q.2, 0)).1 = P.endBase α β (Ξ q.1, q.2) ∧
      (a' q.1 (endParam q.2, 0)).2 =
        g (P.proj (a' q.1 (endParam q.2, 0)).1) := by
    rintro ⟨k, b⟩
    obtain ⟨x, rfl⟩ := Φ₁.symm.surjective k
    rcases x with k | ⟨y, k⟩
    · rw [hA, hΞl]
      refine ⟨rfl, ?_⟩
      change g (P.incl (α k (endParam b))) + 1 * 0 = g (P.proj (P.cutIncl (α k (endParam b))))
      rw [P.proj_cutIncl]
      ring
    · rw [hB, hΞr]
      refine ⟨rfl, ?_⟩
      change g (P.proj (P.earMap y _)) + 1 * 0 = g (P.proj (P.earMap y _))
      ring
  obtain ⟨cr, hcr⟩ : ∃ cr : Fin m' × Bool → P.Crossing,
      ∀ q, cr q = P.endCrossing e (Ξ q.1, q.2) := ⟨_, fun _ => rfl⟩
  have hpair : ∀ x : P.Crossing, ∃ q q', q ≠ q' ∧ cr q = x ∧ cr q' = x ∧
      ∀ q'', cr q'' = x → q'' = q ∨ q'' = q' := by
    intro x
    obtain ⟨q, q', hne, hq, hq', huniq⟩ := P.exists_endCrossing_eq e x
    refine ⟨(Ξ.symm q.1, q.2), (Ξ.symm q'.1, q'.2), fun hqq' => hne ?_, ?_, ?_, fun q'' h'' => ?_⟩
    · exact Prod.ext (Ξ.symm.injective (Prod.mk.inj hqq').1) (Prod.mk.inj hqq').2
    · rw [hcr, Ξ.apply_symm_apply]
      exact hq
    · rw [hcr, Ξ.apply_symm_apply]
      exact hq'
    · rw [hcr] at h''
      rcases huniq _ h'' with hh | hh
      · left
        rw [← hh]
        simp
      · right
        rw [← hh]
        simp
  have hBset : bandSystemSet c' a' = Prod.map P.proj id ⁻¹' U.1.1 := by
    refine hC.preimage_proj g U hU ?_ fun y => ?_
    · exact congrArg (fun T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀) => T.1.1)
        (hparts fun _ _ => (1 : ℤˣ)).1
    · exact congrArg (fun T : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u} => T.1.1)
        ((hparts fun _ _ => (1 : ℤˣ)).2 y)
  have hsum := (P.isWallCut hsurj).apply_mk_eq_finsum_crossings P.boundary_eq_empty h' U hBset
    cr hpair (fun q q' hqq => by
      rw [(hend q).1, (hend q').1]
      exact hC.proj_endBase_eq (by rw [← hcr, ← hcr]; exact hqq))
    (fun q => (hend q).2) θ hθ
  -- the parts in the fans are the words of the strands
  have hfan : ∀ κ : P.Crossing → ℤˣ,
      ∏ y, Λ y (StatedSkein.mk _ R r
        ((StatedTangle.ofParam h' fun k b => κ (cr (k, b))).boundaryPart (hear y))) =
      @ite R (κ = P.stateOf s) (Classical.propDecidable _) 1 0 := by
    intro κ
    refine hΛ κ _ (fun x => ?_) fun b => ?_
    · rw [(hparts _).2 (P.earOf x)]
      obtain ⟨b, j⟩ := x
      have hT : IsStatedArcFamily
          (StatedTangle.ofParam (hE₁ (P.earOf ⟨b, j⟩))
            fun k b' => κ (cr (Φ₁.symm (Sum.inr ⟨P.earOf ⟨b, j⟩, k⟩), b')))
          (fun k => β ⟨P.earOf ⟨b, j⟩, P.strandEquiv _ k⟩)
          (fun k => (g ∘ P.proj ∘ P.earMap (P.earOf ⟨b, j⟩)) ∘
            β ⟨P.earOf ⟨b, j⟩, P.strandEquiv _ k⟩) 1
          (fun k b' => κ (cr (Φ₁.symm (Sum.inr ⟨P.earOf ⟨b, j⟩, k⟩), b'))) :=
        ⟨one_pos, (hC.isLoopArcSystem_ear _).contMDiffOn,
          (hC.isLoopArcSystem_ear _).mfderivWithin_ne_zero, hηE _,
          (hC.isLoopArcSystem_ear _).eq_imp, hE₁ _, rfl⟩
      rw [hT.mk_eq_wordProd r hψ (a := fun k => P.strandSide (⟨_, P.strandEquiv _ k⟩, false))
        (b := fun k => P.strandSide (⟨_, P.strandEquiv _ k⟩, true))
        (fun k => by
          simp only [strandSide, Bool.false_eq_true, if_true, if_false]
          split_ifs <;> decide)
        (fun k => hC.mem_edgeSet _ false) (fun k => hC.mem_edgeSet _ true)
        (fun p q hc hlt => by
          have h1 :=
            IsClosing.crossingLevel_lt_of_side_eq (e := e) (hC.strandSide_eq_of_component hc) hlt
          rw [← hgv, ← hgv] at h1
          change g (P.proj (P.earMap _ _)) < g (P.proj (P.earMap _ _))
          simp only [endBase] at h1
          linarith),
        ← P.wordProd_earGen _ r κ ⟨b, j⟩]
      refine congrArg (fun l : List TriangleGen => ψ (TriangleAlgebra.wordProd _ r l.reverse))
        (congrArg List.ofFn (funext fun k => ?_))
      rw [hcr, hcr, hΞr]
      change arcGen 2 _ (κ (P.baseCrossing (P.earOf ⟨b, j⟩) (P.strandEquiv _ k).1))
        (κ (P.exitCrossing (P.earOf ⟨b, j⟩) (P.strandEquiv _ k).1 (P.strandEquiv _ k).2)) = _
      rw [P.baseCrossing_earOf κ ⟨b, j⟩]
      refine Eq.trans (congrArg (fun c => arcGen 2 c _ _) ?_)
        (P.arcGen_baseState κ b j (P.strandEquiv (P.earOf ⟨b, j⟩) k).1
          (P.strandEquiv (P.earOf ⟨b, j⟩) k).2)
      have hle : (j : ℕ) ≤ ((P.strandEquiv (P.earOf ⟨b, j⟩) k).1 : Fin (P.num b)) :=
        (P.strandEquiv (P.earOf ⟨b, j⟩) k).2
      simp only [strandSide, if_true, earOf, Fin.val_castSucc] at hle ⊢
      split_ifs <;> first | rfl | omega
    · rw [(hparts _).2 (P.cap b)]
      refine StatedTangle.eq_empty_of_fst_eq_empty ?_
      have hemp : IsEmpty (Fin (P.num (P.cap b).1 - ((P.cap b).2 : ℕ))) :=
        ⟨fun k => by have := k.2; simp at this⟩
      simp [bandSystemSet, bandSet, arcBandSet]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hΨ hγ g hg U hU,
    P.contract_cut_eq_mk hCm s hfan hsum, (hparts _).1]
  -- the part in the surface is the diagram, up to the heights
  have hstate : (fun k => fun b => P.stateOf s (cr (Φ₁.symm (Sum.inl k), b))) =
      fun k b => s (e (k, b)) := by
    funext k b
    rw [hcr, hΞl]
    rfl
  rw [hstate]
  refine StatedSkein.mk_eq_of_isotopic
    (hC.isLoopArcSystem.isotopicB hρ one_pos hζ hζp hζ₁ hζp₁ hη hη₁ h hS₁
      (fun q q' hc hlt => ?_) _)
  have hne : q ≠ q' := fun h1 => by
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨hbb, h2⟩ := hnum q q' hne hc
  rw [hlevel, hlevel]
  rcases lt_or_gt_of_ne h2 with hlt' | hlt'
  · exact absurd (hheight q q' hbb hlt') (not_lt.2 hlt.le)
  · have : ((e q').2 : ℝ) + 1 ≤ ((e q).2 : ℕ) := by exact_mod_cast hlt'
    linarith

end Surface.ClosurePattern
