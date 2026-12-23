/-
Pieces in one tetrahedron are determined by their traces on its boundary, up to isotopy.
-/
import Canon.Lemmas.NormalSurface.OctagonCut
import Canon.Lemmas.Topology.BallBoundaryIsotopy

/-!
# Pieces in one tetrahedron up to isotopy

Two families of disjoint normal discs and octagons in a tetrahedron are carried onto one another
by a homeomorphism with any boundary values that match their traces, and an isotopy of the
boundary which preserves the faces and matches the traces extends to an isotopy of the tetrahedron
which preserves the faces and carries the one family onto the other.

## Main results

* `NormalSurface.exists_homeomorph_extend`: the homeomorphism.
* `NormalSurface.exists_isotopy_extend`: the isotopy.
-/

open Set Metric Topology

namespace NormalSurface

variable {ι : Type*} [Finite ι] {D D' : ι → Set (stdSimplex ℝ (Fin 4))}

/-- A piece that is a disc is a squeezable cut. -/
theorem isGoodCut_of_disc_or_octagon {P : Set (stdSimplex ℝ (Fin 4))}
    (h : IsNormalDisc P ∨ IsOctagon P) :
    BallCut.IsGoodCut (EuclideanSpace ℝ (Fin 3)) ℂ simplexBoundary P :=
  h.elim IsNormalDisc.isGoodCut IsOctagon.isGoodCut

/-- Families of disjoint discs with matching traces are carried onto one another, with the given
boundary values. -/
theorem exists_homeomorph_extend (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hd' : Pairwise fun i j => Disjoint (D' i) (D' j))
    (hD : ∀ i, IsNormalDisc (D i) ∨ IsOctagon (D i))
    (hD' : ∀ i, IsNormalDisc (D' i) ∨ IsOctagon (D' i))
    {g : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} (hg : ContinuousOn g simplexBoundary)
    (hb : BijOn g simplexBoundary simplexBoundary)
    (hgD : ∀ i, g '' (D i ∩ simplexBoundary) = D' i ∩ simplexBoundary) :
    ∃ h : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4),
      EqOn h g simplexBoundary ∧ ∀ i, h '' D i = D' i := by
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨h, hh, hhD⟩ := BallCut.exists_homeomorph_image_eq isBallPair_tetrahedron
    (D := fun i => D (ε.symm i)) (D' := fun i => D' (ε.symm i))
    (fun i j hij => hd (ε.symm.injective.ne hij)) (fun i j hij => hd' (ε.symm.injective.ne hij))
    (fun i => by
      obtain ⟨A, B, h, -⟩ := isGoodCut_of_disc_or_octagon (hD (ε.symm i))
      exact ⟨A, B, h⟩)
    (fun i => by
      obtain ⟨A, B, h, -⟩ := isGoodCut_of_disc_or_octagon (hD' (ε.symm i))
      exact ⟨A, B, h⟩)
    (fun i j _ => Or.inl
      ⟨isGoodCut_of_disc_or_octagon (hD _), isGoodCut_of_disc_or_octagon (hD' _)⟩)
    hg hb fun i => hgD _
  exact ⟨h, hh, fun i => by simpa using hhD (ε i)⟩

/-- An isotopy of the boundary that preserves the faces and at the end matches the traces of two
families of disjoint discs extends to an isotopy of the tetrahedron that preserves the faces and
carries the one family onto the other. -/
theorem exists_isotopy_extend (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hd' : Pairwise fun i j => Disjoint (D' i) (D' j))
    (hD : ∀ i, IsNormalDisc (D i) ∨ IsOctagon (D i))
    (hD' : ∀ i, IsNormalDisc (D' i) ∨ IsOctagon (D' i))
    (b : C(unitInterval × stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)))
    (hb : ∀ s, BijOn (fun x => b (s, x)) simplexBoundary simplexBoundary)
    (hface : ∀ s, ∀ x ∈ simplexBoundary, ∀ a,
      (b (s, x) : Fin 4 → ℝ) a = 0 ↔ (x : Fin 4 → ℝ) a = 0)
    (h0 : ∀ x ∈ simplexBoundary, b (0, x) = x)
    (h1 : ∀ i, (fun x => b (1, x)) '' (D i ∩ simplexBoundary) = D' i ∩ simplexBoundary) :
    ∃ H : unitInterval → stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4),
      Continuous (fun p : unitInterval × stdSimplex ℝ (Fin 4) => H p.1 p.2) ∧
        (∀ x, H 0 x = x) ∧ (∀ s, IsFacePreserving (H s)) ∧
          (∀ s, ∀ x ∈ simplexBoundary, H s x = b (s, x)) ∧ ∀ i, H 1 '' D i = D' i := by
  obtain ⟨h, hh, hhD⟩ := exists_homeomorph_extend hd hd' hD hD'
    (g := fun x => b (1, x)) (by fun_prop) (hb 1) h1
  obtain ⟨a, ha⟩ := isBallPair_tetrahedron
  let Θ : stdSimplex ℝ (Fin 4) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (Homeomorph.Set.univ _).symm.trans a
  have hS : {x | ‖(Θ x : EuclideanSpace ℝ (Fin 3))‖ = 1} = simplexBoundary :=
    Set.ext fun x => (ha ⟨x, trivial⟩).symm
  obtain ⟨G, hG0, hG1, hGh, hGb⟩ := Homeomorph.exists_isotopy_of_boundary_family Θ h b
    (fun s => by rw [hS]; exact hb s) (fun x hx => h0 x (hS.subset hx))
    fun x hx => (hh (hS.subset hx)).symm
  have hGb' : ∀ s, ∀ x ∈ simplexBoundary, G (s, x) = b (s, x) := fun s x hx =>
    hGb s x (hS.symm.subset hx)
  refine ⟨fun s => (hGh s).homeomorph, G.continuous, hG0, fun s x i => ?_, hGb', fun i => ?_⟩
  · show (G (s, x) : Fin 4 → ℝ) i = 0 ↔ _
    by_cases hx : x ∈ simplexBoundary
    · rw [hGb' s x hx]
      exact hface s x hx i
    · refine ⟨fun hi => absurd ?_ hx, fun hi => absurd ⟨i, hi⟩ hx⟩
      obtain ⟨y, hy, hyx⟩ := (hb s).surjOn (show G (s, x) ∈ simplexBoundary from ⟨i, hi⟩)
      exact (hGh s).injective ((hGb' s y hy).trans hyx) ▸ hy
  · show (fun x => G (1, x)) '' D i = D' i
    rw [← hhD i]
    exact image_congr fun x _ => hG1 x

end NormalSurface
