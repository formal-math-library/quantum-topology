import Canon.Lemmas.FurtherNotions.SchubertVariety.OrbitMap
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedPairs

/-!
# Loops over fields

A loop over a field `K` over the ground field has a point on the ambient of lattices in two
senses: as a loop of some level, and as the windows of its matrices. They agree.

## Main results

* `SatakeTheory.MainEquivalence.isBounded_iff_hasLevel`: levels are bounds on matrices.
* `SatakeTheory.MainEquivalence.loopPoint_left_eq_windowPoint`: the two points agree.
* `SatakeTheory.MainEquivalence.range_loopPointOver_subset_iff`: the lattices of a loop over an
  algebra are those over its residue fields.
-/

noncomputable section

universe u

open AlgebraicGeometry LanglandsStatement DerivedGeometry SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}

section Field

variable {K : Type u} [Field K] [Algebra k K] {g : LoopGroup k H K}

/-- A loop over a field has level `N` if its matrices and their inverses are bounded by `N`. -/
theorem isBounded_iff_hasLevel : ρ.IsBounded N g ↔ HasLevel ρ N g := by
  have h (j a b) : ρ.matrix g⁻¹ j a b =
      g.val.ofConv (HopfAlgebra.antipode k (ρ.coeff j a b)) := by
    change g⁻¹.val.ofConv (ρ.coeff j a b) = _
    conv_lhs => rw [← HopfPoint.ofAlgHom_ofConv g]
    rfl
  constructor
  · exact fun hg => ⟨fun j a b n hn => (hg j a b n hn).1, fun j a b n hn =>
      (h j a b).symm ▸ (hg j a b n hn).2⟩
  · exact fun hg j a b n hn => ⟨hg.1 j a b n hn, h j a b ▸ hg.2 j a b n hn⟩

/-- The rows of the window. -/
theorem span_row_windowMatrix (hg : HasLevel ρ N g) (j : Fin ρ.count) :
    Submodule.span K (Set.range (windowMatrix ρ N g j).row) = ρ.window N g j := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine Submodule.subset_span ⟨(p.down.1, p.down.2), funext fun q => ?_⟩
    exact (windowMatrix_apply g j p q).symm
  · rw [MatrixRealisation.window, Submodule.span_le]
    rintro _ ⟨⟨b, i⟩, rfl⟩
    by_cases hi : i < 2 * N
    · refine Submodule.subset_span ⟨⟨b, ⟨i, hi⟩⟩, funext fun q => ?_⟩
      exact windowMatrix_apply g j _ q
    · refine (congrArg (· ∈ Submodule.span K _) (funext fun q => hg.1 j _ _ _ ?_)).mpr
        (zero_mem _)
      have := q.down.2.2
      omega

/-- **The point of a loop over a field is that of its windows.** -/
theorem loopPoint_left_eq_windowPoint (hg : HasLevel ρ N g) :
    (ρ.loopPoint N g).left = windowPoint hg := by
  choose M J hJ hM using fun j => Grassmannian.exists_frame (ρ.window N g j)
  let d : ρ.AmbientDim N := fun j => ⟨_, ρ.finrank_window_lt N g j⟩
  have h : IsFramedPoint (K := k) (windowKernel ρ N g) (ρ.loopPoint N g).left :=
    ⟨d, M, J, hJ, fun j => ker_eq_of_span_row_eq ((span_row_windowMatrix hg j).trans (hM j).symm),
      FurtherNotions.SchubertVariety.loopPoint_left_eq_ambientPoint ρ N g (d := d) (fun _ => rfl) M J hJ
        hM⟩
  exact IsLatticePoint.unique hg.projective
    (isLatticePoint_of_forall fun p => ⟨1, (Ideal.ne_top_iff_one _).1 p.2.ne_top, h.map _⟩)
    (isLatticePoint_windowPoint hg)

end Field

/-- The lattices of a loop over an algebra are those over its residue fields. -/
theorem range_loopPointOver_subset_iff {B : CommAlgCat.{u} k} {g : LoopGroup k H B}
    (hg : HasLevel ρ N g) {s : Set (ρ.latticeAmbient N k).left} :
    Set.range (loopPointOver hg).left ⊆ s ↔ ∀ p : PrimeSpectrum B,
      windowPoint (hg.map (IsScalarTower.toAlgHom k B p.asIdeal.ResidueField))
        (IsLocalRing.closedPoint p.asIdeal.ResidueField) ∈ s := by
  have e (p : PrimeSpectrum B) :
      windowPoint (hg.map (IsScalarTower.toAlgHom k B p.asIdeal.ResidueField))
        (IsLocalRing.closedPoint p.asIdeal.ResidueField) = (loopPointOver hg).left p := by
    rw [← map_windowPoint]
    exact congrArg (windowPoint hg) ((PrimeSpectrum.residueField_comap p).le ⟨_, rfl⟩)
  exact Set.range_subset_iff.trans (forall_congr' fun p => (congrArg (· ∈ s) (e p)).symm.to_iff)

end SatakeTheory.MainEquivalence

end
