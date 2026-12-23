import Canon.Lemmas.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SatakeInvariance
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.OpenWindow.SmoothProducts

/-!
# The ambient of one moving label

Points of an affine open of a curve with lattices of a level form a smooth separated scheme of
finite type.  The lattices of loops span a closed part, which has one dimension for a self-dual
realisation.

## Main definitions and results

* `SatakeTheory.OpenWindow.openAmbient`: the scheme.
* `SatakeTheory.OpenWindow.openCompl`: the complement of the closed part.
* `SatakeTheory.OpenWindow.openCompl_compl_subset`: the dimension of the closed part.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
open SatakeTheory.OneLabel

namespace SatakeTheory.OpenWindow

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (V : X.left.Opens)

/-- An open of a curve as a scheme. -/
abbrev openCurve : Over (Spec (CommRingCat.of k)) := Over.mk (V.ι ≫ X.hom)

theorem smoothSeparatedFiniteType_openCurve [IsSmoothProjectiveCurve X.hom]
    (hV : IsAffineOpen V) : smoothSeparatedFiniteType k (openCurve V) := by
  have : IsAffine V.toScheme := hV
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  exact ⟨inferInstanceAs (Smooth (V.ι ≫ X.hom)), inferInstanceAs (IsSeparated (V.ι ≫ X.hom)),
    inferInstanceAs (QuasiCompact (V.ι ≫ X.hom))⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (N : ℕ)

/-- The points of an open of a curve with lattices of a level. -/
abbrev openAmbient : Over (Spec (CommRingCat.of k)) := openCurve V ⨯ ρ.latticeAmbient N k

/-- They form a smooth separated scheme of finite type. -/
abbrev openAmbientSmooth [IsSmoothProjectiveCurve X.hom] (hV : IsAffineOpen V) :
    (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨openAmbient V ρ N, smoothSeparatedFiniteType_prod (smoothSeparatedFiniteType_openCurve V hV)
    (smoothSeparatedFiniteType_latticeAmbient ρ N)⟩

/-- The part of the points whose lattices are not limits of those of loops. -/
def openCompl : (openAmbient V ρ N).left.Opens :=
  (prod.snd : openAmbient V ρ N ⟶ ρ.latticeAmbient N k).left ⁻¹ᵁ
    ⟨(closure (ρ.levelPoints N Set.univ))ᶜ, isClosed_closure.isOpen_compl⟩

variable {ρ N}

theorem mem_openCompl {z : (openAmbient V ρ N).left} :
    z ∈ openCompl V ρ N ↔ (prod.snd : openAmbient V ρ N ⟶ ρ.latticeAmbient N k).left z ∉
      closure (ρ.levelPoints N Set.univ) :=
  Iff.rfl

variable (ρ N) in
/-- The dimension of the points of a curve with lattices of loops. -/
def openDim : ℕ := 1 + ∑ j, (N * ρ.size j) ^ 2

theorem openCompl_compl_subset [IsSmoothProjectiveCurve X.hom] (hρ : IsSelfDual ρ) :
    (openCompl V ρ N : Set (openAmbient V ρ N).left)ᶜ ⊆
      dimensionLocus (openAmbient V ρ N) (openDim ρ N) := by
  intro z hz
  have := ρ.smooth_latticeAmbient N k
  have h₁ : SmoothOfRelativeDimension 1 (openCurve V).hom := by
    simpa using smoothOfRelativeDimension_comp (n := 0) (m := 1) V.ι X.hom
  refine LanglandsSatake.mem_dimensionLocus_prod
    ((dimensionLocus_eq_top_of_smoothOfRelativeDimension (X := openCurve V) 1).ge trivial) ?_
  refine closure_minimal ?_ (isClosed_of_cover (pairwise_disjoint_dimensionLocus _)
    (iSup_dimensionLocus _) _) (not_not.1 hz)
  rintro _ ⟨g, ⟨hg, -⟩, rfl⟩
  exact hρ.loopClosedPoint_mem_dimensionLocus hg

end SatakeTheory.OpenWindow

end
