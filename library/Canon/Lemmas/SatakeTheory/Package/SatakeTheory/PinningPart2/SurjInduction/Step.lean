import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Representation.Classification
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.ConvolutionLine
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.Predicate

/-!
# Adding a cocharacter to one that reaches

Let a pinned equivalence send the irreducible representation of highest weight `l` to `IC_l`. If,
from some level on, the non-zero classes of lowest degree of the members of `IC_θ ⊗ IC_μ` reach the
classes with supports in the Schubert variety of `θ + μ`, then `θ + μ` reaches: `IC_{θ+μ}` maps
into the product, its lowest classes to spanning ones.

## Main results

* `SatakeTheory.exists_simple_isHighestWeight_of_isDominant`
* `SatakeTheory.reachesSchubert_add`
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsStatement SatakePackage.LanglandsStatement
  LanglandsSatake HopfAlgebra SatakePackage.HopfAlgebra

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hGd : IsReductive k Hd) {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)}
  (hdual : P.IsDual Pd)

include hG hGd hdual in
/-- A dominant cocharacter is the highest weight of an irreducible representation of the dual
group. -/
theorem exists_simple_isHighestWeight_of_isDominant {l : Module.Dual ℤ X}
    (hl : P.IsDominant l.toAddMonoidHom) :
    ∃ V : FDComod k Hd, Simple V ∧ Pd.IsHighestWeight V l := by
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hdual
  have := Fintype.ofFinite ι
  have := hG.1
  have := hGd.1
  have : Algebra.FiniteType k H := inferInstance
  have := (SatakeCategory.exists_rootDecomposition_pinning hG hR).1
  obtain ⟨-, hdom, -⟩ := P.toBorelTorus.cocharacter_data hG hev hR
  obtain ⟨hred, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hGd hRd
  obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀ hRd
  obtain ⟨b', T, hb', hpos, -⟩ := F.exists_triangularFrame_borelLie (P := Pd.toBorelTorus)
  obtain rfl : b' = b.flip := by
    have h : b'.support = b.flip.support := Finset.coe_injective
      (R.flip.root.injective.image_injective (hb'.image_support.trans hRd.image_support.symm))
    cases b'; cases h; rfl
  refine BorelTorus.exists_simple_isHighestWeight F
    ((BorelTorus.isDominantWeight_iff hb' hpos).2 fun i hi => ?_)
  exact ((hdom l).1 hl ⟨i, hi⟩).trans_eq (hev (R.root i) l).symm

variable {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  (wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ))
  (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
  {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
    (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
    S β)

include hG hGd hdual hγ hwt hS in
/-- **The step of the induction.** -/
theorem reachesSchubert_add
    (hIC : ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
      Simple V → Pd.IsHighestWeight V l →
        ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V))
    {θ μ : X →+ ℤ} (hθ : P.IsDominant θ) (hμ : P.IsDominant μ)
    (hprod : ∀ A B : ρ.SatakeCategory P.toBorelTorus,
      ρ.IsIntersectionCohomologySystem P.toBorelTorus θ A →
      ρ.IsIntersectionCohomologySystem P.toBorelTorus μ B →
      ∃ N₂, ∀ b, N₂ ≤ b → ∀ n : ℕ,
        ρ.schubertVariety P.toBorelTorus b (θ + μ) ⊆
          dimensionLocus (ρ.latticeAmbient b k) n →
        ∀ s : ℕ, (s : ℤ) + (θ + μ) P.twoRho = n →
          ∀ w : Abelian.Ext (structureModuleOfDim (ρ.latticeAmbient b k) n)
              (StableSystem.obj (A ⊗ B).obj b) s, w ≠ 0 →
            Reaches (isClosed_closure
                (s := ρ.schubertPoints P.toBorelTorus b (θ + μ))).isLocallyClosed w
              (structureModuleOfDim (ρ.latticeAmbient b k) n)) :
    ReachesSchubert ρ P.toBorelTorus (θ + μ) := by
  have hθμ : P.IsDominant (θ + μ) := fun α hα => by
    simpa using add_nonneg (hθ α hα) (hμ α hα)
  obtain ⟨U, _, hU⟩ := exists_simple_isHighestWeight_of_isDominant hG hGd hdual
    (l := θ.toIntLinearMap + μ.toIntLinearMap) hθμ
  obtain ⟨V, _, hV⟩ := exists_simple_isHighestWeight_of_isDominant hG hGd hdual
    (l := θ.toIntLinearMap) hθ
  obtain ⟨W, _, hW⟩ := exists_simple_isHighestWeight_of_isDominant hG hGd hdual
    (l := μ.toIntLinearMap) hμ
  obtain ⟨N₁, hN₁⟩ := exists_hom_lowestClass hG hGd hdual hγ wt hwt hS hU hV hW
  obtain ⟨N₂, hN₂⟩ := hprod (S.obj V) (S.obj W) (hIC θ.toIntLinearMap hθ V ‹_› hV)
    (hIC μ.toIntLinearMap hμ W ‹_› hW)
  obtain ⟨N₃, hN₃⟩ := hIC (θ.toIntLinearMap + μ.toIntLinearMap) hθμ U ‹_› hU
  refine ⟨max N₁ (max N₂ N₃), fun b hb n A hA hn s v hs hv => ?_⟩
  obtain ⟨g, hg⟩ := hN₁ b (by omega) n s hs
  obtain ⟨i⟩ := MatrixRealisation.IsIntersectionCohomology.nonempty_iso hG P.toBorelTorus ρ hθμ hA
    (hN₃ b (by omega))
  have hv' : v.comp (Abelian.Ext.mk₀ i.hom) (add_zero s) ≠ 0 := fun h => hv (by
    have h1 := congrArg (fun x : Abelian.Ext _ _ s => x.comp (Abelian.Ext.mk₀ i.inv) (add_zero s)) h
    simpa using h1)
  refine Reaches.of_comp (f := i.hom ≫ g) (hN₂ b (by omega) n hn s hs _ ?_)
  rw [← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_third_deg_zero]
  exact (hg _ hv').1

end SatakePackage.SatakeTheory

end
