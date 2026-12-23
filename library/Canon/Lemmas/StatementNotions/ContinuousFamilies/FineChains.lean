/-
Piecewise-linear families carry the homology of the fine space of homeomorphisms.
-/
import Canon.Lemmas.SingularHomology.AttachedCell
import Canon.Lemmas.StatementNotions.ContinuousFamilies.BoundedFamilies
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Cells
import Canon.Lemmas.StatementNotions.ContinuousFamilies.CompactSets
import Canon.Lemmas.StatementNotions.ContinuousFamilies.FineFamilies

/-!
# Chains of the fine space of homeomorphisms

The piecewise-linear homeomorphisms of a manifold that fix its boundary carry the finest topology
for which piecewise-linear families are continuous.  Its singular chains have the same homology as
the chains of piecewise-linear families: a compact set of homeomorphisms lies in the image of one
such family, and this image is built from cells that are themselves piecewise-linear families.

## Main results

* `PLBlob.FineHomeoSpace.exists_family_of_isCompact`: compact sets lie in piecewise-linear families.
* `PLBlob.FineHomeoSpace.exists_sub_sbdry_mem`: a chain whose boundary consists of piecewise-linear
  families is homologous to a chain of such families.
-/

open Finsupp Manifold.DeRhamPeriods PiecewiseLinear Set SingularSubdivision

namespace PLBlob.FineHomeoSpace

variable {k : ℕ} {X : Manifold (k + 1)}

theorem isAffineStable_families : IsAffineStable (families X) := fun _ _ σ hσ w =>
  IsPLFamily.comp_param (f := fun t => ⇑(toHomeoSpace X (σ t))) hσ (isPL_affine w)

theorem const_mem_families (n : ℕ) (f : FineHomeoSpace X) : .const _ f ∈ families X n :=
  (toHomeoSpace X f).isPL.isPLFamily

/-- A compact set of homeomorphisms lies in a piecewise-linear family over a compact semilinear
set. -/
theorem exists_family_of_isCompact {K : Set (FineHomeoSpace X)} (hK : IsCompact K) :
    ∃ (m : ℕ) (P : Set (Fin m → ℝ)) (f : P → FineHomeoSpace X), IsCompact P ∧ IsSemilinear P ∧
      IsPLFamily (fun p => ⇑(toHomeoSpace X (f p))) ∧ K ⊆ range f := by
  obtain ⟨r, ⟨A⟩⟩ := exists_cubeAtlas X
  obtain ⟨Λ, n, h⟩ := exists_subset_withPieces A hK
  obtain ⟨m, P, f, hP, hP', hf, hΛ⟩ := exists_family_of_bounded A Λ n
  exact ⟨m, P, f, hP, hP', hf, h.trans hΛ⟩

/-- **Piecewise-linear families carry the homology.**  Every singular chain of the fine space whose
boundary consists of piecewise-linear families is homologous to a chain of such families. -/
theorem exists_sub_sbdry_mem {n : ℕ} {c : SChain (FineHomeoSpace X) (n + 1)}
    (hc : sbdry _ n c ∈ supported ℤ ℤ (families X n)) :
    ∃ b, c - sbdry _ (n + 1) b ∈ supported ℤ ℤ (families X (n + 1)) := by
  obtain ⟨L, hL, -, hcL⟩ :=
    exists_isCompact_mem_chainsIn (S := univ) (c := c) fun _ _ => subset_univ _
  obtain ⟨m, P, f, hPc, hP, hf, hLf⟩ := exists_family_of_isCompact hL
  have hfc := continuous_of_isPLFamily hPc hP hf
  have key : CarriesHomology (families X) (range f) :=
    induction_on_cells hPc hfc (HomeoSpace.isSemilinear_eq hPc hP hf hPc hP hf)
      carriesHomology_empty
      fun Q d χ hQ h hχ hbd hinj => h.attach isAffineStable_families const_mem_families hQ
        ⟨_, hfc.comp hχ.continuous⟩ hbd hinj fun n σ hσ hσQ m w r hr τ h1 h2 =>
          mem_families_of_push (hf.comp_param hχ) hbd hσ hσQ w hr h1 h2
  obtain ⟨b, -, hb⟩ := key n c (chainsIn_mono hLf hcL) hc
  exact ⟨b, hb⟩

end PLBlob.FineHomeoSpace
