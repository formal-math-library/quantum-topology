/-
A subset in normal position with the class of a smooth multicurve is isotopic to it.
-/
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.Skein.MulticurveBasis

/-!
# Equal classes at `A = 1` over `ℤ` force an isotopy

The class in the skein algebra of a finite disjoint union of smooth simple closed curves of an
oriented surface is a power of `-A² - A⁻²` times the class of the union of the curves that
bound no disc, and the classes of the smooth multicurves form a basis.  Over `ℤ` at `A = 1` the
factor is `-2`, which has no power equal to `1` but the zeroth.  Hence a subset in normal
position, with respect to an ideal triangulation of an open subset of the surface, which has
the class of a smooth multicurve is itself a smooth multicurve, isotopic to the given one.

## Main results

* `Skein.isSmoothMulticurve_and_smoothIsotopic_of_curveClass_eq`: the statement above.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Surface

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*}

/-- **A subset in normal position with the class of a smooth multicurve is isotopic to it.**
Let `C` be a smooth multicurve of the oriented surface `S` and `C'` a subset in normal position
with respect to an ideal triangulation of an open subset of `S`.  If `C` and `C'` have the same
class in the skein algebra of `S` over `ℤ` at `A = 1`, then `C'` is a smooth multicurve of `S`,
isotopic to `C`: a component of `C'` which bounds a disc would contribute the factor `-2` to
the class. -/
theorem isSmoothMulticurve_and_smoothIsotopic_of_curveClass_eq
    (o : Manifold.Orientation (𝓡∂ 2) S) {U : Opens S} {lam : IdealTriangulation U F E}
    {C : Set S} (hC : IsSmoothMulticurve C) {C' : Set U} {k : E → ℤ}
    (hC' : lam.IsNormalCurve C' k)
    (h : curveClass o ℤ 1 C = curveClass o ℤ 1 (Subtype.val '' C' : Set S)) :
    IsSmoothMulticurve (Subtype.val '' C' : Set S) ∧
      SmoothIsotopic C (Subtype.val '' C' : Set S) := by
  classical
  obtain ⟨n, γ, hγ, rfl, -⟩ := hC'
  have hγS : IsCurveSystem fun i t => (γ i t : S) := hγ.toIsCurveSystem.coe_opens
  have himg : (Subtype.val '' (⋃ i, range (γ i)) : Set S) = ⋃ i, range fun t => (γ i t : S) :=
    image_val_iUnion_range γ
  rw [himg] at h
  -- the curves which bound no disc of `S` form a smooth multicurve
  obtain ⟨m, ι, hι, hιr⟩ := exists_injective_range_eq
    fun i => ¬ BoundsSmoothDisk (range fun t => (γ i t : S))
  have hιn : ∀ j, ¬ BoundsSmoothDisk (range fun t => (γ (ι j) t : S)) := fun j => by
    have : ι j ∈ {i | ¬ BoundsSmoothDisk (range fun t => (γ i t : S))} :=
      hιr ▸ mem_range_self j
    exact this
  have hD₀ : IsSmoothMulticurve (⋃ j, range fun t => (γ (ι j) t : S)) :=
    ⟨m, fun j => range fun t => (γ (ι j) t : S),
      fun j => ⟨hγS.isSmoothSimpleClosedCurve (ι j), hιn j⟩,
      fun a b hab => hγS.pairwise_disjoint_range fun e => hab (hι e), rfl⟩
  rw [curveClass_iUnion_eq_pow_smul o ℤ 1 (c := fun i => range fun t => (γ i t : S))
    hγS.isSmoothSimpleClosedCurve hγS.pairwise_disjoint_range, ← hιr, biUnion_range] at h
  -- compare the two sides in the basis of the multicurves
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o ℤ 1
  rw [← hb (SmoothMulticurveClass.mk C hC) C ⟨hC, rfl⟩,
    ← hb (SmoothMulticurveClass.mk _ hD₀) _ ⟨hD₀, rfl⟩] at h
  have hcls : SmoothMulticurveClass.mk C hC = SmoothMulticurveClass.mk _ hD₀ := by
    by_contra hne
    have h1 := congrArg (fun x => b.repr x (SmoothMulticurveClass.mk C hC)) h
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, smul_zero] at h1
    exact one_ne_zero h1
  -- no curve bounds a disc
  have hpow : (-((1 : ℤˣ) : ℤ) ^ 2 - (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) ^ 2) ^
      {i | BoundsSmoothDisk (range fun t => (γ i t : S))}.ncard = 1 := by
    have h1 := congrArg (fun x => b.repr x (SmoothMulticurveClass.mk C hC)) h
    rw [← hcls] at h1
    simpa [Module.Basis.repr_self] using h1.symm
  have hzero : {i | BoundsSmoothDisk (range fun t => (γ i t : S))}.ncard = 0 := by
    by_contra hne
    have h2 : ((-((1 : ℤˣ) : ℤ) ^ 2 - (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) ^ 2) ^
        {i | BoundsSmoothDisk (range fun t => (γ i t : S))}.ncard).natAbs = 1 := by
      rw [hpow]
      rfl
    rw [Int.natAbs_pow] at h2
    have h3 : (-((1 : ℤˣ) : ℤ) ^ 2 - (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) ^ 2).natAbs = 2 := by
      simp
    rw [h3] at h2
    exact absurd h2 (Nat.ne_of_gt (Nat.one_lt_two_pow hne))
  have hall : ∀ i, ¬ BoundsSmoothDisk (range fun t => (γ i t : S)) := by
    intro i hi
    have hfin : {i | BoundsSmoothDisk (range fun t => (γ i t : S))}.Finite := Set.toFinite _
    have : i ∈ ({i | BoundsSmoothDisk (range fun t => (γ i t : S))} : Set (Fin n)) := hi
    rw [(Set.ncard_eq_zero hfin).1 hzero] at this
    exact this
  have hU : (⋃ j, range fun t => (γ (ι j) t : S)) = ⋃ i, range fun t => (γ i t : S) := by
    have huniv : range ι = univ := by
      rw [hιr]
      exact eq_univ_of_forall hall
    rw [← biUnion_range (f := ι) (g := fun i => range fun t => (γ i t : S)), huniv,
      biUnion_univ]
  constructor
  · rw [himg, ← hU]
    exact hD₀
  · rw [himg, ← hU]
    exact (SmoothMulticurveClass.mk_eq_mk_iff hC hD₀).1 hcls

end Skein
