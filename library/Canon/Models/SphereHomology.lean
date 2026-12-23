import Canon.Models.SmallChains
import Canon.AlgebraicTopology.SingularHomology.Chains
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Bounding of integral cycles in the three-sphere

The complex of finitely supported integral chains is identified with the singular chain complex of
Mathlib (`SmallChains.chainShortComplexIso`). Saying that every cycle is a boundary is therefore
the same as saying that singular homology vanishes, and for spheres that is known from
`Canon.Lemmas.SingularHomology.SphereHomology`.
-/

noncomputable section

open CategoryTheory Limits
open Simplicial Opposite
open Set AlgebraicTopology

namespace SmallChains

local notation "𝕄" =>
  ModuleCat.of ℤ ℤ
local notation "𝕂" Y =>
  SSet.chainComplex (TopCat.toSSet.obj Y) 𝕄

/-- The integral singular cycles of `Y` in degree `m + 1` are all boundaries. -/
def CyclesBound (Y : Type) [TopologicalSpace Y] (m : ℕ) : Prop :=
  LinearMap.ker ((TopCat.of Y).singularBoundary m) ≤
    LinearMap.range ((TopCat.of Y).singularBoundary (m + 1))

section Comparison

variable (Y : TopCat.{0})

theorem linearCombination_ι_single {q : ℕ}
    (τ : (TopCat.toSSet.obj Y) _⦋q⦌) :
    (Finsupp.linearCombination ℤ fun ρ => ((TopCat.toSSet.obj Y).ιChainComplex (R := 𝕄) ρ).hom 1)
        (Finsupp.single τ 1) =
      ((TopCat.toSSet.obj Y).ιChainComplex (R := 𝕄) τ).hom 1 := by
  refine Eq.trans (Finsupp.linearCombination_single ℤ (1 : ℤ) τ) ?_
  exact ((𝕂 Y).X q).isModule.toMulAction.one_smul _

/-- In each degree, the module of finitely supported chains is isomorphic to the corresponding
term of Mathlib's singular chain complex. -/
def chainIso (q : ℕ) :
    ModuleCat.of ℤ (Y.SingularChain q) ≅ (𝕂 Y).X q where
  hom := ModuleCat.ofHom (Finsupp.linearCombination ℤ fun ρ =>
    ((TopCat.toSSet.obj Y).ιChainComplex (R := 𝕄) ρ).hom 1)
  inv := Cofan.IsColimit.desc ((TopCat.toSSet.obj Y).isColimitChainComplexXCofan 𝕄 q) fun ρ =>
    ModuleCat.ofHom (Finsupp.lsingle ρ)
  hom_inv_id := by
    refine ModuleCat.hom_ext <| Finsupp.lhom_ext' fun τ =>
      LinearMap.ext_ring ?_
    have hinj := Cofan.IsColimit.fac ((TopCat.toSSet.obj Y).isColimitChainComplexXCofan 𝕄 q)
      (fun ρ => ModuleCat.ofHom (Finsupp.lsingle (R := ℤ) (M := ℤ) ρ)) τ
    refine (congrArg (Cofan.IsColimit.desc
      ((TopCat.toSSet.obj Y).isColimitChainComplexXCofan 𝕄 q)
      fun ρ => ModuleCat.ofHom (Finsupp.lsingle (R := ℤ) (M := ℤ) ρ)).hom
      (linearCombination_ι_single Y τ)).trans ?_
    exact congrArg (fun u => u.hom (1 : ℤ)) hinj
  inv_hom_id := by
    refine Cofan.IsColimit.hom_ext
      ((TopCat.toSSet.obj Y).isColimitChainComplexXCofan 𝕄 q) _ _ fun τ => ?_
    have hinj := Cofan.IsColimit.fac ((TopCat.toSSet.obj Y).isColimitChainComplexXCofan 𝕄 q)
      (fun ρ => ModuleCat.ofHom (Finsupp.lsingle (R := ℤ) (M := ℤ) ρ)) τ
    refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
    exact (congrArg (fun c => (Finsupp.linearCombination ℤ fun ρ =>
      ((TopCat.toSSet.obj Y).ιChainComplex (R := 𝕄) ρ).hom 1) c)
      (congrArg (fun u => u.hom (1 : ℤ)) hinj)).trans (linearCombination_ι_single Y τ)

/-- The isomorphisms `chainIso` are compatible with the differentials. -/
theorem chainIso_hom_d (q : ℕ) :
    (chainIso Y (q + 1)).hom ≫ (𝕂 Y).d (q + 1) q =
      ModuleCat.ofHom (Y.singularBoundary q) ≫ (chainIso Y q).hom := by
  refine ModuleCat.hom_ext <| Finsupp.lhom_ext' fun τ =>
    LinearMap.ext_ring ?_
  have hfaces := congrArg (fun u => u.hom (1 : ℤ))
    (SSet.ιChainComplex_d (TopCat.toSSet.obj Y) 𝕄 τ)
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, ModuleCat.hom_comp,
    ModuleCat.hom_sum, ModuleCat.hom_zsmul] at hfaces
  -- evaluate the right-hand side on the generator `τ`, then the left-hand side
  refine Eq.trans ?_
    (congrArg (chainIso Y q).hom.hom
      ((Finsupp.linearCombination_single ℤ (1 : ℤ) τ).trans (one_smul ℤ _))).symm
  refine ((congrArg ((𝕂 Y).d (q + 1) q).hom
    (linearCombination_ι_single Y τ)).trans hfaces).trans ?_
  -- both sides are now alternating sums over the faces
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  exact congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) (linearCombination_ι_single Y _).symm

/-- The boundary of a boundary is zero. -/
theorem singularBoundary_sq (m : ℕ) :
    Y.singularBoundary m ∘ₗ Y.singularBoundary (m + 1) = 0 := by
  suffices hcomp : ModuleCat.ofHom (Y.singularBoundary (m + 1)) ≫
      ModuleCat.ofHom (Y.singularBoundary m) = 0 from congrArg ModuleCat.Hom.hom hcomp
  refine (cancel_mono (chainIso Y m).hom).1 ?_
  rw [Category.assoc, ← chainIso_hom_d, ← Category.assoc, ← chainIso_hom_d, Category.assoc,
    HomologicalComplex.d_comp_d, comp_zero, zero_comp]

/-- The two boundary maps meeting in degree `m + 1` form a short complex isomorphic to the one
cut out of Mathlib's chain complex in that degree. -/
def chainShortComplexIso (m : ℕ) :
    ShortComplex.moduleCatMk
        (Y.singularBoundary (m + 1)) (Y.singularBoundary m) (singularBoundary_sq Y m) ≅
      (𝕂 Y).sc' (m + 2) (m + 1) m :=
  ShortComplex.isoMk
    (chainIso Y (m + 2)) (chainIso Y (m + 1)) (chainIso Y m)
    (chainIso_hom_d Y (m + 1)) (chainIso_hom_d Y m)

/-- All `(m + 1)`-cycles are boundaries if and only if the homology in degree `m + 1` is zero. -/
theorem cyclesBound_iff (m : ℕ) :
    CyclesBound Y m ↔ IsZero ((𝕂 Y).homology (m + 1)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m
    (ChainComplex.prev ℕ _) (ChainComplex.next_nat_succ m)]
  rw [← ShortComplex.exact_iff_of_iso (chainShortComplexIso Y m)]
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
  exact Iff.rfl

end Comparison

/-- The criterion `cyclesBound_iff`, phrased with the singular homology functor. -/
theorem cyclesBound_iff_isZero (Y : Type) [TopologicalSpace Y] (m : ℕ) :
    CyclesBound Y m ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj 𝕄).obj (TopCat.of Y)) :=
  cyclesBound_iff (TopCat.of Y) m

/-- In a contractible space every cycle of positive degree is a boundary. -/
theorem cyclesBound_of_contractible (Y : Type) [TopologicalSpace Y]
    [ContractibleSpace Y] (m : ℕ) : CyclesBound Y m := by
  refine (cyclesBound_iff_isZero Y m).2 ?_
  exact isZero_singularHomologyFunctor_of_contractibleSpace _ m.succ_ne_zero Y

/-- On the three-sphere, cycles of degree one and of degree two are boundaries. -/
theorem cyclesBound_threeSphere :
    CyclesBound
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 ∧
      CyclesBound
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 := by
  refine ⟨(cyclesBound_iff_isZero _ _).2 ?_, (cyclesBound_iff_isZero _ _).2 ?_⟩
  · exact isZero_singularHomologyFunctor_sphere (d := 3) (by norm_num) (by norm_num)
  · exact isZero_singularHomologyFunctor_sphere (d := 3) (by norm_num) (by norm_num)

local notation "E3" =>
  EuclideanSpace ℝ (Fin 3)

/-- The complement in three-space of a closed half-axis: the points of the third axis whose last
coordinate is zero or has the sign of `r` are removed. -/
def mv_slit (r : ℝ) : Set E3 := {v | v 0 = 0 ∧ v 1 = 0 ∧ 0 ≤ r * v 2}ᶜ

theorem mv_isOpen_slit (r : ℝ) :
    IsOpen (mv_slit r) := by
  unfold mv_slit
  rw [isOpen_compl_iff, Set.ofPred_and, Set.ofPred_and]
  refine IsClosed.inter (isClosed_eq ?_ ?_)
    (IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_le ?_ ?_))
  all_goals fun_prop

/-- The slit space contracts, being star-shaped with centre on the half-axis that was kept. -/
theorem mv_contractible_slit {r : ℝ} (hr : r * r = 1) :
    ContractibleSpace (mv_slit r) := by
  have hcentre : (!₂[0, 0, -r] : E3) ∈ mv_slit r := fun hout => by
    have hsign := hout.2.2
    simp at hsign
    nlinarith
  refine StarConvex.contractibleSpace (x := !₂[0, 0, -r])
    (fun v hv a b ha hb hab hmem => ?_) ⟨_, hcentre⟩
  simp [PiLp.add_apply, PiLp.smul_apply] at hmem
  obtain ⟨hfst, hsnd, hthd⟩ := hmem
  rcases hb.eq_or_lt' with rfl | hpos
  -- the end of the segment at the centre
  · nlinarith
  -- elsewhere, a removed point on the segment would force `v` itself to be removed
  · exact hv ⟨by aesop, by aesop, by nlinarith [mul_nonneg ha (le_of_lt hpos)]⟩

end SmallChains
