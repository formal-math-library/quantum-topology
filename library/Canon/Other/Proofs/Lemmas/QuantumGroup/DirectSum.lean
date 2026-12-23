import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightRepresentationSupport
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite direct sums of weight representations

The product of finitely many weight representations is a weight representation; the inclusions and
projections of the factors are morphisms and split the identity.

## Main definitions

* `Canon.WeightRepresentation.piRep`: the finite direct sum.
* `Canon.WeightRepresentation.piIncl`, `Canon.WeightRepresentation.piProj`: the inclusions and
  projections.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

namespace WeightRepresentation

variable {ι : Type} (P : ι → WeightRepresentation R q)

/-- Operators on the factors as an operator on the product. -/
def piEndHom : (∀ r, Module.End S (P r).space) →ₐ[S] Module.End S (∀ r, (P r).space) :=
  AlgHom.ofLinearMap
    { toFun := fun f => LinearMap.pi fun r => f r ∘ₗ LinearMap.proj r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    rfl fun _ _ => rfl

@[simp]
theorem piEndHom_apply (f : ∀ r, Module.End S (P r).space) (x : ∀ r, (P r).space) (r : ι) :
    piEndHom P f x r = f r (x r) :=
  rfl

theorem quantumSerre_piEndHom (f : I → ∀ r, Module.End S (P r).space) (i j : I)
    (h : ∀ r, D.quantumSerre q (fun l => f l r) i j = 0) :
    D.quantumSerre q (fun l => piEndHom P (f l)) i j = 0 := by
  rw [← D.map_quantumSerre, show D.quantumSerre q f i j = 0 from funext fun r =>
    (D.map_quantumSerre q (Pi.evalAlgHom S (fun r => Module.End S (P r).space) r) f i j).trans
      (h r), map_zero]

variable [Finite ι]

/-- The direct sum of finitely many weight representations. -/
@[reducible]
def piRep : WeightRepresentation R q where
  space := ∀ r, (P r).space
  weightSpace μ := Submodule.pi Set.univ fun r => (P r).weightSpace μ
  weightSpace_indep := by
    refine iSupIndep_def.2 fun μ => Submodule.disjoint_def.2 fun x hx hx' => funext fun r => ?_
    refine Submodule.disjoint_def.1 (iSupIndep_def.1 (P r).weightSpace_indep μ) (x r)
      (hx r trivial) ((?_ : (⨆ (ν) (_ : ν ≠ μ), Submodule.pi Set.univ
        fun r => (P r).weightSpace ν) ≤ (⨆ (ν) (_ : ν ≠ μ), (P r).weightSpace ν).comap
          (LinearMap.proj r)) hx')
    exact iSup₂_le fun ν hν y hy => Submodule.mem_iSup_of_mem ν
      (Submodule.mem_iSup_of_mem hν (hy r trivial))
  iSup_weightSpace := by
    classical
    rw [eq_top_iff, ← LinearMap.iSup_range_single S fun r => (P r).space]
    refine iSup_le fun r => ?_
    rw [← Submodule.map_top, ← (P r).iSup_weightSpace, Submodule.map_iSup]
    refine iSup_mono fun μ => Submodule.map_le_iff_le_comap.2 fun x hx s _ => ?_
    rcases eq_or_ne s r with rfl | hs
    · simpa using hx
    · simp [Pi.single_eq_of_ne hs]
  E i := piEndHom P fun r => (P r).E i
  F i := piEndHom P fun r => (P r).F i
  E_mem i μ x hx r _ := (P r).E_mem i μ _ (hx r trivial)
  F_mem i μ x hx r _ := (P r).F_mem i μ _ (hx r trivial)
  E_F_self i μ x hx := funext fun r => (P r).E_F_self i μ _ (hx r trivial)
  E_F_ne i j h := by
    rw [← map_mul, ← map_mul]
    exact congrArg _ (funext fun r => (P r).E_F_ne i j h)
  serre_E i j h := quantumSerre_piEndHom P _ i j fun r => (P r).serre_E i j h
  serre_F i j h := quantumSerre_piEndHom P _ i j fun r => (P r).serre_F i j h

theorem mem_piRep_weightSpace {μ : X} {x : (piRep P).space} :
    x ∈ (piRep P).weightSpace μ ↔ ∀ r, x r ∈ (P r).weightSpace μ := by
  simp [Submodule.mem_pi]

/-- The inclusion of a summand. -/
def piIncl [DecidableEq ι] (r : ι) : P r ⟶ piRep P where
  toLinearMap := LinearMap.single S (fun r => (P r).space) r
  map_mem μ x hx := (mem_piRep_weightSpace P).2 fun s => by
    rcases eq_or_ne s r with rfl | hs
    · simpa using hx
    · simp [Pi.single_eq_of_ne hs]
  comm_E i x := funext fun s => (Pi.apply_single (fun s => (P s).E i)
    (fun s => map_zero _) r x s).symm
  comm_F i x := funext fun s => (Pi.apply_single (fun s => (P s).F i)
    (fun s => map_zero _) r x s).symm

/-- The projection on a summand. -/
def piProj (r : ι) : piRep P ⟶ P r where
  toLinearMap := LinearMap.proj r
  map_mem _ _ hx := hx r trivial
  comm_E _ _ := rfl
  comm_F _ _ := rfl

variable [DecidableEq ι]

@[simp]
theorem piIncl_piProj_self (r : ι) : piIncl P r ≫ piProj P r = 𝟙 _ :=
  hom_ext (LinearMap.ext fun x => Pi.single_eq_same (M := fun r => (P r).space) r x)

theorem piIncl_piProj_of_ne {r s : ι} (h : r ≠ s) : piIncl P r ≫ piProj P s = 0 :=
  hom_ext (LinearMap.ext fun x => Pi.single_eq_of_ne (M := fun r => (P r).space) h.symm x)

/-- The summands split the identity. -/
theorem sum_piProj_piIncl [Fintype ι] : ∑ r, piProj P r ≫ piIncl P r = 𝟙 _ := by
  refine hom_ext ?_
  rw [show (∑ r, piProj P r ≫ piIncl P r).toLinearMap =
      ∑ r, (piProj P r ≫ piIncl P r).toLinearMap from map_sum
    ({ toFun := Hom.toLinearMap, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      (piRep P ⟶ piRep P) →+ Module.End S (piRep P).space) _ Finset.univ]
  exact LinearMap.ext fun x => funext fun s => by
    simp [piProj, piIncl, Finset.sum_apply]

/-- The weight spaces of a direct sum are the products of those of the summands. -/
def piWeightSpaceEquiv (μ : X) :
    (piRep P).weightSpace μ ≃ₗ[S] ∀ r, (P r).weightSpace μ where
  toFun x r := ⟨x.1 r, x.2 r trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨fun r => y r, fun r _ => (y r).2⟩

end WeightRepresentation

end Canon
