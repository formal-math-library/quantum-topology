/-
Families of classes that are carried to each other along paths.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.LocalNaturality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Natural families of classes

A class at every point is carried to itself along every path as soon as this holds near each point,
and it holds for the classes of a family of based loops that moves continuously with its base point.

## Main results

* `LowDimensionalTopology.Tower.mulEquivOfPath_eq_of_local`: carrying along paths is a local property.
* `LowDimensionalTopology.Tower.mulEquivOfPath_loopFamily`: the classes of a continuous family of loops.
-/

open CategoryTheory Set unitInterval Topology
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Tower

open FundamentalGroup (fromPath toArrow fundamentalGroupMulEquivOfPath)

variable {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]

/-- **A family of classes carried along short paths is carried along all paths.** -/
theorem mulEquivOfPath_eq_of_local {h : ∀ x : X, FundamentalGroup X x}
    (hloc : ∀ x : X, ∃ W ∈ 𝓝 x, ∀ {y z : X} (γ : Path y z), (∀ t, γ t ∈ W) →
      fundamentalGroupMulEquivOfPath γ (h y) = h z)
    {x y : X} (p : Path x y) : fundamentalGroupMulEquivOfPath p (h x) = h y := by
  have key := FundamentalGroupoid.naturality_of_local (𝟭 (FundamentalGroupoid X))
    (𝟭 (FundamentalGroupoid X)) (fun x => toArrow (h x)) (fun x => ?_)
    (p := ⟨x⟩) (q := ⟨y⟩) (FundamentalGroupoid.fromPath (qmk p))
  · have key' : FundamentalGroupoid.fromPath (qmk p) ≫ toArrow (h y) =
        toArrow (h x) ≫ FundamentalGroupoid.fromPath (qmk p) := key
    show Groupoid.inv (FundamentalGroupoid.fromPath (qmk p)) ≫ toArrow (h x) ≫
      FundamentalGroupoid.fromPath (qmk p) = toArrow (h y)
    rw [← key', Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc]
  · obtain ⟨W, hW, hn⟩ := hloc x
    refine ⟨W, hW, fun {y z} γ hγ => ?_⟩
    show FundamentalGroupoid.fromPath (qmk γ) ≫ toArrow (h z) =
      toArrow (h y) ≫ FundamentalGroupoid.fromPath (qmk γ)
    rw [← hn γ hγ]
    show FundamentalGroupoid.fromPath (qmk γ) ≫
      Groupoid.inv (FundamentalGroupoid.fromPath (qmk γ)) ≫ toArrow (h y) ≫
        FundamentalGroupoid.fromPath (qmk γ) = _
    rw [Groupoid.inv_eq_inv, IsIso.hom_inv_id_assoc]

/-- **The classes of loops that move continuously with the base point** are carried to each other
along the paths of base points. -/
theorem mulEquivOfPath_loopFamily {j : V → X} (hj : Continuous j)
    (ℓ : ∀ v : V, Path (j v) (j v)) (hℓ : Continuous fun q : V × I => ℓ q.1 q.2) {a b : V}
    (p : Path a b) :
    fundamentalGroupMulEquivOfPath (p.map hj) (fromPath (qmk (ℓ a))) = fromPath (qmk (ℓ b)) := by
  let F : (⟨ℓ a, (ℓ a).continuous⟩ : C(I, X)).Homotopy ⟨ℓ b, (ℓ b).continuous⟩ :=
    { toFun := fun q => ℓ (p q.1) q.2
      continuous_toFun := hℓ.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun t => by rw [p.source]; rfl
      map_one_left := fun t => by rw [p.target]; rfl }
  have h := (Path.Homotopic.map_trans_evalAt F (⟨ContinuousMap.id I, rfl, rfl⟩ : Path (0 : I) 1)
    ).pathCast (ℓ a).source.symm (ℓ b).target.symm
  have h' : ((ℓ a).trans (p.map hj)).Homotopic ((p.map hj).trans (ℓ b)) := by
    convert h using 1 <;> refine Path.ext (funext fun s => ?_) <;>
      simp only [Path.cast_coe, Path.trans_apply] <;> split_ifs
    · rfl
    · exact ((ℓ (p _)).target).symm
    · exact ((ℓ (p _)).source).symm
    · rfl
  have key : FundamentalGroupoid.fromPath (qmk (ℓ a)) ≫
      FundamentalGroupoid.fromPath (qmk (p.map hj)) =
      FundamentalGroupoid.fromPath (qmk (p.map hj)) ≫
        FundamentalGroupoid.fromPath (qmk (ℓ b)) := Quotient.sound h'
  show Groupoid.inv (FundamentalGroupoid.fromPath (qmk (p.map hj))) ≫
    FundamentalGroupoid.fromPath (qmk (ℓ a)) ≫ FundamentalGroupoid.fromPath (qmk (p.map hj)) =
      FundamentalGroupoid.fromPath (qmk (ℓ b))
  rw [key, Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc]

end LowDimensionalTopology.Tower
