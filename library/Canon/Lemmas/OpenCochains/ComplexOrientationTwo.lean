/-
The class of the origin of `ℂ × ℂ` and the complex orientation.
-/
import Canon.Lemmas.OpenCochains.ComplexOrientation
import Canon.Lemmas.OpenCochains.QuadClass

/-!
# The class of the origin of `ℂ × ℂ` and the complex orientation

## Main results

* `OpenCochains.complexGenerator_two`.
-/

open AlgebraicTopology Set

namespace OpenCochains

/-- The two coordinates of `ℂ^2`. -/
def twoCoord : C(Fin 2 → ℂ, ℂ × ℂ) := ⟨fun v => (v 0, v 1), by fun_prop⟩

/-- The two coordinates respect the points off the origin. -/
theorem mapsTo_twoCoord : MapsTo twoCoord ({0}ᶜ : Set (Fin 2 → ℂ)) offQuad := fun v hv =>
  mem_offQuad_iff.2 fun h => hv (funext fun k => by
    fin_cases k
    exacts [congrArg Prod.fst h, congrArg Prod.snd h])

/-- **The class of the origin of `ℂ × ℂ` is the complex orientation of `ℂ^2`.** -/
theorem complexGenerator_two :
    relativeCohomology.complexGenerator 2 =
      relativeCohomology.map ℤ ℤ 4 twoCoord mapsTo_twoCoord (quadClass ℤ) := by
  have hA : IsOpen ({0}ᶜ : Set (Fin 1 → ℂ)) := isOpen_compl_singleton
  have hB : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hp : MapsTo (ContinuousMap.prodMap oneCoord (ContinuousMap.id ℂ))
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 1 → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) offQuad :=
    (mapsTo_prodMap_preimage_fst oneCoord (ContinuousMap.id ℂ) mapsTo_oneCoord).union_union
      (mapsTo_prodMap_preimage_snd oneCoord (ContinuousMap.id ℂ) (Set.mapsTo_id _))
  have hid : MapsTo (ContinuousMap.id ℂ) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) := fun _ hz => hz
  have e := relativeCohomology.map_crossProduct ℤ
    (isOpen_preimage_fst_of_isOpen hB ({0}ᶜ : Set ℂ))
    (isOpen_preimage_snd_of_isOpen (X := ℂ) ({0}ᶜ : Set ℂ) hB)
    (isOpen_preimage_fst_of_isOpen hA ({0}ᶜ : Set ℂ))
    (isOpen_preimage_snd_of_isOpen (X := Fin 1 → ℂ) ({0}ᶜ : Set (Fin 1 → ℂ)) hB)
    oneCoord (ContinuousMap.id ℂ) mapsTo_oneCoord hid (complexClass ℤ)
    (complexClass ℤ)
  rw [← complexGenerator_one,
    LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ ({0}ᶜ : Set ℂ) 2 hid) (complexClass ℤ),
    LinearMap.id_apply] at e
  have hc : MapsTo ((ContinuousMap.prodMap oneCoord (ContinuousMap.id ℂ)).comp
      (complexSplitLast 1)) ({0}ᶜ : Set (Fin 2 → ℂ)) offQuad :=
    hp.comp (mapsTo_complexSplitLast 1)
  refine Eq.trans (congrArg (relativeCohomology.map ℤ ℤ (2 + 2) (complexSplitLast 1)
    (mapsTo_complexSplitLast 1)) ?_)
      ((relativeCohomology.map_map ℤ ℤ (2 + 2) _ _ hp _ _ hc).trans rfl)
  rw [complexLineGenerator_eq]
  exact e.symm

end OpenCochains
