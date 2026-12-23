/-
The class of the origin and the complex orientation.
-/
import Canon.AlgebraicTopology.ComplexGenerator
import Canon.Lemmas.OpenCochains.SectionClass

/-!
# The class of the origin and the complex orientation

The class of the origin of `ℂ` is the class of the complex orientation of `ℂ = ℂ^1`.

## Main results

* `OpenCochains.complexGenerator_one`, `OpenCochains.map_complexGenerator_one`.
-/

open AlgebraicTopology Set

namespace OpenCochains

/-- The only coordinate of `ℂ^1`. -/
def oneCoord : C(Fin 1 → ℂ, ℂ) := ⟨fun v => v 0, by fun_prop⟩

/-- The only coordinate respects the points off the origin. -/
theorem mapsTo_oneCoord : MapsTo oneCoord ({0}ᶜ : Set (Fin 1 → ℂ)) ({0}ᶜ : Set ℂ) :=
  fun _ hv h => hv (funext fun k => by rw [Subsingleton.elim k 0]; exact h)

open relativeCohomology in
/-- The complex orientation class of `ℂ` is the opposite of the canonical generator `e_2`, read
through the real and imaginary parts. -/
theorem complexLineGenerator_eq_map_neg_euclideanGenerator :
    complexLineGenerator = relativeCohomology.map ℤ ℤ 2 complexCoords mapsTo_complexCoords
      (-euclideanGenerator ℤ (1 + 1)) := by
  rw [euclideanGenerator_succ, pow_one, neg_one_smul, neg_neg, euclideanGenerator_one]
  have h := map_crossProduct ℤ
    (isOpen_preimage_fst_of_isOpen (isOpen_compl_singleton (x := (0 : ℝ))) _)
    (isOpen_preimage_snd_of_isOpen _ (isOpen_compl_singleton (x := (0 : ℝ))))
    (isOpen_preimage_fst_of_isOpen (isOpen_compl_singleton (x := (0 : Fin 1 → ℝ))) _)
    (isOpen_preimage_snd_of_isOpen _ (isOpen_compl_singleton (x := (0 : ℝ))))
    (⟨fun x : Fin 1 → ℝ => x 0, continuous_apply 0⟩ : C(Fin 1 → ℝ, ℝ)) (ContinuousMap.id ℝ)
    mapsTo_apply_zero_compl (Set.mapsTo_id _) (lineGenerator ℤ) (lineGenerator ℤ)
  rw [relativeCohomology.map_id ℤ ℤ _ 1 (Set.mapsTo_id _), LinearMap.id_apply] at h
  rw [← h]
  have h₁ : MapsTo ((euclideanSplitLast 1).comp complexCoords) ({0}ᶜ : Set ℂ)
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 1 → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :=
    (mapsTo_euclideanSplitLast 1).comp mapsTo_complexCoords
  let p : C((Fin 1 → ℝ) × ℝ, ℝ × ℝ) :=
    ContinuousMap.prodMap ⟨fun x : Fin 1 → ℝ => x 0, continuous_apply 0⟩ (ContinuousMap.id ℝ)
  have hp : p.comp ((euclideanSplitLast 1).comp complexCoords) = complexReImMap := by
    ext z <;> rfl
  have h₂ : MapsTo (p.comp ((euclideanSplitLast 1).comp complexCoords)) ({0}ᶜ : Set ℂ)
      (Prod.fst ⁻¹' ({0}ᶜ : Set ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) := by
    rw [hp]
    exact mapsTo_complexReImMap
  refine Eq.symm ?_
  refine (relativeCohomology.map_map ℤ ℤ (1 + 1) (euclideanSplitLast 1) complexCoords
    (mapsTo_euclideanSplitLast 1) mapsTo_complexCoords _ h₁).trans ?_
  refine (relativeCohomology.map_map ℤ ℤ (1 + 1) p ((euclideanSplitLast 1).comp complexCoords)
    _ h₁ _ h₂).trans ?_
  exact LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ (1 + 1) h₂ mapsTo_complexReImMap hp)
    _

/-- The complex orientation class of `ℂ` is the class of the origin. -/
theorem complexLineGenerator_eq : relativeCohomology.complexLineGenerator = complexClass ℤ :=
  complexLineGenerator_eq_map_neg_euclideanGenerator.trans
    (complexClass_eq_neg_euclideanGenerator ℤ).symm

/-- The unit class is a left unit for the product with a class of degree `2`. -/
theorem triadCupProduct_unitClass_two {X : Type} [TopologicalSpace X] {S T : Set X} (hS0 : S = ∅)
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T)))
    (b : relativeCohomology ℤ X ℤ T 2) :
    triadCupProduct (LinearMap.mul ℤ ℤ) hS hT (relativeCohomology.unitClass ℤ hS0) b =
      relativeCohomology.map ℤ ℤ 2 (ContinuousMap.id X)
        (mapsTo_id_union_of_eq_empty_left hS0 T) b := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hcup : cochainCup (LinearMap.mul ℤ ℤ) 0 2 (functionCochain ℤ fun _ : X => (1 : ℤ)) ψ.1 =
      ψ.1 := by
    funext s
    exact (cochainCup_const_left (LinearMap.mul ℤ ℤ) 2 1 ψ.1 s).trans (one_mul _)
  have hmem : cochainCup (LinearMap.mul ℤ ℤ) 0 2 (functionCochain ℤ fun _ : X => (1 : ℤ)) ψ.1 ∈
      relativeCochains ℤ X ℤ (S ∪ T) (0 + 2) := by
    rw [hcup, hS0, Set.empty_union]
    exact ψ.2.1
  rw [relativeCohomology.unitClass, triadCupProduct_mk_of_mem _ hS hT _ ψ hmem,
    relativeCohomology.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change _ = singularCochainMap ℤ ℤ 2 (ContinuousMap.id X) ψ.1
  rw [singularCochainMap_id, LinearMap.id_apply]
  exact hcup

/-- **The class of the origin is the complex orientation of `ℂ^1`.** -/
theorem complexGenerator_one :
    relativeCohomology.complexGenerator 1 =
      relativeCohomology.map ℤ ℤ 2 oneCoord mapsTo_oneCoord (complexClass ℤ) := by
  have hf : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 0 → ℂ))) :
      Set ↥(Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 0 → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ))) :=
    isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _
  have hs : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) :
      Set ↥(Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 0 → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ))) :=
    isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton
  have he : (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 0 → ℂ)) : Set ((Fin 0 → ℂ) × ℂ)) = ∅ :=
    eq_empty_of_forall_notMem fun p hp => hp (Subsingleton.elim p.1 0)
  have hm : MapsTo (⟨Prod.snd, continuous_snd⟩ : C((Fin 0 → ℂ) × ℂ, ℂ))
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 0 → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) ({0}ᶜ : Set ℂ) :=
    fun p hp => hp.elim (fun h => absurd (Subsingleton.elim p.1 0) h) id
  have h : relativeCohomology.crossProduct ℤ hf hs
      (relativeCohomology.unitClass ℤ complexCompl_zero_eq_empty) (complexClass ℤ) =
      relativeCohomology.map ℤ ℤ 2 (⟨Prod.snd, continuous_snd⟩ : C((Fin 0 → ℂ) × ℂ, ℂ)) hm
        (complexClass ℤ) := by
    rw [relativeCohomology.crossProduct_apply, relativeCohomology.map_unitClass ℤ _
      (Set.mapsTo_preimage Prod.fst _) he complexCompl_zero_eq_empty,
      triadCupProduct_unitClass_two he hf hs]
    exact relativeCohomology.map_map ℤ ℤ 2 _ _ _ _ _ hm
  rw [← complexLineGenerator_eq] at h ⊢
  have hc : MapsTo ((⟨Prod.snd, continuous_snd⟩ : C((Fin 0 → ℂ) × ℂ, ℂ)).comp
      (complexSplitLast 0)) ({0}ᶜ : Set (Fin 1 → ℂ)) ({0}ᶜ : Set ℂ) := mapsTo_oneCoord
  exact ((congrArg (relativeCohomology.map ℤ ℤ 2 (complexSplitLast 0) (mapsTo_complexSplitLast 0))
    h).trans (relativeCohomology.map_map ℤ ℤ 2 _ _ _ _ _ hc))

/-- The pull-back of the complex orientation of `ℂ^1`, read in the real and imaginary parts: it is
the pull-back of the opposite of the canonical generator `e_2`. -/
theorem map_complexGenerator_one {X : Type} [TopologicalSpace X] {S : Set X} (f : C(X, Fin 1 → ℂ))
    (hf : MapsTo f S ({0}ᶜ : Set (Fin 1 → ℂ))) :
    relativeCohomology.map ℤ ℤ 2 f hf (relativeCohomology.complexGenerator 1) =
      relativeCohomology.map ℤ ℤ 2 (complexCoords.comp (oneCoord.comp f))
        (mapsTo_complexCoords.comp (mapsTo_oneCoord.comp hf))
        (-relativeCohomology.euclideanGenerator ℤ 2) :=
  (congrArg _ (complexGenerator_one.trans (congrArg _
    (complexClass_eq_neg_euclideanGenerator ℤ)))).trans ((relativeCohomology.map_map ℤ ℤ 2 oneCoord
      f mapsTo_oneCoord hf _ (mapsTo_oneCoord.comp hf)).trans (relativeCohomology.map_map ℤ ℤ 2
        complexCoords (oneCoord.comp f) mapsTo_complexCoords (mapsTo_oneCoord.comp hf) _ _))

end OpenCochains
