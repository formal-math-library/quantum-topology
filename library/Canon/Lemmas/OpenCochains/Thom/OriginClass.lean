/-
The Thom isomorphism of a trivial complex vector bundle.
-/
import Canon.Lemmas.OpenCochains.ComplexOrientation
import Canon.Lemmas.OpenCochains.Thom.AddLine

/-!
# The Thom isomorphism of a trivial complex vector bundle

The class of the origin of `ℂ^(m + 1)`, over any ring, is the iterated cross product of the class of
the origin of `ℂ`.  Over the integers it is the complex orientation.  The product with its pull-back
to `X × ℂ^(m + 1)` is an isomorphism from the cohomology of `X`.

## Main definitions

* `OpenCochains.originClass R m`.

## Main results

* `OpenCochains.complexGenerator_succ`: the complex orientation.
* `OpenCochains.hasThomIso_trivial`: the isomorphism.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable (R : Type) [CommRing R]

/-- The class of the origin of `ℂ^(m + 1)`. -/
noncomputable def originClass (m : ℕ) :
    relativeCohomology R (Fin (m + 1) → ℂ) R ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * (m + 1)) :=
  match m with
  | 0 => relativeCohomology.map R R 2 oneCoord mapsTo_oneCoord (complexClass R)
  | m + 1 => relativeCohomology.map R R (2 * (m + 1 + 1)) (complexSplitLast (m + 1))
      (mapsTo_complexSplitLast (m + 1))
      (relativeCohomology.crossProduct R (isOpen_preimage_over isOpen_compl_singleton)
        (isOpen_preimage_off _) (originClass m) (complexClass R))

/-- Over the integers the class of the origin is the complex orientation. -/
theorem complexGenerator_succ (m : ℕ) :
    relativeCohomology.complexGenerator (m + 1) = originClass ℤ m := by
  induction m with
  | zero => exact complexGenerator_one
  | succ m h =>
    rw [relativeCohomology.complexGenerator, h, complexLineGenerator_eq]
    rfl

variable {R} {X : Type} [TopologicalSpace X]

/-- The points of `X × ℂ^(m + 1)` off the zero section. -/
def offZeroSection (X : Type) (m : ℕ) : Set (X × (Fin (m + 1) → ℂ)) :=
  Prod.snd ⁻¹' ({0}ᶜ : Set (Fin (m + 1) → ℂ))

/-- The vector of a point of `X × ℂ^(m + 1)`. -/
def vectorPart (X : Type) [TopologicalSpace X] (m : ℕ) :
    C(X × (Fin (m + 1) → ℂ), Fin (m + 1) → ℂ) :=
  ⟨Prod.snd, continuous_snd⟩

/-- The vector respects the points off the zero section. -/
theorem mapsTo_vectorPart (m : ℕ) :
    MapsTo (vectorPart X m) (offZeroSection X m) ({0}ᶜ : Set (Fin (m + 1) → ℂ)) :=
  fun _ h => h

/-- The projection of `X × ℂ^(m + 1)` to `X`. -/
def basePart (X : Type) [TopologicalSpace X] (m : ℕ) : C(X × (Fin (m + 1) → ℂ), X) :=
  ⟨Prod.fst, continuous_fst⟩

/-- A vector of `ℂ^1` as a number. -/
noncomputable def oneHomeo (X : Type) [TopologicalSpace X] : X × ℂ ≃ₜ X × (Fin 1 → ℂ) :=
  (Homeomorph.refl X).prodCongr (Homeomorph.funUnique (Fin 1) ℂ).symm

/-- A vector of `ℂ^(m + 2)` as a vector of `ℂ^(m + 1)` and a number. -/
def succHomeo (X : Type) [TopologicalSpace X] (m : ℕ) :
    (X × (Fin (m + 1) → ℂ)) × ℂ ≃ₜ X × (Fin (m + 1 + 1) → ℂ) where
  toFun p := (p.1.1, Fin.snoc (α := fun _ => ℂ) p.1.2 p.2)
  invFun p := ((p.1, fun i => p.2 i.castSucc), p.2 (Fin.last _))
  left_inv p := by simp
  right_inv p := Prod.ext rfl (Fin.snoc_init_self (α := fun _ => ℂ) p.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The Thom isomorphism of a trivial complex vector bundle.** -/
theorem hasThomIso_trivial (m : ℕ) :
    ∀ {X : Type} [TopologicalSpace X]
      (η : relativeCocycles R (X × (Fin (m + 1) → ℂ)) R (offZeroSection X m) (2 * m + 1 + 1)),
      (Submodule.Quotient.mk η :
        relativeCohomology R (X × (Fin (m + 1) → ℂ)) R (offZeroSection X m) (2 * (m + 1))) =
          relativeCohomology.map R R (2 * (m + 1)) (vectorPart X m) (mapsTo_vectorPart m)
            (originClass R m) →
      HasThomIso (basePart X m) η := by
  induction m with
  | zero =>
    intro X _ η hη
    have hD : offSection X = oneHomeo X ⁻¹' offZeroSection X 0 := by
      ext p
      exact not_congr ⟨fun h => funext fun _ => h, fun h => congrFun h 0⟩
    have hm : MapsTo (oneHomeo X : C(X × ℂ, X × (Fin 1 → ℂ))) (offSection X)
      (offZeroSection X 0) := fun p hp => by rwa [hD] at hp
    refine HasThomIso.of_homeomorph (h := oneHomeo X) (f' := sectionFst X) (D' := offSection X)
      (η' := relativeCocycleMap R R 2 (oneHomeo X : C(X × ℂ, X × (Fin 1 → ℂ))) hm η)
      (fun _ => rfl) hD rfl (hasThomIso_of_thomHom fun n => isExactAt_cone_section _ ?_ n)
    have h₁ : MapsTo (oneCoord.comp (vectorPart X 0)) (offZeroSection X 0) ({0}ᶜ : Set ℂ) :=
      mapsTo_oneCoord.comp (mapsTo_vectorPart 0)
    have h₂ : MapsTo ((oneCoord.comp (vectorPart X 0)).comp
      (oneHomeo X : C(X × ℂ, X × (Fin 1 → ℂ)))) (offSection X) ({0}ᶜ : Set ℂ) := h₁.comp hm
    have e : (Submodule.Quotient.mk η :
        relativeCohomology R (X × (Fin 1 → ℂ)) R (offZeroSection X 0) 2) =
          relativeCohomology.map R R 2 (oneCoord.comp (vectorPart X 0)) h₁ (complexClass R) :=
      hη.trans (relativeCohomology.map_map R R 2 oneCoord (vectorPart X 0) mapsTo_oneCoord
        (mapsTo_vectorPart 0) _ h₁)
    rw [← map_snd_complexClass (X := X)]
    exact (congrArg (relativeCohomology.map R R 2 (oneHomeo X : C(X × ℂ, X × (Fin 1 → ℂ))) hm)
      e).trans (relativeCohomology.map_map R R 2 (oneCoord.comp (vectorPart X 0)) _ h₁ hm _ h₂)
  | succ m ih =>
    intro X _ η hη
    let D' : Set ((X × (Fin (m + 1) → ℂ)) × ℂ) :=
      Prod.fst ⁻¹' offZeroSection X m ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)
    have hD : D' = succHomeo X m ⁻¹' offZeroSection X (m + 1) := by
      ext p
      change ¬p.1.2 = 0 ∨ ¬p.2 = 0 ↔ ¬Fin.snoc (α := fun _ => ℂ) p.1.2 p.2 = 0
      rw [← not_and_or]
      refine not_congr ⟨fun h => ?_, fun h => ⟨funext fun i => ?_, ?_⟩⟩
      · rw [h.1, h.2]
        exact funext fun i => Fin.lastCases (by simp) (by simp) i
      · simpa using congrFun h i.castSucc
      · simpa using congrFun h (Fin.last _)
    have hm : MapsTo (succHomeo X m : C((X × (Fin (m + 1) → ℂ)) × ℂ, X × (Fin (m + 2) → ℂ))) D'
      (offZeroSection X (m + 1)) := fun p hp => by rwa [hD] at hp
    refine HasThomIso.of_homeomorph (h := succHomeo X m) (f' := (basePart X m).comp (sectionFst _))
      (D' := D') (η' := relativeCocycleMap R R (2 * m + 2 + 1 + 1)
        (succHomeo X m : C((X × (Fin (m + 1) → ℂ)) × ℂ, X × (Fin (m + 2) → ℂ))) hm η)
      (fun _ => rfl) hD rfl (hasThomIso_crossProduct (S := offZeroSection X m) ?_ ih _ ?_)
    · exact isOpen_compl_singleton.preimage continuous_snd
    · let σ : C((X × (Fin (m + 1) → ℂ)) × ℂ, X × (Fin (m + 2) → ℂ)) := succHomeo X m
      have h₁ : MapsTo ((complexSplitLast (m + 1)).comp (vectorPart X (m + 1)))
        (offZeroSection X (m + 1))
        (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin (m + 1) → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) :=
        (mapsTo_complexSplitLast (m + 1)).comp (mapsTo_vectorPart (m + 1))
      have h₂ : MapsTo (((complexSplitLast (m + 1)).comp (vectorPart X (m + 1))).comp σ) D'
        (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin (m + 1) → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) := h₁.comp hm
      have hc : ((complexSplitLast (m + 1)).comp (vectorPart X (m + 1))).comp σ =
          (vectorPart X m).prodMap (ContinuousMap.id ℂ) := by
        refine ContinuousMap.ext fun p => Prod.ext (funext fun i => ?_) ?_
        · exact Fin.snoc_castSucc (α := fun _ => ℂ) _ _ _
        · exact Fin.snoc_last (α := fun _ => ℂ) _ _
      have e := hη.trans (relativeCohomology.map_map R R (2 * (m + 1 + 1))
        (complexSplitLast (m + 1)) (vectorPart X (m + 1)) (mapsTo_complexSplitLast (m + 1))
        (mapsTo_vectorPart (m + 1)) _ h₁)
      refine (congrArg (relativeCohomology.map R R (2 * (m + 1 + 1)) σ hm) e).trans
        ((relativeCohomology.map_map R R (2 * (m + 1 + 1)) _ σ h₁ hm _ h₂).trans ?_)
      have hid : MapsTo (ContinuousMap.id ℂ) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) := fun _ h => h
      refine (LinearMap.congr_fun (relativeCohomology.map_congr R R (2 * (m + 1 + 1)) h₂
        (hc ▸ h₂) hc) _).trans ((relativeCohomology.map_crossProduct R
          (isOpen_preimage_over isOpen_compl_singleton) (isOpen_preimage_off _)
          (isOpen_preimage_over (isOpen_compl_singleton.preimage continuous_snd))
          (isOpen_preimage_off _) (vectorPart X m) (ContinuousMap.id ℂ) (mapsTo_vectorPart m) hid
          (originClass R m) (complexClass R)).trans ?_)
      rw [LinearMap.congr_fun (relativeCohomology.map_id R R ({0}ᶜ : Set ℂ) 2 hid)]
      rfl

end OpenCochains
