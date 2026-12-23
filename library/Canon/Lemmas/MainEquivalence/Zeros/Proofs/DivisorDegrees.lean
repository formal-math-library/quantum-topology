import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DegreeClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ClassTorusStep
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ConstantFamilies
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.NormalDivisorKernel
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.TupleSheaves

/-!
# Functions on local systems at the lines of divisors

Let `T = B 𝔾ₘ`, and let the functions of an affine family over `V × T` near finite subsets of a
curve have degrees.  Take the functions on local systems with values in this family, multiply them
with a sheaf from the `V`-local systems and with the Poincaré kernel, and take the direct image
along the local systems.  This is a sheaf on the stack of lines.  It receives jointly universal
invariant arrows from sheaves on tuples of points: the direct images along the `V`-local systems of
the functions of each degree at a constant local system of rank one, multiplied with the same sheaf.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main definitions

* `MainEquivalence.FunctionDegrees.atPoint`: the functions of a degree at a point of `T`.
* `MainEquivalence.FunctionDegrees.timesKernel`: the functions of a degree times a kernel.

## Main results

* `MainEquivalence.exists_kernel_isUniversalInvariant`: these arrows.
* `MainEquivalence.FunctionDegrees.exists_isUniversalInvariant_divisors`: their equation, for given
  isomorphisms between the functions of a degree at the point and their products with the kernel.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial Opposite SSet ClassicalLanglands
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.BunPicard
open LanglandsSpectral LanglandsStatement SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W' V T : Prestack k} {f : W' ⟶ prod V T} {c : (SheafClasses T)ˣ}
  {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}

/-- **The functions of a degree** at the `V`-local systems and tuples of points, for a point of
`T`. -/
def FunctionDegrees.atPoint (d : FunctionDegrees c β) (π : point k ⟶ T) (i : ℕ) :
    ActedSheaf (s := fun σ : Equiv.Perm (ULift.{u} (Fin i)) =>
        prod.map (𝟙 (localSystems X V)) (tuplesDiagonal X σ))
      fun σ τ => prodMap_of_comp (localSystems X V) (tuplesDiagonal_comp X τ σ).symm :=
  ActedSheaf.alongFirst (s := fun σ : Equiv.Perm (ULift.{u} (Fin i)) => tuplesDiagonal X σ)
    (localSystemsMap X (prod.lift (𝟙 V) (toPoint V ≫ π)))
    (fun σ τ => (tuplesDiagonal_comp X τ σ).symm) (d.atTuples i)

/-- The functions of a degree at a point of `T`, times a sheaf on the `V`-local systems. -/
abbrev FunctionDegrees.timesAtPoint (d : FunctionDegrees c β) (π : point k ⟶ T)
    (E : sheafColours (localSystems X V)) (i : ℕ) :
    ActedSheaf (s := fun σ : Equiv.Perm (ULift.{u} (Fin i)) =>
        prod.map (𝟙 (localSystems X V)) (tuplesDiagonal X σ))
      fun σ τ => prodMap_of_comp (localSystems X V) (tuplesDiagonal_comp X τ σ).symm :=
  ActedSheaf.timesFst (s := fun σ : Equiv.Perm (ULift.{u} (Fin i)) => tuplesDiagonal X σ)
    (fun σ τ => (tuplesDiagonal_comp X τ σ).symm) (d.atPoint π i) E

/-- Local systems with values in a product are pairs of local systems. -/
instance isIso_lift_localSystemsMap :
    IsIso (prod.lift (localSystemsMap X (prod.fst V T)) (localSystemsMap X (prod.snd V T))) := by
  have h : prod.lift (prod.fst V T) (prod.snd V T) = 𝟙 _ :=
    prod.hom_ext ((prod.lift_fst _ _).trans (Category.id_comp _).symm)
      ((prod.lift_snd _ _).trans (Category.id_comp _).symm)
  rw [lift_localSystemsMap, h, localSystemsMap_id, Category.id_comp]
  infer_instance

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

section Kernel

variable (d : FunctionDegrees c β) (π : point k ⟶ T)
  (K : sheafColours (prod (localSystems X T) (bunStack X (lineUnits k)).deRham)) (i : ℕ)

/-- The functions of a degree at a point of `T`, over the local systems with values in `V × T`. -/
abbrev FunctionDegrees.overAtPoint :
    ActedSheaf (s := fun σ : Equiv.Perm (ULift.{u} (Fin i)) => prod.map (𝟙 (localSystems X V))
        (prod.map (𝟙 (localSystems X T)) (tuplesDiagonal X σ)))
      fun σ τ => prodMap_of_comp _ (prodMap_of_comp _ (tuplesDiagonal_comp X τ σ).symm) :=
  ActedSheaf.overProduct (s := fun σ : Equiv.Perm (ULift.{u} (Fin i)) => tuplesDiagonal X σ)
    (fun σ τ => (tuplesDiagonal_comp X τ σ).symm) (localSystems X T) (d.atPoint π i)

/-- The functions of a degree times a kernel at the lines of divisors. -/
abbrev FunctionDegrees.timesKernel :
    ActedSheaf (s := fun σ : Equiv.Perm (ULift.{u} (Fin i)) => prod.map (𝟙 (localSystems X V))
        (prod.map (𝟙 (localSystems X T)) (tuplesDiagonal X σ)))
      fun σ τ => prodMap_of_comp _ (prodMap_of_comp _ (tuplesDiagonal_comp X τ σ).symm) :=
  (ActedSheaf.overFactors (s := fun σ : Equiv.Perm (ULift.{u} (Fin i)) => tuplesDiagonal X σ)
    (localSystemsMap X (prod.fst V T)) (localSystemsMap X (prod.snd V T))
      (fun σ τ => (tuplesDiagonal_comp X τ σ).symm) (d.atTuples i)).tensor
    (ActedSheaf.ofKernel (s := fun σ : Equiv.Perm (ULift.{u} (Fin i)) => tuplesDiagonal X σ)
      (fun σ τ => (tuplesDiagonal_comp X τ σ).symm) (fun σ => tuplesDiagonal_divisorOfTuple σ)
        (localSystems X V) K)

variable {π K}

/-- **The functions on local systems at the lines of divisors**, for given isomorphisms of the
products with the kernel. -/
theorem FunctionDegrees.exists_isUniversalInvariant_divisors
    {N : qcohHo.obj (op (localSystems X (prod V T)))}
    {t : ∀ i, (d.atTuples i).obj ⟶
      (sheafPullback (prod.fst _ (tuplesDeRham X (ULift.{u} (Fin i))))).obj N}
    (ht : IsUniversalInvariant (fun i => (d.atTuples i).onArrows) t)
    (hK : ∀ i : ℕ, IsUnit (pullbackClass (prod.map (𝟙 (localSystems X T))
      (divisorOfTuple X (ULift.{u} (Fin i)))) (toSkeleton K)))
    (hV : IsPerfectArtinStack (localSystems X V)) (hT : IsPerfectArtinStack (localSystems X T))
    (K' : sheafColours (prod (localSystems X T) (bunStack X (lineUnits k)).deRham))
    [ExactPairing K' K] {Φ : sheafColours (prod (localSystems X T) (point k)) ⥤
      sheafColours (bunStack X (lineUnits k)).deRham} [Φ.IsEquivalence]
    (hΦ : HasTransform (prod.map (𝟙 _) (toPoint _)) (prod.snd (localSystems X T) _) K Φ)
    (E : sheafColours (localSystems X V)) (M : ∀ i, TupleSheaf X (ULift.{u} (Fin i)))
    {α : ∀ i, (colourPullback (prod.snd (localSystems X V) _)).obj (M i).obj ⟶
      (d.timesAtPoint π E i).obj} (hα : ∀ i, IsDirectImage _ (α i))
    (hα' : ∀ i (σ : Equiv.Perm (ULift.{u} (Fin i))),
      (colourPullback (prod.snd (localSystems X V) _)).map ((M i).move σ).hom ≫
        pullImage (prod.map_snd (𝟙 _) (tuplesDiagonal X σ)) (α i) =
          α i ≫ ((d.timesAtPoint π E i).move σ).hom)
    {φ : ∀ i, (d.overAtPoint π i).obj ≅ (d.timesKernel K i).obj}
    (hφ : ∀ i, (d.overAtPoint π i).IsEquivariant (d.timesKernel K i) (φ i).hom)
    {p₀ : prod (localSystems X V) (prod (localSystems X T) (point k)) ⟶ localSystems X (prod V T)}
    (hp₀ : p₀ = overFactors (localSystemsMap X (prod.fst V T)) (localSystemsMap X (prod.snd V T))
      (point k) ≫ prod.fst _ _) {P : sheafColours (bunStack X (lineUnits k)).deRham}
    {ε : (colourPullback (prod.snd (localSystems X V) _ ≫ prod.snd (localSystems X T) _)).obj P ⟶
      (kernelTensorOver (toPoint _) K (localSystems X V)).obj
        ((colourPullback (prod.fst _ _)).obj E ⊗
          (colourPullback p₀).obj ((toSheafColours _).obj N))} (hε : IsDirectImage _ ε) :
    ∃ t' : ∀ i, (M i).obj ⟶ (colourPullback (divisorOfTuple X _)).obj P,
      IsUniversalInvariant (fun i => (M i).onArrows fun σ =>
        colourPullback_of_comp (tuplesDiagonal_divisorOfTuple σ)) t' ∧
      ∀ i, (colourPullback (prod.snd (localSystems X V) _ ≫ prod.snd (localSystems X T) _)).map
          (t' i) ≫ pullImage (map_map_snd_snd (divisorOfTuple X _)) ε =
        ActedSheaf.timesKernelArrow (s := fun σ : Equiv.Perm (ULift.{u} (Fin i)) =>
            tuplesDiagonal X σ) (fun σ τ => (tuplesDiagonal_comp X τ σ).symm) (d.atTuples i)
          (fun σ => tuplesDiagonal_divisorOfTuple σ) (φ i) hp₀ (t i) (α i) :=
  exists_isUniversalInvariant_overFactors
    (s := fun i (σ : Equiv.Perm (ULift.{u} (Fin i))) => tuplesDiagonal X σ)
    (fun _ σ τ => (tuplesDiagonal_comp X τ σ).symm)
    (fun _ σ => tuplesDiagonal_divisorOfTuple σ) d.atTuples ht hK
    (fun _ => isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
      isUniversallyLeftAdjointable_projectiveLine _) hV hT K' hΦ E M hα hα' hφ hp₀ hε

end Kernel

variable {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ T.obj}

/-- **The functions on local systems at the lines of divisors.** -/
theorem exists_kernel_isUniversalInvariant (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    {L : (QCoh T : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle T L) (π : point k ⟶ T)
    (hc : (c : SheafClasses T) * Prestack.sheafClass L = 1)
    (hV : IsPerfectArtinStack (localSystems X V)) (hT : IsPerfectArtinStack (localSystems X T)) :
    ∃ K : SheafClasses (prod (localSystems X T) (bunStack X (lineUnits k)).deRham),
      (∀ (κ : Type u) [Fintype κ], pullbackClass (prod.map (𝟙 _) (divisorOfTuple X κ)) K =
        valuesClass (universalMap X T) fun _ => Prestack.sheafClass L) ∧
      ∀ (d : FunctionDegrees c β) {N : qcohHo.obj (op (localSystems X (prod V T)))}
        {t : ∀ i, (d.atTuples i).obj ⟶
          (sheafPullback (prod.fst _ (tuplesDeRham X (ULift.{u} (Fin i))))).obj N},
        IsUniversalInvariant (fun i => (d.atTuples i).onArrows) t →
        ∀ (E : sheafColours (localSystems X V)) (M : ∀ i, TupleSheaf X (ULift.{u} (Fin i)))
          {α : ∀ i, (colourPullback (prod.snd (localSystems X V) _)).obj (M i).obj ⟶
            (d.timesAtPoint π E i).obj},
        (∀ i, IsDirectImage _ (α i)) →
        (∀ i (σ : Equiv.Perm (ULift.{u} (Fin i))),
          (colourPullback (prod.snd (localSystems X V) _)).map ((M i).move σ).hom ≫
            pullImage (prod.map_snd (𝟙 _) (tuplesDiagonal X σ)) (α i) =
              α i ≫ ((d.timesAtPoint π E i).move σ).hom) →
        ∀ {P : sheafColours (bunStack X (lineUnits k)).deRham},
        IsImageClass (prod.snd (localSystems X (prod V T)) _) (pullbackClass (prod.fst _ _)
          (toSkeleton ((toSheafColours _).obj N) *
            pullbackClass (localSystemsMap X (prod.fst V T)) (toSkeleton E)) *
              pullbackClass (prod.map (localSystemsMap X (prod.snd V T)) (𝟙 _)) K) (toSkeleton P) →
        ∃ t' : ∀ i, (M i).obj ⟶ (colourPullback (divisorOfTuple X _)).obj P,
          IsUniversalInvariant (fun i => (M i).onArrows fun σ =>
            colourPullback_of_comp (tuplesDiagonal_divisorOfTuple σ)) t' := by
  obtain ⟨K, K', ⟨_⟩, hK₁, hK₂, hK₃⟩ := exists_normalDivisorKernel X hζ hL π
  refine ⟨toSkeleton K, hK₂, fun d N t ht E M α hα hαs P hP => ?_⟩
  have : IsIso (prod.lift (toPoint (bunStack X (lineUnits k)).deRham) (𝟙 _)) :=
    ⟨prod.snd _ _, prod.lift_snd _ _, prod.hom_ext (toPoint_ext _ _) (by
      rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp])⟩
  obtain ⟨Φ, _, hΦ⟩ := hK₃ (toPoint _) (𝟙 _) (K₁ := K) (by
    rw [prodMap_id, LanglandsSpectral.RankOne.DerivedPoint.pullbackClass_id_apply])
  let p := localSystemsMap X (prod.fst V T)
  let b := localSystemsMap X (prod.snd V T)
  have : IsIso (prod.lift p b) := isIso_lift_localSystemsMap
  have ha : localSystemsMap X (prod.lift (𝟙 V) (toPoint V ≫ π)) ≫ p = 𝟙 _ := by
    rw [← localSystemsMap_comp, prod.lift_fst, localSystemsMap_id]
  have ha' : localSystemsMap X (prod.lift (𝟙 V) (toPoint V ≫ π)) ≫ b =
      toPoint _ ≫ (localSystemsPointIso X).inv ≫ localSystemsMap X π := by
    have h : toPoint (localSystems X V) ≫ (localSystemsPointIso X).inv =
        localSystemsMap X (toPoint V) := (Iso.comp_inv_eq _).2 (toPoint_ext _ _)
    rw [← localSystemsMap_comp, prod.lift_snd, localSystemsMap_comp, ← Category.assoc, h]
  have hv (i : ℕ) : valuesClass (universalMap X T) (fun _ : ULift.{u} (Fin i) =>
      (c : SheafClasses T)) * valuesClass (universalMap X T) (fun _ : ULift.{u} (Fin i) =>
        Prestack.sheafClass L) = 1 := by
    rw [valuesClass, valuesClass, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [← map_mul, hc, map_one]
  have hm (i : ℕ) : ∃ m, Prestack.sheafClass (d.atTuples i).obj.as.as *
      pullbackClass (prod.map b (divisorOfTuple X _)) (toSkeleton K) =
        pullbackClass (prod.map p (𝟙 _)) m := by
    obtain ⟨m, hm⟩ := d.exists_sheafClass_atTuples i
    have h : prod.map b (divisorOfTuple X (ULift.{u} (Fin i))) =
        prod.map b (𝟙 _) ≫ prod.map (𝟙 _) (divisorOfTuple X _) := by
      rw [prod.map_map, Category.comp_id, Category.id_comp]
    refine ⟨m, ?_⟩
    rw [hm, h, ← pullbackClass_pullbackClass, hK₂, ← valuesClass_comp,
      ← prodMap_localSystemsMap_universal, valuesClass_prodMap, mul_assoc, ← map_mul, hv, map_one,
      mul_one]
  exact exists_isUniversalInvariant_of_class
    (s := fun i (σ : Equiv.Perm (ULift.{u} (Fin i))) => tuplesDiagonal X σ) _
    (fun i σ τ => (tuplesDiagonal_comp X τ σ).symm)
    (fun i σ => tuplesDiagonal_divisorOfTuple σ) d.atTuples ht
    (fun i => hK₂ (ULift.{u} (Fin i)) ▸ IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (hv i)))
    (fun i => isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
      isUniversallyLeftAdjointable_projectiveLine _) hV hT K' hΦ E M hα hαs ha ha' hK₁ hm
    (fun g hg => isIso_of_isIso_constant hζ _ g hg) hP

end MainEquivalence

end
