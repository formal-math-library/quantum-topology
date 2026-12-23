import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ForgetPoints
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.PowerMaps

/-!
# Values near tuples of distinct points

A map to a stack `Y` from the neighbourhood of a tuple of distinct points has values at the points,
and is determined by them: over these tuples the prestack of maps is a product of powers of `Y` with
the tuples.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `MainEquivalence.distinctValues X Y i`: the values at some of the points.
* `MainEquivalence.distinctForget`: some of the points are left out.
* `MainEquivalence.isPointwiseEquivalence_values`,
  `MainEquivalence.isPointwiseEquivalence_values_sum`: the prestack of maps is a product.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsStatement SatakeTheory
  SatakeTheory.Tori AlgebraicGeometry
open Limits (Fan IsLimit productIsProduct)

noncomputable section

namespace MainEquivalence

attribute [local instance] hasFiniteProducts_prestack

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (Y : Prestack k)
  {Z : Prestack k} {κ μ ν : Type u}

/-- Maps into products after another map. -/
theorem comp_prodLift {S S' A B : Prestack k} (g : S' ⟶ S) (a : S ⟶ A) (b : S ⟶ B) :
    g ≫ prod.lift a b = prod.lift (g ≫ a) (g ≫ b) :=
  prod.hom_ext (by rw [Category.assoc, prod.lift_fst, prod.lift_fst])
    (by rw [Category.assoc, prod.lift_snd, prod.lift_snd])

/-- Maps into a product of three prestacks. -/
theorem lift_prodAssoc {S U V W : Prestack k} (a : S ⟶ prod U V) (b : S ⟶ W) :
    prod.lift a b ≫ (prodAssoc U V W).hom =
      prod.lift (a ≫ prod.fst U V) (prod.lift (a ≫ prod.snd U V) b) := by
  refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;> simp only [prodAssoc, Category.assoc,
    prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_fst.{u},
    Category.comp_id]

/-- Some points of tuples of distinct points are left out. -/
def distinctForget {i : μ → κ} (hi : Function.Injective i) :
    distinctTuples X κ ⟶ distinctTuples X μ :=
  subprestack.map distinctPoints_closed (tuplesDiagonal X i) distinctPoints_closed
    fun _ hx => tuplesDiagonal_mem_distinctPoints X hi hx

theorem distinctSpreadForget_proj {i : μ → κ} (hi : Function.Injective i) :
    distinctSpreadForget X Y hi ≫ distinctSpreadProj X Y μ =
      distinctSpreadProj X Y κ ≫ distinctForget X hi := by
  have h (κ : Type u) : distinctSpreadProj X Y κ ≫ distinctInclusion X κ =
    distinctSpreadInclusion X Y κ ≫ spreadProj X Y κ := subprestack.map_ι _ _ _ _
  have h' : distinctForget X hi ≫ distinctInclusion X μ =
    distinctInclusion X κ ≫ tuplesDiagonal X i := subprestack.map_ι _ _ _ _
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((cancel_mono
    (InfinityCat.fullSubcomplex (tuplesDeRham X μ).points (distinctPoints X μ)).ι).1 ?_))
  refine congrArg Hom.points (?_ : (distinctSpreadForget X Y hi ≫ distinctSpreadProj X Y μ) ≫
    distinctInclusion X μ = (distinctSpreadProj X Y κ ≫ distinctForget X hi) ≫
      distinctInclusion X μ)
  rw [Category.assoc, Category.assoc, h, h', ← Category.assoc, distinctSpreadForget_inclusion,
    Category.assoc, spreadDiagonal_proj, ← Category.assoc, ← Category.assoc, h]

variable [Finite μ]

/-- The values at some points of tuples of distinct points. -/
def distinctValues (i : μ → κ) : distinctSpread X Y κ ⟶ ∏ᶜ fun _ : μ => Y :=
  Limits.Pi.lift fun j => distinctSpreadInclusion X Y κ ≫ entryValue X Y (i j)

theorem distinctValues_π (i : μ → κ) (j : μ) : distinctValues X Y i ≫ Limits.Pi.π _ j =
    distinctSpreadInclusion X Y κ ≫ entryValue X Y (i j) :=
  Limits.Pi.lift_π _ _

variable {Y} in
/-- The values of a map followed by a map of targets. -/
theorem distinctSpreadMap_values (g : Y ⟶ Z) (i : μ → κ) :
    distinctSpreadMap X g κ ≫ distinctValues X Z i =
      distinctValues X Y i ≫ Limits.Pi.map fun _ => g := by
  refine Limits.Pi.hom_ext _ _ fun j => ?_
  rw [Category.assoc, distinctValues_π, ← Category.assoc, distinctSpreadMap_inclusion,
    Category.assoc, spreadMap_entryValue, Category.assoc, Limits.Pi.map_π, ← Category.assoc,
    ← Category.assoc, distinctValues_π]

/-- The values when the other points are left out. -/
theorem distinctSpreadForget_values {i : μ → κ} (hi : Function.Injective i) :
    distinctSpreadForget X Y hi ≫ distinctValues X Y id = distinctValues X Y i := by
  refine Limits.Pi.hom_ext _ _ fun j => ?_
  rw [Category.assoc, distinctValues_π, ← Category.assoc, distinctSpreadForget_inclusion,
    Category.assoc, spreadDiagonal_entryValue, distinctValues_π]
  rfl

variable [CharZero k] [IsSeparated X.hom] {Y} (hY : IsDerivedStack Y.obj)

include hY

/-- **Over tuples of distinct points** the prestack of maps is a product with a power. -/
theorem isPointwiseEquivalence_values : IsPointwiseEquivalence
    (prod.lift (distinctValues X Y (id : μ → μ)) (distinctSpreadProj X Y μ)) :=
  isPointwiseEquivalence_distinctSpread hY (productIsProduct fun _ : μ => Y)

/-- **Over tuples of distinct points** the prestack of maps is a product with two powers, when the
points are divided into two sets. -/
theorem isPointwiseEquivalence_values_sum [Finite ν] {i : μ → κ} {j : ν → κ}
    (h : Function.Bijective (Sum.elim i j)) :
    IsPointwiseEquivalence (prod.lift (distinctValues X Y i)
      (prod.lift (distinctValues X Y j) (distinctSpreadProj X Y κ))) := by
  have : Finite κ := .of_surjective _ h.2
  let e := Equiv.ofBijective _ h
  let M := ∏ᶜ fun _ : μ => Y
  let N := ∏ᶜ fun _ : ν => Y
  let c (x : κ) : prod M N ⟶ Y := (e.symm x).elim (fun a => prod.fst M N ≫ Limits.Pi.π _ a)
    fun a => prod.snd M N ≫ Limits.Pi.π _ a
  have hi (a : μ) : c (i a) = prod.fst M N ≫ Limits.Pi.π _ a :=
    congrArg (Sum.elim _ _) (e.symm_apply_apply (.inl a))
  have hj (a : ν) : c (j a) = prod.snd M N ≫ Limits.Pi.π _ a :=
    congrArg (Sum.elim _ _) (e.symm_apply_apply (.inr a))
  have hc : IsLimit (Fan.mk (prod M N) c) := Fan.IsLimit.mk _
    (fun s => prod.lift (Limits.Pi.lift fun a => s.proj (i a))
      (Limits.Pi.lift fun a => s.proj (j a)))
    (fun s x => by
      obtain ⟨a | a, rfl⟩ := h.2 x
      · refine (congrArg (_ ≫ ·) (hi a)).trans ?_
        rw [← Category.assoc, prod.lift_fst, Limits.Pi.lift_π]
        rfl
      · refine (congrArg (_ ≫ ·) (hj a)).trans ?_
        rw [← Category.assoc, prod.lift_snd, Limits.Pi.lift_π]
        rfl)
    fun s m hm => by
      refine prod.hom_ext (Limits.Pi.hom_ext _ _ fun a => ?_) (Limits.Pi.hom_ext _ _ fun a => ?_)
      · rw [prod.lift_fst, Limits.Pi.lift_π, Category.assoc, ← hi, ← hm]
        rfl
      · rw [prod.lift_snd, Limits.Pi.lift_π, Category.assoc, ← hj, ← hm]
        rfl
  let b := hc.lift (Fan.mk _ fun x => distinctSpreadInclusion X Y κ ≫ entryValue X Y x)
  have hb (x : κ) : b ≫ c x = distinctSpreadInclusion X Y κ ≫ entryValue X Y x := hc.fac _ ⟨x⟩
  have h₁ : b ≫ prod.fst M N = distinctValues X Y i := Limits.Pi.hom_ext _ _ fun a => by
    rw [Category.assoc, ← hi, hb, distinctValues_π]
  have h₂ : b ≫ prod.snd M N = distinctValues X Y j := Limits.Pi.hom_ext _ _ fun a => by
    rw [Category.assoc, ← hj, hb, distinctValues_π]
  refine Eq.mp (congrArg IsPointwiseEquivalence ?_)
    ((isPointwiseEquivalence_distinctSpread (X := X) hY hc).comp
      (isPointwiseEquivalence_of_isIso (prodAssoc M N (distinctTuples X κ)).hom))
  exact (lift_prodAssoc b _).trans (congrArg₂ (fun f g => prod.lift f (prod.lift g _)) h₁ h₂)

end MainEquivalence
