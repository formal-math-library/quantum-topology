import Canon.Lemmas.MainEquivalence.CompactValues.ReachedObjects
import Canon.Lemmas.MainEquivalence.Reducible.LabelTelescopes

/-!
# Telescopes of labels are reached from products

A telescope of sums of invariants of products of labels is reached from the products: the maps from
a compact object to its value are sums of maps through values at products.

## Main results

* `SatakeTheory.MainEquivalence.IsInvariantSum.exists_comp_eq_id`: sums of invariants are retracts.
* `SatakeTheory.MainEquivalence.LabelTelescope.reachedObjects`: the theorem.
-/

universe w v' v u' u

open CategoryTheory Limits MonoidalCategory Pretriangulated BraidRep SatakeTheory.CoarseFunctor
  Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

/-- **Sums of invariants are retracts** of objects to which the objects with actions map. -/
theorem IsInvariantSum.exists_comp_eq_id {A I : Type*} [Category* A] [Preadditive A]
    {H : I → Type*} [∀ i, Group (H i)] [∀ i, Finite (H i)] {G : I → A} {m : ∀ i, H i → (G i ⟶ G i)}
    {b : A} {ω : ∀ i, G i ⟶ b} (hm : ∀ i σ τ, m i (σ * τ) = m i τ ≫ m i σ)
    (hG : ∀ n : ℕ, n ≠ 0 → ∀ X : A, IsIso (n • 𝟙 X)) (h : IsInvariantSum m ω) {B : A}
    {j : ∀ i, G i ⟶ B} {p : B ⟶ b} (hp : ∀ i, j i ≫ p = ω i) : ∃ s : b ⟶ B, s ≫ p = 𝟙 b := by
  have := fun i => Fintype.ofFinite (H i)
  have (i : I) : IsIso (Fintype.card (H i) • 𝟙 (G i)) := hG _ Fintype.card_ne_zero _
  obtain ⟨s, hs, -⟩ := h.2 (fun i => inv (Fintype.card (H i) • 𝟙 (G i)) ≫ (∑ σ, m i σ) ≫ j i)
    fun i τ => by
      have h₁ : m i τ ≫ ∑ σ, m i σ = ∑ σ, m i σ := by
        rw [Preadditive.comp_sum]
        exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => (hm i σ τ).symm
      have h₂ : m i τ ≫ inv (Fintype.card (H i) • 𝟙 (G i)) =
          inv (Fintype.card (H i) • 𝟙 (G i)) ≫ m i τ := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        simp
      rw [reassoc_of% h₂, reassoc_of% h₁]
  refine ⟨s, (h.2 ω h.1).unique (fun i => ?_) fun i => Category.comp_id _⟩
  rw [reassoc_of% hs, hp, IsIso.inv_comp_eq]
  simp [Preadditive.sum_comp, h.1]

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {𝒞 : Type u} [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.OplaxMonoidal] {J : 𝒟} {C : 𝒞}
  {ι : Ψ.obj J ⟶ C} {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯]
  [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯]
  {Q : 𝒞 ⥤ 𝒯} {Z : 𝒯} {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D] {H : 𝒯 ⥤ D}
  [H.CommShift ℤ] [H.IsTriangulated] [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) H] {P : D}
  {S : ObjectProperty 𝒯}

/-- **Telescopes of products of labels are reached from the products.** -/
theorem LabelTelescope.reachedObjects (T : LabelTelescope.{w} ι Q Z)
    (h𝒯 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒯, IsIso (n • 𝟙 X)) (hP : factorsFiniteSums.{w} D P)
    (hS : ∀ n K, S (Q.obj ((labelProducts Ψ C n).obj K))) : reachedObjects S H P Z := by
  obtain ⟨a, b, hT, -⟩ := T.exists_triangle
  refine reachedObjects_telescope hP hT fun m => ?_
  have hm (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
      Q.map (Ψ.obj (T.label m) ◁ (permPow C n (σ * τ)).hom) =
        Q.map (Ψ.obj (T.label m) ◁ (permPow C n τ).hom) ≫
          Q.map (Ψ.obj (T.label m) ◁ (permPow C n σ).hom) := by
    rw [map_mul, ← Q.map_comp, ← MonoidalCategory.whiskerLeft_comp]
    rfl
  obtain ⟨s, hs⟩ := (T.isInvariantSum m).exists_comp_eq_id hm h𝒯
    (j := fun n => Sigma.ι (fun n : ULift.{w} ℕ => Q.obj ((labelProducts Ψ C n.down).obj _)) ⟨n⟩)
    (p := Sigma.desc fun n => T.toPart m n.down) fun n => Sigma.ι_desc _ _
  exact (MainEquivalence.reachedObjects S H P).prop_of_retract ⟨s, _, hs⟩
    (reachedObjects_sigma hP fun n => reachedObjects_of_prop (hS _ _))

variable {𝒯' : Type*} [Category* 𝒯'] [Preadditive 𝒯'] [HasZeroObject 𝒯'] [HasShift 𝒯' ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯' n).Additive] [Pretriangulated 𝒯'] {I : 𝒯 ⥤ 𝒯'} [I.CommShift ℤ]
  [I.IsTriangulated] [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) I] {H' : 𝒯' ⥤ D}
  [H'.CommShift ℤ] [H'.IsTriangulated] [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) H']
  {S' : ObjectProperty 𝒯'}

/-- **The images of telescopes** of products of labels are reached from the images of the
products. -/
theorem LabelTelescope.reachedObjects_map (T : LabelTelescope.{w} ι Q Z)
    (h𝒯 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒯, IsIso (n • 𝟙 X)) (hP : factorsFiniteSums.{w} D P)
    (hS : ∀ n K, S' (I.obj (Q.obj ((labelProducts Ψ C n).obj K)))) :
    MainEquivalence.reachedObjects S' H' P (I.obj Z) := by
  refine fun a => AddSubgroup.closure_mono ?_
    (T.reachedObjects (H := I ⋙ H') (S := fun M => S' (I.obj M)) h𝒯 hP hS a)
  rintro _ ⟨M, hM, b, f, rfl⟩
  exact ⟨_, hM, b, I.map f, rfl⟩

end SatakeTheory.MainEquivalence
