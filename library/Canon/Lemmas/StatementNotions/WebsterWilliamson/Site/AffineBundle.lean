import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StackMap

/-!
# Affine bundles of quotient stacks from families of points

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsUniversal.of_family`: let the points of the source over a
  point of the target be the members of a natural family, each of exactly one. If the parameters of
  the family are functions, then the member for the variables of a polynomial ring is universal.
* `WebsterWilliamson.QuotientStack.Map.IsUniversal.of_bijective`: the same, if the groups agree.
* `WebsterWilliamson.QuotientStack.Map.IsAffineBundle.of_existsUnique`: a space modulo a subgroup
  with a complement that is an affine space, over the space modulo the group.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack.Map

variable {k : Type} [CommRing k] {S T : QuotientStack k} {φ : Map S T}

namespace IsUniversal

variable {A : Type} [CommRing A] [Algebra k A] {ι : Type}

/-- A natural family of points over the point `y`, with functions as parameters, gives a universal
point. -/
theorem of_family {y : T.Points A}
    {x : ∀ {C : Type} [CommRing C] [Algebra k C], (A →ₐ[k] C) → (ι → C) → S.Points C}
    {h : ∀ {C : Type} [CommRing C] [Algebra k C], (A →ₐ[k] C) → (ι → C) → T.Group C}
    (mapPoint_x : ∀ {C D : Type} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
      (g : C →ₐ[k] D) (f : A →ₐ[k] C) (v : ι → C), mapPoint g (x f v) = x (g.comp f) (g ∘ v))
    (mapGroup_h : ∀ {C D : Type} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
      (g : C →ₐ[k] D) (f : A →ₐ[k] C) (v : ι → C), mapGroup g (h f v) = h (g.comp f) (g ∘ v))
    (smul_x : ∀ {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (v : ι → C),
      h f v • φ.onPoints (x f v) = mapPoint f y)
    (existsUnique : ∀ {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (x' : S.Points C)
      (h' : T.Group C), h' • φ.onPoints x' = mapPoint f y → ∃! σ : (ι → C) × S.Group C,
        σ.2 • x' = x f σ.1 ∧ h f σ.1 * φ.onGroup C σ.2 = h') :
    φ.IsUniversal y (x (IsScalarTower.toAlgHom k A (MvPolynomial ι A)) MvPolynomial.X)
      (h (IsScalarTower.toAlgHom k A (MvPolynomial ι A)) MvPolynomial.X) where
  smul_onPoints := smul_x _ _
  existsUnique {C} _ _ f x' h' hx' := by
    obtain ⟨⟨v, c⟩, ⟨h₁, h₂⟩, huniq⟩ := existsUnique f x' h' hx'
    let : Algebra A C := f.toRingHom.toAlgebra
    have : IsScalarTower k A C := .of_algHom f
    let e : MvPolynomial ι A →ₐ[k] C := (MvPolynomial.aeval v).restrictScalars k
    have he : e.comp (IsScalarTower.toAlgHom k A (MvPolynomial ι A)) = f :=
      AlgHom.ext fun a ↦ MvPolynomial.aeval_C v a
    have hv : e ∘ MvPolynomial.X = v := funext fun i ↦ MvPolynomial.aeval_X v i
    refine ⟨(e, c), ⟨he, ?_, ?_⟩, ?_⟩
    · rw [mapPoint_x, he, hv]
      exact h₁
    · rw [mapGroup_h, he, hv]
      exact h₂
    · rintro ⟨e', c'⟩ ⟨h₃, h₄, h₅⟩
      rw [mapPoint_x, h₃] at h₄
      rw [mapGroup_h, h₃] at h₅
      have key := huniq (e' ∘ MvPolynomial.X, c') ⟨h₄, h₅⟩
      refine Prod.ext (AlgHom.coe_ringHom_injective <| MvPolynomial.ringHom_ext (fun a ↦ ?_)
        fun i ↦ ?_) congr($key.2)
      · exact congr($(h₃.trans he.symm) a)
      · exact congrFun (congr($key.1).trans hv.symm) i

/-- A natural family of points over the point `y`, with functions as parameters, gives a universal
point, if the groups of the source and of the target agree. -/
theorem of_bijective {y : T.Points A}
    {x : ∀ {C : Type} [CommRing C] [Algebra k C], (A →ₐ[k] C) → (ι → C) → S.Points C}
    (bijective : ∀ (C : Type) [CommRing C] [Algebra k C], Function.Bijective (φ.onGroup C))
    (mapPoint_x : ∀ {C D : Type} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
      (g : C →ₐ[k] D) (f : A →ₐ[k] C) (v : ι → C), mapPoint g (x f v) = x (g.comp f) (g ∘ v))
    (onPoints_x : ∀ {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (v : ι → C),
      φ.onPoints (x f v) = mapPoint f y)
    (existsUnique : ∀ {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (x' : S.Points C),
      φ.onPoints x' = mapPoint f y → ∃! v, x f v = x') :
    φ.IsUniversal y (x (IsScalarTower.toAlgHom k A (MvPolynomial ι A)) MvPolynomial.X) 1 :=
  of_family (h := fun _ _ ↦ 1) mapPoint_x (fun _ _ _ ↦ map_one _)
    (fun f v ↦ (one_smul _ _).trans (onPoints_x f v)) fun {C} _ _ f x' h' hx' ↦ by
      obtain ⟨c, rfl⟩ := (bijective C).2 h'
      obtain ⟨v, hv, huniq⟩ := existsUnique f (c • x') (by rw [φ.onPoints_smul, hx'])
      refine ⟨(v, c), ⟨hv.symm, one_mul _⟩, ?_⟩
      rintro ⟨v', c'⟩ ⟨h₁, h₂⟩
      obtain rfl := (bijective C).1 ((one_mul _).symm.trans h₂)
      rw [huniq v' h₁.symm]

end IsUniversal

/-- Let every element of the group of the target be uniquely a product of a member of a natural
family, with functions as parameters, and an element of the group of the source. If the spaces of
the source and of the target agree, then the fibres are affine spaces. -/
theorem IsAffineBundle.of_existsUnique {ι : Type}
    (bijective : ∀ (C : Type) [CommRing C] [Algebra k C],
      Function.Bijective (φ.onPoints : S.Points C → T.Points C))
    (u : ∀ {C : Type} [CommRing C] [Algebra k C], (ι → C) → T.Group C)
    (mapGroup_u : ∀ {C D : Type} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
      (g : C →ₐ[k] D) (v : ι → C), mapGroup g (u v) = u (g ∘ v))
    (existsUnique : ∀ {C : Type} [CommRing C] [Algebra k C] (h : T.Group C),
      ∃! σ : (ι → C) × S.Group C, u σ.1 * φ.onGroup C σ.2 = h) : φ.IsAffineBundle ι := by
  intro A _ _ y
  choose x hx using fun (C : Type) [CommRing C] [Algebra k C] ↦ (bijective C).2
  refine ⟨_, _, IsUniversal.of_family (x := fun {C} _ _ f v ↦ x C ((u v)⁻¹ • mapPoint f y))
    (h := fun _ v ↦ u v) (fun g f v ↦ (bijective _).1 ?_) (fun g f v ↦ mapGroup_u g v)
    (fun f v ↦ ?_) fun f x' h' hx' ↦ ?_⟩
  · rw [φ.onPoints_mapPoint, hx, hx, mapPoint_smul, map_inv, mapGroup_u, mapPoint_comp]
  · rw [hx, smul_inv_smul]
  · obtain ⟨σ, hσ, huniq⟩ := existsUnique h'
    refine ⟨σ, ⟨(bijective _).1 ?_, hσ⟩, fun τ hτ ↦ huniq τ hτ.2⟩
    rw [hx, φ.onPoints_smul, eq_inv_smul_iff, ← hx', ← hσ, mul_smul]

end WebsterWilliamson.QuotientStack.Map
