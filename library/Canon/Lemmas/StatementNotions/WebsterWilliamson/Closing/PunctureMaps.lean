import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.AffineBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AffineBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PunctureClasses

/-!
# Maps that are line bundles without their zero sections

A map of quotient stacks may be the line bundle of a character of the target, without its zero
section. Then the Gysin sequence of the character describes the restriction of classes along the
map.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.IsPuncture`: the maps.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsPuncture.mapExactFunctor_eq_zero_iff`: the classes with
  restriction zero are the multiples of the Chern class.
* `WebsterWilliamson.QuotientStack.Map.IsPuncture.surjective_iff`: all classes are restrictions if
  and only if the product with the Chern class is injective.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

section Map

variable {k : Type} [CommRing k] {S T U : QuotientStack k}

/-- A map is an affine bundle of dimension zero if it is bijective on groups and on points. -/
theorem Map.isAffineBundle_of_bijective {φ : Map S T}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A))
    (h' : ∀ (A : Type) [CommRing A] [Algebra k A],
      Function.Bijective (φ.onPoints : S.Points A → T.Points A)) : φ.IsAffineBundle Empty := by
  intro A _ _ y
  obtain ⟨x, rfl⟩ := (h' A).2 y
  exact ⟨_, _, Map.IsUniversal.of_bijective (φ := φ) (x := fun f _ ↦ mapPoint f x) h
    (fun g f _ ↦ (mapPoint_comp g f x).symm) (fun f _ ↦ φ.onPoints_mapPoint f x) fun f x' hx' ↦
      ⟨Empty.elim, (h' _).1 ((φ.onPoints_mapPoint f x).trans hx'.symm),
        fun _ _ ↦ funext fun i ↦ i.elim⟩⟩

/-- The map is the line bundle of a character without its zero section. -/
def Map.IsPuncture (σ : Map U T) (ψ : Character T) : Prop :=
  ∃ j : Map U ψ.puncture, j.IsAffineBundle Empty ∧ ψ.projection.comp j = σ

theorem Map.IsPuncture.isSmooth {σ : Map U T} {ψ : Character T} (h : σ.IsPuncture ψ) :
    σ.IsSmooth := by
  obtain ⟨j, hj, rfl⟩ := h
  exact ψ.isSmooth_projection.comp hj.isSmooth

/-- The map has the kernel of a character as its group, and the character has a section. Then it is
the line bundle of the character without its zero section. -/
theorem Map.IsPuncture.of_section {σ : Map U T} {ψ : Character T}
    (bijective : ∀ (A : Type) [CommRing A] [Algebra k A],
      Function.Bijective (σ.onPoints : U.Points A → T.Points A))
    (value_eq_one_iff : ∀ (A : Type) [CommRing A] [Algebra k A] (g : T.Group A),
      ψ.value A g = 1 ↔ ∃! u, σ.onGroup A u = g)
    (s : ∀ {A : Type} [CommRing A] [Algebra k A], Aˣ → T.Group A)
    (mapGroup_s : ∀ {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
      (f : A →ₐ[k] B) (u : Aˣ), mapGroup f (s u) = s (Units.map f.toRingHom.toMonoidHom u))
    (value_s : ∀ {A : Type} [CommRing A] [Algebra k A] (u : Aˣ), ψ.value A (s u) = u) :
    σ.IsPuncture ψ := by
  have injective (A : Type) [CommRing A] [Algebra k A] : Function.Injective (σ.onGroup A) := by
    refine (injective_iff_map_eq_one _).2 fun u hu ↦ ?_
    exact ((value_eq_one_iff A 1).1 (map_one _)).unique hu (map_one _)
  have value_σ {A : Type} [CommRing A] [Algebra k A] (u : U.Group A) :
      ψ.value A (σ.onGroup A u) = 1 :=
    (value_eq_one_iff A _).2 ⟨u, rfl, fun _ h ↦ injective A h⟩
  let j : Map U ψ.puncture :=
    { onGroup := σ.onGroup
      onPoints x := ψ.point (σ.onPoints x) 1
      onGroup_mapGroup := σ.onGroup_mapGroup
      onPoints_mapPoint f x := Prod.ext (σ.onPoints_mapPoint f x)
        (map_one (Units.map f.toRingHom.toMonoidHom)).symm
      onPoints_smul g x := Prod.ext (σ.onPoints_smul g x)
        ((congrArg (· * 1) (value_σ g)).trans (one_mul _)).symm }
  refine ⟨j, fun A _ _ y ↦ ?_, rfl⟩
  let y₁ : T.Points A := y.1
  let z : Aˣ := y.2
  choose x hx using fun (C : Type) [CommRing C] [Algebra k C] ↦ (bijective C).2
  let g {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) : T.Group C :=
    s (Units.map f.toRingHom.toMonoidHom z)
  refine ⟨_, _, Map.IsUniversal.of_family (φ := j) (y := y)
    (x := fun {C} _ _ f _ ↦ x C ((g f)⁻¹ • mapPoint f y₁)) (h := fun f _ ↦ g f)
    (fun f' f _ ↦ (bijective _).1 ?_) (fun f' f _ ↦ mapGroup_s f' _) (fun f _ ↦ ?_) ?_⟩
  · rw [σ.onPoints_mapPoint, hx, hx, mapPoint_smul, map_inv, mapGroup_s, mapPoint_comp]
    rfl
  · have h₁ : g f • σ.onPoints (x _ ((g f)⁻¹ • mapPoint f y₁)) = mapPoint f y₁ := by
      rw [hx, smul_inv_smul]
    exact Prod.ext h₁ ((mul_one _).trans (value_s _))
  · intro C _ _ f x' (h' : T.Group C) hx'
    have h₁ : h' • σ.onPoints x' = mapPoint f y₁ := congrArg Prod.fst hx'
    have h₂ : ψ.value C h' = Units.map f.toRingHom.toMonoidHom z :=
      (mul_one _).symm.trans (congrArg Prod.snd hx')
    obtain ⟨u, hu, huniq⟩ := (value_eq_one_iff C ((g f)⁻¹ * h')).1 (by
      rw [map_mul, map_inv, value_s, h₂, inv_mul_cancel])
    refine ⟨(Empty.elim, u), ⟨(bijective C).1 ?_, ?_⟩, fun τ hτ ↦ Prod.ext (funext fun i ↦ i.elim)
      (huniq _ (eq_inv_mul_of_mul_eq hτ.2))⟩
    · rw [σ.onPoints_smul, hx, hu, mul_smul, h₁]
    · exact mul_eq_of_eq_inv_mul hu

end Map

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S T U : QuotientStack k}

namespace Map.IsPuncture

variable {σ : Map U T} {ψ : Character T} (h : σ.IsPuncture ψ)
  {X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}

theorem exists_addEquiv (b : ℤ) (n : ℕ) :
    ∃ e : Ext ((inverseImage ψ.isSmooth_projection ℤ_[ℓ]).obj X)
        ((inverseImage ψ.isSmooth_projection ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) n ≃+
      Ext ((inverseImage h.isSmooth ℤ_[ℓ]).obj X)
        ((inverseImage h.isSmooth ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) n,
      ∀ x : Ext X (constantSheaf F ℓ ∅ b) n, x.mapExactFunctor (inverseImage h.isSmooth ℤ_[ℓ]) =
        e (x.mapExactFunctor (inverseImage ψ.isSmooth_projection ℤ_[ℓ])) := by
  obtain ⟨j, hj, hσ⟩ := id h
  obtain ⟨e, he⟩ := exists_mapExactFunctor_extMap (R := ℤ_[ℓ])
    (inverseImage_comp (F := F) ψ.isSmooth_projection hj.isSmooth h.isSmooth ℤ_[ℓ] hσ)
    (Iso.refl ((inverseImage ψ.isSmooth_projection ℤ_[ℓ]).obj X))
    (constantIso F ψ.isSmooth_projection ℓ b) n
  refine ⟨(extCongr ℤ_[ℓ] (Iso.refl _) (constantIso F ψ.isSmooth_projection ℓ b) n).toAddEquiv.trans
    ((AddEquiv.ofBijective _ (bijective_mapExtAddHom_constantSheaf hj _ ∅ b n)).trans e.symm),
    fun x ↦ (e.symm_apply_eq.2 (he x)).symm⟩

/-- The classes with restriction zero are the multiples of the Chern class. -/
theorem mapExactFunctor_eq_zero_iff {b b' : ℤ} (hb : b + 1 = b') {n : ℕ}
    (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) X (constantSheaf F ℓ ∅ b')
      (n + 2)) : x.mapExactFunctor (inverseImage h.isSmooth ℤ_[ℓ]) = 0 ↔
        ∃ y : Ext X (constantSheaf F ℓ ∅ b) n, y.comp (c.chern ψ hb) rfl = x := by
  obtain ⟨e, he⟩ := h.exists_addEquiv (X := X) b' (n + 2)
  rw [he, map_eq_zero_iff e e.injective, c.map_eq_zero_iff ψ hb]

/-- All classes are restrictions if and only if the product with the Chern class is injective. -/
theorem surjective_iff {b b' : ℤ} (hb : b + 1 = b') (n : ℕ) :
    Function.Surjective ((inverseImage h.isSmooth ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b')
      (n + 1)) ↔ ∀ y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) X
        (constantSheaf F ℓ ∅ b) n, y.comp (c.chern ψ hb) rfl = 0 → y = 0 := by
  obtain ⟨e, he⟩ := h.exists_addEquiv (X := X) b' (n + 1)
  have he' : ⇑((inverseImage h.isSmooth ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b') (n + 1)) =
      e ∘ fun x ↦ x.mapExactFunctor (inverseImage ψ.isSmooth_projection ℤ_[ℓ]) := funext he
  rw [he', ← c.surjective_map_iff ψ hb X n]
  exact e.toEquiv.comp_surjective _

include c in
/-- Maps to the constant sheaf are determined by their restrictions. -/
theorem bijective_zero (b : ℤ) : Function.Bijective
    ((inverseImage h.isSmooth ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) 0) := by
  obtain ⟨e, he⟩ := h.exists_addEquiv (X := X) b 0
  have he' : ⇑((inverseImage h.isSmooth ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) 0) =
      e ∘ fun x ↦ x.mapExactFunctor (inverseImage ψ.isSmooth_projection ℤ_[ℓ]) := funext he
  rw [he']
  refine e.bijective.comp ((Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective _ _)).1 ?_)
  convert (Ext.mk₀_bijective _ _).comp (c.bijective_map ψ b X) using 1
  exact funext fun f ↦ Ext.mapExactFunctor_mk₀ _ _

include c in
theorem injective_one (b : ℤ) : Function.Injective
    ((inverseImage h.isSmooth ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) 1) := by
  obtain ⟨e, he⟩ := h.exists_addEquiv (X := X) b 1
  intro x y hxy
  exact c.injective_map_one ψ b X (e.injective ((he x).symm.trans (hxy.trans (he y))))

end Map.IsPuncture

end WebsterWilliamson.QuotientStack
