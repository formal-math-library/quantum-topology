/-
The half-braiding law of a product of central algebras is independent of its other laws: a
presentation of a tensor category as a product, with isomorphisms of central functors that
are natural and compatible with tensorators and unit maps, under which the half-braidings
do not correspond.
-/
import Canon.Lemmas.PrTensor.InflatedCentral
import Canon.Lemmas.PrTensor.RepUnitProduct

/-!
# Isomorphisms of central functors that fail only the half-braiding law

The representations of the Klein four-group `ℤˣ × ℤˣ` form a central algebra over the
representations of the group of signs `ℤˣ` in two ways, `inflFlipCentralAlg k` and
`inflKleinCentralAlg k`, with the same tensor category, tensorators and unit maps, and
different half-braidings. The functor `(V, x) ↦ V ⊗ x` presents their tensor category as the
product of vector spaces with itself, and its inverse tensorators are isomorphisms from the
product of the central functors of the regular central algebra of vector spaces and of
`inflFlipCentralAlg k` to the central functor of `inflKleinCentralAlg k`.

* `PrTensorLemmas.inflTrivProduct k`, `PrTensorLemmas.inflCentralIso k`: the presentation
  and the isomorphisms.
* `PrTensorLemmas.inflCentralIso_naturality`, `PrTensorLemmas.inflCentralIso_tensor`,
  `PrTensorLemmas.inflCentralIso_unit`: they are natural and compatible with the tensorators
  and the unit maps.
* `PrTensorLemmas.inflCentralIso_inflFlipHalfBraiding`: they carry the pairs of
  half-braidings to the half-braidings of `inflFlipCentralAlg k`.
* `PrTensorLemmas.not_inflCentralIso_halfBraiding`: they do not carry them to the
  half-braidings of `inflKleinCentralAlg k`.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

section Generic

variable {E : Type*} [Category* E] [MonoidalCategory E]

/-- Two half-braidings of an object that agree at an object agree at every object isomorphic
to it. -/
theorem halfBraiding_β_hom_eq_of_iso {x v w : E} (b b' : HalfBraiding x) (j : v ≅ w)
    (h : (b.β v).hom = (b'.β v).hom) : (b.β w).hom = (b'.β w).hom := by
  have h1 := b.naturality j.hom
  have h2 := b'.naturality j.hom
  rw [h] at h1
  exact (cancel_epi (x ◁ j.hom)).1 (h1.trans h2.symm)

end Generic

variable (k : Type u) [Field k] [NeZero (2 : k)]

/-- The presentation, by the functor `(V, x) ↦ V ⊗ x`, of the tensor category of
`inflKleinCentralAlg k` as the product of the tensor category of vector spaces with that of
`inflFlipCentralAlg k`; the tensor categories of `inflFlipCentralAlg k` and of
`inflKleinCentralAlg k` are both that of the representations of the Klein four-group. -/
noncomputable def inflTrivProduct :
    TensCat.Product (regularCentralAlg (BrTensCat.vect k)).toTensCat
      (inflFlipCentralAlg k).toTensCat (inflKleinCentralAlg k).toTensCat where
  functor := trivTensor k (ℤˣ × ℤˣ)
  monoidal := (inferInstance : (trivTensor k (ℤˣ × ℤˣ)).Monoidal)
  isDeligneKellyProduct := isDeligneKellyProduct_curry_trivTensor k (ℤˣ × ℤˣ)

/-- The inverse tensorator `(V ⊗ W) ⊗ (x ⊗ y) ≅ (V ⊗ x) ⊗ (W ⊗ y)` of the functor
`(V, x) ↦ V ⊗ x`, for vector spaces `V`, `W` and representations `x`, `y` of the Klein
four-group inflated from the group of signs: an isomorphism from the product of the central
functors of the regular central algebra of vector spaces and of `inflFlipCentralAlg k` to
the central functor of `inflKleinCentralAlg k`. -/
noncomputable def inflCentralIso
    (p : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier)
    (p' : (repBrTensCat k ℤˣ).carrier × (repBrTensCat k ℤˣ).bop.carrier) :
    (inflTrivProduct k).functor.obj (((regularCentralAlg (BrTensCat.vect k)).functor.obj p).1,
        ((inflFlipCentralAlg k).functor.obj p').1) ≅
      ((inflKleinCentralAlg k).functor.obj
        ((repUnitProduct k ℤˣ).functor.obj (p.1, p'.1),
          (repUnitProduct k ℤˣ).functor.obj (p.2, p'.2))).1 :=
  (Functor.Monoidal.μIso (trivTensor k (ℤˣ × ℤˣ)) (p.1, (inflSnd k).obj p'.1)
    (p.2, (inflSnd k).obj p'.2)).symm

/-- The isomorphisms `inflCentralIso k` are natural in both pairs. -/
theorem inflCentralIso_naturality
    {p q : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier}
    {p' q' : (repBrTensCat k ℤˣ).carrier × (repBrTensCat k ℤˣ).bop.carrier}
    (f : p ⟶ q) (f' : p' ⟶ q') :
    (inflTrivProduct k).functor.map
        (Prod.mkHom ((regularCentralAlg (BrTensCat.vect k)).functor.map f).f
          ((inflFlipCentralAlg k).functor.map f').f) ≫
        (inflCentralIso k q q').hom =
      (inflCentralIso k p p').hom ≫
        ((inflKleinCentralAlg k).functor.map
          (Prod.mkHom ((repUnitProduct k ℤˣ).functor.map (Prod.mkHom f.1 f'.1))
            ((repUnitProduct k ℤˣ).functor.map (Prod.mkHom f.2 f'.2)))).f :=
  (δ_natural (trivTensor k (ℤˣ × ℤˣ))
    (Prod.mkHom f.1 ((inflSnd k).map f'.1) :
      ((p.1, (inflSnd k).obj p'.1) : ModuleCat.{u} k × Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) ⟶
        (q.1, (inflSnd k).obj q'.1))
    (Prod.mkHom f.2 ((inflSnd k).map f'.2) :
      ((p.2, (inflSnd k).obj p'.2) : ModuleCat.{u} k × Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) ⟶
        (q.2, (inflSnd k).obj q'.2))).symm

/-- The isomorphism `inflCentralIso k` at the unit objects is compatible with the unit maps
of the three central functors and of the presentations. -/
theorem inflCentralIso_unit :
    ε (inflTrivProduct k).functor ≫
        (inflTrivProduct k).functor.map
            (Prod.mkHom (ε (regularCentralAlg (BrTensCat.vect k)).functor).f
              (ε (inflFlipCentralAlg k).functor).f) ≫
          (inflCentralIso k (𝟙_ ((BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier))
            (𝟙_ ((repBrTensCat k ℤˣ).carrier × (repBrTensCat k ℤˣ).bop.carrier))).hom =
      (ε (inflKleinCentralAlg k).functor).f ≫
        ((inflKleinCentralAlg k).functor.map
          (Prod.mkHom (ε (repUnitProduct k ℤˣ).functor) (ε (repUnitProduct k ℤˣ).functor))).f := by
  have eV : (ε (regularCentralAlg (BrTensCat.vect k)).functor).f =
      (λ_ (𝟙_ (ModuleCat.{u} k))).inv := regularFunctor_ε_f (ModuleCat.{u} k)
  have e1 : (ε (inflFlipCentralAlg k).functor).f =
      (λ_ (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))).inv := inflFlipFunctor_ε_f k
  have e2 : (ε (inflKleinCentralAlg k).functor).f =
      (λ_ (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))).inv := inflKleinFunctor_ε_f k
  have g := ε_comp_map_leftUnitor_inv_comp_δ (trivTensor k (ℤˣ × ℤˣ))
  have e0 : (Prod.mkHom (ε (regularCentralAlg (BrTensCat.vect k)).functor).f
        (ε (inflFlipCentralAlg k).functor).f :
      ((𝟙_ (ModuleCat.{u} k), 𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ))) :
        ModuleCat.{u} k × Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) ⟶ _) =
      (λ_ (𝟙_ (ModuleCat.{u} k × Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))).inv :=
    Prod.ext eV e1
  refine Eq.trans (congrArg (fun t => ε (trivTensor k (ℤˣ × ℤˣ)) ≫
    (trivTensor k (ℤˣ × ℤˣ)).map t ≫ δ (trivTensor k (ℤˣ × ℤˣ)) (𝟙_ _) (𝟙_ _)) e0)
    (g.trans ?_)
  exact congrArg₂ (· ≫ ·) e2.symm rfl

/-- The isomorphisms `inflCentralIso k` are compatible with the tensorators of the three
central functors and of the presentations. -/
theorem inflCentralIso_tensor
    (p q : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier)
    (p' q' : (repBrTensCat k ℤˣ).carrier × (repBrTensCat k ℤˣ).bop.carrier) :
    μ (inflTrivProduct k).functor (((regularCentralAlg (BrTensCat.vect k)).functor.obj p).1,
            ((inflFlipCentralAlg k).functor.obj p').1)
          (((regularCentralAlg (BrTensCat.vect k)).functor.obj q).1,
            ((inflFlipCentralAlg k).functor.obj q').1) ≫
        (inflTrivProduct k).functor.map
            (Prod.mkHom (μ (regularCentralAlg (BrTensCat.vect k)).functor p q).f
              (μ (inflFlipCentralAlg k).functor p' q').f) ≫
          (inflCentralIso k (p ⊗ q) (p' ⊗ q')).hom =
      ((inflCentralIso k p p').hom ⊗ₘ (inflCentralIso k q q').hom) ≫
        (μ (inflKleinCentralAlg k).functor
            ((repUnitProduct k ℤˣ).functor.obj (p.1, p'.1),
              (repUnitProduct k ℤˣ).functor.obj (p.2, p'.2))
            ((repUnitProduct k ℤˣ).functor.obj (q.1, q'.1),
              (repUnitProduct k ℤˣ).functor.obj (q.2, q'.2))).f ≫
          ((inflKleinCentralAlg k).functor.map
            (Prod.mkHom (μ (repUnitProduct k ℤˣ).functor (p.1, p'.1) (q.1, q'.1))
              (μ (repUnitProduct k ℤˣ).functor (p.2, p'.2) (q.2, q'.2)))).f := by
  have eV : (μ (regularCentralAlg (BrTensCat.vect k)).functor p q).f =
      @tensorμ _ _ _ (reverseBraiding (ModuleCat.{u} k)) p.1 p.2 q.1 q.2 :=
    regularFunctor_μ_f (ModuleCat.{u} k) p q
  have e1 : (μ (inflFlipCentralAlg k).functor p' q').f =
      @tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        ((inflSnd k).obj p'.1) ((inflSnd k).obj p'.2) ((inflSnd k).obj q'.1)
        ((inflSnd k).obj q'.2) := inflFlipFunctor_μ_f k p' q'
  have e2 : (μ (inflKleinCentralAlg k).functor
        ((repUnitProduct k ℤˣ).functor.obj (p.1, p'.1),
          (repUnitProduct k ℤˣ).functor.obj (p.2, p'.2))
        ((repUnitProduct k ℤˣ).functor.obj (q.1, q'.1),
          (repUnitProduct k ℤˣ).functor.obj (q.2, q'.2))).f =
      @tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        ((inflSnd k).obj ((repUnitProduct k ℤˣ).functor.obj (p.1, p'.1)))
        ((inflSnd k).obj ((repUnitProduct k ℤˣ).functor.obj (p.2, p'.2)))
        ((inflSnd k).obj ((repUnitProduct k ℤˣ).functor.obj (q.1, q'.1)))
        ((inflSnd k).obj ((repUnitProduct k ℤˣ).functor.obj (q.2, q'.2))) :=
    inflKleinFunctor_μ_f k
      ((repUnitProduct k ℤˣ).functor.obj (p.1, p'.1),
        (repUnitProduct k ℤˣ).functor.obj (p.2, p'.2))
      ((repUnitProduct k ℤˣ).functor.obj (q.1, q'.1),
        (repUnitProduct k ℤˣ).functor.obj (q.2, q'.2))
  have g := μ_comp_map_tensorμ_reverse_comp_δ_of_isProdBraided
    (isProdBraided_trivTensor_symm k (ℤˣ × ℤˣ))
    (p.1, (inflSnd k).obj p'.1) (p.2, (inflSnd k).obj p'.2)
    (q.1, (inflSnd k).obj q'.1) (q.2, (inflSnd k).obj q'.2)
  have e0 : (Prod.mkHom (μ (regularCentralAlg (BrTensCat.vect k)).functor p q).f
        (μ (inflFlipCentralAlg k).functor p' q').f :
      (((p.1 ⊗ p.2) ⊗ (q.1 ⊗ q.2),
        ((inflSnd k).obj p'.1 ⊗ (inflSnd k).obj p'.2) ⊗
          ((inflSnd k).obj q'.1 ⊗ (inflSnd k).obj q'.2)) :
        ModuleCat.{u} k × Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) ⟶
        ((p.1 ⊗ q.1) ⊗ (p.2 ⊗ q.2),
          ((inflSnd k).obj p'.1 ⊗ (inflSnd k).obj q'.1) ⊗
            ((inflSnd k).obj p'.2 ⊗ (inflSnd k).obj q'.2))) =
      Prod.mkHom (@tensorμ _ _ _ (reverseBraiding (ModuleCat.{u} k)) p.1 p.2 q.1 q.2)
        (@tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
          ((inflSnd k).obj p'.1) ((inflSnd k).obj p'.2) ((inflSnd k).obj q'.1)
          ((inflSnd k).obj q'.2)) :=
    Prod.ext eV e1
  refine Eq.trans (congrArg (fun t =>
    μ (trivTensor k (ℤˣ × ℤˣ))
        ((p.1, (inflSnd k).obj p'.1) ⊗ (p.2, (inflSnd k).obj p'.2))
        ((q.1, (inflSnd k).obj q'.1) ⊗ (q.2, (inflSnd k).obj q'.2)) ≫
      (trivTensor k (ℤˣ × ℤˣ)).map t ≫
        δ (trivTensor k (ℤˣ × ℤˣ))
          ((p.1, (inflSnd k).obj p'.1) ⊗ (q.1, (inflSnd k).obj q'.1))
          ((p.2, (inflSnd k).obj p'.2) ⊗ (q.2, (inflSnd k).obj q'.2))) e0) (g.trans ?_)
  exact congrArg (fun t =>
    (δ (trivTensor k (ℤˣ × ℤˣ)) (p.1, (inflSnd k).obj p'.1) (p.2, (inflSnd k).obj p'.2) ⊗ₘ
      δ (trivTensor k (ℤˣ × ℤˣ)) (q.1, (inflSnd k).obj q'.1) (q.2, (inflSnd k).obj q'.2)) ≫ t)
    (congrArg₂ (· ≫ ·) e2.symm rfl)

/-- Under `inflCentralIso k`, the half-braiding `inflFlipHalfBraiding k` of
`(V ⊗ x) ⊗ (W ⊗ y)` with `c ⊗ c'` is the pair of the half-braidings of the regular central
functor of vector spaces at `(V, W)` with `c` and of the central functor of
`inflFlipCentralAlg k` at `(x, y)` with `c'`. -/
theorem inflCentralIso_inflFlipHalfBraiding
    (p : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier)
    (p' : (repBrTensCat k ℤˣ).carrier × (repBrTensCat k ℤˣ).bop.carrier)
    (c : (regularCentralAlg (BrTensCat.vect k)).carrier) (c' : (inflFlipCentralAlg k).carrier) :
    ((inflCentralIso k p p').hom ▷ (inflTrivProduct k).functor.obj (c, c')) ≫
        ((inflFlipHalfBraiding k ((repUnitProduct k ℤˣ).functor.obj (p.1, p'.1))
          ((repUnitProduct k ℤˣ).functor.obj (p.2, p'.2))).β
            ((inflTrivProduct k).functor.obj (c, c'))).hom =
      μ (inflTrivProduct k).functor (((regularCentralAlg (BrTensCat.vect k)).functor.obj p).1,
          ((inflFlipCentralAlg k).functor.obj p').1) (c, c') ≫
        (inflTrivProduct k).functor.map
            (Prod.mkHom (((regularCentralAlg (BrTensCat.vect k)).functor.obj p).2.β c).hom
              (((inflFlipCentralAlg k).functor.obj p').2.β c').hom) ≫
          δ (inflTrivProduct k).functor (c, c')
              (((regularCentralAlg (BrTensCat.vect k)).functor.obj p).1,
                ((inflFlipCentralAlg k).functor.obj p').1) ≫
            ((inflTrivProduct k).functor.obj (c, c') ◁ (inflCentralIso k p p').hom) :=
  δ_whiskerRight_comp_regularFunctor_β (isProdBraided_trivTensor_symm k (ℤˣ × ℤˣ)) p
    ((inflSnd k).obj p'.1, (inflSnd k).obj p'.2) c c'

/-- The isomorphisms `inflCentralIso k` do not carry the pairs of half-braidings of the
regular central functor of vector spaces and of the central functor of
`inflFlipCentralAlg k` to the half-braidings of the central functor of
`inflKleinCentralAlg k`: the half-braiding law of a product of central algebras fails for
them, at the pair of the unit object and the sign character, with the first sign character
of the Klein four-group. -/
theorem not_inflCentralIso_halfBraiding :
    ¬ ∀ (p : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier)
      (p' : (repBrTensCat k ℤˣ).carrier × (repBrTensCat k ℤˣ).bop.carrier)
      (c : (regularCentralAlg (BrTensCat.vect k)).carrier)
      (c' : (inflFlipCentralAlg k).carrier),
      ((inflCentralIso k p p').hom ▷ (inflTrivProduct k).functor.obj (c, c')) ≫
          (((inflKleinCentralAlg k).functor.obj
            ((repUnitProduct k ℤˣ).functor.obj (p.1, p'.1),
              (repUnitProduct k ℤˣ).functor.obj (p.2, p'.2))).2.β
                ((inflTrivProduct k).functor.obj (c, c'))).hom =
        μ (inflTrivProduct k).functor
            (((regularCentralAlg (BrTensCat.vect k)).functor.obj p).1,
              ((inflFlipCentralAlg k).functor.obj p').1) (c, c') ≫
          (inflTrivProduct k).functor.map
              (Prod.mkHom (((regularCentralAlg (BrTensCat.vect k)).functor.obj p).2.β c).hom
                (((inflFlipCentralAlg k).functor.obj p').2.β c').hom) ≫
            δ (inflTrivProduct k).functor (c, c')
                (((regularCentralAlg (BrTensCat.vect k)).functor.obj p).1,
                  ((inflFlipCentralAlg k).functor.obj p').1) ≫
              ((inflTrivProduct k).functor.obj (c, c') ◁ (inflCentralIso k p p').hom) := by
  intro H
  have h1 := (inflCentralIso_inflFlipHalfBraiding k
    (𝟙_ (ModuleCat.{u} k), ModuleCat.of k k)
    (𝟙_ (Action (ModuleCat.{u} k) ℤˣ),
      charRep ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ)))
    (ModuleCat.of k k) (charRep (kleinChar₁ k))).trans
    (H (𝟙_ (ModuleCat.{u} k), ModuleCat.of k k)
      (𝟙_ (Action (ModuleCat.{u} k) ℤˣ),
        charRep ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ)))
      (ModuleCat.of k k) (charRep (kleinChar₁ k))).symm
  have h2 := (cancel_epi _).1 h1
  have h3 := halfBraiding_β_hom_eq_of_iso _ _
    ((trivTensorUnitIso k (ℤˣ × ℤˣ)).app (charRep (kleinChar₁ k))) h2
  have h4 := congrArg
    (fun b : HalfBraiding
        ((inflSnd k).obj ((repUnitProduct k ℤˣ).functor.obj
            (𝟙_ (ModuleCat.{u} k), 𝟙_ (Action (ModuleCat.{u} k) ℤˣ))) ⊗
          (inflSnd k).obj ((repUnitProduct k ℤˣ).functor.obj (ModuleCat.of k k,
            charRep ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ))))) =>
      (b.β (charRep (kleinChar₁ k))).hom)
    (inflKleinCentralAlg_functor_obj_snd k
      ((repUnitProduct k ℤˣ).functor.obj
        (𝟙_ (ModuleCat.{u} k), 𝟙_ (Action (ModuleCat.{u} k) ℤˣ)))
      ((repUnitProduct k ℤˣ).functor.obj (ModuleCat.of k k,
        charRep ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ)))))
  refine inflFlipHalfBraiding_β_hom_ne k _ _ ?_ ?_ (h3.trans h4)
  · letI := TensorCat.FunctorExamples.resMonoidal (ModuleCat.{u} k) (MonoidHom.snd ℤˣ ℤˣ)
    exact Functor.Monoidal.εIso (inflSnd k) ≪≫
      (inflSnd k).mapIso (Functor.Monoidal.εIso (trivTensor k ℤˣ))
  · exact (inflSnd k).mapIso ((trivTensorUnitIso k ℤˣ).app
      (charRep ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ))))

end PrTensorLemmas
