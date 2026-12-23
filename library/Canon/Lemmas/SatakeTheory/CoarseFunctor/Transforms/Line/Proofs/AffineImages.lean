import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.Duality
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.LineLocalization
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.LineSequence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.ShiftedCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.SequenceCovectors
import Canon.Lemmas.SatakeTheory.Tori.Localisation.UniversalCounits

/-!
# Direct images along the projective line on smooth affine schemes

Let a crystal on the product of a smooth affine scheme with the projective line vanish at infinity.
The cohomology modules of its direct image are given by the derivation along the line on the
complement of infinity.  So the characteristic covectors of the direct image are constant ones of
the crystal.

## Main definitions and results

* `SatakeTheory.Transforms.IsProduct.exists_shiftedDualArrow`: duality for the projective line.
* `SatakeTheory.Transforms.VanishesAtInfinity`: crystals that vanish at infinity.
* `SatakeTheory.Transforms.VanishesAtInfinity.exists_isAffineCharacteristic`,
  `SatakeTheory.Transforms.VanishesAtInfinity.isAffineCharacteristic`: the covectors.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Polynomial DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor.Joint TensorProduct
open AlgebraicGeometry (projectiveLine)
open scoped LaurentPolynomial

namespace SatakeTheory.Transforms

open Crystals

variable {k : Type u} [Field k] [CharZero k]

variable {E X : ClassicalPrestack k} {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory}

/-- **Duality for the projective line**, with shifts. -/
theorem IsProduct.exists_shiftedDualArrow (hE : IsProduct s t) {G : Crystals E} {V : Crystals X}
    {ξ : G ⟶ (pull s).obj V} (hξ : (pull s).IsUniversalArrowTo ξ) :
    ∃ γ : (pull s).obj (V⟦(-2 : ℤ)⟧) ⟶ G,
      (∀ U, Function.Bijective fun v : U ⟶ V⟦(-2 : ℤ)⟧ => (pull s).map v ≫ γ) ∧
        ∀ (f : G ⟶ G) (g : V ⟶ V), f ≫ ξ = ξ ≫ (pull s).map g →
          (pull s).map (g⟦(-2 : ℤ)⟧' ) ≫ γ = γ ≫ f := by
  obtain ⟨γ, hγ, hγ'⟩ := hE.exists_dualArrow hξ
  obtain ⟨i⟩ := nonempty_tensorRight_pull_iso X.toFinal (-2)
  let e : (pull s ⋙ tensorRight ((pull s).obj (lineTwist k X))) ⋙ 𝟭 _ ≅
      shiftFunctor (Crystals X) (-2 : ℤ) ⋙ pull s :=
    Functor.Monoidal.commTensorRight (pull s) (lineTwist k X) ≪≫ Functor.isoWhiskerRight i (pull s)
  refine ⟨e.inv.app V ≫ γ, (bijective_map_comp_equivalence_iff e γ).2 hγ, fun f g h => ?_⟩
  exact (e.inv.naturality_assoc g γ).trans ((congrArg (e.inv.app V ≫ ·) (hγ' f g h)).trans
    (Category.assoc _ _ _).symm)

/-- Exact sequences with an isomorphic middle term. -/
theorem exact_of_iso {D : Type u} [Ring D] {M₀ M₁ M₂ M₃ H H' : ModuleCat.{u} D} {d : M₀ ⟶ M₁}
    {w : M₁ ⟶ H} {u : H ⟶ M₂} {d' : M₂ ⟶ M₃} (θ : H ≅ H') (h₁ : Function.Exact d w)
    (h₂ : Function.Exact w u) (h₃ : Function.Exact u d') :
    Function.Exact d (w ≫ θ.hom) ∧ Function.Exact (w ≫ θ.hom) (θ.inv ≫ u) ∧
      Function.Exact (θ.inv ≫ u) d' := by
  have h1 (x) : θ.inv (θ.hom x) = x := ConcreteCategory.congr_hom θ.hom_inv_id x
  have h2 (x) : θ.hom (θ.inv x) = x := ConcreteCategory.congr_hom θ.inv_hom_id x
  refine ⟨fun x => Iff.trans ?_ (h₁ x), fun x => ?_, fun x => ?_⟩
  · exact ⟨fun hx => (h1 (w x)).symm.trans ((congrArg θ.inv hx).trans (map_zero θ.inv.hom)),
      fun hx => (congrArg θ.hom hx).trans (map_zero θ.hom.hom)⟩
  · exact (h₂ (θ.inv x)).trans ⟨fun ⟨y, hy⟩ => ⟨y, (congrArg θ.hom hy).trans (h2 x)⟩,
      fun ⟨y, hy⟩ => ⟨y, (h1 (w y)).symm.trans (congrArg θ.inv hy)⟩⟩
  · exact (h₃ x).trans ⟨fun ⟨y, hy⟩ => ⟨θ.hom y, (congrArg u (h1 y)).trans hy⟩,
      fun ⟨y, hy⟩ => ⟨θ.inv y, hy⟩⟩

section Affine

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable {R : CommAlgCat.{u} k} [Algebra.Smooth k R]
  {s : E.toBasedCategory ⥤ᵇ (affinePoints R).toBasedCategory}
  {F F' : (affinePoints (.of k R[X])).toBasedCategory ⥤ᵇ E.toBasedCategory} {G : Crystals E}

variable (s F F' G) in
/-- A crystal on a product with the projective line that vanishes at infinity, in terms of the chart
that is the complement and one around infinity. -/
structure VanishesAtInfinity : Prop where
  comp_eq : F.comp s = affineMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[X]))
  overlap_eq : (affineMap (CommAlgCat.ofHom (overlapMap k R))).comp F =
    (affineMap (CommAlgCat.ofHom (overlapInverse k R))).comp F'
  isZero : IsZero ((pull ((affineMap (CommAlgCat.ofHom ((aeval (0 : R)).restrictScalars k :
    R[X] →ₐ[k] R))).comp F')).obj G)
  bijective_map (M) : Function.Bijective ((pull F).map : (M ⟶ G) → _)

namespace VanishesAtInfinity

/-- **Duality** in terms of complexes of modules over the operators. -/
theorem exists_dualArrow (h : VanishesAtInfinity s F F' G) (hE : IsProduct s t)
    {V : Crystals (affinePoints R)} {ξ : G ⟶ (pull s).obj V} (hξ : (pull s).IsUniversalArrowTo ξ) :
    ∃ γ : (derivedPullback (IsScalarTower.toAlgHom k R R[X])).obj
        ((affineComplex R).obj (V⟦(-2 : ℤ)⟧)) ⟶
          (affineComplex (.of k R[X])).obj ((pull F).obj G),
      (∀ U, Function.Bijective fun v : U ⟶ _ => (derivedPullback _).map v ≫ γ) ∧
        ∀ (f : G ⟶ G) (g : V ⟶ V), f ≫ ξ = ξ ≫ (pull s).map g →
          (derivedPullback _).map ((affineComplex R).map (g⟦(-2 : ℤ)⟧' )) ≫ γ =
            γ ≫ (affineComplex _).map ((pull F).map f) := by
  obtain ⟨γ, hγ, hγ'⟩ := hE.exists_shiftedDualArrow hξ
  obtain ⟨i⟩ := nonempty_affineComplex_affineMap
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[X]))
  let e : (pull s ⋙ pull F) ⋙ affineComplex (.of k R[X]) ≅
      affineComplex R ⋙ derivedPullback (IsScalarTower.toAlgHom k R R[X]) :=
    Functor.isoWhiskerRight (eqToIso ((pull_comp F s).symm.trans (congrArg pull h.comp_eq))) _ ≪≫
      i.symm
  have h1 (U) : Function.Bijective fun v : U ⟶ V⟦(-2 : ℤ)⟧ =>
      (pull s ⋙ pull F).map v ≫ (pull F).map γ :=
    (congrArg Function.Bijective (funext fun v => (pull F).map_comp _ _)).mp
      ((h.bijective_map _).comp (hγ U))
  have := isEquivalence_affineComplex (.of k R[X])
  refine ⟨e.inv.app _ ≫ (affineComplex _).map ((pull F).map γ),
    (bijective_map_comp_equivalence_iff e _).2 h1, fun f g hfg => ?_⟩
  refine (e.inv.naturality_assoc _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (e.inv.app _ ≫ ·) (((affineComplex _).map_comp _ _).symm.trans
    ((congrArg (affineComplex _).map ?_).trans ((affineComplex _).map_comp _ _)))
  exact ((pull F).map_comp _ _).symm.trans ((congrArg (pull F).map (hγ' f g hfg)).trans
    ((pull F).map_comp _ _))

/-- The complexes on both charts agree on the overlap. -/
theorem nonempty_overlap_iso (h : VanishesAtInfinity s F F' G) :
    Nonempty ((pull F ⋙ affineComplex (.of k R[X])) ⋙ derivedPullback (overlapMap k R) ≅
      (pull F' ⋙ affineComplex (.of k R[X])) ⋙ derivedPullback (overlapInverse k R)) := by
  obtain ⟨a⟩ := nonempty_affineComplex_affineMap (CommAlgCat.ofHom (overlapMap k R))
  obtain ⟨a'⟩ := nonempty_affineComplex_affineMap (CommAlgCat.ofHom (overlapInverse k R))
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (pull F) a ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso
      ((pull_comp _ F).symm.trans ((congrArg pull h.overlap_eq).trans (pull_comp _ F')))) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (pull F') a'.symm ≪≫
          (Functor.associator _ _ _).symm⟩

/-- The complex around infinity vanishes there. -/
theorem isZero_derivedPullback (h : VanishesAtInfinity s F F' G) :
    IsZero ((derivedPullback ((aeval (0 : R)).restrictScalars k : R[X] →ₐ[k] R)).obj
      ((affineComplex (.of k R[X])).obj ((pull F').obj G))) := by
  obtain ⟨a⟩ := nonempty_affineComplex_affineMap (CommAlgCat.ofHom
    ((aeval (0 : R)).restrictScalars k : R[X] →ₐ[k] R))
  have h' := h.isZero
  rw [pull_comp] at h'
  exact ((affineComplex R).map_isZero h').of_iso (a.app ((pull F').obj G))

/-- **The module around infinity** is a localisation of that on the complement. -/
theorem exists_isLocalized (h : VanishesAtInfinity s F F' G) {n : ℕ}
    (c : CoordinateSystem k R (Fin n)) (i : ℤ) :
    ∃ ρ : c.baseModule.obj ((affineCohomology (.of k R[X]) i).obj ((pull F).obj G)) ⟶
        c.baseModule.obj ((affineCohomology (.of k R[X]) i).obj ((pull F').obj G)),
      c.IsLocalized ρ ∧ ∀ f : G ⟶ G,
        c.baseModule.map ((affineCohomology (.of k R[X]) i).map ((pull F).map f)) ≫ ρ =
          ρ ≫ c.baseModule.map ((affineCohomology (.of k R[X]) i).map ((pull F').map f)) := by
  obtain ⟨e⟩ := h.nonempty_overlap_iso
  obtain ⟨ρ, hρ, h'⟩ := Transforms.exists_isLocalized c (e.app G) h.isZero_derivedPullback i
  exact ⟨ρ, hρ, fun f => h' _ _ (e.hom.naturality f)⟩

/-- The exact sequence of the direct image, with a shift. -/
theorem exists_shiftedSequence (h : VanishesAtInfinity s F F' G) (hE : IsProduct s t) {n : ℕ}
    (c : CoordinateSystem k R (Fin n)) {V : Crystals (affinePoints R)} {ξ : G ⟶ (pull s).obj V}
    (hξ : (pull s).IsUniversalArrowTo ξ) (i : ℤ) :
    ∃ (w : c.baseModule.obj ((affineCohomology (.of k R[X]) i).obj ((pull F).obj G)) ⟶
        (affineCohomology R (i + 1)).obj (V⟦(-2 : ℤ)⟧))
      (u : (affineCohomology R (i + 1)).obj (V⟦(-2 : ℤ)⟧) ⟶ c.baseModule.obj
        ((affineCohomology (.of k R[X]) (i + 1)).obj ((pull F).obj G))),
      Function.Exact (c.lineDerivation.app _) w ∧ Function.Exact w u ∧
      Function.Exact u (c.lineDerivation.app _) ∧ ∀ (f : G ⟶ G) (g : V ⟶ V),
        f ≫ ξ = ξ ≫ (pull s).map g →
          w ≫ (affineCohomology R (i + 1)).map (g⟦(-2 : ℤ)⟧' ) = c.baseModule.map
            ((affineCohomology (.of k R[X]) i).map ((pull F).map f)) ≫ w ∧
          (affineCohomology R (i + 1)).map (g⟦(-2 : ℤ)⟧' ) ≫ u = u ≫ c.baseModule.map
            ((affineCohomology (.of k R[X]) (i + 1)).map ((pull F).map f)) := by
  obtain ⟨γ, hγ, hγ'⟩ := h.exists_dualArrow hE hξ
  obtain ⟨w, u, h₁, h₂, h₃, h'⟩ := exists_lineSequence c hγ i
  exact ⟨w, u, h₁, h₂, h₃, fun f g hfg => h' _ _ (hγ' f g hfg)⟩

/-- **The exact sequence of the direct image.** -/
theorem exists_sequence (h : VanishesAtInfinity s F F' G) (hE : IsProduct s t) {n : ℕ}
    (c : CoordinateSystem k R (Fin n)) {V : Crystals (affinePoints R)} {ξ : G ⟶ (pull s).obj V}
    (hξ : (pull s).IsUniversalArrowTo ξ) (j : ℤ) :
    ∃ (w : c.baseModule.obj ((affineCohomology (.of k R[X]) (j + 1)).obj ((pull F).obj G)) ⟶
        (affineCohomology R j).obj V)
      (u : (affineCohomology R j).obj V ⟶ c.baseModule.obj
        ((affineCohomology (.of k R[X]) (j + 1 + 1)).obj ((pull F).obj G))),
      Function.Exact (c.lineDerivation.app _) w ∧ Function.Exact w u ∧
      Function.Exact u (c.lineDerivation.app _) ∧ ∀ (f : G ⟶ G) (g : V ⟶ V),
        f ≫ ξ = ξ ≫ (pull s).map g →
          w ≫ (affineCohomology R j).map g = c.baseModule.map
            ((affineCohomology (.of k R[X]) (j + 1)).map ((pull F).map f)) ≫ w ∧
          (affineCohomology R j).map g ≫ u = u ≫ c.baseModule.map
            ((affineCohomology (.of k R[X]) (j + 1 + 1)).map ((pull F).map f)) := by
  obtain ⟨w, u, h₁, h₂, h₃, h'⟩ := h.exists_shiftedSequence hE c hξ (j + 1)
  obtain ⟨θ⟩ := nonempty_shift_affineCohomology c (m := -2) (i := j + 1 + 1) (j := j) (by omega)
  obtain ⟨h₁, h₂, h₃⟩ := exact_of_iso (θ.app V) h₁ h₂ h₃
  refine ⟨w ≫ (θ.app V).hom, (θ.app V).inv ≫ u, h₁, h₂, h₃, fun f g hfg => ⟨?_, ?_⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (θ.hom.naturality g).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ.hom.app V) (h' f g hfg).1).trans
        (Category.assoc _ _ _))))
  · exact (θ.inv.naturality_assoc g u).trans ((congrArg (θ.inv.app V ≫ ·) (h' f g hfg).2).trans
      (Category.assoc _ _ _).symm)

variable {n : ℕ} {c : CoordinateSystem k R (Fin n)} {A : Type u} [CommRing A] [Algebra k A]
  [IsNoetherianRing A] {α : A →ₐ[k] End G} {V : Crystals (affinePoints R)} {β : A →ₐ[k] End V}
  {K : Type u} [Field K] {q : A ⊗[k] R →+* K} {η : Fin n → K}

/-- **Covectors of the direct image** come from constant covectors on one of the charts. -/
theorem exists_isAffineCharacteristic (h : VanishesAtInfinity s F F' G) (hE : IsProduct s t)
    (hV : IsPushed s α β) (hη : IsAffineCharacteristic c β q η) :
    ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : A ⊗[k] R[X] →+* L),
      q'.comp (CoordinateSystem.lineInclusion k R A) = τ.comp q ∧
        (IsAffineCharacteristic c.line (mapAction (pull F) α) q' (Fin.snoc (τ ∘ η) 0) ∨
          IsAffineCharacteristic c.line (mapAction (pull F') α) q' (Fin.snoc (τ ∘ η) 0)) := by
  obtain ⟨j, hη⟩ := hη
  obtain ⟨ξ, hξ, hα⟩ := hV
  obtain ⟨w, u, h₁, h₂, h₃, h'⟩ := h.exists_sequence hE c hξ j
  obtain ⟨ρ₁, hρ₁, hμ₁⟩ := h.exists_isLocalized c (j + 1)
  obtain ⟨ρ₂, hρ₂, hμ₂⟩ := h.exists_isLocalized c (j + 1 + 1)
  obtain ⟨L, i, τ, q', h4, h5⟩ := CoordinateSystem.exists_isCharacteristic_of_sequence hρ₁
    (μ₁ := affineAction c.line (mapAction (pull F) α) (j + 1))
    (μ₁' := affineAction c.line (mapAction (pull F') α) (j + 1)) (fun a => hμ₁ (α a)) hρ₂
    (μ₂ := affineAction c.line (mapAction (pull F) α) (j + 1 + 1))
    (μ₂' := affineAction c.line (mapAction (pull F') α) (j + 1 + 1)) (fun a => hμ₂ (α a)) h₁ h₂ h₃
    (fun a => (h' _ _ (hα a)).1) (fun a => (h' _ _ (hα a)).2) hη
  refine ⟨L, i, τ, q', h4, ?_⟩
  obtain (h5 | h5) | h5 | h5 := h5
  exacts [.inl ⟨_, h5⟩, .inr ⟨_, h5⟩, .inl ⟨_, h5⟩, .inr ⟨_, h5⟩]

/-- **Constant covectors** on one of the charts that are not so everywhere are covectors of the
direct image. -/
theorem isAffineCharacteristic (h : VanishesAtInfinity s F F' G) (hE : IsProduct s t)
    (hV : IsPushed s α β)
    (h₀ : ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : A ⊗[k] R[X] →+* L),
      q'.comp (CoordinateSystem.lineInclusion k R A) = τ.comp q ∧
        ¬ IsAffineCharacteristic c.line (mapAction (pull F) α) q' (Fin.snoc (τ ∘ η) 0))
    (h₀' : ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : A ⊗[k] R[X] →+* L),
      q'.comp (CoordinateSystem.lineInclusion k R A) = τ.comp q ∧
        ¬ IsAffineCharacteristic c.line (mapAction (pull F') α) q' (Fin.snoc (τ ∘ η) 0))
    (hη : ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : A ⊗[k] R[X] →+* L),
      q'.comp (CoordinateSystem.lineInclusion k R A) = τ.comp q ∧
        (IsAffineCharacteristic c.line (mapAction (pull F) α) q' (Fin.snoc (τ ∘ η) 0) ∨
          IsAffineCharacteristic c.line (mapAction (pull F') α) q' (Fin.snoc (τ ∘ η) 0))) :
    IsAffineCharacteristic c β q η := by
  obtain ⟨L, _, τ, q', h4, h5⟩ := hη
  obtain ⟨j, h5⟩ : ∃ j : ℤ,
      c.line.IsCharacteristic (affineAction c.line (mapAction (pull F) α) (j + 1)) q'
        (Fin.snoc (τ ∘ η) 0) ∨
      c.line.IsCharacteristic (affineAction c.line (mapAction (pull F') α) (j + 1)) q'
        (Fin.snoc (τ ∘ η) 0) := by
    obtain ⟨i, h5⟩ | ⟨i, h5⟩ := h5 <;> obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exacts [⟨j, .inl h5⟩, ⟨j, .inr h5⟩]
  obtain ⟨ξ, hξ, hα⟩ := hV
  obtain ⟨w, u, h₁, -, -, h'⟩ := h.exists_sequence hE c hξ j
  obtain ⟨ρ, hρ, hμ⟩ := h.exists_isLocalized c (j + 1)
  refine ⟨j, hρ.isCharacteristic_of_exact (μ := affineAction c.line (mapAction (pull F) α) (j + 1))
    (μ' := affineAction c.line (mapAction (pull F') α) (j + 1)) (fun a => hμ (α a)) h₁
    (fun a => (h' _ _ (hα a)).1) ?_ ?_ ⟨L, _, τ, q', h4, h5⟩⟩
  · exact h₀.imp fun L h => h.imp fun _ h => h.imp fun τ h => h.imp fun q' h =>
      ⟨h.1, fun h' => h.2 ⟨_, h'⟩⟩
  · exact h₀'.imp fun L h => h.imp fun _ h => h.imp fun τ h => h.imp fun q' h =>
      ⟨h.1, fun h' => h.2 ⟨_, h'⟩⟩

end VanishesAtInfinity

end Affine

end SatakeTheory.Transforms

end
