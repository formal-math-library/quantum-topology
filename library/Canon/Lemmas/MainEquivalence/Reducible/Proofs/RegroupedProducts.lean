import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CoverSquares
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.WordSquares

/-!
# Regrouping products of three sheaves

An exterior product of three sheaves is a product of the first sheaf with that of the others.  This
is natural, and compatible with maps of prestacks.  Universal arrows from exterior products move
along isomorphisms.

## Main definitions

* `SatakeTheory.MainEquivalence.regroupFactors`: the isomorphism.
* `SatakeTheory.MainEquivalence.moveArrow`: arrows from exterior products move along isomorphisms.

## Main results

* `SatakeTheory.MainEquivalence.tensorHom_comp_restrict_regroupFactors`: maps of prestacks.
* `SatakeTheory.MainEquivalence.isUniversalArrowTo_moveArrow`: universal arrows.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- Maps of products of three factors over a monoidal functor. -/
theorem associator_comp_tensorHom {𝒱 𝒱' : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒱']
    [MonoidalCategory 𝒱'] {F : 𝒱 ⥤ 𝒱'} [F.LaxMonoidal] {a c p b : 𝒱} {a' c' p' b' : 𝒱'}
    {m : c ⊗ p ⟶ b} {m' : c' ⊗ p' ⟶ b'} {φ : a' ⟶ F.obj a} {ψ : c' ⟶ F.obj c} {χ : p' ⟶ F.obj p}
    {β : b' ⟶ F.obj b} (h : m' ≫ β = (ψ ⊗ₘ χ) ≫ μ F c p ≫ F.map m) :
    ((α_ a' c' p').hom ≫ a' ◁ m') ≫ (φ ⊗ₘ β) ≫ μ F a b =
      (((φ ⊗ₘ ψ) ≫ μ F a c ⊗ₘ χ) ≫ μ F (a ⊗ c) p) ≫ F.map ((α_ a c p).hom ≫ a ◁ m) := by
  have h₁ := Functor.LaxMonoidal.associativity F a c p
  have h₂ := Functor.LaxMonoidal.μ_natural_right F a m
  have h₃ : ((φ ⊗ₘ ψ) ≫ μ F a c ⊗ₘ χ) = ((φ ⊗ₘ ψ) ⊗ₘ χ) ≫ μ F a c ▷ F.obj p := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h₃, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← h₂, associator_naturality_assoc]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, h]

variable {k : Type u} [Field k] [CharZero k]

section Right

variable {V W Y V' W' Y' : Prestack k} {a : V ⟶ W} {r : W ⟶ Y} {s : V ⟶ Y} (h : a ≫ r = s)

/-- The restriction of the product of a sheaf and a pullback. -/
def restrictRight (C : sheafColours W) (P : sheafColours Y) :
    (colourPullback a).obj C ⊗ (colourPullback s).obj P ⟶
      (colourPullback a).obj (C ⊗ (colourPullback r).obj P) :=
  (𝟙 _ ⊗ₘ eqToHom (colourPullback_obj_of_comp h P)) ≫ μ (colourPullback a) _ _

instance isIso_restrictRight (C : sheafColours W) (P : sheafColours Y) :
    IsIso (restrictRight h C P) := by
  unfold restrictRight
  infer_instance

/-- It is natural. -/
theorem tensorHom_comp_restrictRight {C C' : sheafColours W} (ψ : C' ⟶ C)
    {P P' : sheafColours Y} (χ : P' ⟶ P) :
    ((colourPullback a).map ψ ⊗ₘ (colourPullback s).map χ) ≫ restrictRight h C P =
      restrictRight h C' P' ≫ (colourPullback a).map (ψ ⊗ₘ (colourPullback r).map χ) :=
  tensorHom_comp_μ (colourPullback _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (colourPullback_map_eqToHom h χ)

/-- It is compatible with maps of prestacks. -/
theorem restrictRight_comp_map {a' : V' ⟶ W'} {r' : W' ⟶ Y'} {s' : V' ⟶ Y'} (h' : a' ≫ r' = s')
    {f : Y' ⟶ Y} {g : W' ⟶ W} {g' : V' ⟶ V} (wa : a' ≫ g = g' ≫ a) (wr : r' ≫ f = g ≫ r)
    (ws : s' ≫ f = g' ≫ s) {C : sheafColours W} {C' : sheafColours W'}
    (ψ : C' ⟶ (colourPullback g).obj C) (P : sheafColours Y) :
    restrictRight h' C' ((colourPullback f).obj P) ≫
        (colourPullback a').map ((ψ ⊗ₘ eqToHom (colourPullback_obj_comm wr P)) ≫
          μ (colourPullback g) _ _) ≫ eqToHom (colourPullback_obj_comm wa _) =
      (((colourPullback a').map ψ ≫ eqToHom (colourPullback_obj_comm wa C) ⊗ₘ
        eqToHom (colourPullback_obj_comm ws P)) ≫ μ (colourPullback g') _ _) ≫
          (colourPullback g').map (restrictRight h C P) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square wa
  refine tensor_square (colourPullback_obj_comm wa) he ?_ ?_
  · rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  · simp only [eqToHom_map, eqToHom_trans]

end Right

section Triples

variable {V W₁ W₂ Y V' W₁' W₂' Y' : Prestack k} (p : V ⟶ W₁) {a : V ⟶ W₂} {r : W₂ ⟶ Y} {s : V ⟶ Y}
  (h : a ≫ r = s)

/-- The restriction of two factors of a product of three. -/
def regroupFactors (A : sheafColours W₁) (C : sheafColours W₂) (P : sheafColours Y) :
    ((colourPullback p).obj A ⊗ (colourPullback a).obj C) ⊗ (colourPullback s).obj P ≅
      (colourPullback p).obj A ⊗ (colourPullback a).obj (C ⊗ (colourPullback r).obj P) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (asIso (restrictRight h C P))

/-- It is natural. -/
theorem tensorHom_comp_regroupFactors {A A' : sheafColours W₁} (φ : A' ⟶ A) {C C' : sheafColours W₂}
    (ψ : C' ⟶ C) {P P' : sheafColours Y} (χ : P' ⟶ P) :
    (((colourPullback p).map φ ⊗ₘ (colourPullback a).map ψ) ⊗ₘ (colourPullback s).map χ) ≫
        (regroupFactors p h A C P).hom =
      (regroupFactors p h A' C' P').hom ≫ ((colourPullback p).map φ ⊗ₘ
        (colourPullback a).map (ψ ⊗ₘ (colourPullback r).map χ)) := by
  have h₁ := tensorHom_comp_restrictRight h ψ χ
  simp only [regroupFactors, Iso.trans_hom, whiskerLeftIso_hom, asIso_hom, ← id_tensorHom,
    Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom, Category.comp_id,
    Category.id_comp, h₁]

/-- It is compatible with maps of prestacks. -/
theorem regroupFactors_comp_tensorHom {p' : V' ⟶ W₁'} {a' : V' ⟶ W₂'} {r' : W₂' ⟶ Y'} {s' : V' ⟶ Y'}
    (h' : a' ≫ r' = s') {f : Y' ⟶ Y} {g₁ : W₁' ⟶ W₁} {g : W₂' ⟶ W₂} {g' : V' ⟶ V}
    (wp : p' ≫ g₁ = g' ≫ p) (wa : a' ≫ g = g' ≫ a) (wr : r' ≫ f = g ≫ r) (ws : s' ≫ f = g' ≫ s)
    {A : sheafColours W₁} {A' : sheafColours W₁'} (φ : A' ⟶ (colourPullback g₁).obj A)
    {C : sheafColours W₂} {C' : sheafColours W₂'} (ψ : C' ⟶ (colourPullback g).obj C)
    (P : sheafColours Y) :
    (regroupFactors p' h' A' C' ((colourPullback f).obj P)).hom ≫
        ((colourPullback p').map φ ≫ eqToHom (colourPullback_obj_comm wp A) ⊗ₘ
          (colourPullback a').map ((ψ ⊗ₘ eqToHom (colourPullback_obj_comm wr P)) ≫
            μ (colourPullback g) _ _) ≫ eqToHom (colourPullback_obj_comm wa _)) ≫
              μ (colourPullback g') _ _ =
      ((((colourPullback p').map φ ≫ eqToHom (colourPullback_obj_comm wp A) ⊗ₘ
        (colourPullback a').map ψ ≫ eqToHom (colourPullback_obj_comm wa C)) ≫
          μ (colourPullback g') _ _ ⊗ₘ eqToHom (colourPullback_obj_comm ws P)) ≫
            μ (colourPullback g') _ _) ≫
              (colourPullback g').map (regroupFactors p h A C P).hom :=
  associator_comp_tensorHom
    ((restrictRight_comp_map h h' wa wr ws ψ P).trans (Category.assoc _ _ _))

/-- An arrow from a product of three factors restricts. -/
theorem tensorHom_comp_restrict_regroupFactors {p' : V' ⟶ W₁'} {a' : V' ⟶ W₂'} {r' : W₂' ⟶ Y'}
    {s' : V' ⟶ Y'} (h' : a' ≫ r' = s') {f : Y' ⟶ Y} {g₁ : W₁' ⟶ W₁} {g : W₂' ⟶ W₂} {g' : V' ⟶ V}
    (wp : p' ≫ g₁ = g' ≫ p) (wa : a' ≫ g = g' ≫ a) (wr : r' ≫ f = g ≫ r) (ws : s' ≫ f = g' ≫ s)
    {A : sheafColours W₁} {A' : sheafColours W₁'} (φ : A' ⟶ (colourPullback g₁).obj A)
    {C : sheafColours W₂} {C' : sheafColours W₂'} (ψ : C' ⟶ (colourPullback g).obj C)
    (P : sheafColours Y) {N : sheafColours V} (u : ((colourPullback p).obj A ⊗
      (colourPullback a).obj C) ⊗ (colourPullback s).obj P ⟶ N) {N' : sheafColours V'}
    (hN : (colourPullback g').obj N = N') :
    ((colourPullback p').map φ ⊗ₘ (colourPullback a').map
        ((ψ ⊗ₘ eqToHom (colourPullback_obj_comm wr P)) ≫ μ (colourPullback g) _ _)) ≫
          restrictPairing g' ((regroupFactors p h A C P).inv ≫ u) (colourPullback_obj_comm wp A)
            (colourPullback_obj_comm wa _) hN =
      (regroupFactors p' h' A' C' ((colourPullback f).obj P)).inv ≫
        ((((colourPullback p').map φ ≫ eqToHom (colourPullback_obj_comm wp A) ⊗ₘ
          (colourPullback a').map ψ ≫ eqToHom (colourPullback_obj_comm wa C)) ≫
            μ (colourPullback g') _ _ ⊗ₘ eqToHom (colourPullback_obj_comm ws P)) ≫
              μ (colourPullback g') _ _) ≫ (colourPullback g').map u ≫ eqToHom hN := by
  have e := regroupFactors_comp_tensorHom p h h' wp wa wr ws φ ψ P
  rw [Iso.eq_inv_comp, restrictPairing, tensorHom_comp_tensorHom_assoc, reassoc_of% e,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc, Category.assoc]

end Triples

/-- Universal arrows of isomorphic objects are natural. -/
theorem comp_inv_comp_unit {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] {I : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜}
    (adj : I ⊣ G) {K K' O O' : 𝒜} {r : K ≅ O} {r' : K' ≅ O'} {x : K ⟶ K'} {y : O ⟶ O'}
    (h : x ≫ r'.hom = r.hom ≫ y) :
    y ≫ r'.inv ≫ adj.unit.app K' = (r.inv ≫ adj.unit.app K) ≫ G.map (I.map x) := by
  have h₁ : x ≫ adj.unit.app K' = adj.unit.app K ≫ G.map (I.map x) := adj.unit.naturality x
  rw [Category.assoc, ← h₁, Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id_assoc]

/-- Transposes of universal arrows are isomorphisms. -/
theorem isIso_homEquiv_symm {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] {I : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜}
    (adj : I ⊣ G) {K : 𝒜} {N : ℬ} {α : K ⟶ G.obj N} (hα : G.IsUniversalArrowTo α) :
    IsIso ((adj.homEquiv K N).symm α) := by
  have h : G.IsUniversalArrowTo (adj.unit.app K) := fun N => (adj.homEquiv K N).bijective
  exact h.isIso_of_comp ((congrArg G.IsUniversalArrowTo ((adj.homEquiv_unit ..).symm.trans
    (Equiv.apply_symm_apply _ α))).mpr hα)

/-- The restriction of an inverse image. -/
theorem restrictHom_map {Z Z₀ W : Prestack k} {z : Z ⟶ Z₀} {p : Z₀ ⟶ W} {p' : Z ⟶ W}
    (w : z ≫ p = p') {A B : sheafColours W} (φ : A ⟶ B)
    (h : (colourPullback p').obj A = (colourPullback z).obj ((colourPullback p).obj A))
    (h' : (colourPullback z).obj ((colourPullback p).obj B) = (colourPullback p').obj B) :
    restrictHom z ((colourPullback p).map φ) h h' = (colourPullback p').map φ := by
  subst w
  have h₁ := Functor.congr_hom (colourPullback_comp (rfl : z ≫ p = _)) φ
  rw [Functor.comp_map] at h₁
  rw [restrictHom, h₁]

/-- The restriction of an inverse image along a square. -/
theorem restrictHom_map_map {Z Z₀ W W' : Prestack k} {z : Z ⟶ Z₀} {p : Z₀ ⟶ W} {q : Z ⟶ W'}
    {r : W' ⟶ W} (w : z ≫ p = q ≫ r) {A B : sheafColours W} (φ : A ⟶ B)
    (h : (colourPullback q).obj ((colourPullback r).obj A) =
      (colourPullback z).obj ((colourPullback p).obj A))
    (h' : (colourPullback z).obj ((colourPullback p).obj B) =
      (colourPullback q).obj ((colourPullback r).obj B)) :
    restrictHom z ((colourPullback p).map φ) h h' =
      (colourPullback q).map ((colourPullback r).map φ) := by
  rw [restrictHom, colourPullback_map_comp_eqToHom w φ, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Squares of arrows from products restrict. -/
theorem restrictPairing_square {Z Z₀ : Prestack k} (z : Z ⟶ Z₀) {A A' B B' M N : sheafColours Z₀}
    {x : B ⟶ A} {x' : B' ⟶ A'} {η : A ⊗ A' ⟶ N} {η' : B ⊗ B' ⟶ M} {ν : M ⟶ N}
    (hη : (x ⊗ₘ x') ≫ η = η' ≫ ν) {W W' V V' O O' : sheafColours Z}
    (h : W = (colourPullback z).obj B)
    (h' : W' = (colourPullback z).obj B') (k : V = (colourPullback z).obj A)
    (k' : V' = (colourPullback z).obj A') (l : (colourPullback z).obj M = O)
    (l' : (colourPullback z).obj N = O') :
    (restrictHom z x h k.symm ⊗ₘ restrictHom z x' h' k'.symm) ≫ restrictPairing z η k k' l' =
      restrictPairing z η' h h' l ≫ restrictHom z ν l.symm l' := by
  rw [← tensorHom_comp_restrictPairing z x x' η h h' k k' l', hη, restrictPairing_comp]

section Arrows

variable {U V W₁ W₂ T Z : Prestack k} {g : U ⟶ V} {p : V ⟶ W₁} {a : V ⟶ W₂} {σ : U ⟶ W₁}
  {τ : U ⟶ W₂} {t : V ⟶ Z} {π : U ⟶ T} {i : T ⟶ Z} (hσ : g ≫ p = σ) (hτ : g ≫ a = τ)
  (hπ : g ≫ t = π ≫ i) {A : sheafColours W₁} {b : sheafColours W₂} {M : sheafColours Z}

/-- An arrow from an exterior product, moved along an isomorphism. -/
def moveArrow (η : (colourPullback p).obj A ⊗ (colourPullback a).obj b ⟶ (colourPullback t).obj M) :
    (colourPullback σ).obj A ⊗ (colourPullback τ).obj b ⟶
      (colourPullback π).obj ((colourPullback i).obj M) :=
  restrictPairing g η (colourPullback_obj_of_comp hσ A) (colourPullback_obj_of_comp hτ b)
    (colourPullback_obj_comm hπ M)

variable {η : (colourPullback p).obj A ⊗ (colourPullback a).obj b ⟶ (colourPullback t).obj M}

/-- Universal arrows stay universal. -/
theorem isUniversalArrowTo_moveArrow [IsIso g] [IsIso i]
    (hη : (colourPullback t).IsUniversalArrowTo η) :
    (colourPullback π).IsUniversalArrowTo (moveArrow hσ hτ hπ η) := by
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso g)
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso i)
  have e : colourPullback t ⋙ colourPullback g = colourPullback i ⋙ colourPullback π :=
    ((colourPullback_comp (rfl : g ≫ t = _)).symm.trans (congrArg colourPullback hπ)).trans
      (colourPullback_comp (rfl : π ≫ i = _))
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2
    ((Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.map_equivalence_congr_iff e η).2 hη))

/-- Moving arrows is natural. -/
theorem tensorHom_comp_moveArrow {A' : sheafColours W₁} {b' : sheafColours W₂} {M' : sheafColours Z}
    {η' : (colourPullback p).obj A' ⊗ (colourPullback a).obj b' ⟶ (colourPullback t).obj M'}
    {φ : A' ⟶ A} {ψ : b' ⟶ b} {θ : M' ⟶ M}
    (h : ((colourPullback p).map φ ⊗ₘ (colourPullback a).map ψ) ≫ η =
      η' ≫ (colourPullback t).map θ) :
    ((colourPullback σ).map φ ⊗ₘ (colourPullback τ).map ψ) ≫ moveArrow hσ hτ hπ η =
      moveArrow hσ hτ hπ η' ≫ (colourPullback π).map ((colourPullback i).map θ) := by
  have h₁ := restrictPairing_square g h (colourPullback_obj_of_comp hσ A')
    (colourPullback_obj_of_comp hτ b') (colourPullback_obj_of_comp hσ A)
    (colourPullback_obj_of_comp hτ b) (colourPullback_obj_comm hπ M') (colourPullback_obj_comm hπ M)
  rwa [restrictHom_map hσ, restrictHom_map hτ, restrictHom_map_map hπ] at h₁

/-- Moving arrows is compatible with maps of prestacks. -/
theorem tensorHom_comp_restrict_moveArrow {U' V' W₁' W₂' : Prestack k} {g' : U' ⟶ V'}
    {p' : V' ⟶ W₁'} {a' : V' ⟶ W₂'} {σ' : U' ⟶ W₁'} {τ' : U' ⟶ W₂'} {t' : V' ⟶ Z} {π' : U' ⟶ T}
    (hσ' : g' ≫ p' = σ') (hτ' : g' ≫ a' = τ') (hπ' : g' ≫ t' = π' ≫ i) {F : U' ⟶ U} {f : V' ⟶ V}
    (w : F ≫ g = g' ≫ f) {g₁ : W₁' ⟶ W₁} {g₂ : W₂' ⟶ W₂} (h₁ : p' ≫ g₁ = f ≫ p)
    (h₂ : a' ≫ g₂ = f ≫ a) (ht : f ≫ t = t')
    {A' : sheafColours W₁'} {b' : sheafColours W₂'} {M' : sheafColours Z}
    {η' : (colourPullback p').obj A' ⊗ (colourPullback a').obj b' ⟶ (colourPullback t').obj M'}
    {φ : A' ⟶ (colourPullback g₁).obj A} {ψ : b' ⟶ (colourPullback g₂).obj b} {θ : M' ⟶ M}
    (h : ((colourPullback p').map φ ⊗ₘ (colourPullback a').map ψ) ≫
      restrictPairing f η (colourPullback_obj_comm h₁ A) (colourPullback_obj_comm h₂ b)
        (colourPullback_obj_of_comp ht M).symm = η' ≫ (colourPullback t').map θ)
    {h₃ h₄ h₅} :
    ((colourPullback σ').map φ ⊗ₘ (colourPullback τ').map ψ) ≫
        restrictPairing F (moveArrow hσ hτ hπ η) h₃ h₄ h₅ =
      moveArrow hσ' hτ' hπ' η' ≫ (colourPullback π').map ((colourPullback i).map θ) := by
  have e := restrictPairing_square g' h (colourPullback_obj_of_comp hσ' A')
    (colourPullback_obj_of_comp hτ' b') (colourPullback_obj_of_comp hσ' _)
    (colourPullback_obj_of_comp hτ' _) (colourPullback_obj_comm hπ' M')
    (colourPullback_obj_comm hπ' M)
  rw [restrictHom_map hσ', restrictHom_map hτ', restrictHom_map_map hπ',
    restrictPairing_restrictPairing w.symm] at e
  rw [moveArrow, restrictPairing_restrictPairing rfl]
  exact e

end Arrows

end SatakeTheory.MainEquivalence

end
