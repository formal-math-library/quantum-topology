import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.ConstantAlgebra
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Frames
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.Character
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Derivations of the universal generator of a line

Let `m : a ⟶ b` be a map of families of torsors and suppose that the maps out of `b` are the maps
out of `a` with a generator of a line at their target. A derivation along a map out of `b` is a
derivation along the composite with `m` together with its value under the character of the universal
generator. So a constant Lie algebra of derivations of `a` becomes one of `b` when the scalars of
the generator are added.

## Main definitions

* `SatakeTheory.CoarseFunctor.UnitCocycle.IsUniversal`: the universal property.

## Main results

* `SatakeTheory.CoarseFunctor.UnitCocycle.IsUniversal.derivationEquiv`: the derivations.
* `SatakeTheory.CoarseFunctor.UnitCocycle.IsUniversal.exists_isConstantAlgebra`: the constant Lie
  algebra.
-/

noncomputable section

open CategoryTheory TrivSqZeroExt
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

/-- The map `h + ε x` to the trivial deformation is a sum of a map and a derivation. -/
theorem IsExpansion.isShift {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
    {h : TwoChartTorsor.Hom f T T'} {E : TwoChartTorsor H C (TrivSqZeroExt R' R')}
    {s : TwoChartTorsor.Hom (inlAlgHom k R' R') T' E} {x : FamilyDerivation h}
    {g : R →ₐ[k] TrivSqZeroExt R' R'} {F : TwoChartTorsor.Hom g T E} (hx : IsExpansion s x F) :
    IsShift ((inr 1 : TrivSqZeroExt R' R') • x.postcomp s) F where
  apply_eq a := (hx.apply_eq a).trans (congrArg (_ + ·) (by
    change _ = (inr 1 : TrivSqZeroExt R' R') * inl (x.base a)
    simp [inr_mul_inl]))
  map₀_eq := hx.map₀_eq
  map₁_eq := hx.map₁_eq
  map_eq := hx.map_eq

/-- A constant Lie algebra after an isomorphism of Lie algebras. -/
theorem IsConstantAlgebra.comp_equiv {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C R} {𝔤 𝔥 : Type*} [LieRing 𝔤] [LieAlgebra k 𝔤] [LieRing 𝔥]
    [LieAlgebra k 𝔥] {θ : 𝔤 →ₗ⁅k⁆ Atiyah T} (hθ : IsConstantAlgebra θ) (e : 𝔥 ≃ₗ⁅k⁆ 𝔤) :
    IsConstantAlgebra (θ.comp e.toLieHom) := by
  intro S _ _ f T' h
  have h₁ := IsBaseChange.comp_equiv e.toLinearEquiv _ (hθ h)
  exact (congrArg (IsBaseChange S) (LinearMap.ext fun x => rfl)).mp h₁

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UnitCocycle

variable {a b c : ChartFamily H C}

/-- The maps out of `b` are the maps out of `a` with a generator of the line at their target. -/
def IsUniversal (ρ : UnitCocycle b) (m : a ⟶ b) : Prop :=
  ∀ ⦃d : ChartFamily H C⦄ (F : b ⟶ d) (f : a ⟶ d) (u : (d.base : Type u)ˣ),
    ∃! G : b ⟶ d, m ≫ G = f ∧ ρ.ratio G F = u

namespace IsUniversal

variable {ρ : UnitCocycle b} {m : a ⟶ b}

/-- A derivation along a map out of the universal generator is a derivation along the composite
with a number. -/
theorem bijective (h : ρ.IsUniversal m) (φ : b ⟶ c) :
    Function.Bijective fun x : FamilyDerivation φ.map =>
      ((x.precomp m.map, ρ.character φ x) : FamilyDerivation (m ≫ φ).map × c.base) := by
  obtain ⟨E, s, r, hrs⟩ := exists_dualFamily c.family
  let e : ChartFamily H C := ⟨.of k (TrivSqZeroExt c.base c.base), E⟩
  let s' : c ⟶ e := ⟨CommAlgCat.ofHom (inlAlgHom k c.base c.base), s⟩
  let r' : e ⟶ c := ⟨CommAlgCat.ofHom (fstHom k c.base c.base), r⟩
  have hsr : s' ≫ r' = 𝟙 c := ChartFamily.hom_ext_of_agrees
    ⟨AlgHom.ext fun x => fst_inl (c.base : Type u) x, congrArg Prod.fst hrs, congrArg (·.2.1) hrs,
      congrArg (·.2.2) hrs⟩
  have hε : (inr 1 : TrivSqZeroExt c.base c.base) * inr 1 = 0 := inr_mul_inr _ _ _
  -- the unit of `φ + ε x`
  have hu : ∀ {x : FamilyDerivation φ.map} {G : b ⟶ e}, IsExpansion s x G.map →
      ρ.ratio G (φ ≫ s') = (1 + inr (ρ.character φ x) : TrivSqZeroExt c.base c.base) :=
    fun {x G} hG => (ρ.ratio_eq s' hε hG.isShift).trans (congrArg (1 + ·)
      ((inr_mul_inl (ρ.character φ x) 1).trans (congrArg inr (one_mul _))))
  have hu' : ∀ t : c.base, IsUnit (1 + inr t : TrivSqZeroExt c.base c.base) := fun t =>
    .of_mul_eq_one (1 - inr t) (by linear_combination -inr_mul_inr c.base t t)
  constructor
  · intro x y hxy
    obtain ⟨hm, hχ⟩ := Prod.mk.inj hxy
    obtain ⟨g, F, hF⟩ := x.exists_isExpansion s
    obtain ⟨g', F', hF'⟩ := y.exists_isExpansion s
    let G : b ⟶ e := ⟨CommAlgCat.ofHom g, F⟩
    let G' : b ⟶ e := ⟨CommAlgCat.ofHom g', F'⟩
    have hmF := hF.precomp m.map
    have hmF' := hF'.precomp m.map
    rw [← hm] at hmF'
    have e₁ := hmF.maps_eq hmF'
    have hG : G = G' := (h (φ ≫ s') (m ≫ G) (hu' (ρ.character φ x)).unit).unique
      ⟨rfl, hu (G := G) hF⟩ ⟨ChartFamily.hom_ext_of_agrees ⟨AlgHom.ext fun r =>
        (hmF'.apply_eq r).trans (hmF.apply_eq r).symm, (congrArg Prod.fst e₁).symm,
        (congrArg (·.2.1) e₁).symm, (congrArg (·.2.2) e₁).symm⟩,
        (hu (G := G') hF').trans (by rw [← hχ]; rfl)⟩
    have e₂ := congrArg (fun G : b ⟶ e => (⟨G.base.hom, G.map.maps⟩ : _ × _)) hG
    exact hF.eq_of_maps_eq hF' (congrArg Prod.fst e₂) (congrArg Prod.snd e₂)
  · rintro ⟨z, t⟩
    obtain ⟨g, F, hF⟩ := z.exists_isExpansion s
    let f : a ⟶ e := ⟨CommAlgCat.ofHom g, F⟩
    obtain ⟨G, ⟨hG, hGt⟩, -⟩ := h (φ ≫ s') f (hu' t).unit
    have hf : f ≫ r' = m ≫ φ := ChartFamily.hom_ext_of_agrees ⟨AlgHom.ext fun r => by
      change (g r).fst = _
      rw [hF.apply_eq]
      simp, congrArg Prod.fst (hF.maps_comp hrs), congrArg (·.2.1) (hF.maps_comp hrs),
      congrArg (·.2.2) (hF.maps_comp hrs)⟩
    have hGr : G ≫ r' = φ := (h φ (m ≫ φ) 1).unique ⟨by rw [← Category.assoc, hG, hf], by
      have := ρ.map_ratio r' G (φ ≫ s')
      rw [Category.assoc, hsr, Category.comp_id] at this
      rw [← this, hGt]
      change (1 + inr t : TrivSqZeroExt c.base c.base).fst = 1
      simp⟩ ⟨rfl, ρ.ratio_self φ⟩
    have e₁ := congrArg (fun G : b ⟶ c => (⟨G.base.hom, G.map.maps⟩ : _ × _)) hGr
    obtain ⟨x, hx⟩ := exists_isExpansion_of_hom hrs G.map (h := φ.map) (congrArg Prod.fst e₁)
      (congrArg Prod.snd e₁)
    refine ⟨x, Prod.ext ?_ ?_⟩
    · have e₂ := congrArg (fun G : a ⟶ e => (⟨G.base.hom, G.map.maps⟩ : _ × _)) hG
      exact (hx.precomp m.map).eq_of_maps_eq hF (congrArg Prod.fst e₂) (congrArg Prod.snd e₂)
    · exact inr_injective (add_left_cancel ((hu hx).symm.trans hGt))

/-- **Derivations along maps out of the universal generator.** -/
def derivationEquiv (h : ρ.IsUniversal m) (φ : b ⟶ c) :
    FamilyDerivation φ.map ≃ₗ[c.base] FamilyDerivation (m ≫ φ).map × c.base :=
  let precomp : FamilyDerivation φ.map →ₗ[c.base] FamilyDerivation (m ≫ φ).map :=
    ⟨⟨fun x => x.precomp m.map, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  .ofBijective (precomp.prod (ρ.character φ)) (h.bijective φ)

open FamilyDerivation in
/-- **The constant Lie algebra of the universal generator.** -/
theorem exists_isConstantAlgebra (h : ρ.IsUniversal m) {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra k 𝔤]
    {θ : 𝔤 →ₗ⁅k⁆ Atiyah a.family} (hθ : IsConstantAlgebra θ) :
    ∃ η : 𝔤 × k →ₗ⁅k⁆ Atiyah b.family, IsConstantAlgebra η ∧
      (∀ x, ofTarget m.map (η x) = ofSource m.map (θ x.1)) ∧
      ∀ x, ρ.character (𝟙 b) (η x) = algebraMap k b.base x.2 := by
  let e : Atiyah b.family ≃ₗ[b.base] FamilyDerivation m.map × b.base := h.derivationEquiv (𝟙 b)
  let η : 𝔤 × k →ₗ[k] Atiyah b.family := (e.symm.restrictScalars k).toLinearMap ∘ₗ
    (ofSourceScalars m.map ∘ₗ (θ : 𝔤 →ₗ[k] Atiyah a.family)).prodMap (Algebra.linearMap k b.base)
  have hη : ∀ x, e (η x) = (ofSource m.map (θ x.1), algebraMap k b.base x.2) := fun x =>
    e.apply_symm_apply _
  have h₁ : ∀ x, ofTarget m.map (η x) = ofSource m.map (θ x.1) := fun x => congrArg Prod.fst (hη x)
  have h₂ : ∀ x, ρ.character (𝟙 b) (η x) = algebraMap k b.base x.2 := fun x =>
    congrArg Prod.snd (hη x)
  refine ⟨{ η with map_lie' := fun {x y} => e.injective (Prod.ext ?_ ?_) }, ?_, h₁, h₂⟩
  · exact (h₁ _).trans (θ.map_lie x.1 y.1 ▸ ofSource_lie _ (h₁ x).symm (h₁ y).symm)
  · refine (h₂ _).trans (Eq.trans ?_ (ρ.character_lie (η x) (η y)).symm)
    have h₃ : ∀ (x : Atiyah b.family) (t : k), x.base (algebraMap k b.base t) = 0 :=
      fun x t => base_algebraMap x t
    rw [h₂, h₂, h₃, h₃, sub_zero, ← map_zero (algebraMap k b.base)]
    exact congrArg _ (sub_eq_zero.2 (mul_comm x.2 y.2))
  · intro S _ _ f T' h'
    let φ : b ⟶ ⟨.of k S, T'⟩ := ⟨CommAlgCat.ofHom f, h'⟩
    let e' : FamilyDerivation h' ≃ₗ[S] FamilyDerivation (h'.comp m.map) × S := h.derivationEquiv φ
    have h₃ := ((hθ (h'.comp m.map)).prodMap _ _ (IsBaseChange.linearMap k S)).comp
      (IsBaseChange.ofEquiv e'.symm)
    refine (congrArg (IsBaseChange S) (LinearMap.ext fun x => e'.injective ?_)).mp h₃
    refine (e'.apply_symm_apply _).trans (Prod.ext ?_ ?_)
    · exact congrArg (postcomp h') (h₁ x).symm
    · exact ((ρ.character_postcomp (𝟙 b) φ (η x)).trans
        ((congrArg f (h₂ x)).trans (f.commutes x.2))).symm

end IsUniversal

end UnitCocycle

end SatakeTheory.CoarseFunctor

end
