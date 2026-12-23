/-
Morphisms of hat tops in the first corner over marked surfaces, on the generators of one diagram.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.ImageParities

/-!
# Changes of the lower circles over marked surfaces

Triangles over a marked surface with a hat top in the first corner make morphisms between the
complexes of two pairs of families of circles.  The generators have the same parities on all marked
surfaces, and so do hat tops.

## Main definitions

* `RefinedNotions.SignedNaturality.surfaceLower`: the triangles with a chain in the first corner.
* `RefinedNotions.SignedNaturality.IsSurfaceLowerHom`: the morphisms.

## Main results

* `RefinedNotions.SignedNaturality.hasParity_surface`: parities over other marked surfaces.
* `RefinedNotions.SignedNaturality.isSurfaceLowerHom_hom`: the morphism of a family over the triangle.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {W : C(M.Surface, Circle)} {T : Set (Fin N)}
  {m : Fin M.k} {X Y : MarkedSurface M.Surface}

variable (W T m) in
/-- The triangles over a marked surface with the chain `θ` in the first corner, after `n` sign
changes of the odd points, on the generators in `S₂` and `S₃`. -/
def surfaceLower (K : (markedMulti M X).FamilyOn) (S₂ : Set (M.Generator j l))
    (S₃ : Set (M.Generator i l)) (n : ℕ) (θ : torsionGenerators M m i j →₀ ℤ) :
    (S₂ →₀ ℤ) →ₗ[ℤ] (S₃ →₀ ℤ) :=
  productMap (fun (x : torsionGenerators M m i j) (y : S₂) (v : S₃) =>
    SignRule.triangles (D := markedMulti M X) (sideRule W T X) m K (markedPoint M X i j x.1)
      (markedPoint M X j l y.1) (markedPoint M X i l v.1)) θ ∘ₗ
    (absoluteRule M.Surface M.d).involution S₂ ^ n

section Parity

variable (hij : i ≠ j) {P : MarkedPath (M := M) X} {P' : MarkedPath (M := M) Y} {n : ℕ}
  {θ : torsionGenerators M m i j →₀ ℤ}
include hij

/-- The parity of a chain over a marked surface, on the generators of the diagram. -/
theorem hasParity_surface_iff :
    SignRule.HasParity (D := markedMulti M X) (sideRule W T X) m P
        (θ.equivMapDomain (torsionEquiv hij X)) n ↔
      (absoluteRule M.Surface M.d).involution _ θ - (-1 : ℤˣ) ^ n • θ ∈ LinearMap.range
        (matrixMap fun x y : torsionGenerators M m i j => SignRule.discs (D := markedMulti M X)
          (sideRule W T X) m P (markedPoint M X i j x.1) (markedPoint M X i j y.1)) := by
  have : Finite (M.Generator i j) := (M.pair i j hij).finite_generator
  have : Finite ((markedMulti M X).Generator i j) :=
    ((markedMulti M X).pair i j hij).finite_generator
  let E : (torsionGenerators M m i j →₀ ℤ) ≃ₗ[ℤ]
      (torsionGenerators (markedMulti M X) m i j →₀ ℤ) := Finsupp.domLCongr (torsionEquiv hij X)
  have h₁ : ∀ s, (sideRule W T X).involution _ (E s) =
      E ((absoluteRule M.Surface M.d).involution _ s) := fun s => by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | single x r =>
      simp only [E, Finsupp.domLCongr_single, SignRule.involution_single]
      exact congrArg (fun p : ZMod 2 => Finsupp.single _ (r * (-1) ^ p.val))
        (parity_markedPoint X hij x.1)
  have h₂ : ∀ s, SignRule.differential (D := markedMulti M X) (sideRule W T X) m P _ (E s) =
      E (matrixMap (fun x y : torsionGenerators M m i j => SignRule.discs (D := markedMulti M X)
        (sideRule W T X) m P (markedPoint M X i j x.1) (markedPoint M X i j y.1)) s) := fun s => by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | single x r =>
      refine Finsupp.ext fun v => ?_
      obtain ⟨v, rfl⟩ := (torsionEquiv hij X).surjective v
      simp only [E, SignRule.differential, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single, Equiv.symm_apply_apply,
        matrixMap_single_apply]
      rfl
  change _ - (-1 : ℤˣ) ^ n • E θ ∈ _ ↔ _
  refine ⟨fun ⟨b, hb⟩ => ⟨E.symm b, E.injective ?_⟩, fun ⟨b, hb⟩ => ⟨E b, ?_⟩⟩
  · rw [← h₂, E.apply_symm_apply, hb, map_sub, ← h₁, Units.smul_def, Units.smul_def, map_smul]
    rfl
  · rw [h₂, hb, map_sub, ← h₁, Units.smul_def, Units.smul_def, map_smul]
    rfl

/-- **Parities over other marked surfaces**, for a path with as many discs between torsion
generators. -/
theorem hasParity_surface (h : ∀ x ∈ torsionGenerators M m i j, ∀ y ∈ torsionGenerators M m i j,
      SignRule.discs (D := markedMulti M Y) (sideRule W T Y) m P' (markedPoint M Y i j x)
          (markedPoint M Y i j y) =
        SignRule.discs (D := markedMulti M X) (sideRule W T X) m P (markedPoint M X i j x)
          (markedPoint M X i j y))
    (hθ : SignRule.HasParity (D := markedMulti M X) (sideRule W T X) m P
      (θ.equivMapDomain (torsionEquiv hij X)) n) :
    SignRule.HasParity (D := markedMulti M Y) (sideRule W T Y) m P'
      (θ.equivMapDomain (torsionEquiv hij Y)) n := by
  rw [hasParity_surface_iff] at hθ ⊢
  rwa [show (fun x y : torsionGenerators M m i j => SignRule.discs (D := markedMulti M Y)
      (sideRule W T Y) m P' (markedPoint M Y i j x.1) (markedPoint M Y i j y.1)) = _ from
    funext fun x => funext fun y => h x.1 x.2 y.1 y.2]

end Parity

section Lower

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {K : (markedMulti M X).FamilyOn}
  {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)} {n : ℕ}
  {θ : torsionGenerators M m i j →₀ ℤ}

include hjl hil in
/-- The entries of the triangles with a chain in the first corner. -/
theorem lowerMap_image_apply (y : S₂) (v : S₃) :
    SignRule.lowerMap (D := markedMulti M X) (sideRule W T X) m K (markedPoint M X j l '' S₂)
        (markedPoint M X i l '' S₃) n (θ.equivMapDomain (torsionEquiv hij X))
        (.single ((markedPoint M X j l).image S₂ y) 1) ((markedPoint M X i l).image S₃ v) =
      surfaceLower W T m K S₂ S₃ n θ (.single y 1) v := by
  have : Finite (M.Generator i j) := (M.pair i j hij).finite_generator
  have : Finite (M.Generator j l) := (M.pair j l hjl).finite_generator
  have : Finite (M.Generator i l) := (M.pair i l hil).finite_generator
  have : Finite ((markedMulti M X).Generator i j) :=
    ((markedMulti M X).pair i j hij).finite_generator
  have : Finite ((markedMulti M X).Generator j l) :=
    ((markedMulti M X).pair j l hjl).finite_generator
  have : Finite ((markedMulti M X).Generator i l) :=
    ((markedMulti M X).pair i l hil).finite_generator
  rw [SignRule.lowerMap, SignRule.product, surfaceLower, LinearMap.comp_apply, LinearMap.comp_apply,
    SignRule.involution_pow_single, SignRule.involution_pow_single, productMap_apply,
    productMap_apply, ← finsum_comp_equiv (torsionEquiv hij X)]
  refine finsum_congr fun y => ?_
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, matrixMap_single_apply,
    matrixMap_single_apply]
  exact congrArg (fun p : ZMod 2 => _ * (1 * (-1) ^ (n * p).val * _))
    (parity_markedPoint X hjl _)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData M}

variable (W T Δ m S₂ S₃) in
/-- Over a marked surface the morphism `φ` between the complexes of two pairs of families is the
class of the signed triangles with a hat top in the first corner, after as many sign changes of the
odd points as its parity says, the paths `Q` and `R` being at the two others. -/
def IsSurfaceLowerHom (Q R : MarkedPath (M := M) X)
    (φ : (surfaceComplex (M.pair j l hjl) W m S₂ Q).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group) : Prop :=
  ∃ (ψ : (SignRule.pathComplex (D := markedMulti M X) (sideRule W T X) m Q
      (markedPoint M X j l '' S₂)).group ⟶ (SignRule.pathComplex (D := markedMulti M X)
        (sideRule W T X) m R (markedPoint M X i l '' S₃)).group)
    (h : (surfaceComplex (M.pair j l hjl) W m S₂ Q).IsCarriedBy (SignRule.pathComplex
      (D := markedMulti M X) (sideRule W T X) m Q (markedPoint M X j l '' S₂))
      ((markedPoint M X j l).image S₂) 1)
    (h' : (surfaceComplex (M.pair i l hil) W m S₃ R).IsCarriedBy (SignRule.pathComplex
      (D := markedMulti M X) (sideRule W T X) m R (markedPoint M X i l '' S₃))
      ((markedPoint M X i l).image S₃) 1),
    SignRule.IsLowerHom (D := markedMulti M X) (sideRule W T X) (markedMultiData X Δ) m hij Q R ψ ∧
      φ ≫ ClassComplex.hom _ h'.isMap = ClassComplex.hom _ h.isMap ≫ ψ

/-- **The morphism of a regular family** over the triangle. -/
theorem isSurfaceLowerHom_hom (hi : i ∈ T) (hj : j ∈ T) (hl : l ∉ T)
    (H : IsLowerCorner (markedMulti M X) m (markedPoint M X j l '' S₂) (markedPoint M X i l '' S₃))
    {L : Fin N → Fin N → MarkedPath (M := M) X}
    (hP : (markedMultiData X Δ).IsRegularPath 3 i j hij (L i j))
    (hQ : (markedMultiData X Δ).IsRegularPath 3 j l hjl (L j l))
    (hR : (markedMultiData X Δ).IsRegularPath 3 i l hil (L i l))
    (hK : (markedMultiData X Δ).IsRegularFamily 3 L i j l K)
    (hθ : SignRule.IsHatTop (D := markedMulti M X) (sideRule W T X) m (L i j)
      (θ.equivMapDomain (torsionEquiv hij X)))
    (hn : SignRule.HasParity (D := markedMulti M X) (sideRule W T X) m (L i j)
      (θ.equivMapDomain (torsionEquiv hij X)) n) :
    ∃ h : (surfaceComplex (M.pair j l hjl) W m S₂ (L j l)).IsMap
      (surfaceComplex (M.pair i l hil) W m S₃ (L i l)) (surfaceLower W T m K S₂ S₃ n θ),
      IsSurfaceLowerHom W T m hij hjl hil S₂ S₃ Δ (L j l) (L i l) (ClassComplex.hom _ h) := by
  have e := lowerMap_image_apply (W := W) (T := T) (m := m) hij hjl hil (K := K) (S₂ := S₂)
    (S₃ := S₃) (n := n) (θ := θ)
  have h₁ := isCarriedBy_surfaceComplex (W := W) (m := m) hjl hj hl (L j l) S₂
  have h₃ := isCarriedBy_surfaceComplex (W := W) (m := m) hil hi hl (L i l) S₃
  have hf := (isLawful_twist_absoluteRule (D := markedMulti M X) _ m).isMap_lowerMap H hP hQ hR hK
    hθ.hasOneTorsionClass hθ.map_eq_zero n
  have hff : ∀ x v, SignRule.lowerMap (D := markedMulti M X) (sideRule W T X) m K _ _ n
      (θ.equivMapDomain (torsionEquiv hij X)) (.single ((markedPoint M X j l).image S₂ x) 1)
        ((markedPoint M X i l).image S₃ v) =
          ((1 : S₂ → ℤˣ) x : ℤ) * ((1 : S₃ → ℤˣ) v : ℤ) *
            surfaceLower W T m K S₂ S₃ n θ (.single x 1) v := fun x v => by
    rw [e]
    simp
  have hs := ((markedPoint M X i l).image S₃).surjective
  have hm := h₁.isMap_of h₃ hff (fun _ v _ => hs v) hf
  exact ⟨hm, _, h₁, h₃, ⟨L i j, K, _, n, hf, hP, SignRule.isRegularFamily_congr
    (trianglePaths_fst (D := markedMulti M X) _ _ _ hjl).symm
    (trianglePaths_snd (D := markedMulti M X) _ _ _ hij).symm
    (trianglePaths_top (D := markedMulti M X) _ _ _).symm hK, hθ, hn, rfl⟩,
    h₁.hom_comp_hom_of h₃ hff (fun _ v _ => hs v) hm hf⟩

end Lower

end RefinedNotions.SignedNaturality
