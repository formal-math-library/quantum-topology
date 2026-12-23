/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Graph.Graft

/-!
# Grafting and changes of coordinates

Adding coordinate lines commutes with a change of scalars, as both are given on Plücker
coordinates by the same minors. Hence a graft followed by a map of lattice ambient varieties given
by matrices is the change of scalars followed by the graft of the product matrices: a graft over an
algebra of matrices `E * P`, with `E` over the field and `P` invertible, is a constant graft moved
by the automorphism of `P`.

## Main results

* `SatakeTheory.extend_substitution`: adding coordinate lines commutes with a change of scalars.
* `SatakeTheory.graftAmbient_ambientMap`: the same for grafts of lattice ambient varieties.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake MvPolynomial

namespace SatakeTheory

section Extend

open Grassmannian

variable {k k' : Type u} [CommRing k] [CommRing k'] (φ : k →+* k') {ι : Type u} [Fintype ι]
  [DecidableEq ι] (d b : ℕ)

/-- Adding coordinate lines commutes with a change of scalars on coordinate rings. -/
theorem extendHom_substitutionHom_apply (s : CoordinateRing k (ι ⊕ Fin b) (d + b)) :
    substitutionHom d φ (1 : Matrix ι ι k') (extendHom k ι d b s) =
      extendHom k' ι d b (substitutionHom (d + b) φ
        (1 : Matrix (ι ⊕ Fin b) (ι ⊕ Fin b) k') s) := by
  obtain ⟨p, rfl⟩ := (pluckerMap k (ι ⊕ Fin b) (d + b)).rangeRestrict_surjective s
  refine RingHom.congr_fun
    (f := (substitutionHom d φ (1 : Matrix ι ι k')).toRingHom.comp
      ((extendHom k ι d b).toRingHom.comp
        (pluckerMap k (ι ⊕ Fin b) (d + b)).rangeRestrict.toRingHom))
    (g := (extendHom k' ι d b).toRingHom.comp
      ((substitutionHom (d + b) φ (1 : Matrix (ι ⊕ Fin b) (ι ⊕ Fin b) k')).toRingHom.comp
        (pluckerMap k (ι ⊕ Fin b) (d + b)).rangeRestrict.toRingHom)) ?_ p
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun J ↦ ?_
  · apply Subtype.ext
    change ambientSubstitution d φ 1 (ambientExtend k ι d b
        (pluckerMap k (ι ⊕ Fin b) (d + b) (MvPolynomial.C c))) =
      ambientExtend k' ι d b (ambientSubstitution (d + b) φ 1
        (pluckerMap k (ι ⊕ Fin b) (d + b) (MvPolynomial.C c)))
    simp [ambientSubstitution, ambientExtend, pluckerMap, Polynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (d + b) × (ι ⊕ Fin b)) k)
        (Ambient k (ι ⊕ Fin b) (d + b)),
      MvPolynomial.algebraMap_eq]
  · apply Subtype.ext
    change ambientSubstitution d φ 1 (extendHom k ι d b (coordinate J) : Ambient k ι d) =
      ambientExtend k' ι d b
        ((substitutionHom (d + b) φ (1 : Matrix (ι ⊕ Fin b) (ι ⊕ Fin b) k')
          (coordinate (k := k) J) : CoordinateRing k' (ι ⊕ Fin b) (d + b)) :
          Ambient k' (ι ⊕ Fin b) (d + b))
    rw [extendHom_coordinate, substitutionHom_coordinate, ambientSubstitution, ambientExtend,
      Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.coe_mapAlgHom,
      Polynomial.map_monomial, RingHom.map_det, RingHom.map_det]
    congr 2
    refine Matrix.ext fun x y => ?_
    rcases h : finSumFinEquiv.symm x with x' | x' <;> rcases hy : J y with y' | y' <;>
      simp [extendedMatrix, substitutedMatrix, Grassmannian.genericMatrix, h, hy,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_apply, apply_ite]
    by_cases e : x' = y' <;> simp [e]

/-- **Adding coordinate lines commutes with a change of scalars.** -/
theorem extend_substitution (h : ∃ E : Matrix ι ι k', (1 : Matrix ι ι k') * E = 1)
    (h' : ∃ E : Matrix (ι ⊕ Fin b) (ι ⊕ Fin b) k',
      (1 : Matrix (ι ⊕ Fin b) (ι ⊕ Fin b) k') * E = 1) :
    Grassmannian.extend k' ι d b ≫
        substitution (d + b) φ (1 : Matrix (ι ⊕ Fin b) (ι ⊕ Fin b) k') h' =
      substitution d φ (1 : Matrix ι ι k') h ≫ Grassmannian.extend k ι d b := by
  rw [Grassmannian.extend, Grassmannian.extend, substitution, substitution, ← Proj.map_comp,
    ← Proj.map_comp]
  congr 1
  exact GradedRingHom.ext fun s ↦ (extendHom_substitutionHom_apply φ d b s).symm

end Extend

section Ambient

variable {K K' : Type u} [CommRing K] [CommRing K'] (φ : K →+* K')

/-- One factor of a graft, followed by the map of a matrix. -/
theorem graftFactor_latticeFactorMap {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {b : ℕ} (hb : Fintype.card ι + b ≤ Fintype.card κ)
    (G : Matrix (ι ⊕ Fin b) κ K) (hG : ∃ D : Matrix κ (ι ⊕ Fin b) K, G * D = 1)
    (G' : Matrix (ι ⊕ Fin b) κ K') (hG' : ∃ D : Matrix κ (ι ⊕ Fin b) K', G' * D = 1)
    (C : Matrix κ κ K') (hC : ∃ D, C * D = 1) (h : G' * C = G.map φ) :
    (graftFactor hb G' hG').left ≫ (latticeFactorMap φ C hC).left =
      (latticeFactorMap φ (1 : Matrix ι ι K') ⟨1, one_mul 1⟩).left ≫
        (graftFactor hb G hG).left := by
  have hmap : ∃ E : Matrix κ (ι ⊕ Fin b) K', G.map φ * E = 1 := by
    obtain ⟨E, hE⟩ := hG
    exact ⟨E.map φ, by rw [← Matrix.map_mul, hE, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  refine latticeFactor_hom_ext fun d => ?_
  have h₁ : ∃ E : Matrix κ (ι ⊕ Fin b) K', G' * C.map (RingHom.id K') * E = 1 := by
    rwa [RingHom.coe_id, Matrix.map_id, h]
  rw [← Category.assoc, latticeFactorι_graftFactor, Category.assoc, Category.assoc,
    latticeFactorι_latticeFactorMap, ← Category.assoc (latticeFactorι K' ι d),
    latticeFactorι_latticeFactorMap, Category.assoc, latticeFactorι_graftFactor]
  simp only [← Category.assoc]
  congr 1
  rw [Category.assoc, Category.assoc,
    ← reassoc_of% extend_substitution φ d.1 b ⟨1, one_mul 1⟩ ⟨1, one_mul 1⟩]
  refine congrArg (Grassmannian.extend K' ι d.1 b ≫ ·) ?_
  rw [Grassmannian.substitution_comp φ C hC (RingHom.id K') G' hG' h₁,
    Grassmannian.substitution_comp (RingHom.id K) G hG φ
      (1 : Matrix (ι ⊕ Fin b) (ι ⊕ Fin b) K') ⟨1, one_mul 1⟩ (by simpa using hmap)]
  congr 1
  simp [h]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {A B : ℕ} {b : Fin ρ.count → ℕ}
  (hb : ∀ j, Fintype.card (ρ.Slots j A) + b j ≤ Fintype.card (ρ.Slots j B))

/-- **A graft followed by a map of matrices** is a change of scalars followed by the graft of the
products. -/
theorem graftAmbient_ambientMap (G : ∀ j, Matrix (ρ.Slots j A ⊕ Fin (b j)) (ρ.Slots j B) K)
    (hG : ∀ j, ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j A ⊕ Fin (b j)) K, G j * D = 1)
    (G' : ∀ j, Matrix (ρ.Slots j A ⊕ Fin (b j)) (ρ.Slots j B) K')
    (hG' : ∀ j, ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j A ⊕ Fin (b j)) K', G' j * D = 1)
    (C : ∀ j, Matrix (ρ.Slots j B) (ρ.Slots j B) K') (hC : ∀ j, ∃ D, C j * D = 1)
    (h : ∀ j, G' j * C j = (G j).map φ) :
    (graftAmbient ρ hb G' hG').left ≫ ρ.ambientMap B φ C hC =
      ρ.ambientMap A φ (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) ≫
        (graftAmbient ρ hb G hG).left := by
  refine ρ.ambient_hom_ext B ?_ fun j => ?_
  · rw [Category.assoc, MatrixRealisation.ambientMap_hom, ← Category.assoc, Over.w,
      Category.assoc, Over.w, MatrixRealisation.ambientMap_hom]
  · rw [Category.assoc, MatrixRealisation.ambientMap_factor, ← Category.assoc,
      graftAmbient_factor, Category.assoc, Category.assoc, graftAmbient_factor,
      ← Category.assoc (ρ.ambientMap A φ _ _), MatrixRealisation.ambientMap_factor,
      Category.assoc]
    exact congrArg (ρ.ambientFactor A K' j ≫ ·)
      (graftFactor_latticeFactorMap φ (hb j) (G j) (hG j) (G' j) (hG' j) (C j) (hC j) (h j))

end Ambient

end SatakeTheory

end
