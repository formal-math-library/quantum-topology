/-
The multicurve basis of the skein algebra of a surface.
-/
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.CurveClassIsotopy
import Canon.Lemmas.Skein.Fibred.SectionedBasis
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Surface.SmoothMulticurve
import Canon.Skein.CurveClass

/-!
# The multicurve basis of the skein algebra of a surface

The thickened surface `F × ℝ` of an oriented surface `F` is fibred over `F` by the first
projection, with the section at the height `0`.  The basis theorem for fibred maps with a section
gives the basis of the skein algebra of `F` formed by the smooth multicurves, one for each
isotopy class, each with its vertical framing.

## Main results

* `Skein.isSectioned_fst`: the first projection of a thickened surface and its section at the
  height `0` form a smooth map with a smooth section.
* `Skein.exists_framedLink_isFramingOf_prod_Icc`: the vertical band over a finite disjoint union
  of smooth simple closed curves is a framing of its copy at the height `0`.
* `Skein.exists_basis_curveClass_smoothMulticurveClass`: the classes of the smooth multicurves,
  one for each isotopy class, form a basis of the skein algebra.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface Skein.Fibred

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The first projection of a thickened surface `F × ℝ` and its section at the height `0` form a
smooth map with a smooth section, both preserving interior points. -/
theorem isSectioned_fst :
    IsSectioned (J.prod 𝓘(ℝ, ℝ)) J (Prod.fst : F × ℝ → F) fun y => (y, (0 : ℝ)) where
  proj_section _ := rfl
  contMDiff_proj := contMDiff_fst
  contMDiff_section := contMDiff_id.prodMk contMDiff_const
  isInteriorPoint_proj hx := isInteriorPoint_prod_real_iff.1 hx
  isInteriorPoint_section hy := isInteriorPoint_prod_real_iff.2 hy

end General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The vertical band over a finite disjoint union of smooth simple closed curves is a framing of
its copy at the height `0`. -/
theorem exists_framedLink_isFramingOf_prod_Icc {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, IsSmoothSimpleClosedCurve (c i)) (hd : Pairwise (Function.onFun Disjoint c)) :
    ∃ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = (⋃ i, c i) ×ˢ Icc (-1 : ℝ) 1 ∧
        L.IsFramingOf ((fun y : F => (y, (0 : ℝ))) '' ⋃ i, c i) := by
  choose γ hγ hγp hγd hγinj hγint hγr using hc
  have hb : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      fun i => verticalBand (γ i) (fun _ => (0 : ℝ)) 1 := by
    refine isBandFamily_verticalBand_const (m := fun _ => (0 : ℝ)) (r := fun _ => (1 : ℝ))
      (fun _ => one_pos) hγ hγp (fun i t h0 => ?_) hγinj (fun i j hij hmeet => ?_) hγint
    · have h1 : (1 : ℝ) = 0 := hγd i t (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) (by rw [h0]; rfl)
      exact one_ne_zero h1
    · obtain ⟨t, t', e⟩ := hmeet
      have h1 : γ i t ∈ c i := hγr i ▸ mem_range_self t
      have h2 : γ i t ∈ c j := hγr j ▸ ⟨t', e.symm⟩
      exact (Set.disjoint_left.1 (hd hij) h1 h2).elim
  have hset : bandSet (fun i => verticalBand (γ i) (fun _ => (0 : ℝ)) 1) =
      (⋃ i, c i) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [bandSet_verticalBand_const_const γ 0 one_pos]
    simp only [hγr, zero_sub, zero_add]
  refine ⟨⟨bandSet fun i => verticalBand (γ i) (fun _ => (0 : ℝ)) 1, n, _, hb, rfl⟩, hset,
    inferInstance, inferInstance, n, _, hb, rfl, ?_⟩
  ext ⟨x, y⟩
  simp only [mem_image, mem_iUnion, mem_ofPred_eq, verticalBand_apply, Prod.mk.injEq, mul_zero,
    add_zero, ← hγr, mem_range]
  constructor
  · rintro ⟨_, ⟨i, s, rfl⟩, rfl, rfl⟩
    exact ⟨i, s, rfl, rfl⟩
  · rintro ⟨i, s, rfl, rfl⟩
    exact ⟨_, ⟨i, s, rfl⟩, rfl, rfl⟩

/-- **The multicurve basis of the skein algebra of a surface.**  Let `F` be an oriented surface.
The classes of the smooth multicurves of `F`, with their vertical framings, one for each isotopy
class, the empty multicurve included, form a basis of the skein algebra of `F` over every
commutative ring `R` and for every unit `A`: there is a basis indexed by the isotopy classes
whose vector at a class is the class of every multicurve of that class. -/
theorem exists_basis_curveClass_smoothMulticurveClass (o : Manifold.Orientation (𝓡∂ 2) F)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ b : Module.Basis (SmoothMulticurveClass F) R (SkeinModule (thickenedOrientation o) R A),
      ∀ c, ∀ C ∈ c, b c = curveClass o R A C := by
  classical
  have hE3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  have hE2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  -- a multicurve in each class and the vertical framed link over it
  have h : ∀ c : SmoothMulticurveClass F, ∃ (C : Set F)
      (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)), C ∈ c ∧
      (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 ∧
      L.IsFramingOf ((fun y : F => (y, (0 : ℝ))) '' C) := fun c => by
    obtain ⟨C, hC⟩ := c.exists_mem
    obtain ⟨n, k, hk, hd, rfl⟩ := SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
    obtain ⟨L, hL, hfr⟩ := exists_framedLink_isFramingOf_prod_Icc (fun i => (hk i).1) hd
    exact ⟨_, L, hC, hL, hfr⟩
  choose C L hC hLset hLfr using h
  obtain ⟨b, hb⟩ := exists_basis_mk_of_isSectioned hE3 isSectioned_fst (thickenedOrientation o)
    (isFibred_fst hE2 o) R A (L := L) fun c => ⟨C c, hC c, hLfr c⟩
  refine ⟨b, fun c C' hC' => ?_⟩
  have hcl : curveClass o R A (C c) = SkeinModule.mk (thickenedOrientation o) R A (L c) :=
    curveClass_eq_mk_of_coe_eq o R A (hLset c)
  rw [hb c, ← hcl]
  have hiso : SmoothIsotopic (C c) C' := SmoothMulticurveClass.smoothIsotopic_of_mem (hC c) hC'
  obtain ⟨n, k, hk, hd, hCk⟩ := SmoothMulticurveClass.isSmoothMulticurve_of_mem (hC c)
  rw [hCk] at hiso ⊢
  exact curveClass_eq_of_smoothIsotopic o R A (fun i => (hk i).1) hd hiso

end Skein
