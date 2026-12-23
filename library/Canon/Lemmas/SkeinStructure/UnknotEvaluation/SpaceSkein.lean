/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.IteratedCable
import Canon.Lemmas.SkeinStructure.Interface.IteratedCable
import Canon.Lemmas.SkeinStructure.Spanning.Levels
import Canon.Lemmas.SkeinStructure.Spanning.Resolution
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.PlaneKnot

/-!
# The skein of space and the evaluation at the unknot

With an invertible framing parameter every element of the framed HOMFLYPT skein of the thickened
plane, and so of space, is a multiple of the class of the empty link.  So there is at most one
evaluation at the 0-framed unknot, and it is multiplicative: it factors through the skein algebra
of the thickened plane, which consists of scalars.

## Main results

* `SkeinStructure.UnknotEvaluation.exists_eq_smul_one`: the skein of the thickened plane.
* `SkeinStructure.UnknotEvaluation.exists_eq_smul_mk_empty`: the skein of space.
* `SkeinStructure.UnknotEvaluation.eq_of_isUnknotEvaluation`: at most one evaluation.
* `SkeinStructure.UnknotEvaluation.map_one_of_isUnknotEvaluation`,
  `SkeinStructure.UnknotEvaluation.map_mul_of_isUnknotEvaluation`: it is a character.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.UnknotEvaluation

open Homfly Skein
open Skein.ComplexPlane (toSpace ofSpace spaceDiffeomorph coords3_toSpace)

variable {R : Type*} [CommRing R] {a z δ : R} {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}

/-- **The skein of the thickened plane consists of scalars** when the framing parameter is a
unit. -/
theorem exists_eq_smul_one
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace)
    (ha : IsUnit a) (x : FramedSkein (thickenedOrientation o) a z δ) : ∃ c : R, x = c • 1 := by
  have h : Subalgebra.toSubmodule (⊥ : Subalgebra R (FramedSkein (thickenedOrientation o) a z δ)) =
      ⊤ := by
    refine Spanning.induction_diagrams _ Complex.finrank_real_complex ha fun n γ h _ => ?_
    refine Spanning.exists_mk_mem_of_components _ h fun i => ?_
    exact exists_heights_mk_mem ho ha (Subalgebra.toSubmodule ⊥)
      (one_mem (⊥ : Subalgebra R (FramedSkein (thickenedOrientation o) a z δ)))
      (h.comp (e := fun _ : Fin 1 => i) (injective_of_subsingleton _))
  have hx : x ∈ (⊥ : Subalgebra R (FramedSkein (thickenedOrientation o) a z δ)) := by
    rw [← Subalgebra.mem_toSubmodule, h]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
  exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩

/-- The identification with space takes the unit to the class of the empty link. -/
theorem map_toSpace_one
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace) :
    FramedSkein.map a z δ ComplexPlane.contMDiff_toSpace ComplexPlane.injective_toSpace ho
        (1 : FramedSkein (thickenedOrientation o) a z δ) =
      FramedSkein.mk (Manifold.Orientation.euclidean 3) a z δ Fin.elim0
        (IsBandFamily.of_fin_zero _) :=
  (FramedSkein.map_mk a z δ ComplexPlane.contMDiff_toSpace ComplexPlane.injective_toSpace ho
    Fin.elim0 (IsBandFamily.of_fin_zero _)).trans
    (FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))

/-- **The skein of space is spanned by the empty link** when the framing parameter is a unit. -/
theorem exists_eq_smul_mk_empty (ha : IsUnit a)
    (x : FramedSkein (Manifold.Orientation.euclidean 3) a z δ) :
    ∃ c : R, x = c • FramedSkein.mk _ a z δ Fin.elim0 (IsBandFamily.of_fin_zero _) := by
  obtain ⟨o, ho⟩ := ComplexPlane.exists_orientation_preserves
  set S : Submodule R (FramedSkein (Manifold.Orientation.euclidean 3) a z δ) :=
    Submodule.span R {FramedSkein.mk _ a z δ Fin.elim0 (IsBandFamily.of_fin_zero _)} with hS
  have hb : ∀ n b (hb : IsBandFamily (𝓡 3) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))),
      FramedSkein.mk _ a z δ b hb ∈ S := by
    intro n b hb
    have hΦ : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3)
        spaceDiffeomorph := ho
    have hb' : IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) fun i p => ofSpace (b i p) :=
      hb.comp_of_preserves ComplexPlane.contMDiff_ofSpace spaceDiffeomorph.symm.injective
        hΦ.diffeomorph_symm
    obtain ⟨c, hc⟩ := exists_eq_smul_one ho ha (FramedSkein.mk _ a z δ _ hb')
    have hmap := congrArg (FramedSkein.map a z δ ComplexPlane.contMDiff_toSpace
      ComplexPlane.injective_toSpace ho) hc
    rw [FramedSkein.map_mk, map_smul, map_toSpace_one] at hmap
    have hmk := hmap.symm.trans (FramedSkein.mk_congr _ a z δ (hb' := hb)
      (OrientedLinkClass.mk_eq_of_reindex _ hb (Equiv.refl _)
        fun i => funext fun p => spaceDiffeomorph.apply_symm_apply (b i p)))
    rw [← hmk]
    exact S.smul_mem c (Submodule.mem_span_singleton_self _)
  have h0 : S.mkQ = 0 := FramedSkein.hom_ext fun n b hb' => by
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hb n b hb'
  have hx : x ∈ S := by
    rw [← S.ker_mkQ, h0, LinearMap.ker_zero]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨c, hc.symm⟩

open FramedAnnulus

variable {K : Type*} [Field K] {v s : Kˣ} {ev ev' : AnnulusAlgebra v s →ₗ[K] K}

/-- **There is at most one evaluation at the 0-framed unknot.** -/
theorem eq_of_isUnknotEvaluation (h : IsUnknotEvaluation v s ev)
    (h' : IsUnknotEvaluation v s ev') : ev = ev' := by
  obtain ⟨e, he, rfl⟩ := exists_of_isUnknotEvaluation h
  obtain ⟨e', he', rfl⟩ := exists_of_isUnknotEvaluation h'
  suffices e = e' by rw [this]
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, rfl⟩ := exists_eq_smul_mk_empty (v⁻¹).isUnit x
  rw [map_smul, map_smul, he, he']

/-- The point of the plane under the tube. -/
theorem ofSpace_unknotTube (p : (Circle × ℝ) × ℝ) :
    ofSpace (unknotTube p) = ((Real.exp (-p.1.2) : ℂ) * p.1.1, p.2) := by
  refine ComplexPlane.injective_toSpace ((spaceDiffeomorph.apply_symm_apply _).trans ?_)
  have e := coords3_toSpace ((Real.exp (-p.1.2) : ℂ) * p.1.1, p.2)
  simp only [Knot.coords3_apply, Prod.mk.injEq, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at e
  ext k
  fin_cases k <;> simp [unknotTube, -Complex.ofReal_exp, e.1, e.2.1, e.2.2]

/-- The evaluation at the 0-framed unknot factors through the skein algebra of the thickened
plane, compatibly with the products. -/
theorem map_one_and_map_mul_of_isUnknotEvaluation (h : IsUnknotEvaluation v s ev) :
    ev 1 = 1 ∧ ∀ x y, ev (x * y) = ev x * ev y := by
  obtain ⟨e, he, rfl⟩ := exists_of_isUnknotEvaluation h
  obtain ⟨o, ho⟩ := ComplexPlane.exists_orientation_preserves
  have hΦ : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3)
      spaceDiffeomorph := ho
  set j : (Circle × ℝ) × ℝ → ℂ × ℝ := ofSpace ∘ unknotTube with hjdef
  have hj : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ j :=
    ComplexPlane.contMDiff_ofSpace.comp contMDiff_unknotTube
  have hji : Injective j := spaceDiffeomorph.symm.injective.comp injective_unknotTube
  have hjo : (thickenedOrientation annulusOrientation).Preserves (thickenedOrientation o) j :=
    fun p => Manifold.Orientation.PreservesAt.comp (g := ofSpace) (f := unknotTube)
      (hΦ.diffeomorph_symm _) (preserves_unknotTube p)
      (ComplexPlane.contMDiff_ofSpace.mdifferentiableAt (by simp))
      (contMDiff_unknotTube.mdifferentiableAt (by simp))
  set a' : K := ↑v⁻¹
  set z' : K := (s : K) - ↑s⁻¹
  set δ' : K := ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)
  set T := FramedSkein.map a' z' δ' hj hji hjo
  set U := FramedSkein.map a' z' δ' ComplexPlane.contMDiff_toSpace
    ComplexPlane.injective_toSpace ho
  have hUT : ∀ x, U (T x) = FramedSkein.map a' z' δ' contMDiff_unknotTube injective_unknotTube
      preserves_unknotTube x :=
    LinearMap.congr_fun (f := U.comp T) <| FramedSkein.hom_ext fun n b hb => by
      rw [LinearMap.comp_apply, FramedSkein.map_mk, FramedSkein.map_mk, FramedSkein.map_mk]
      exact FramedSkein.mk_congr _ _ _ _ (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _)
        fun i => funext fun p => spaceDiffeomorph.apply_symm_apply _)
  have hone : T 1 = 1 := (FramedSkein.map_mk a' z' δ' hj hji hjo Fin.elim0
    (IsBandFamily.of_fin_zero _)).trans (FramedSkein.mk_congr _ _ _ _
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))
  have hjeq : ∀ (q : Circle × ℝ) (t t' : ℝ), (j (q, t)).1 = (j (q, t')).1 ∧ (j (q, t)).2 = t :=
    fun q t t' => by simp [hjdef, ofSpace_unknotTube]
  have hmul : ∀ x y, T (x * y) = T x * T y := by
    have key : (FramedSkeinAlgebra.mul annulusOrientation a' z' δ').compr₂ T =
        (FramedSkeinAlgebra.mul o a' z' δ').compl₁₂ T T := by
      refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun m c hc => ?_
      rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, FramedSkeinAlgebra.mul_mk,
        FramedSkein.map_mk, FramedSkein.map_mk, FramedSkein.map_mk, FramedSkeinAlgebra.mul_mk]
      refine FramedSkein.mk_congr _ _ _ _ (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _)
        fun i => funext fun p => ?_)
      induction i using Fin.addCases with
      | left i =>
        simp only [Equiv.refl_apply, Fin.append_left]
        exact Prod.ext (hjeq _ _ _).1 (by simp [hjdef, ofSpace_unknotTube])
      | right i =>
        simp only [Equiv.refl_apply, Fin.append_right]
        exact Prod.ext (hjeq _ _ _).1 (by simp [hjdef, ofSpace_unknotTube])
    exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun key x) y
  have hev : ∀ x, (e.comp (FramedSkein.map a' z' δ' contMDiff_unknotTube injective_unknotTube
      preserves_unknotTube)) x = e (U (T x)) := fun x => by rw [hUT]; rfl
  have hsc : ∀ c : K, e (U (c • 1)) = c := fun c => by
    rw [map_smul, map_smul, map_toSpace_one, he, smul_eq_mul, mul_one]
  refine ⟨?_, fun x y => ?_⟩
  · rw [hev, hone]
    simpa using hsc 1
  · obtain ⟨c, hc⟩ := exists_eq_smul_one ho (v⁻¹).isUnit (T x)
    obtain ⟨d, hd⟩ := exists_eq_smul_one ho (v⁻¹).isUnit (T y)
    rw [hev, hev, hev, hmul, hc, hd, smul_mul_smul_comm, mul_one, hsc, hsc, hsc]

/-- The evaluation takes the empty link to `1`. -/
theorem map_one_of_isUnknotEvaluation (h : IsUnknotEvaluation v s ev) : ev 1 = 1 :=
  (map_one_and_map_mul_of_isUnknotEvaluation h).1

/-- The evaluation at the 0-framed unknot is multiplicative. -/
theorem map_mul_of_isUnknotEvaluation (h : IsUnknotEvaluation v s ev) (x y : AnnulusAlgebra v s) :
    ev (x * y) = ev x * ev y :=
  (map_one_and_map_mul_of_isUnknotEvaluation h).2 x y

end SkeinStructure.UnknotEvaluation
