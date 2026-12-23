/-
The meridian of a fibred solid torus in the first homology of its boundary.
-/
import Canon.Lemmas.Checks.Seifert.BoundaryPair
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Surface.TorusCircleMaps
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Manifold3.FibredTube

/-!
# The meridian in the homology of the boundary torus

Let a section outside a fibred solid torus of multiplicity `α` meet its boundary torus in the
simple closed curve `q`, let `h` be a fibre there and `m` the boundary of a meridian disc. With
`q · h = 1` the meridian is homologous to `α q + β h` for the integer `β` of
`Manifold3.SeifertFibration.FibredTube.HasBoundaryPair`.

## Main results

* `TorusCircle.homologyOne_map_eq_iff`: curves on the torus are homologous if their winding
  numbers agree.
* `Manifold3.SeifertFibration.FibredTube.hasBoundaryPair_iff_homologous`
-/

noncomputable section

open CategoryTheory Checks.BoundaryPair Function Set TorusCircle

namespace TorusCircle

/-- A self-map of the circle multiplies the first homology by its degree. -/
theorem homologyOne_map_apply (f : C(Circle, Circle)) (x : homologyOne.obj (TopCat.of Circle)) :
    (homologyOne.map (TopCat.ofHom f)).hom x = Circle.degree f • x := by
  have h : homologyOne.map (TopCat.ofHom f) =
      homologyOne.map (TopCat.ofHom (Circle.zpowMap (Circle.degree f))) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (C := ModuleCat.{0} ℤ) (f := TopCat.ofHom f) (g := TopCat.ofHom (Circle.zpowMap _))
      (Circle.homotopic_of_degree_eq (Circle.degree_zpow _).symm).some _ 1
  rw [h]
  exact Hurewicz.circle_zpow_map (LinearEquiv.refl ℤ ℤ) _ x

/-- A class in the first homology of the torus with trivial projections is zero. -/
theorem eq_zero_of_map_eq_zero {y : homologyOne.obj (TopCat.of (Circle × Circle))}
    (h1 : (homologyOne.map (TopCat.ofHom ContinuousMap.fst)).hom y = 0)
    (h2 : (homologyOne.map (TopCat.ofHom ContinuousMap.snd)).hom y = 0) : y = 0 := by
  let φ : ModuleCat.of ℤ ℤ ≃ₗ[ℤ] ℤ := LinearEquiv.refl ℤ ℤ
  have key : ∀ q : FundamentalGroup Circle 1,
      Hurewicz.loopClass φ 1 (Additive.ofMul q) = 0 → q = 1 := fun q hq => by
    have h := (Hurewicz.circleHomologyOneEquiv_loopClass φ 1 q).symm.trans
      (congrArg (Hurewicz.circleHomologyOneEquiv φ) hq)
    rw [map_zero, Int.cast_id, toAdd_eq_zero] at h
    exact (MulEquiv.map_eq_one_iff _).1 h
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective φ ((1 : Circle), (1 : Circle)) y
  have hp : p.toMul = 1 := (FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle)).injective
    (Prod.ext (key _ ((Hurewicz.loopClass_map φ ContinuousMap.fst _ p).symm.trans h1))
      (key _ ((Hurewicz.loopClass_map φ ContinuousMap.snd _ p).symm.trans h2)))
  rw [show p = 0 from hp, map_zero]

/-- A closed curve on the torus is homologous to a combination of two others if and only if its
winding numbers are that combination of theirs. -/
theorem homologyOne_map_eq_iff {m q h : C(Circle, Circle × Circle)} {a b : ℤ} :
    homologyOne.map (TopCat.ofHom m) =
        a • homologyOne.map (TopCat.ofHom q) + b • homologyOne.map (TopCat.ofHom h) ↔
      Torus.loopClass m = a • Torus.loopClass q + b • Torus.loopClass h := by
  have key : ∀ (pr : C(Circle × Circle, Circle)) (x : homologyOne.obj (TopCat.of Circle)),
      (homologyOne.map (TopCat.ofHom pr)).hom ((homologyOne.map (TopCat.ofHom m)).hom x -
          (a • (homologyOne.map (TopCat.ofHom q)).hom x +
            b • (homologyOne.map (TopCat.ofHom h)).hom x)) =
        (Circle.degree (pr.comp m) - (a * Circle.degree (pr.comp q) +
          b * Circle.degree (pr.comp h))) • x := fun pr x => by
    have h1 : ∀ c : C(Circle, Circle × Circle), (homologyOne.map (TopCat.ofHom pr)).hom
        ((homologyOne.map (TopCat.ofHom c)).hom x) = Circle.degree (pr.comp c) • x := fun c =>
      (congrArg (fun f => f.hom x) (homologyOne.map_comp (TopCat.ofHom c)
        (TopCat.ofHom pr))).symm.trans (homologyOne_map_apply (pr.comp c) x)
    rw [map_sub, map_add, map_zsmul, map_zsmul, h1, h1, h1, sub_zsmul, add_zsmul,
      mul_zsmul, mul_zsmul, sub_eq_add_neg]
  constructor
  · intro e
    let g := Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
    have h2 : ∀ pr : C(Circle × Circle, Circle), Circle.degree (pr.comp m) =
        a * Circle.degree (pr.comp q) + b * Circle.degree (pr.comp h) := fun pr => by
      have h3 : (homologyOne.map (TopCat.ofHom m)).hom (g.symm 1) =
          a • (homologyOne.map (TopCat.ofHom q)).hom (g.symm 1) +
            b • (homologyOne.map (TopCat.ofHom h)).hom (g.symm 1) :=
        congrArg (fun f => f.hom (g.symm 1)) e
      have h4 := congrArg g (key pr (g.symm 1))
      rw [h3, sub_self, map_zero, map_zero, map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul,
        mul_one] at h4
      exact sub_eq_zero.1 h4.symm
    ext i
    fin_cases i
    exacts [h2 ContinuousMap.fst, h2 ContinuousMap.snd]
  · intro e
    refine ModuleCat.hom_ext (LinearMap.ext fun x => sub_eq_zero.1 (eq_zero_of_map_eq_zero ?_ ?_))
    · exact (key ContinuousMap.fst x).trans
        ((congrArg (· • x) (sub_eq_zero.2 (congrFun e 0))).trans (zero_smul ℤ x))
    · exact (key ContinuousMap.snd x).trans
        ((congrArg (· • x) (sub_eq_zero.2 (congrFun e 1))).trans (zero_smul ℤ x))

end TorusCircle

namespace Manifold3.SeifertFibration.FibredTube

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} (V : S.FibredTube)

/-- **The boundary pair in homology.**  Let `m` be the boundary of a meridian disc of the tube `V`,
let `q` be the curve in which the set `σ` meets its boundary torus, and `h` a fibre there, with
`q · h = 1`, the determinant of their winding numbers. Then `β` is the integer for which `m` is
homologous to `α q + β h` in the boundary torus, with which `V.boundaryPoint` identifies the
product of two circles. -/
theorem hasBoundaryPair_iff_homologous {σ : Set M} {β : ℤ} :
    V.HasBoundaryPair σ β ↔ ∃ m q h : C(Circle, Circle × Circle),
      Injective m ∧ (∃ w, range m = univ ×ˢ {w}) ∧
      Injective q ∧ range (V.boundaryPoint ∘ q) = σ ∩ range V.boundaryPoint ∧
      Injective h ∧ range (V.boundaryPoint ∘ h) ∈ S.fibres.classes ∧
      (Matrix.of ![Torus.loopClass q, Torus.loopClass h]).det = 1 ∧
      homologyOne.map (TopCat.ofHom m) = (V.α : ℤ) • homologyOne.map (TopCat.ofHom q) +
        β • homologyOne.map (TopCat.ofHom h) := by
  simp only [homologyOne_map_eq_iff]
  constructor
  · rintro ⟨c, a, d, hc, hσ, hh, h1, h2, h3⟩
    have hq := Torus.homotopic_powerLoop_iff.1 hh
    refine ⟨Torus.powerLoop 1 0, c, Torus.powerLoop V.p V.α, powerLoop_injective isCoprime_one_left,
      ⟨1, ?_⟩, hc, hσ, powerLoop_injective V.isCoprime, ⟨V.boundaryPoint 1, ?_⟩, ?_, ?_⟩
    · ext x
      simp [Torus.powerLoop_apply, Prod.ext_iff, eq_comm]
    · refine Set.ext fun y => Iff.trans ?_
        (fibres_torusPoint_iff V.comap_fibres V.mem_range_of_rel).symm
      simp [torusPoint, boundaryPoint]
    · rw [hq, Torus.loopClass_powerLoop]
      exact (Matrix.det_fin_two_of a d V.p V.α).trans h1
    · rw [hq, Torus.loopClass_powerLoop, Torus.loopClass_powerLoop]
      ext i
      fin_cases i
      exacts [h2.symm, h3.symm]
  · rintro ⟨m, q, h, hm, ⟨w, hw⟩, hq, hσ, hh, hx, h1, h2⟩
    obtain ⟨e', hcl'⟩ : ∃ e' : ℤ, Torus.loopClass m = ![e', 0] := by
      let f : C(Circle, Circle × Circle) := ⟨fun t => (t, w), by fun_prop⟩
      have hf : Torus.loopClass f = ![1, 0] :=
        congrArg₂ (fun a b => ![a, b]) Circle.degree_id (Circle.degree_const w)
      have hr : range f = range m := by
        rw [hw]
        ext x
        simp [f, Prod.ext_iff, eq_comm]
      rcases Torus.loopClass_eq_or_eq_neg_of_range_eq (fun s t h => congrArg Prod.fst h) hm hr with
        em | em
      · exact ⟨1, em.trans hf⟩
      · exact ⟨-1, by simp [em, hf]⟩
    obtain ⟨e, he, hcl⟩ := loopClass_fibre V.comap_fibres V.mem_range_of_rel
      V.isClosedEmbedding.injective V.isCoprime hh hx
    have h3 : 0 = V.α * Torus.loopClass q 1 + β * (e * V.α) := by
      simpa [hcl', hcl] using congrFun h2 1
    have h4 : Torus.loopClass q 0 * (e * V.α) - Torus.loopClass q 1 * (e * V.p) = 1 := by
      simpa [hcl, Matrix.det_fin_two] using h1
    have he2 : e * e = 1 := by rcases he with rfl | rfl <;> rfl
    have hd : e * Torus.loopClass q 1 = -β := by
      refine mul_left_cancel₀ (Int.natCast_ne_zero.2 V.α_pos.ne') ?_
      linear_combination -e * h3 - β * V.α * he2
    have hb : Bijective fun z : Circle => z ^ e := by
      rcases he with rfl | rfl
      · simpa only [zpow_one] using! bijective_id
      · simpa using inv_involutive.bijective
    refine ⟨q.comp ⟨fun z => z ^ e, by fun_prop⟩, e * Torus.loopClass q 0, e * Torus.loopClass q 1,
      hq.comp hb.1, (hb.2.range_comp (V.boundaryPoint ∘ q)).trans hσ,
      Torus.homotopic_powerLoop_iff.2 ?_, ?_, ?_, ?_⟩
    · ext i
      rw [Torus.loopClass_comp_zpow]
      fin_cases i <;> simp [mul_comm]
    · linear_combination h4
    · linear_combination h4 + V.p * hd
    · linear_combination V.α * hd

end Manifold3.SeifertFibration.FibredTube

end
