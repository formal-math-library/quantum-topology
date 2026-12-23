import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorValues
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiDegree

/-!
# The values of Abel–Jacobi maps at a rational point

The value of an Abel–Jacobi map at a point is inverse to the ideal of the graph of the point, so
two Abel–Jacobi maps followed by evaluation at a rational point have values joined over the
identity.

See more: Milne, *Jacobian varieties*, Section 2.

## Main results

* `LanglandsSpectral.RK1.exists_vertical_evaluationAt_abelJacobi`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open DerivedGeometry ClassicalLanglands

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

/-- Two bundles inverse to the ideal of one graph have values joined over the identity. -/
theorem exists_vertical_of_mul_graphIdeal {R : CommAlgCat.{u} k}
    (ξ : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X) (b b' : (picardPrestack X).obj)
    (hb : (picardPrestack X).p.obj b = R) (hb' : (picardPrestack X).p.obj b' = R)
    (e : Scheme.Modules.tensorObj (bundleAt b) (Scheme.Modules.idealModule (lift
        (show (algSpec (CommRingCat.of k)).obj (op ((picardPrestack X).p.obj b)) ⟶ X from
          ((Scheme.schemePoints (CommRingCat.of k)).obj X).map (eqToHom hb.symm) ξ) (𝟙 _)).left) ≅
      SheafOfModules.unit _)
    (e' : Scheme.Modules.tensorObj (bundleAt b') (Scheme.Modules.idealModule (lift
        (show (algSpec (CommRingCat.of k)).obj (op ((picardPrestack X).p.obj b')) ⟶ X from
          ((Scheme.schemePoints (CommRingCat.of k)).obj X).map (eqToHom hb'.symm) ξ) (𝟙 _)).left) ≅
      SheafOfModules.unit _) :
    ∃ (h : (classifyingGm (CommRingCat.of k)).p.obj ((evaluationAt x).obj b) =
        (classifyingGm (CommRingCat.of k)).p.obj ((evaluationAt x).obj b'))
      (θ : (evaluationAt x).obj b ⟶ (evaluationAt x).obj b'),
      (classifyingGm (CommRingCat.of k)).p.map θ = eqToHom h := by
  obtain ⟨T, M⟩ := b
  obtain ⟨T', M'⟩ := b'
  change T = R at hb
  change T' = R at hb'
  subst hb hb'
  let z : (algSpec (CommRingCat.of k)).obj (op T') ⟶ X :=
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).map (𝟙 T') ξ
  let c : ((X ⊗ (algSpec (CommRingCat.of k)).obj (op T')).left).LineClass :=
    Scheme.LineClass.mk M.of.obj M.of.property
  let c' : ((X ⊗ (algSpec (CommRingCat.of k)).obj (op T')).left).LineClass :=
    Scheme.LineClass.mk M'.of.obj M'.of.property
  have h : c * Autoduality.graphIdealClass z = 1 := Scheme.LineClass.mk_eq_mk_iff.2 ⟨e⟩
  have h' : c' * Autoduality.graphIdealClass z = 1 := Scheme.LineClass.mk_eq_mk_iff.2 ⟨e'⟩
  obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1
    (left_inv_eq_right_inv h ((mul_comm _ _).trans h'))
  obtain ⟨θ, hθ⟩ := exists_vertical_of_modules
    ((evaluationAt x).obj (⟨T', M⟩ : Pseudofunctor.Grothendieck (picardPoints X))).fiber
    ((evaluationAt x).obj (⟨T', M'⟩ : Pseudofunctor.Grothendieck (picardPoints X))).fiber
    ((Scheme.Modules.pullback
      (sectionAlong x ((algSpec (CommRingCat.of k)).obj (op T'))).left).mapIso i) rfl rfl
  exact ⟨rfl, θ, hθ⟩

/-- **Abel–Jacobi maps have values at `x` joined over the identity.** -/
theorem exists_vertical_evaluationAt_abelJacobi
    {f a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hf : HasPointValues f) (ha : HasPointValues a) (z : (schemePrestack X).obj) :
    ∃ θ : (f.comp (evaluationAt x)).obj z ⟶ (a.comp (evaluationAt x)).obj z,
      (classifyingGm (CommRingCat.of k)).p.map θ = eqToHom
          (((f.comp (evaluationAt x)).w_obj z).trans
        ((a.comp (evaluationAt x)).w_obj z).symm) := by
  obtain ⟨e⟩ := hf z
  obtain ⟨e'⟩ := ha z
  obtain ⟨_, θ, hθ⟩ := exists_vertical_of_mul_graphIdeal x z.2 (f.obj z) (a.obj z)
    (f.w_obj z) (a.w_obj z) e e'
  exact ⟨θ, hθ⟩

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
