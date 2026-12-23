import Canon.Lemmas.AffineGroup.TorsorLifting.Thickening
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.CurveCharts
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.NeighbourhoodChart
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveComplement
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopValues
import Canon.Lemmas.MainEquivalence.Uniformisation.PointCover

/-!
# Torsors off a point of a curve do not deform

The part of a smooth projective curve off a rational point is affine, and torsors of reductive
groups on affine schemes do not deform. So covectors of bundles on the curve are determined by their
values on the loops at the point.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_retraction_of_isSplitThickening`: torsors on affine
  schemes do not deform.
* `ClassicalLanglands.exists_offChart`: the part off a rational point is affine.
* `ClassicalLanglands.isRigid_pointCover`: torsors off the point do not deform.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open HopfAlgebra DerivedGeometry RightComodule
open scoped TensorProduct

/-- Tensor products keep split thickenings. -/
theorem DerivedGeometry.IsSplitThickening.map_id {k R K : Type u} [CommRing k] [CommRing R]
    [Algebra k R] [CommRing K] [Algebra k K] {p : R →ₐ[k] K} {i : K →ₐ[k] R}
    (h : IsSplitThickening p i) (S : Type u) [CommRing S] [Algebra k S] :
    IsSplitThickening (Algebra.TensorProduct.map p (AlgHom.id k S))
      (Algebra.TensorProduct.map i (AlgHom.id k S)) where
  section_apply z := by
    induction z with
    | zero => simp
    | tmul a s => simp [h.section_apply]
    | add y z hy hz => simp_all
  mul_eq_zero y z hy hz := by
    let q : R →ₗ[k] R := LinearMap.id - (i.comp p).toLinearMap
    have hq (a b : R) : q a * q b = 0 := h.mul_eq_zero _ _ (by simp [q, h.section_apply])
      (by simp [q, h.section_apply])
    have e (z : R ⊗[k] S) : q.rTensor S z = z - Algebra.TensorProduct.map i (AlgHom.id k S)
        (Algebra.TensorProduct.map p (AlgHom.id k S) z) := by
      induction z with
      | zero => simp
      | tmul a s => simp [q]
      | add y z hy hz => rw [map_add, hy, hz, map_add, map_add, add_sub_add_comm]
    have ey : q.rTensor S y = y := (e y).trans (by rw [hy, map_zero, sub_zero])
    have ez : q.rTensor S z = z := (e z).trans (by rw [hz, map_zero, sub_zero])
    rw [← ey, ← ez]
    clear hy hz e ey ez
    induction y with
    | zero => simp
    | add y y' hy hy' => rw [map_add, add_mul, hy, hy', add_zero]
    | tmul a s =>
      induction z with
      | zero => simp
      | add y y' hy hy' => rw [map_add, mul_add, hy, hy', add_zero]
      | tmul b s' => simp [hq]

namespace AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {μ : H →ₗ[k] k}
  {S : Type u} [CommRing S] [Algebra k S] {S' : Type u} [CommRing S'] [Algebra k S']
  {Y Y' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {P₁ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}

/-- **Torsors on affine schemes do not deform**: on a split square-zero thickening a torsor is the
inverse image of its restriction. -/
theorem exists_retraction_of_isSplitThickening (hμ : IsNormalizedIntegral μ)
    (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y) (j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ Y')
    [IsIso j] [IsIso j'] {p : S →ₐ[k] S'} {i : S' →ₐ[k] S} (h : IsSplitThickening p i)
    {f : Y' ⟶ Y} {g : Y ⟶ Y'} (hf : algHomEquivSpec p ≫ j = j' ≫ f)
    (hg : algHomEquivSpec i ≫ j' = j ≫ g) (m : MapOver f P₁ P) :
    ∃ r : MapOver g P P₁, m.hom ≫ r.hom = 𝟙 _ := by
  obtain ⟨a⟩ := exists_affineRestriction P j
  obtain ⟨b⟩ := exists_affineRestriction P₁ j'
  obtain ⟨φ, hφ⟩ := a.exists_hom b m hf
  obtain ⟨ψ, hψ⟩ := φ.exists_lift hμ (fun s => ⟨i s, h.section_apply s⟩) (by
    rw [pow_two]
    exact le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => h.mul_eq_zero a b ha hb)) (χ := i)
    (χ₀ := AlgHom.id k S') (fun s => (h.section_apply s).symm) (.id _)
  obtain ⟨r, hr⟩ := b.exists_mapOver a ψ hg
  refine ⟨r, ?_⟩
  have := b.isIso_point
  rw [← cancel_epi b.point, ← reassoc_of% hφ, ← hr, ← Category.assoc, ← algHomEquivSpec_comp,
    show φ.toAlgHom.comp ψ.toAlgHom = AlgHom.id k _ from AlgHom.ext hψ, algHomEquivSpec_id,
    Category.id_comp, Category.comp_id]

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands

/-- Open parts with the same points are isomorphic. -/
theorem exists_iso_of_range_left_eq {B : Scheme.{u}} {Y Z W : Over B} (a : Y ⟶ W) (b : Z ⟶ W)
    [IsOpenImmersion a.left] [IsOpenImmersion b.left] (h : Set.range a.left = Set.range b.left) :
    ∃ e : Y ≅ Z, e.hom ≫ b = a :=
  ⟨Over.isoMk (IsOpenImmersion.isoOfRangeEq a.left b.left h)
    ((congrArg (_ ≫ ·) (Over.w b).symm).trans
      ((IsOpenImmersion.isoOfRangeEq_hom_fac_assoc _ _ h _).trans (Over.w a))),
    Over.OverMorphism.ext (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- The part of the products off a rational point is affine, uniformly in the parameter. -/
theorem exists_offChart [AlgebraicGeometry.IsIntegral X.left] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S)
      (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X)
      (e : ∀ A : CommAlgCat.{u} k, (Spec (.of (A ⊗[k] S))).asOver (Spec (.of k)) ≅
        (pointCover ht).off.obj (op A)),
      ∀ A, (e A).hom ≫ (pointCover ht).offMap.app (op A) = prodChart j A := by
  obtain ⟨U, hU, -, hUx⟩ := LanglandsSpectral.RankOne.exists_isAffineOpen_compl_singleton X.hom
    ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  let _ := (CurveBridge.constants X.hom U).toAlgebra
  let j : (Spec (.of Γ(X.left, U))).asOver (Spec (.of k)) ⟶ X := SplitTorus.chartι hU
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have hj : (U : Set X.left) = Set.range j.left := hU.range_fromSpec.symm
  suffices h : ∀ A : CommAlgCat.{u} k, ∃ e : (Spec (.of (A ⊗[k] Γ(X.left, U)))).asOver
      (Spec (.of k)) ≅ (pointCover ht).off.obj (op A),
      e.hom ≫ (pointCover ht).offMap.app (op A) = prodChart j A by
    choose e he using h
    exact ⟨_, _, _, j, e, he⟩
  intro A
  have h1 : IsOpenImmersion (prodChart j A).left := LanglandsSpectral.isOpenImmersion_prodChart j
  have h2 : IsOpenImmersion ((pointCover ht).offMap.app (op A)).left :=
    inferInstanceAs (IsOpenImmersion (punctureAt x _).ι)
  refine @exists_iso_of_range_left_eq _ _ _ _ (prodChart j A) ((pointCover ht).offMap.app (op A))
    h1 h2 ?_
  refine (LanglandsSpectral.range_prodChart_eq j U hj).trans (Eq.trans ?_
    (Scheme.Opens.range_ι (punctureAt x _)).symm)
  exact congrArg (fun W : Set X.left => (fst X _).left ⁻¹' W) hUx

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- **Torsors off a rational point do not deform.** -/
theorem isRigid_pointCover [CharZero k] [AlgebraicGeometry.IsIntegral X.left]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) :
    (pointCover ht).IsRigid (LanglandsStatement.hopfGroup k H) := by
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨S, _, _, j, e, he⟩ := exists_offChart ht
  have hn {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
      algHomEquivSpec (Algebra.TensorProduct.map f.hom (AlgHom.id k S)) ≫ (e A).hom =
        (e B).hom ≫ (pointCover ht).off.map f.op := by
    have : Mono ((pointCover ht).offMap.app (op A)).left :=
      inferInstanceAs (Mono (punctureAt x _).ι)
    have : Mono ((pointCover ht).offMap.app (op A)) := Over.mono_of_mono_left _
    rw [← cancel_mono ((pointCover ht).offMap.app (op A)), Category.assoc, Category.assoc, he,
      (pointCover ht).offMap.naturality f.op, ← Category.assoc (e B).hom, he]
    exact algHomEquivSpec_map_prodChart f.hom (by rw [algHomEquivSpec_id, Category.id_comp])
  intro A K p i h T T₀ m
  exact SchemeTorsor.exists_retraction_of_isSplitThickening hμ (e A).hom (e K).hom (h.map_id S)
    (hn p) (hn i) m

end ClassicalLanglands

end
