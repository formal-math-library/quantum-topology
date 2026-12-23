import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.CovectorTransport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.GroupCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothPullbacks
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothProducts

/-!
# Covectors of invariant crystals

Let the inverse images of a crystal under two smooth maps `m` and `p` be isomorphic.  A covector of
the crystal vanishes on the images under `m` of the tangent vectors that `p` kills, because it pulls
back to a covector of the second inverse image.  So a crystal on a product with a group that is
invariant under right translations by a subgroup has covectors that vanish on the Lie algebra of the
subgroup.

## Main results

* `SatakeTheory.Transforms.toFun_eq_zero_of_actionIso`: two smooth maps.
* `SatakeTheory.Transforms.tangentValue_groupDirection_eq_zero`: invariant crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement ClassicalLanglands
open DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open PositiveGradedBialgebra (pointHom)
open scoped TensorProduct

namespace SatakeTheory.Transforms

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {A K L : CommAlgCat.{u} k}

/-- Maps of points of a product with a group. -/
theorem groupPair_comp (s : A ⟶ K) (g : Points k H K) (f : K ⟶ L) :
    groupPair s g ≫ f = groupPair (s ≫ f) (pointsMap k H f.hom g) :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun a h => (congrArg f.hom
    (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => .all _ _) a h)).trans
      ((map_mul f.hom _ _).trans (Algebra.TensorProduct.lift_tmul (s ≫ f).hom
        (pointHom (pointsMap k H f.hom g)) (fun _ _ => .all _ _) a h).symm))

/-- A point of a product with a group is the pair of its components. -/
theorem groupPair_basePart_groupPart (φ : withGroup A H ⟶ K) :
    groupPair (basePart φ) (groupPart φ) = φ :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun a h =>
    (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => .all _ _) a h).trans
      ((map_mul φ.hom (a ⊗ₜ 1) (1 ⊗ₜ h)).symm.trans (congrArg φ.hom
        ((Algebra.TensorProduct.tmul_mul_tmul a 1 1 h).trans
          (congrArg₂ (· ⊗ₜ ·) (mul_one a) (one_mul h))))))

/-- The first component of a pair. -/
theorem basePart_groupPair (s : A ⟶ K) (g : Points k H K) : basePart (groupPair s g) = s :=
  CommAlgCat.hom_ext (AlgHom.ext fun a => (Algebra.TensorProduct.lift_tmul _ _
    (fun _ _ => .all _ _) a 1).trans ((congrArg (s.hom a * ·) (map_one _)).trans (mul_one _)))

/-- The component in the group of a pair. -/
theorem groupPart_groupPair (s : A ⟶ K) (g : Points k H K) : groupPart (groupPair s g) = g :=
  Points.toAlgHom_injective (AlgHom.ext fun a => (Algebra.TensorProduct.lift_tmul _ _
    (fun _ _ => .all _ _) 1 a).trans ((congrArg (· * pointHom g a) (map_one _)).trans (one_mul _)))

variable {B : Type u} [CommRing B] [Algebra k B]

/-- The projection of a product with the spectrum of an algebra. -/
private def proj (A : CommAlgCat.{u} k) (H B : Type u) [CommRing H] [Algebra k H] [CommRing B]
    [Algebra k B] : withGroup A H ⟶ withGroup (withGroup A H) B :=
  CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft :
    withGroup A H →ₐ[k] withGroup A H ⊗[k] B)

/-- The functions of the second factor. -/
private def second (A : CommAlgCat.{u} k) (H B : Type u) [CommRing H] [Algebra k H] [CommRing B]
    [Algebra k B] : B →ₐ[k] withGroup (withGroup A H) B :=
  (Algebra.TensorProduct.includeRight : B →ₐ[k] withGroup A H ⊗[k] B)

/-- Right translation by the points that the algebra parametrises. -/
private def translate (A : CommAlgCat.{u} k) (c : Points k H B) :
    withGroup A H ⟶ withGroup (withGroup A H) B :=
  groupPair (basePart (proj A H B)) (groupPart (proj A H B) * pointsMap k H (second A H B) c)

/-- Points of the product. -/
private def pairMap (φ : withGroup A H ⟶ K) (β : B →ₐ[k] K) : withGroup (withGroup A H) B ⟶ K :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lift φ.hom β fun _ _ => .all _ _)

private theorem proj_pairMap (φ : withGroup A H ⟶ K) (β : B →ₐ[k] K) :
    proj A H B ≫ pairMap φ β = φ :=
  CommAlgCat.hom_ext (AlgHom.ext fun a => (Algebra.TensorProduct.lift_tmul φ.hom β
    (fun _ _ => .all _ _) a 1).trans ((congrArg (φ.hom a * ·) (map_one β)).trans (mul_one _)))

private theorem pairMap_second (φ : withGroup A H ⟶ K) (β : B →ₐ[k] K) (b : B) :
    (pairMap φ β).hom (second A H B b) = β b :=
  (Algebra.TensorProduct.lift_tmul φ.hom β (fun _ _ => .all _ _) 1 b).trans
    ((congrArg (· * β b) (map_one φ.hom)).trans (one_mul _))

private theorem pair_hom_ext {f g : withGroup (withGroup A H) B ⟶ K}
    (h : proj A H B ≫ f = proj A H B ≫ g)
    (h' : ∀ b, f.hom (second A H B b) = g.hom (second A H B b)) : f = g :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext
    (AlgHom.ext fun a => congrArg (fun f => f.hom a) h) (AlgHom.ext h'))

/-- The translate of a point. -/
private theorem translate_pairMap (φ : withGroup A H ⟶ K) (β : B →ₐ[k] K) (c : Points k H B) :
    translate A c ≫ pairMap φ β = groupPair (basePart φ) (groupPart φ * pointsMap k H β c) := by
  have h : groupPair (basePart (proj A H B) ≫ pairMap φ β)
      (pointsMap k H (pairMap φ β).hom (groupPart (proj A H B))) = φ := by
    rw [← groupPair_comp, groupPair_basePart_groupPart, proj_pairMap]
  have h' : pointsMap k H (pairMap φ β).hom (pointsMap k H (second A H B) c) =
      pointsMap k H β c :=
    Points.toAlgHom_injective (AlgHom.ext fun a => pairMap_second φ β (c.toAlgHom a))
  rw [translate, groupPair_comp, map_mul, h']
  conv_rhs => rw [← h, basePart_groupPair, groupPart_groupPair]

/-- Translations by inverse points are inverse to each other. -/
private theorem pairMap_translate {c d : Points k H B} (h : d * c = 1) :
    pairMap (translate A c) (second A H B) ≫ pairMap (translate A d) (second A H B) = 𝟙 _ := by
  have h₁ : translate A c ≫ pairMap (translate A d) (second A H B) = proj A H B := by
    rw [translate_pairMap, translate, basePart_groupPair, groupPart_groupPair, mul_assoc, ← map_mul,
      h, map_one, mul_one, groupPair_basePart_groupPart]
  refine pair_hom_ext ?_ fun b => (congrArg (pairMap (translate A d) (second A H B)).hom
    (pairMap_second _ _ b)).trans (pairMap_second _ _ b)
  rw [← Category.assoc, proj_pairMap, h₁, Category.comp_id]

private theorem smooth_proj (A : CommAlgCat.{u} k) (H B : Type u) [CommRing H] [Algebra k H]
    [CommRing B] [Algebra k B] [Algebra.Smooth k B] : (proj A H B).hom.toRingHom.Smooth :=
  (RingHom.smooth_algebraMap (R := withGroup A H) (S := withGroup A H ⊗[k] B)).2 inferInstance

private theorem smooth_translate [Algebra.Smooth k B] (c : Points k H B) :
    (translate A c).hom.toRingHom.Smooth := by
  let f := pairMap (translate A c) (second A H B)
  let g := pairMap (translate A c⁻¹) (second A H B)
  have h₁ : f ≫ g = 𝟙 _ := pairMap_translate (inv_mul_cancel c)
  have h₂ : g ≫ f = 𝟙 _ := pairMap_translate (mul_inv_cancel c)
  have hf : Function.Bijective f.hom.toRingHom := Function.bijective_iff_has_inverse.2 ⟨g.hom,
    fun a => congrArg (fun f => f.hom a) h₁, fun a => congrArg (fun f => f.hom a) h₂⟩
  rw [← proj_pairMap (translate A c) (second A H B)]
  exact (smooth_proj A H B).comp (.of_bijective hf)

end Points

section Covectors

variable {k : Type u} [Field k]

/-- Smooth maps of affine schemes lift points along thickenings. -/
theorem isFormallySmooth_schemeMap {A Q : CommAlgCat.{u} k} {m : A ⟶ Q}
    (hm : m.hom.toRingHom.Smooth) : IsFormallySmooth (schemeMap (testHom m)) := by
  have : Smooth (testHom m).left := (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2 hm
  intro w₀ x p hp
  obtain ⟨v, g, hv, hg⟩ := exists_lift_schemeMap (testHom m) p hp
  exact ⟨v, g, eqToIso hv, hg.symm⟩

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Crystals with isomorphic inverse images** under two smooth maps have covectors that vanish on
the images under one of them of the tangent vectors that the other kills. -/
theorem toFun_eq_zero_of_actionIso {A Q K : CommAlgCat.{u} k} [Algebra.Smooth k Q] {m p : A ⟶ Q}
    (hm : m.hom.toRingHom.Smooth) (hp : p.hom.toRingHom.Smooth) {B : Type u} [Field B] [Algebra k B]
    {M : Crystals (schemePoints (testScheme A))} {α : B →ₐ[k] End M}
    (h : ActionIso (mapAction (Crystals.pull (schemeMap (testHom m))) α)
      (mapAction (Crystals.pull (schemeMap (testHom p))) α))
    {ψ : Q ⟶ K} (D : tangentVectors ψ.hom) (hD : ∀ a, D.1 (p.hom a) = 0)
    {y : testScheme K ⟶ testScheme A} (hy : testHom ψ ≫ testHom m = y)
    {ξ : Covector (X := schemePoints (testScheme A)) ⟨K, y⟩}
    (hξ : MainEquivalence.IsCovectorOf
      (mapAction (Crystals.toStable (schemePoints (testScheme A))) α) ξ)
    (g : (algPoint (𝟙 A) : (schemePoints (testScheme A)).obj) ⟶ ⟨K, y⟩)
    (E : tangentVectors ((schemePoints (testScheme A)).p.map g).hom)
    (hE : ∀ a : A, E.1 a = D.1 (m.hom a)) : ξ.toFun g E = 0 := by
  subst hy
  let X := schemePoints (testScheme Q)
  let Y := schemePoints (testScheme A)
  let F := schemeMap (testHom m)
  let G := schemeMap (testHom p)
  let x : X.obj := algPoint ψ
  have hS : AlgebraicGeometry.Smooth (testScheme Q).hom := (smooth_iff_algSpec _).1 ‹_›
  obtain ⟨hK, -, χ, hξ⟩ := hξ
  have hx : IsField (X.p.obj x) := hK
  have := hx.isDomain
  have : IsDomain (Y.p.obj (F.obj x)) := hx.isDomain
  have : IsDomain (Y.p.obj (G.obj x)) := hx.isDomain
  have hX : X.HasFibreProducts := hasFibreProducts_schemePoints _
  have hY : Y.HasFibreProducts := hasFibreProducts_schemePoints _
  have h₁ : Crystals.IsCharacteristic (x := x) (mapAction (Crystals.pull F) α) χ
      (Covector.pullback F (x := x) ξ) :=
    (isCharacteristic_pullback_iff (isFormallySmooth_schemeMap hm) hX hY hx
      (hasChartAt_schemePoints hx)).2 hξ
  obtain ⟨η, hη, -⟩ := exists_pullback_of_isCharacteristic (isFormallySmooth_schemeMap hp) hX hY hx
    (hasChartAt_schemePoints hx) (h.isCharacteristic_iff.1 h₁)
  let q : (algPoint (𝟙 Q) : X.obj) ⟶ x := ⟨ψ, (PuncturedDiscData.testHom_comp (𝟙 Q) ψ).symm.trans
    (congrArg testHom (Category.id_comp ψ))⟩
  have hu (n : A ⟶ Q) : testHom n ≫ testHom (𝟙 A) = testHom (𝟙 Q) ≫ testHom n := by
    rw [← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp, Category.comp_id,
      Category.id_comp]
  let b : (algPoint (𝟙 A) : Y.obj) ⟶ F.obj (algPoint (𝟙 Q)) := ⟨m, hu m⟩
  let b' : (algPoint (𝟙 A) : Y.obj) ⟶ G.obj (algPoint (𝟙 Q)) := ⟨p, hu p⟩
  have hg : b ≫ F.map q = g := by
    have h₂ : testHom (m ≫ ψ) = testHom (𝟙 A ≫ g.1) := (PuncturedDiscData.testHom_comp m ψ).trans
      (g.2.symm.trans (PuncturedDiscData.testHom_comp (𝟙 A) g.1).symm)
    exact CategoryOfElements.ext _ _ _ ((congrArg Quiver.Hom.unop
      ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective h₂)).trans
        (Category.id_comp _))
  subst hg
  have h₂ := Covector.toFun_pullback F q b ξ D E hE
  have h₃ := Covector.toFun_pullback_eq_zero G q b' η D hD
  rw [hη, h₂] at h₃
  exact (algebraIso F x).injective (h₃.trans (map_zero _).symm)

end Covectors

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Covectors of invariant crystals** vanish on the Lie algebra of the subgroup. -/
theorem tangentValue_groupDirection_eq_zero {A : CommAlgCat.{u} k} (hA : Algebra.Smooth k A)
    {B : Type u} [Field B] [Algebra k B] {M : Crystals (schemePoints (testScheme (withGroup A H)))}
    {α : B →ₐ[k] End M} {J : Ideal H} [J.IsHopfIdeal k]
    (hM : ∀ ⦃Q : CommAlgCat.{u} k⦄ (s : A ⟶ Q) (g b : Points k H Q),
      (∀ a ∈ J, pointHom b a = 0) →
        ActionIso (mapAction (Crystals.pull (schemeMap (testHom (groupPair s (g * b))))) α)
          (mapAction (Crystals.pull (schemeMap (testHom (groupPair s g)))) α))
    {K : CommAlgCat.{u} k} {φ : withGroup A H ⟶ K} {ξ : Covector (algPoint φ)}
    (hξ : IsAlgebraCovector α ξ) {v : tangentSpace k H K} (hv : ∀ a ∈ J, v.1 a = 0) :
    tangentValue ξ (groupDirection φ v) (groupDirection_comp _ _) = 0 := by
  have : Algebra.Smooth k H := smooth_of_finiteType_of_charZero k H
  have : Algebra.Smooth k (H ⧸ J) := smooth_of_finiteType_of_charZero k (H ⧸ J)
  have hQ : Algebra.Smooth k (withGroup (withGroup A H) (H ⧸ J)) := by
    have : Algebra.Smooth k (A ⊗[k] H) := .comp k A _
    exact .comp k (A ⊗[k] H) ((A ⊗[k] H) ⊗[k] (H ⧸ J))
  let c : Points k H (H ⧸ J) := Points.ofAlgHom k H (Ideal.Quotient.mkₐ k J)
  have hJ (a) (ha : a ∈ J) : tangentAlgHom v a = 0 := TrivSqZeroExt.ext
    ((fst_tangentAlgHom v a).trans (by
      rw [Submodule.IsCoideal.counit_eq_zero (I := J.restrictScalars k) ha, map_zero]
      rfl)) ((snd_tangentAlgHom v a).trans (hv a ha))
  let δ : withGroup (withGroup A H) (H ⧸ J) ⟶ dual K :=
    pairMap (φ ≫ dualι K) (Ideal.Quotient.liftₐ J (tangentAlgHom v) hJ)
  have hδ : translate A c ≫ δ = groupDirection φ v := by
    rw [translate_pairMap]
    rfl
  have hp := hM (basePart (proj A H (H ⧸ J))) (groupPart (proj A H (H ⧸ J)))
    (pointsMap k H (second A H (H ⧸ J)) c) fun a ha =>
      (congrArg (second A H (H ⧸ J)) (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero _)
  rw [groupPair_basePart_groupPart] at hp
  refine toFun_eq_zero_of_actionIso (smooth_translate c) (smooth_proj A H _) hp
    (dualTangent δ rfl) (fun a => congrArg (fun f => (f.hom a).snd) (proj_pairMap (φ ≫ dualι K) _))
    ((PuncturedDiscData.testHom_comp _ _).symm.trans (congrArg testHom ?_)) hξ _ _
      fun a => congrArg (fun f => (f.hom a).snd) hδ.symm
  rw [← Category.assoc, hδ, groupDirection_comp]

end SatakeTheory.Transforms

end
