/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ChartIndependence
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.SchemeCharts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartShifts
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ValuesAlong
import Canon.MainEquivalence.FramedLoops

/-!
# Covectors of the cohomology of a crystal on an affine scheme

An algebra that acts on a crystal on an affine scheme acts on the cohomology of its complex. The
covectors of this module on a smooth chart come from covectors of the crystal, with the same values
on the fields on the chart.

## Main results

* `DerivedGeometry.ClassicalPrestack.Covector.toFun_eq_sum`: covectors in coordinates.
* `SatakeTheory.CoarseFunctor.Joint.isCharacteristic_chartAction`: modules on charts.
* `SatakeTheory.MainEquivalence.exists_functorCovector`: covectors of affine schemes.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
  TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open DerivedGeometry.SmoothCrystals (inverseImage)
open LanglandsStatement (testScheme testHom)

namespace DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {w w' x : X.obj} (ξ : Covector x)

/-- **The values of a covector** on tangent vectors, in coordinates. -/
theorem toFun_eq_sum {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x)
    (D : tangentVectors (X.p.map g).hom) :
    ξ.toFun g D = ∑ l, D.1 (c.coord l) * ξ.coordinates c g l :=
  (congrArg (ξ.toFun g) (c.eq_sum_tangentVector _ D)).trans ((map_sum _ _ _).trans
    (Finset.sum_congr rfl fun _ _ => map_smul _ _ _))

/-- The value of a covector on the image of a tangent vector. -/
theorem toFun_eq_of_comp {m : w ⟶ w'} {g : w' ⟶ x} {h : w ⟶ x} (hm : m ≫ g = h)
    {D : tangentVectors (X.p.map g).hom} {E : tangentVectors (X.p.map h).hom}
    (hE : ∀ s, E.1 s = D.1 ((X.p.map m).hom s)) : ξ.toFun h E = ξ.toFun g D := by
  subst hm
  exact (congrArg (ξ.toFun _) (Subtype.ext (LinearMap.ext hE))).trans (ξ.map_comp m g D)

end DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

namespace SatakeTheory.CoarseFunctor.Joint

variable {X : ClassicalPrestack k} {V : StableHomotopy (isStableCategory_qcoh X.deRham)}
  {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)] [Algebra.Smooth k (X.p.obj w')]
  {Q : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w)))} {j : ℤ}
  {e : (chartComplex w).obj V ≅ Q⟦j⟧} {i n : ℤ} (h : j + i = n)

include h

/-- The modules of the translates of a crystal are the cohomology of its complex, with all
endomorphisms. -/
theorem exists_cohomology_iso {A : Type*} {δ : A → (V ⟶ V)} {τ : A → (Q ⟶ Q)}
    (he : ∀ a, (chartComplex w).map (δ a) ≫ e.hom = e.hom ≫ (τ a)⟦j⟧' ) :
    ∃ φ : (DerivedCategory.homologyFunctor _ n).obj Q ≅ (chartModule w).obj (V⟦i⟧),
      ∀ a, (DerivedCategory.homologyFunctor _ n).map (τ a) ≫ φ.hom =
        φ.hom ≫ (chartModule w).map ((δ a)⟦i⟧' ) := by
  obtain ⟨s⟩ := nonempty_chartModule_translate_iso w i
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k (X.p.obj w)))
  let r : shiftFunctor _ j ⋙ H i ≅ H n := (H 0).shiftIso j i n h
  refine ⟨(r.app Q).symm ≪≫ (H i).mapIso e.symm ≪≫ (s.app V).symm, fun a => ?_⟩
  have h₁ : (H n).map (τ a) ≫ r.inv.app Q = r.inv.app Q ≫ (H i).map ((τ a)⟦j⟧' ) :=
    r.inv.naturality (τ a)
  have h₂ : (H i).map ((chartComplex w).map (δ a)) ≫ s.inv.app V =
      s.inv.app V ≫ (chartModule w).map ((δ a)⟦i⟧' ) := s.inv.naturality (δ a)
  have h₃ : (H i).map ((τ a)⟦j⟧' ) ≫ (H i).map e.inv =
      (H i).map e.inv ≫ (H i).map ((chartComplex w).map (δ a)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [Iso.eq_inv_comp, ← Category.assoc, ← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  exact ((CommSq.mk h₁.symm).horiz_comp
    ((CommSq.mk h₃.symm).horiz_comp (CommSq.mk h₂.symm))).w.symm

variable {A : Type u} [CommRing A] [Algebra k A] {δ : A →ₐ[k] End V} {τ : A → (Q ⟶ Q)}

/-- **Covectors of the cohomology on a chart** are covectors of the modules of the crystal. -/
theorem isCharacteristic_chartAction
    (he : ∀ a, (chartComplex w).map (δ a) ≫ e.hom = e.hom ≫ (τ a)⟦j⟧' )
    (g : w ⟶ w') (hg : (X.p.map g).hom.toRingHom.Smooth) {d : ℕ}
    (c : CoordinateSystem k (X.p.obj w') (Fin d)) {K : Type*} [CommRing K] [IsDomain K]
    (q : A ⊗[k] X.p.obj w' →+* K) (η : Fin d → K) :
    letI := (X.p.map g).hom.toRingHom.toAlgebra
    haveI : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
      IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
    ∀ {β : A →ₐ[k] End ((inverseImage k (X.p.obj w) (X.p.obj w')).obj
        ((DerivedCategory.homologyFunctor _ n).obj Q))},
      (∀ a, β a = (inverseImage k _ _).map ((DerivedCategory.homologyFunctor _ n).map (τ a))) →
      c.IsCharacteristic β q η → c.IsCharacteristic (chartAction δ w' i) q η := by
  intro β hβ hη
  let := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
  obtain ⟨φ, hφ⟩ := exists_cohomology_iso h he
  obtain ⟨t⟩ := nonempty_chartModule_iso g hg
  refine (CoordinateSystem.isCharacteristic_iff_of_iso
    ((inverseImage k (X.p.obj w) (X.p.obj w')).mapIso φ ≪≫ t.app (V⟦i⟧)) fun a => ?_).1 hη
  have h₁ := congrArg (inverseImage k (X.p.obj w) (X.p.obj w')).map (hφ a)
  rw [Functor.map_comp, Functor.map_comp] at h₁
  rw [hβ]
  exact ((CommSq.mk h₁.symm).horiz_comp (CommSq.mk (t.hom.naturality ((δ a)⟦i⟧' )).symm)).w.symm

end SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (chartComplex)

variable {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {S : CommAlgCat.{u} k}
  [Algebra.Smooth k S] {V : SchemeCrystals (testScheme S)} (δ : A →ₐ[k] End V)
  {Q : DerivedCategory (ModuleCat.{u} (differentialOperators k S))} (τ : A → (Q ⟶ Q)) {j : ℤ}
  (e : haveI : Algebra.Smooth k ((ofFunctor ((Scheme.schemePoints (.of k)).obj
      (testScheme S))).p.obj (universalPoint S)) := ‹_›
    (chartComplex (universalPoint S)).obj V ≅ Q⟦j⟧)
  (he : ∀ a, haveI : Algebra.Smooth k ((ofFunctor ((Scheme.schemePoints (.of k)).obj
      (testScheme S))).p.obj (universalPoint S)) := ‹_›
    (chartComplex (universalPoint S)).map (δ a) ≫ e.hom = e.hom ≫ (τ a)⟦j⟧' )
  {n : ℤ} {β : A →ₐ[k] End ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj Q)}
  (hβ : ∀ a, β a = (DerivedCategory.homologyFunctor (ModuleCat _) n).map (τ a))
  {B : Type u} [CommRing B] [Algebra k B] [Algebra S B] [IsScalarTower k S B]
  [Algebra.Smooth S B] {d : ℕ} {c : CoordinateSystem k B (Fin d)}
  {β' : A →ₐ[k] End ((inverseImage k S B).obj
    ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj Q))}
  (hβ' : ∀ a, β' a = (inverseImage k S B).map (β a))
  {Ω : Type u} [Field Ω] [Algebra k Ω] {q : A ⊗[k] B →ₐ[k] Ω} {η : Fin d → Ω}
  (hη : c.IsCharacteristic β' q.toRingHom η)

include he hβ hβ' hη in
/-- **Covectors of the cohomology of a crystal on an affine scheme**, in coordinates on a smooth
chart, come from covectors of the crystal. -/
theorem exists_functorCovector {z : S ⟶ .of k Ω} (hz : ∀ s, z.hom s = q (1 ⊗ₜ algebraMap S B s))
    {χ : A →ₐ[k] CommAlgCat.of k Ω} (hχ : ∀ a, χ a = q (a ⊗ₜ 1)) :
    ∃ θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme S)) (testHom z),
      (∀ (D : tangentVectors z.hom) (v : Derivation k B B),
        (∀ s, D.1 s = q (1 ⊗ₜ v (algebraMap S B s))) →
          θ.toFun (toPoint z) D = ∑ j, q (1 ⊗ₜ v (c.coord j)) * η j) ∧
      letI y : ((Scheme.schemePoints (.of k)).obj (testScheme S)).Elements := ⟨_, testHom z⟩
      haveI : IsDomain ((ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme S))).p.obj y) :=
        inferInstanceAs (IsDomain Ω)
      Joint.IsCharacteristic (x := y) δ χ θ := by
  obtain ⟨f, hf⟩ : ∃ f : S →ₐ[k] B, f.toRingHom.toAlgebra = ‹Algebra S B› :=
    ⟨IsScalarTower.toAlgHom k S B, Algebra.algebra_ext _ _ fun _ => rfl⟩
  subst hf
  let := f.toRingHom.toAlgebra
  have hB : Algebra.Smooth k B := Algebra.Smooth.comp k S B
  let F := (Scheme.schemePoints (.of k)).obj (testScheme S)
  let w : F.Elements := ⟨.of k B, testHom (CommAlgCat.ofHom f)⟩
  let x : F.Elements := ⟨.of k Ω, testHom z⟩
  let r : B →ₐ[k] Ω := q.comp Algebra.TensorProduct.includeRight
  have hr : CommAlgCat.ofHom f ≫ CommAlgCat.ofHom r = z :=
    CommAlgCat.hom_ext (AlgHom.ext fun s => (hz s).symm)
  let p : w ⟶ x := CategoryOfElements.homMk _ _ (CommAlgCat.ofHom r)
    (((algSpec (.of k)).map_comp _ _).symm.trans (congrArg (fun h => testHom h) hr))
  have : Algebra.Smooth k ((ofFunctor F).p.obj w) := hB
  have : Algebra.Smooth k ((ofFunctor F).p.obj (universalPoint S)) := ‹Algebra.Smooth k S›
  have : IsDomain ((ofFunctor F).p.obj x) := inferInstanceAs (IsDomain Ω)
  have hq : q = Algebra.TensorProduct.productMap χ ((ofFunctor F).p.map p).hom :=
    Algebra.TensorProduct.ext' fun a b => by
      change q (a ⊗ₜ b) = χ a * q (1 ⊗ₜ b)
      rw [hχ]
      exact (congrArg q (by simp)).trans (map_mul q (a ⊗ₜ 1) (1 ⊗ₜ b))
  have h₁ := Joint.isCharacteristic_chartAction (X := ofFunctor F) (w := universalPoint S) (w' := w)
    (δ := δ) (add_sub_cancel j n) he (toPoint (CommAlgCat.ofHom f)) ‹Algebra.Smooth S B› c
    q.toRingHom η (β := β') (fun a => (hβ' a).trans (congrArg (inverseImage k S B).map (hβ a))) hη
  have h₂ : c.IsCharacteristic (Joint.chartAction δ w (n - j))
      (Algebra.TensorProduct.productMap χ ((ofFunctor F).p.map p).hom).toRingHom η := hq ▸ h₁
  have hd : (ofFunctor F).HasAffineDiagonal := hasAffineDiagonal_scheme
  have : IsOpenImmersion (Over.Hom.left (𝟙 (testScheme S))) :=
    inferInstanceAs (IsOpenImmersion (𝟙 (testScheme S).left))
  have hw : (ofFunctor F).HasInfinitesimalLifting w :=
    hasInfinitesimalLifting_of_smooth
      (hasInfinitesimalLifting_of_isOpenImmersion (𝟙 (testScheme S)))
      (toPoint (CommAlgCat.ofHom f)) ‹Algebra.Smooth S B›
  obtain ⟨θ, hθ, hθ'⟩ := Joint.exists_covector_of_isCharacteristic (X := ofFunctor F) (x := x)
    (w := w) δ χ (fun a b _ _ ha hb => hd.haveSmoothCoproduct ha hb) (Field.toIsField Ω) hw c p
    (fun b => by
      obtain ⟨v, m, n, h, -⟩ := hd w b
      exact ⟨v, m, n, fun _ => h⟩) h₂
  refine ⟨θ, fun D v hD => ?_, hθ'⟩
  have hv (a b : B) : r (v (a * b)) = r a * r (v b) + r b * r (v a) := by
    rw [v.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  let D' : tangentVectors ((ofFunctor F).p.map p).hom := ⟨r.toLinearMap ∘ₗ (v : B →ₗ[k] B), hv⟩
  refine (Covector.toFun_eq_of_comp (X := ofFunctor F) (x := x) θ
    (m := toPoint (CommAlgCat.ofHom f)) (g := p) (h := toPoint z) (D := D')
    (CategoryOfElements.ext _ _ _ hr) hD).trans
    ((Covector.toFun_eq_sum (X := ofFunctor F) (w := w) (x := x) θ c p D').trans ?_)
  rw [hθ]
  rfl

end SatakeTheory.MainEquivalence

end
