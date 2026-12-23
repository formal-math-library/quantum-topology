import Canon.Lemmas.MainEquivalence.Covectors.AffineDiagonal
import Canon.Lemmas.MainEquivalence.Levels.RelativeLifting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts

/-!
# Coproducts with points that are versal over a base

On the stack of bundles with a square root of a line, let a point be versal relative to some of its
functions.  Its coproducts with other points are smooth over the products of these functions with
those of the other point.

## Main results

* `SatakeTheory.MainEquivalence.exists_smooth_coproduct_of_relativeLifting`.
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct DerivedGeometry AlgebraicGeometry LanglandsStatement
  ClassicalLanglands
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

section Algebras

variable {k : Type u} [CommRing k]

/-- Maps of finite presentation are stable under pushout. -/
theorem finitePresentation_of_isPushout {A B O P : CommAlgCat.{u} k} {ξ : A ⟶ B} {φ : A ⟶ O}
    {f : B ⟶ P} {i : O ⟶ P} (hP : IsPushout ξ φ f i) (he : φ.hom.toRingHom.FinitePresentation) :
    f.hom.toRingHom.FinitePresentation := by
  have := preservesLimitsOfSize_algSpec.{0, 0, u} (R := CommRingCat.of k)
  have sq := (hP.op.map (algSpec (CommRingCat.of k))).map (Over.forget _)
  have h : LocallyOfFinitePresentation ((algSpec (CommRingCat.of k)).map φ.op).left :=
    HasRingHomProperty.Spec_iff.2 he
  exact HasRingHomProperty.Spec_iff.1
    (MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq h)

variable {V : ClassicalPrestack k}

/-- Functions of two points as functions of a point under both. -/
def pairMap {p q c : V.obj} (m : p ⟶ c) (n : q ⟶ c) :
    CommAlgCat.of k (V.p.obj p ⊗[k] V.p.obj q) ⟶ V.p.obj c :=
  CommAlgCat.ofHom (Algebra.TensorProduct.productMap (V.p.map m).hom (V.p.map n).hom)

/-- Coproducts of points after maps of both of them. -/
theorem exists_coproduct_of_homs {p p' q q' c : V.obj} (f : p ⟶ p') (g : q ⟶ q') {m : p ⟶ c}
    {n : q ⟶ c} (h : ∀ {y : V.obj} (f : p ⟶ y) (g : q ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (hfp : (pairMap m n).hom.toRingHom.FinitePresentation) :
    ∃ (c' : V.obj) (m' : p' ⟶ c') (n' : q' ⟶ c'),
      (∀ {y : V.obj} (f : p' ⟶ y) (g : q' ⟶ y), ∃! t : c' ⟶ y, m' ≫ t = f ∧ n' ≫ t = g) ∧
        (pairMap m' n').hom.toRingHom.FinitePresentation := by
  let il {A B : CommAlgCat.{u} k} : A ⟶ CommAlgCat.of k (A ⊗[k] B) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let ir {A B : CommAlgCat.{u} k} : B ⟶ CommAlgCat.of k (A ⊗[k] B) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let π {A B S : CommAlgCat.{u} k} (f : A ⟶ S) (g : B ⟶ S) : CommAlgCat.of k (A ⊗[k] B) ⟶ S :=
    CommAlgCat.ofHom (Algebra.TensorProduct.productMap f.hom g.hom)
  have hl {A B S : CommAlgCat.{u} k} (f : A ⟶ S) (g : B ⟶ S) : il ≫ π f g = f :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)
  have hr {A B S : CommAlgCat.{u} k} (f : A ⟶ S) (g : B ⟶ S) : ir ≫ π f g = g :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)
  have ext {A B S : CommAlgCat.{u} k} {s t : CommAlgCat.of k (A ⊗[k] B) ⟶ S}
      (h : il ≫ s = il ≫ t) (h' : ir ≫ s = ir ≫ t) : s = t :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.ext (congrArg CommAlgCat.Hom.hom h)
      (congrArg CommAlgCat.Hom.hom h'))
  let φ := π (V.p.map m) (V.p.map n)
  let ψ := π (V.p.map f ≫ il) (V.p.map g ≫ ir (A := V.p.obj p'))
  obtain ⟨S, j, i, hS, -⟩ := exists_pushout ψ φ
  obtain ⟨c', κ, e, hκ⟩ := V.exists_lift_iso c i
  obtain ⟨m', hm, hm'⟩ := V.exists_factor f (m ≫ κ) (il ≫ j ≫ e.hom) (by
    rw [V.p.map_comp, hκ, ← hl (V.p.map m) (V.p.map n), Category.assoc, ← reassoc_of% hS.w,
      reassoc_of% hl (V.p.map f ≫ il) (V.p.map g ≫ ir (A := V.p.obj p'))])
  obtain ⟨n', hn, hn'⟩ := V.exists_factor g (n ≫ κ) (ir ≫ j ≫ e.hom) (by
    rw [V.p.map_comp, hκ, ← hr (V.p.map m) (V.p.map n), Category.assoc, ← reassoc_of% hS.w,
      reassoc_of% hr (V.p.map f ≫ il) (V.p.map g ≫ ir (A := V.p.obj p'))])
  have hpair : pairMap m' n' = j ≫ e.hom := ext ((hl _ _).trans hm) ((hr _ _).trans hn)
  refine ⟨c', m', n', fun {y} u v => ?_, ?_⟩
  · obtain ⟨t₀, ⟨ht, ht'⟩, ht₀⟩ := h (f ≫ u) (g ≫ v)
    have w : ψ ≫ π (V.p.map u) (V.p.map v) = φ ≫ V.p.map t₀ := ext
      (by rw [reassoc_of% hl (V.p.map f ≫ il) (V.p.map g ≫ ir (A := V.p.obj p')), hl,
        reassoc_of% hl (V.p.map m) (V.p.map n), ← V.p.map_comp, ← V.p.map_comp, ht])
      (by rw [reassoc_of% hr (V.p.map f ≫ il) (V.p.map g ≫ ir (A := V.p.obj p')), hr,
        reassoc_of% hr (V.p.map m) (V.p.map n), ← V.p.map_comp, ← V.p.map_comp, ht'])
    obtain ⟨t, hκt, hκt'⟩ := V.exists_factor κ t₀ (e.inv ≫ hS.desc _ _ w) (by
      rw [hκ, Category.assoc, e.hom_inv_id_assoc, hS.inr_desc])
    refine ⟨t, ⟨V.hom_ext_of_factor f ?_ ?_, V.hom_ext_of_factor g ?_ ?_⟩, fun t' ⟨h₁, h₂⟩ => ?_⟩
    · rw [V.p.map_comp, hm, hκt]
      simp only [Category.assoc, e.hom_inv_id_assoc, hS.inl_desc, hl]
    · rw [reassoc_of% hm', hκt', ht]
    · rw [V.p.map_comp, hn, hκt]
      simp only [Category.assoc, e.hom_inv_id_assoc, hS.inl_desc, hr]
    · rw [reassoc_of% hn', hκt', ht']
    · have h₃ : κ ≫ t' = t₀ := ht₀ _ ⟨by rw [← reassoc_of% hm', h₁], by rw [← reassoc_of% hn', h₂]⟩
      refine V.hom_ext_of_factor κ ((cancel_epi e.hom).1 (hS.hom_ext ?_ ?_)) (h₃.trans hκt'.symm)
      · rw [hκt, e.hom_inv_id_assoc, hS.inl_desc]
        refine ext ?_ ?_
        · rw [hl, ← h₁, V.p.map_comp, hm]
          simp only [Category.assoc]
        · rw [hr, ← h₂, V.p.map_comp, hn]
          simp only [Category.assoc]
      · rw [hκt, e.hom_inv_id_assoc, hS.inr_desc, ← reassoc_of% hκ, ← V.p.map_comp, h₃]
  · rw [hpair]
    exact .comp (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
      (finitePresentation_of_isPushout hS hfp)

end Algebras

/-- A map of finite type out of an algebra of finite type over a field is of finite presentation. -/
theorem finitePresentation_of_finiteType {k : Type u} [Field k] {A B : CommAlgCat.{u} k}
    (f : A ⟶ B) (hA : Algebra.FiniteType k A) (hB : Algebra.FiniteType k B) :
    f.hom.toRingHom.FinitePresentation := by
  let _ : Algebra A B := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (f.hom.commutes r).symm
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k _
  have : Algebra.FiniteType A B := .of_restrictScalars_finiteType k _ _
  exact RingHom.finitePresentation_algebraMap.2 (Algebra.FinitePresentation.of_finiteType.1 this)

/-- Functions on the first of two factors may be replaced by part of them. -/
theorem finitePresentation_productMap {k : Type u} [CommRing k] {A B P S : CommAlgCat.{u} k}
    {ρ : A ⟶ P} (hρ : ρ.hom.toRingHom.FinitePresentation) (f : P ⟶ S) (g : B ⟶ S)
    (h : (Algebra.TensorProduct.productMap f.hom g.hom).toRingHom.FinitePresentation) :
    (Algebra.TensorProduct.productMap (ρ ≫ f).hom g.hom).toRingHom.FinitePresentation := by
  have t := CommAlgCat.isInitialSelf (R := k)
  let il (A : CommAlgCat.{u} k) : A ⟶ CommAlgCat.of k (A ⊗[k] B) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let ir (A : CommAlgCat.{u} k) : B ⟶ CommAlgCat.of k (A ⊗[k] B) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  have h₁ (A : CommAlgCat.{u} k) : IsPushout (t.to A) (t.to B) (il A) (ir A) :=
    .of_is_coproduct (CommAlgCat.binaryCofanIsColimit A B) t
  let ψ : CommAlgCat.of k (A ⊗[k] B) ⟶ CommAlgCat.of k (P ⊗[k] B) := CommAlgCat.ofHom
    (Algebra.TensorProduct.map ρ.hom (AlgHom.id k B))
  have e : ir A ≫ ψ = ir P :=
    CommAlgCat.hom_ext (AlgHom.ext fun b => congrArg (· ⊗ₜ[k] b) (map_one ρ.hom))
  have e' : ρ ≫ il P = il A ≫ ψ := CommAlgCat.hom_ext (AlgHom.ext fun a =>
      congrArg (ρ.hom a ⊗ₜ[k] ·) (map_one (AlgHom.id k B)).symm)
  have h₂ : IsPushout ρ (il A) (il P) ψ :=
    IsPushout.of_left (by rw [e, t.hom_ext (t.to A ≫ ρ) (t.to P)]; exact h₁ P) e' (h₁ A)
  have h₃ : (Algebra.TensorProduct.productMap f.hom g.hom).comp ψ.hom =
      Algebra.TensorProduct.productMap (ρ ≫ f).hom g.hom :=
    Algebra.TensorProduct.ext' fun a b => rfl
  exact h₃ ▸ h.comp (finitePresentation_of_isPushout h₂.flip hρ)

section Gerbe

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- **Smooth coproducts** with points that are versal over a base. -/
theorem exists_smooth_coproduct_of_relativeLifting (hG : HopfAlgebra.IsReductive k H)
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    {p : (squareRootGerbe L).obj} {B : CommAlgCat.{u} k} {ρ : B ⟶ (squareRootGerbe L).p.obj p}
    (hρ : (squareRootGerbe L).HasRelativeLifting ρ) (hρ' : ρ.hom.toRingHom.FinitePresentation)
    (E : (squareRootGerbe L).obj) :
    ∃ (c : (squareRootGerbe L).obj) (i : p ⟶ c) (j : E ⟶ c),
      (∀ {y : (squareRootGerbe L).obj} (f : p ⟶ y) (g : E ⟶ y), ∃! t : c ⟶ y,
        i ≫ t = f ∧ j ≫ t = g) ∧
        (Algebra.TensorProduct.productMap (ρ ≫ (squareRootGerbe L).p.map i).hom
          ((squareRootGerbe L).p.map j).hom).toRingHom.Smooth := by
  obtain ⟨p₀, φ, hp, -⟩ := SquareRootPoint.exists_descended p
    (BunG.exists_descend_bunStack C hG p.point)
  obtain ⟨E₀, χ, hE, -⟩ := SquareRootPoint.exists_descended E
    (BunG.exists_descend_bunStack C hG E.point)
  have hp' : Algebra.FiniteType k ((squareRootGerbe L).p.obj p₀) := hp
  have hE' : Algebra.FiniteType k ((squareRootGerbe L).p.obj E₀) := hE
  obtain ⟨c₀, i₀, j₀, h₀, hft⟩ := exists_coproduct_squareRootGerbe_bunStack L p₀ E₀
  obtain ⟨c, i, j, h, hfp⟩ := exists_coproduct_of_homs φ χ (fun f g => h₀ f g)
    (finitePresentation_of_finiteType _ (Algebra.FiniteType.trans hp' inferInstance) (hft hp' hE'))
  exact ⟨c, i, j, h, RingHom.smooth_def.2 ⟨hρ.formallySmooth_of_coproduct i j fun d f g => h f g,
    finitePresentation_productMap hρ' _ _ hfp⟩⟩

end Gerbe

end SatakeTheory.MainEquivalence

end
