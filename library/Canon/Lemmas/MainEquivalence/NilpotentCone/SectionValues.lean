import Canon.Lemmas.LanglandsSpectral.LS.HorizontalValues
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.SectionPullback

/-!
# Horizontal coadjoint sections and their values

A horizontal coadjoint section of a local system over an algebra is determined by its values at
the points of the torsor.  The values of a multiple of the section are multiples, and the values of
an inverse image are the values at the images of the points.

## Main results

* `LanglandsSpectral.pointValue_smul`: multiples.
* `LanglandsSpectral.pointValue_pullbackSection`: inverse images.
* `LanglandsSpectral.eq_zero_of_pointValue`: a section all of whose values vanish is zero.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  TopologicalSpace HopfAlgebra ClassicalLanglands
open scoped TensorProduct

namespace LanglandsSpectral

section Scalars

variable {R : CommRingCat.{u}} {Y P : Scheme.{u}} {B : CommRingCat.{u}}

/-- An element of `R` pulled back along a map to a scheme over `Spec R`. -/
theorem appLE_globalScalars (f : Y ⟶ Spec R) (π : P ⟶ Y) (g : Spec B ⟶ P) (a : R ⟶ B)
    (h : g ≫ π ≫ f = Spec.map a) (e : ⊤ ≤ g ⁻¹ᵁ π ⁻¹ᵁ ⊤) (r : R) :
    (g.appLE _ ⊤ e).hom ((π.app ⊤).hom ((Y.presheaf.map (homOfLE (le_top : ⊤ ≤ ⊤)).op).hom
      (Scheme.Modules.globalScalars f r))) = (Scheme.ΓSpecIso B).inv.hom (a.hom r) := by
  have h₁ : f.appTop ≫ Y.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op ≫ π.app ⊤ ≫
      g.appLE _ ⊤ e = (Spec.map a).appTop := by
    have h₂ : Y.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op = 𝟙 _ :=
      Y.presheaf.map_id _
    have h₃ : ∀ e', (g ≫ π).appLE ⊤ ⊤ e' = (g ≫ π).appTop := fun e' => by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    rw [h₂, Category.id_comp, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, h₃,
      ← Scheme.Hom.comp_appTop, Category.assoc, h]
  exact (ConcreteCategory.congr_hom h₁ ((Scheme.ΓSpecIso R).inv r)).trans
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality a) r).symm

end Scalars

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {A A' : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  {B : Type u} [CommRing B] [Algebra k B]

omit [Algebra.FiniteType k H] in
/-- The value of a multiple of a coadjoint vector. -/
theorem coadjointValue_smul {T : Type u} [CommRing T] [Algebra k T] (t : T)
    (v : T ⊗[k] Module.Dual k (PointDerivation k H)) :
    coadjointValue (t • v) = t • coadjointValue v := by
  induction v using TensorProduct.induction_on with
  | zero => rw [smul_zero, coadjointValue_map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, coadjointValue_map_add, hx, hy, coadjointValue_map_add, smul_add]
  | tmul x y =>
    rw [TensorProduct.smul_tmul']
    ext ξ
    simp [coadjointValue]

/-- **The value of a multiple of a section at a point.** -/
theorem pointValue_smul (c : A.toBunPoint.algebra)
    (s : A.horizontalSections (coadjointComodule k H)) (a : A.toBunPoint.algebra →ₐ[k] B)
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ A.toBunPoint.torsor.tot)
    (hp : p ≫ A.toBunPoint.torsor.proj ≫ CartesianMonoidalCategory.snd _ _ = algHomEquivSpec a)
    (ξ : PointDerivation k H) :
    pointValue (horizontalVector A (c • s)) p ξ = a c * pointValue (horizontalVector A s) p ξ := by
  let Y := X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)
  let f := (CartesianMonoidalCategory.snd X
    ((algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))).left ≫
      𝟙 (Spec (CommRingCat.of A.toBunPoint.algebra))
  let t : totalSections Y.hom A.toBunPoint.torsor.proj.left ⊤ :=
    SquareRoot.toTotal Y.hom A.toBunPoint.torsor.proj.left ⊤
      ((Y.left.presheaf.map (homOfLE (le_top : (⊤ : Y.left.Opens) ≤ ⊤)).op).hom
        (Scheme.Modules.globalScalars f c))
  have h₁ : horizontalVector A (c • s) = t • horizontalVector A s := rfl
  have h₂ : evalPoint p t = a c := by
    refine (BunG.bijective_toSpecSections_algebra (k := k)).1
      ((BunG.toSpecSections_specPullback _).trans ?_)
    exact appLE_globalScalars f A.toBunPoint.torsor.proj.left p.left
      (CommRingCat.ofHom a.toRingHom) (congrArg CommaMorphism.left hp) _ c
  rw [h₁]
  refine (congrArg (evalPoint p) (LinearMap.congr_fun (coadjointValue_smul t _) ξ)).trans
    ((map_mul _ _ _).trans (congrArg (· * _) h₂))

/-- **The value of the inverse image of a section at a point.** -/
theorem pointValue_pullbackSection (m : A ⟶ A') (s : A.horizontalSections (coadjointComodule k H))
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ A'.toBunPoint.torsor.tot) :
    pointValue (horizontalVector A' ⟨_, pullbackSection_mem_horizontalSections m _ s⟩) p =
      pointValue (horizontalVector A s) (p ≫ m.toBunHom.torsor.hom) :=
  LinearMap.ext fun η => value_pullSection m.toBunHom.torsor
    (show equivariantSections _ A.toBunPoint.torsor.proj.left A.toBunPoint.torsor.schemeAct
      A.toBunPoint.torsor.schemeAct_proj (coadjointComodule k H) ⊤ from s.1) p le_top η

omit [Algebra.FiniteType k H] in
/-- A function on a torsor that vanishes at all points with values in algebras is zero. -/
theorem eq_zero_of_evalPoint {Y : Over (Spec (.of k))}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    (a : totalSections Y.hom P.proj.left ⊤)
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B]
      (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot), evalPoint p a = 0) : a = 0 := by
  refine Scheme.zero_of_zero_cover _ P.tot.left.affineOpenCover.openCover fun i => ?_
  let f : Spec (P.tot.left.affineOpenCover.X i) ⟶ P.tot.left := P.tot.left.affineOpenCover.f i
  let _ : Algebra k (P.tot.left.affineOpenCover.X i) :=
    (Spec.preimage (f ≫ P.tot.hom)).hom.toAlgebra
  let p : (Spec (.of (P.tot.left.affineOpenCover.X i))).asOver (Spec (.of k)) ⟶ P.tot :=
    Over.homMk f (Spec.map_preimage (f ≫ P.tot.hom)).symm
  have h₁ := (BunG.toSpecSections_specPullback (hg := left_comp_proj_hom p) (e := le_top)
    a).symm.trans ((congrArg (toSpecSections _) (h _ p)).trans (map_zero _))
  have h₂ : (f.appLE (P.proj.left ⁻¹ᵁ ⊤) ⊤ le_top).hom a = 0 := h₁
  have h₃ : f.appLE (P.proj.left ⁻¹ᵁ ⊤) ⊤ le_top = f.app (P.proj.left ⁻¹ᵁ ⊤) := by
    rw [Scheme.Hom.app_eq_appLE]
    rfl
  exact (congrArg (fun φ => φ.hom a) h₃).symm.trans h₂

/-- A coadjoint vector is determined by its linear form. -/
theorem eq_zero_of_coadjointValue {T : Type u} [CommRing T] [Algebra k T]
    (v : T ⊗[k] Module.Dual k (PointDerivation k H)) (h : coadjointValue v = 0) : v = 0 := by
  have hv : ∀ w : T ⊗[k] Module.Dual k (PointDerivation k H),
      dualTensorHomEquiv k (PointDerivation k H) T (TensorProduct.comm k _ _ w) =
        coadjointValue w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, coadjointValue_map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, coadjointValue_map_add]
    | tmul a φ => exact LinearMap.ext fun ξ => rfl
  exact (TensorProduct.comm k T _).injective
    ((dualTensorHomEquiv k (PointDerivation k H) T).injective
      (((hv v).trans h).trans (by rw [map_zero, map_zero])))

/-- **A horizontal section whose values at all points of the torsor vanish is zero.** -/
theorem eq_zero_of_pointValue (s : A.horizontalSections (coadjointComodule k H))
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B]
      (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ A.toBunPoint.torsor.tot) ξ,
        pointValue (horizontalVector A s) p ξ = 0) : s = 0 :=
  Subtype.ext (Subtype.ext (eq_zero_of_coadjointValue _ (LinearMap.ext fun ξ =>
    eq_zero_of_evalPoint _ fun B _ _ p => h B p ξ)))

end LanglandsSpectral

end
