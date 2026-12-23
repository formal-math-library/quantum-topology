import Canon.Lemmas.MainEquivalence.NilpotentCone.CocharacterValues
import Canon.Lemmas.MainEquivalence.NilpotentCone.SectionValues

/-!
# Values of a section on the special fibre of a degeneration

Let a local system over `D` be isomorphic, where `t` is invertible, to a constant one by the
cocharacter `l(t)`, and let a section of it be there a multiple of a constant section that kills the
Lie algebra of the attractor of `l`.  Then the section vanishes at the points with `t = 0` that come
from the reduction to the attractor.

## Main results

* `LanglandsSpectral.pointValue_degeneration`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsSpectral

open Algebra.TensorProduct

/-- A point over `R` of an algebra `D` over a field `R₀` extends to the base changes of `D` and of
an algebra that contains it. -/
theorem exists_test_algebra {k R₀ D K R : Type u} [CommRing k] [CommRing R₀] [Algebra k R₀]
    [CommRing D] [Algebra k D] [CommRing K] [Algebra k K] [CommRing R] [Algebra k R]
    (hR₀ : IsField R₀) (c : R₀ →ₐ[k] D) (i : D →ₐ[k] K) (hi : Function.Injective i)
    (δ : D →ₐ[k] R) :
    ∃ (C L : Type u) (_ : CommRing C) (_ : Algebra k C) (_ : CommRing L) (_ : Algebra k L)
      (a : R →ₐ[k] C) (b : D →ₐ[k] C) (b' : K →ₐ[k] L) (κ : C →ₐ[k] L) (ε : C →ₐ[k] R),
      a.comp (δ.comp c) = b.comp c ∧ κ.comp b = b'.comp i ∧ ε.comp a = AlgHom.id k R ∧
        ε.comp b = δ ∧ Function.Injective κ := by
  let := hR₀.toField
  let _ : Algebra R₀ D := c.toRingHom.toAlgebra
  let _ : Algebra R₀ K := (i.comp c).toRingHom.toAlgebra
  let _ : Algebra R₀ R := (δ.comp c).toRingHom.toAlgebra
  have : IsScalarTower k R₀ D := .of_algebraMap_eq fun r => (c.commutes r).symm
  have : IsScalarTower k R₀ K := .of_algebraMap_eq fun r => ((i.comp c).commutes r).symm
  have : IsScalarTower k R₀ R := .of_algebraMap_eq fun r => ((δ.comp c).commutes r).symm
  let i' : D →ₐ[R₀] K := { i with commutes' := fun _ => rfl }
  let δ' : D →ₐ[R₀] R := { δ with commutes' := fun _ => rfl }
  refine ⟨R ⊗[R₀] D, R ⊗[R₀] K, inferInstance, inferInstance, inferInstance, inferInstance,
    includeLeft, (includeRight : D →ₐ[R₀] R ⊗[R₀] D).restrictScalars k,
    (includeRight : K →ₐ[R₀] R ⊗[R₀] K).restrictScalars k,
    (map (AlgHom.id R₀ R) i').restrictScalars k,
    (lift (AlgHom.id R₀ R) δ' fun _ _ => .all _ _).restrictScalars k, ?_, ?_, ?_, ?_, ?_⟩
  · exact AlgHom.ext fun r => ((includeLeft : R →ₐ[R₀] R ⊗[R₀] D).commutes r).trans
      ((includeRight : D →ₐ[R₀] R ⊗[R₀] D).commutes r).symm
  · ext r
    simp [i']
  · ext r
    simp
  · ext r
    simp [δ']
  · exact Module.Flat.lTensor_preserves_injective_linearMap (M := R) i'.toLinearMap hi

end LanglandsSpectral

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  HopfAlgebra ClassicalLanglands SatakeTheory.Parabolic AlgebraicGeometry.SchemeTorsor
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {X S₀ S S' G P V V₁ V₂ : Over B} [GrpObj G] [GrpObj P]

/-- A point of the inverse image of a torsor, spread out over a larger family of parameters. -/
theorem exists_spread_points {f₀ : S ⟶ S₀} {e : S' ⟶ S} (Q : SchemeTorsor P (X ⊗ S₀))
    {T : SchemeTorsor G (X ⊗ S)} {T' : SchemeTorsor G (X ⊗ S')} (m : MapOver (X ◁ e) T' T)
    {u : (Q.pullback (X ◁ f₀)).tot ⟶ T.tot} (hu : u ≫ T.proj = (Q.pullback (X ◁ f₀)).proj)
    {a : V₁ ⟶ V} {b : V₁ ⟶ S} {b' : V₂ ⟶ S'} {c : V₂ ⟶ V₁} {r : V ⟶ V₁} {d : V ⟶ S}
    (h₁ : a ≫ d ≫ f₀ = b ≫ f₀) (h₂ : c ≫ b = b' ≫ e) (h₃ : r ≫ a = 𝟙 V) (h₄ : r ≫ b = d)
    (w : V ⟶ (Q.pullback (X ◁ f₀)).tot) (hw : w ≫ (Q.pullback (X ◁ f₀)).proj ≫ snd X S = d) :
    ∃ (w₁ : V₁ ⟶ (Q.pullback (X ◁ f₀)).tot) (z : V₂ ⟶ T'.tot), r ≫ w₁ = w ∧
      w₁ ≫ Q.pullbackFst (X ◁ f₀) = a ≫ w ≫ Q.pullbackFst (X ◁ f₀) ∧
        z ≫ m.hom = c ≫ w₁ ≫ u ∧ z ≫ T'.proj ≫ snd X S' = b' := by
  let E := Q.pullback (X ◁ f₀)
  let b₁ : V₁ ⟶ X ⊗ S := lift (a ≫ w ≫ E.proj ≫ fst X S) b
  have hw₁ : (a ≫ w ≫ Q.pullbackFst (X ◁ f₀)) ≫ Q.proj = b₁ ≫ X ◁ f₀ := by
    rw [Category.assoc, Category.assoc, (Q.isPullback_pullbackFst _).w]
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [b₁, E]) ?_
    simp only [Category.assoc, whiskerLeft_snd, b₁, lift_snd_assoc]
    rw [reassoc_of% hw, h₁]
  let w₁ : V₁ ⟶ E.tot := (Q.isPullback_pullbackFst (X ◁ f₀)).lift _ b₁ hw₁
  have hz : (c ≫ w₁ ≫ u) ≫ T.proj = lift (c ≫ a ≫ w ≫ E.proj ≫ fst X S) b' ≫ X ◁ e := by
    rw [Category.assoc, Category.assoc, hu, (Q.isPullback_pullbackFst (X ◁ f₀)).lift_snd]
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [b₁]) ?_
    simp [b₁, h₂]
  refine ⟨w₁, m.isPullback.lift (c ≫ w₁ ≫ u) _ hz, ?_, (Q.isPullback_pullbackFst _).lift_fst _ _ _,
    m.isPullback.lift_fst _ _ _, ?_⟩
  · refine (Q.isPullback_pullbackFst (X ◁ f₀)).hom_ext ?_ ?_
    · rw [Category.assoc, (Q.isPullback_pullbackFst (X ◁ f₀)).lift_fst, reassoc_of% h₃]
    · rw [Category.assoc, (Q.isPullback_pullbackFst (X ◁ f₀)).lift_snd]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [b₁, reassoc_of% h₃, E]
      · simp [b₁, h₄, hw]
  · rw [m.isPullback.lift_snd_assoc, lift_snd]

end AlgebraicGeometry.SchemeTorsor

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {A₀ A B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  {X₀ : Type u} [AddCommGroup X₀] [Module.Free ℤ X₀] {φ : H →ₐc[k] AddMonoidAlgebra k X₀}
  {l : X₀ →+ ℤ}
  {Q : SchemeTorsor ((Spec (.of (H ⧸ attractorIdeal (innerAction φ) l))).asOver
    (Spec (CommRingCat.of k))) (X ⊗ (algSpec (CommRingCat.of k)).obj (op A₀.toBunPoint.algebra))}

/-- **A section that is, where the parameter is invertible, a multiple of a constant section killing
the Lie algebra of the attractor vanishes at the points of the reduction where the parameter is
zero.** -/
theorem pointValue_degeneration (hA₀ : IsField A₀.toBunPoint.algebra)
    {s₀ : A₀.horizontalSections (coadjointComodule k H)} {j : Q.tot ⟶ A₀.toBunPoint.torsor.tot}
    (hkill : ∀ {R : Type u} [CommRing R] [Algebra k R]
        (x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ Q.tot),
        ∀ ξ ∈ idealLie k (attractorIdeal (innerAction φ) l),
          pointValue (horizontalVector A₀ s₀) (x ≫ j) ξ = 0)
    (c₀ : A₀.toBunPoint.algebra ⟶ A.toBunPoint.algebra)
    {u : (Q.pullback (X ◁ (algSpec (.of k)).map c₀.op)).tot ⟶ A.toBunPoint.torsor.tot}
    (hu : u ≫ A.toBunPoint.torsor.proj = (Q.pullback (X ◁ (algSpec (.of k)).map c₀.op)).proj)
    {m : A ⟶ B} {m₀ : A₀ ⟶ B} (hm : Function.Injective m.toBunHom.map.hom)
    {t : A.toBunPoint.algebra} {v : B.toBunPoint.algebraˣ} (hv : m.toBunHom.map.hom t = v)
    (h : ∀ {V : Over (Spec (CommRingCat.of k))} (z : V ⟶ B.toBunPoint.torsor.tot)
      (w : V ⟶ (Q.pullback (X ◁ (algSpec (.of k)).map c₀.op)).tot),
      z ≫ m.toBunHom.torsor.hom = w ≫ u → z ≫ m₀.toBunHom.torsor.hom =
        lift (w ≫ Q.pullbackFst _ ≫ j) (z ≫ B.toBunPoint.torsor.proj ≫
          CartesianMonoidalCategory.snd _ _ ≫ cocharacterValue φ l B.toBunPoint.algebra v)⁻¹ ≫
            A₀.toBunPoint.torsor.act)
    (s : A.horizontalSections (coadjointComodule k H)) (d : A.toBunPoint.algebra)
    (hs : (⟨_, pullbackSection_mem_horizontalSections m _ s⟩ : B.horizontalSections _) =
      m.toBunHom.map.hom d • ⟨_, pullbackSection_mem_horizontalSections m₀ _ s₀⟩)
    {R : Type u} [CommRing R] [Algebra k R] (δ : A.toBunPoint.algebra →ₐ[k] R) (hδ : δ t = 0)
    (w : (Spec (.of R)).asOver (Spec (.of k)) ⟶
      (Q.pullback (X ◁ (algSpec (.of k)).map c₀.op)).tot)
    (hw : w ≫ (Q.pullback (X ◁ (algSpec (.of k)).map c₀.op)).proj ≫
      CartesianMonoidalCategory.snd _ _ = algHomEquivSpec δ) (ξ : PointDerivation k H) :
    pointValue (horizontalVector A s) (w ≫ u) ξ = 0 := by
  obtain ⟨C, L, _, _, _, _, a, b, b', κ, ε, h₁, h₂, h₃, h₄, hκ⟩ :=
    exists_test_algebra (k := k) hA₀ c₀.hom m.toBunHom.map.hom hm δ
  obtain ⟨w₁, z, hw₁, hq, hz, hz'⟩ := exists_spread_points (f₀ := (algSpec (.of k)).map c₀.op) Q
    m.toBunHom.torsor hu (a := algHomEquivSpec a) (b := algHomEquivSpec b)
    (b' := algHomEquivSpec b') (c := algHomEquivSpec κ) (r := algHomEquivSpec ε)
    (d := algHomEquivSpec δ)
    ((congrArg (_ ≫ ·) (algHomEquivSpec_comp δ c₀.hom).symm).trans
      ((algHomEquivSpec_comp a (δ.comp c₀.hom)).symm.trans ((congrArg algHomEquivSpec h₁).trans
        (algHomEquivSpec_comp b c₀.hom))))
    ((algHomEquivSpec_comp κ b).symm.trans ((congrArg algHomEquivSpec h₂).trans
      (algHomEquivSpec_comp b' m.toBunHom.map.hom)))
    ((algHomEquivSpec_comp ε a).symm.trans ((congrArg algHomEquivSpec h₃).trans
      algHomEquivSpec_id))
    ((algHomEquivSpec_comp ε b).symm.trans (congrArg algHomEquivSpec h₄)) w hw
  have hV : κ (pointValue (horizontalVector A s) (w₁ ≫ u) ξ) = κ (b d) *
      pointValue (horizontalVector A₀ s₀) (z ≫ m₀.toBunHom.torsor.hom) ξ := by
    rw [← pointValue_comp, ← hz, ← pointValue_pullbackSection m s z, hs,
      ← pointValue_pullbackSection m₀ s₀ z]
    refine (pointValue_smul _ _ b' z hz' ξ).trans ?_
    exact congrArg (· * _) (AlgHom.congr_fun h₂ d).symm
  let p := algHomEquivSpec κ ≫ algHomEquivSpec a ≫ w ≫ Q.pullbackFst _
  have hp : (algHomEquivSpec κ ≫ w₁) ≫ Q.pullbackFst _ ≫ j = p ≫ j := by
    rw [Category.assoc, reassoc_of% hq]
    simp only [p, Category.assoc]
  have hz₀ : z ≫ m₀.toBunHom.torsor.hom = lift (p ≫ j)
      (cocharacterValue φ l L (Units.map (b' : _ →* L) v))⁻¹ ≫ A₀.toBunPoint.torsor.act := by
    rw [h z (algHomEquivSpec κ ≫ w₁) (hz.trans (Category.assoc _ _ _).symm), hp,
      ← algHomEquivSpec_comp_cocharacterValue]
    have h₅ : z ≫ B.toBunPoint.torsor.proj ≫ CartesianMonoidalCategory.snd _ _ ≫
        cocharacterValue φ l B.toBunPoint.algebra v =
          algHomEquivSpec b' ≫ cocharacterValue φ l B.toBunPoint.algebra v :=
      (congrArg (z ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) hz'))
    exact congrArg (fun g => lift (p ≫ j) g⁻¹ ≫ A₀.toBunPoint.torsor.act) h₅
  have hv' : b' v = κ (b t) := by
    rw [← hv]
    exact (AlgHom.congr_fun h₂ t).symm
  have hM := pointValue_cocharacterValue_mem s₀.1.2 (p ≫ j) (fun ξ hξ => hkill p ξ hξ)
    (Units.map (b' : _ →* L) v) (M := (Ideal.span {b t}).toAddSubgroup.map (κ : C →+ L))
      (fun n ξ => ⟨b t ^ (n + 1) * pointValue (horizontalVector A₀ s₀)
        ((algHomEquivSpec a ≫ w ≫ Q.pullbackFst _) ≫ j) ξ, ?_, ?_⟩) ξ
  · rw [← hz₀] at hM
    obtain ⟨c, hc, hcκ⟩ := hM
    have h₆ : pointValue (horizontalVector A s) (w₁ ≫ u) ξ = b d * c :=
      hκ (hV.trans ((congrArg (κ (b d) * ·) hcκ.symm).trans (map_mul κ _ _).symm))
    obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    rw [← hw₁, Category.assoc, pointValue_comp, h₆, map_mul, map_mul,
      show ε (b t) = 0 from (AlgHom.congr_fun h₄ t).trans hδ, mul_zero, mul_zero]
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _
      n.succ_pos)
  · refine (map_mul κ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
    · rw [map_pow, ← hv']
      rfl
    · rw [← pointValue_comp]
      simp only [p, Category.assoc]

end LanglandsSpectral

end
