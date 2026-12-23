import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGeometry.FiniteQuotient.Descent.Invertible

/-!
# The line bundle of a character on a free quotient

Let a finite group act freely on a scheme with only constant functions, over a field. A character
with values in the field twists the linearisation of the structure sheaf, and the invariant module
is a line bundle on the quotient with trivial inverse image. It is itself trivial only if the
character is.

## Main results

* `AlgebraicGeometry.Scheme.IsInvariantQuotient.exists_lineClass_ne_one_pullback_eq_one`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- The canonical isomorphism of an inverse image of the structure sheaf sends a pulled back
function to that function. -/
theorem pullbackUnitIso_app_pullbackSection (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (r : Γ(Y, U)) :
    (pullbackUnitIso f).hom.app V
        (pullbackSectionHom f (SheafOfModules.unit Y.ringCatSheaf) h r) = f.appLE U V h r := by
  refine (res_app (pullbackUnitIso f).hom h _).symm.trans ?_
  have e : (pullbackPushforwardAdjunction f).homEquiv _ _ (pullbackUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit] at e
  exact congrArg (X.presheaf.map (homOfLE h).op)
    (ConcreteCategory.congr_hom (congrArg (fun t => Modules.Hom.app t U) e) r)

/-- Multiplication of the functions by a global function. -/
def unitMul (c : Γ(X, ⊤)) :
    SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf :=
  homOfSections (M := SheafOfModules.unit X.ringCatSheaf)
    (N := SheafOfModules.unit X.ringCatSheaf)
    (fun W => (AddMonoidHom.mulLeft
      (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op c) : Γ(X, W) →+ Γ(X, W)))
    (fun {W V} h x => by
      change X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c *
          X.presheaf.map (homOfLE h).op (show Γ(X, W) from x) =
        X.presheaf.map (homOfLE h).op
          (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op c * (show Γ(X, W) from x))
      rw [map_mul, ← ConcreteCategory.comp_apply (f := X.presheaf.map _), ← Functor.map_comp]
      rfl)
    fun W r x => mul_left_comm (G := Γ(X, W)) _ r _

theorem unitMul_comp (c d : Γ(X, ⊤)) (h : d * c = 1) : unitMul c ≫ unitMul d = 𝟙 _ := by
  refine hom_ext _ _ fun W => ?_
  ext x
  change X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op d *
    (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op c * (show Γ(X, W) from x)) = x
  rw [← mul_assoc, ← map_mul, h, map_one, one_mul]

/-- Multiplication by an invertible function is an automorphism. -/
def unitMulIso (c : Γ(X, ⊤)ˣ) :
    SheafOfModules.unit X.ringCatSheaf ≅ SheafOfModules.unit X.ringCatSheaf where
  hom := unitMul c.1
  inv := unitMul c⁻¹.1
  hom_inv_id := unitMul_comp _ _ c.inv_mul
  inv_hom_id := unitMul_comp _ _ c.mul_inv

/-- The law of a linearisation for two maps and their composite, on sections. -/
lemma comp_eq_of_pullbackSection {Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {r : X ⟶ Z}
    (hr : f ≫ g = r) {M : Z.Modules} {N : Y.Modules} {P : X.Modules}
    {a : (pullback g).obj M ⟶ N} {b : (pullback f).obj N ⟶ P} {c : (pullback r).obj M ⟶ P}
    (h : ∀ {U : Z.Opens} {W : Y.Opens} {V : X.Opens} (hW : W ≤ g ⁻¹ᵁ U) (hV : V ≤ f ⁻¹ᵁ W)
      (hV' : V ≤ r ⁻¹ᵁ U) (x : Γ(M, U)),
      b.app V (pullbackSectionHom f N hV (a.app W (pullbackSectionHom g M hW x))) =
        c.app V (pullbackSectionHom r M hV' x)) :
    (pullbackComp f g).inv.app M ≫ (pullback f).map a ≫ b = (pullbackCongr hr).hom.app M ≫ c := by
  subst hr
  refine hom_ext_pullbackSection (f ≫ g) fun U x ↦ ?_
  let e := (pullbackComp f g).app M
  have hc : e.inv.app ((f ≫ g) ⁻¹ᵁ U) (pullbackSectionHom (f ≫ g) M le_rfl x) =
      pullbackSectionHom f _ (V := (f ≫ g) ⁻¹ᵁ U) le_rfl
        (pullbackSectionHom g M (le_refl (g ⁻¹ᵁ U)) x) := by
    refine (congrArg (e.inv.app _) (pullbackComp_hom_pullbackSection f g M
      (le_refl (g ⁻¹ᵁ U)) le_rfl x).symm).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun t ↦ Modules.Hom.app t _) e.hom_inv_id) _
  refine (congrArg (fun t ↦ b.app _ (((pullback f).map a).app _ t)) hc).trans ?_
  exact (congrArg (b.app _) (pullbackSection_naturality a _ _)).trans (h le_rfl le_rfl le_rfl x)

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.IsInvariantQuotient

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Y : Scheme.{u}}
  {G : Type*} [Group G] [Finite G] {σ : G →* Aut X.left} {q : X.left ⟶ Y}

/-- **The bundle of a character.** A non-trivial character gives a non-trivial class on the
quotient with trivial inverse image, when all functions upstairs are constants. -/
theorem exists_lineClass_ne_one_pullback_eq_one (hq : IsInvariantQuotient σ q)
    (hσ : IsFreeAction σ) (hk : ∀ g, (σ g).hom ≫ X.hom = X.hom)
    (hX : Function.Bijective X.hom.appTop) (χ : G →* kˣ) {g₀ : G} (hg₀ : χ g₀ ≠ 1) :
    ∃ c : Y.LineClass, c ≠ 1 ∧ LineClass.pullback q c = 1 := by
  let ι₀ : k →+* Γ(X.left, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop).hom
  have hι₀ : Function.Bijective ι₀ := by
    simp only [ι₀, CommRingCat.hom_comp, RingHom.coe_comp]
    exact hX.comp (ConcreteCategory.bijective_of_isIso _)
  have hfix : ∀ (g : G) (a : k), (σ g).hom.appTop (ι₀ a) = ι₀ a := fun g a => by
    change (X.hom.appTop ≫ (σ g).hom.appTop) _ = _
    rw [← Scheme.Hom.comp_appTop, hk]
    rfl
  let φ (g : G) : (pullback (σ g).hom).obj (SheafOfModules.unit X.left.ringCatSheaf) ≅
      SheafOfModules.unit X.left.ringCatSheaf :=
    pullbackUnitIso (σ g).hom ≪≫ unitMulIso (Units.map ι₀.toMonoidHom (χ g))
  let res (V : X.left.Opens) (a : k) : Γ(X.left, V) :=
    X.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (ι₀ a)
  have htr : ∀ (g : G) {U V : X.left.Opens} (h : V ≤ (σ g).hom ⁻¹ᵁ U) (x : Γ(X.left, U)),
      translateSection σ φ g h x = res V (χ g).1 * (σ g).hom.appLE U V h x := fun g U V h x =>
    congrArg (res V (χ g).1 * ·) (pullbackUnitIso_app_pullbackSection (σ g).hom h x)
  have happ : ∀ (g : G) {U V : X.left.Opens} (h : V ≤ (σ g).hom ⁻¹ᵁ U) (a : k),
      (σ g).hom.appLE U V h (res U a) = res V a := fun g U V h a => by
    conv_rhs => rw [show res V a = X.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
      ((σ g).hom.appTop (ι₀ a)) by rw [hfix]]
    change (X.left.presheaf.map _ ≫ (σ g).hom.appLE U V h) (ι₀ a) =
      ((σ g).hom.appTop ≫ X.left.presheaf.map _) (ι₀ a)
    rw [Scheme.Hom.map_appLE]
    rfl
  have hres : ∀ (V : X.left.Opens) (a b : k), res V a * res V b = res V (a * b) := fun V a b => by
    simp only [res, map_mul]
  have hlin : IsLinearisation σ φ := fun g h =>
    comp_eq_of_pullbackSection _ fun {U W V} hW hV hgh x => by
      let x' : Γ(X.left, U) := x
      change translateSection σ φ h hV (translateSection σ φ g hW x) =
        translateSection σ φ (g * h) hgh x
      rw [htr g hW x', htr (g * h) hgh x']
      refine (htr h hV _).trans ?_
      rw [map_mul, happ h hV, ← mul_assoc, hres, map_mul, Units.val_mul, mul_comm (χ g).1]
      congr 1
      change ((σ g).hom.appLE U W hW ≫ (σ h).hom.appLE W V hV) x' = _
      rw [Scheme.Hom.appLE_comp_appLE]
      simp only [Scheme.hom_map_mul g h]
  have hN := isInvertible_invariants hq hσ hlin (isInvertible_unit X.left)
  have : (SheafOfModules.unit X.left.ringCatSheaf).IsQuasicoherent :=
    (isInvertible_unit X.left).isQuasicoherent
  have := isIso_pullbackInvariantsMap hq hσ hlin
  refine ⟨LineClass.mk _ hN, fun h1 => hg₀ ?_, LineClass.mk_eq_one_iff.2
    ⟨asIso (pullbackInvariantsMap hq.comp_eq φ)⟩⟩
  obtain ⟨θ⟩ := LineClass.mk_eq_one_iff.1 h1
  let N := invariants hq.comp_eq φ
  let n : Γ(N, ⊤) := θ.inv.app ⊤ (1 : Γ(Y, ⊤))
  obtain ⟨a, ha⟩ := hι₀.2 (show Γ(X.left, ⊤) from (invariantsι hq.comp_eq φ).app ⊤ n)
  have hn := translateSection_invariantsι hq.comp_eq φ g₀ ⊤ n
  have ha' : res ⊤ a = (show Γ(X.left, ⊤) from (invariantsι hq.comp_eq φ).app ⊤ n) := by
    refine Eq.trans ?_ ha
    exact ConcreteCategory.congr_hom (X.left.presheaf.map_id (op ⊤)) (ι₀ a)
  have hfixed : res ⊤ (χ g₀).1 * res ⊤ a = res ⊤ a := by
    refine Eq.trans ?_ ((congrArg (fun t : Γ(X.left, ⊤) => t) hn).trans ha'.symm)
    refine Eq.trans ?_ (htr g₀ _ _).symm
    exact congrArg (res ⊤ (χ g₀).1 * ·)
      ((happ g₀ _ a).symm.trans (congrArg ((σ g₀).hom.appLE ⊤ ⊤ _) ha'))
  have hinj : Function.Injective (res ⊤) := fun b b' hb => hι₀.1 <|
    (ConcreteCategory.congr_hom (X.left.presheaf.map_id (op ⊤)) (ι₀ b)).symm.trans
      (hb.trans (ConcreteCategory.congr_hom (X.left.presheaf.map_id (op ⊤)) (ι₀ b')))
  have ha0 : a ≠ 0 := fun h0 => by
    have hn0 : (invariantsι hq.comp_eq φ).app ⊤ n = 0 :=
      ha'.symm.trans (by simp [res, h0])
    have hn' : n = 0 := invariantsι_app_injective hq.comp_eq φ ⊤ (hn0.trans (map_zero _).symm)
    have h10 : (1 : Γ(Y, ⊤)) = 0 := by
      refine Eq.trans ?_ ((congrArg (θ.hom.app ⊤) hn').trans (map_zero _))
      exact (ConcreteCategory.congr_hom (congrArg (fun t : SheafOfModules.unit Y.ringCatSheaf ⟶
          SheafOfModules.unit Y.ringCatSheaf => Modules.Hom.app t ⊤) θ.inv_hom_id)
        (1 : Γ(Y, ⊤))).symm
    have h10' : ι₀ 1 = ι₀ 0 := by
      have := congrArg q.appTop h10
      rw [map_one, map_zero] at this
      rw [map_one, map_zero]
      exact this
    exact one_ne_zero (hι₀.1 h10')
  have h := hinj ((hres ⊤ _ _).symm.trans hfixed)
  exact Units.ext (mul_right_cancel₀ ha0 (h.trans (one_mul a).symm))

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.IsInvariantQuotient
