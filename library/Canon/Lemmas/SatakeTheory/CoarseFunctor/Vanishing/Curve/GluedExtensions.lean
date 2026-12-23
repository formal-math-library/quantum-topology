import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSectionsAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.AcyclicExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleLifts
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Extensions of glued D-modules

Let two affine opens `W₀`, `W₁` cover a smooth separated scheme. The D-module glued from the
operators on both opens by an invertible operator `σ` on the overlap is free of rank one on each of
them. So its extensions by a D-module `M` vanish in degrees above one, and in degree one if every
section of `M` over the overlap is the sum of a section over `W₁` and of `σ⁻¹` times a section over
`W₀`.

## Main results

* `SatakeTheory.CoarseFunctor.ext_eq_zero_of_isIso_unit`: extensions by a D-module with sections on
  an affine open.
* `SatakeTheory.CoarseFunctor.ext_glued_eq_zero`: extensions of glued D-modules.
-/

universe w u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Abelian ClassicalLanglands
open DerivedGeometry DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] sectionsAlgebra

/-- A D-module whose sections over an affine open are free on one of them has projective
sections. -/
theorem projective_openSections {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {W : X.left.Opens} (hW : IsAffineOpen W) {P : DModule X} {x : (operatorSections W).obj P}
    (hx : Function.Bijective fun r : OperatorsOn W => r • x) :
    Projective ((openSections hW).obj P) := by
  have : Module.Free (OperatorsOn W) ((operatorSections W).obj P) :=
    Module.Free.of_equiv (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ x) hx)
  exact ((operatorsModulesEquiv hW).map_projective_iff _).2 inferInstance

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {W₀ W₁ W : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
  (hW : IsAffineOpen W)

section Unit

variable {P B : DModule X}

theorem isIso_openSections_map_unit (B : DModule X) :
    IsIso ((openSections hW).map ((openSectionsAdjunction hW).unit.app B)) :=
  IsIso.of_isIso_fac_right ((openSectionsAdjunction hW).left_triangle_components B)

/-- A D-module with sections on an affine open is the extension of these sections. -/
theorem isIso_unit_of_hasSectionsOn (hB : HasSectionsOn W B.obj) :
    IsIso ((openSectionsAdjunction hW).unit.app B) := by
  have h := isIso_openSections_map_unit hW B
  obtain ⟨g, hg⟩ := (bijective_openSections_map hW hB).2
    (inv ((openSections hW).map ((openSectionsAdjunction hW).unit.app B)))
  refine ⟨g, (bijective_openSections_map hW hB).1 ?_, (bijective_openSections_map hW
    (hasSectionsOn_extendObj hW ((openSections hW).obj B))).1 ?_⟩
  · rw [Functor.map_comp, hg, IsIso.hom_inv_id]
    exact ((openSections hW).map_id _).symm
  · exact ((openSections hW).map_comp _ _).trans ((congrArg (· ≫ _) hg).trans
      ((IsIso.inv_hom_id _).trans ((openSections hW).map_id _).symm))

/-- A D-module without sections over one member of an affine cover is the extension of its sections
over the other one. -/
theorem isIso_unit_of_isZero (h : W₀ ⊔ W₁ = ⊤) (hB : IsZero ((openSections h₀).obj B)) :
    IsIso ((openSectionsAdjunction h₁).unit.app B) := by
  refine isIso_of_openSections (W := fun b : Bool => bif b then W₀ else W₁)
    (by simpa using ⟨h₁, h₀⟩) (fun x => ?_) _ (Bool.forall_bool.2 ⟨?_, ?_⟩)
  · obtain hx | hx : x ∈ W₀ ∨ x ∈ W₁ := (h.ge trivial : x ∈ W₀ ⊔ W₁)
    exacts [⟨true, hx⟩, ⟨false, hx⟩]
  · exact isIso_openSections_map_unit h₁ B
  · exact hB.isIso (isZero_openSections_extendSections h₁ h₀ hB) _

/-- **Extensions by a D-module that is extended from an affine open** vanish if the sections of the
other one over this open are projective. -/
theorem ext_eq_zero_of_isIso_unit [HasExt.{w} (DModule X)]
    (hB : IsIso ((openSectionsAdjunction hW).unit.app B)) [Projective ((openSections hW).obj P)]
    {n : ℕ} (e : Ext P B (n + 1)) : e = 0 := by
  let η : B ⟶ (extendSections hW).obj ((openSections hW).obj B) :=
    (openSectionsAdjunction hW).unit.app B
  have : IsIso η := hB
  have h := ext_eq_zero_of_adjunction (openSectionsAdjunction hW) (e.comp (Ext.mk₀ η) (add_zero _))
  rw [← e.comp_mk₀_id, ← IsIso.hom_inv_id η, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero, h, Ext.zero_comp]

/-- Maps to a D-module that is extended from an affine open are determined by a generator of the
sections over it. -/
theorem hom_ext_of_generator {x : (operatorSections W).obj P}
    (hx : Function.Surjective fun r : OperatorsOn W => r • x)
    (hB : IsIso ((openSectionsAdjunction hW).unit.app B)) {f g : P ⟶ B}
    (h : (operatorSections W).map f x = (operatorSections W).map g x) : f = g := by
  have e : (operatorSections W).map f = (operatorSections W).map g :=
    ModuleCat.hom_ext (LinearMap.ext fun y => by
      obtain ⟨r, rfl⟩ := hx y
      exact (map_smul _ r x).trans ((congrArg (r • ·) h).trans (map_smul _ r x).symm))
  refine (cancel_mono ((openSectionsAdjunction hW).unit.app B)).1 ?_
  exact ((openSectionsAdjunction hW).unit.naturality f).trans ((congrArg (fun a => _ ≫
    (extendSections hW).map ((operatorsModulesEquiv hW).functor.map a)) e).trans
      ((openSectionsAdjunction hW).unit.naturality g).symm)

end Unit

/-- A section that goes to one under an isomorphism with the operators on an affine open is a
basis. -/
theorem bijective_smul_of_isIso {P : DModule X} (f : P ⟶ extendOperators hW)
    [IsIso ((operatorSections W).map f)] {x : (operatorSections W).obj P}
    (hx : (operatorSections W).map f x = (1 : OperatorsOn (W ⊓ W))) :
    Function.Bijective fun r : OperatorsOn W => r • x := by
  have h : Function.Bijective fun r : OperatorsOn W =>
      resOperators (inf_le_right : W ⊓ W ≤ W) r * 1 :=
    Function.bijective_iff_has_inverse.2 ⟨resOperators (le_inf le_rfl le_rfl),
      fun r => by dsimp only; rw [mul_one, ringRes_ringRes, ringRes_self],
      fun r => by dsimp only; rw [mul_one, ringRes_ringRes, ringRes_self]⟩
  refine (Function.Bijective.of_comp_iff' ((ConcreteCategory.isIso_iff_bijective
    ((operatorSections W).map f)).1 inferInstance) _).1 ?_
  exact (funext fun r => (map_smul ((operatorSections W).map f).hom r x).trans
    (congrArg (r • ·) hx) :
      ((operatorSections W).map f ∘ fun r : OperatorsOn W => r • x) = _) ▸ h

variable {σ τ : OperatorsOn (W₀ ⊓ W₁)}

/-- The sections of a glued module over the first open are free on one section. -/
theorem exists_generator_fst : ∃ x : (operatorSections W₀).obj (glued h₀ h₁ σ),
    (operatorSections W₀).map (gluedFst h₀ h₁ σ) x = (1 : OperatorsOn (W₀ ⊓ W₀)) ∧
      Function.Bijective fun r : OperatorsOn W₀ => r • x := by
  have := isIso_operatorSections_gluedFst h₀ h₁ σ
  obtain ⟨x, hx⟩ := ((ConcreteCategory.isIso_iff_bijective
    ((operatorSections W₀).map (gluedFst h₀ h₁ σ))).1 this).2 (1 : OperatorsOn (W₀ ⊓ W₀))
  exact ⟨x, hx, bijective_smul_of_isIso h₀ _ hx⟩

/-- The sections of a glued module over the second open are free on one section. -/
theorem exists_generator_snd (hτ : τ * σ = 1) (hσ : IsUnit σ) :
    ∃ x : (operatorSections W₁).obj (glued h₀ h₁ σ),
      (operatorSections W₁).map (gluedFst h₀ h₁ σ) x = τ ∧
      Function.Bijective fun r : OperatorsOn W₁ => r • x := by
  have := isIso_operatorSections_gluedSnd h₀ h₁ hσ
  have := (preservesFiniteLimits_and_colimits_operatorSections (X := X) h₁).1
  have hp := ((isPullback_glued h₀ h₁ σ).map (operatorSections W₁)).map (forget _)
  have hW : W₀ ⊓ W₁ ⊓ W₁ ≤ W₀ ⊓ W₁ := inf_le_left
  have e : resOperators hW τ * resOperators hW σ = resOperators (inf_le_inf_right W₁ inf_le_right)
      (1 : OperatorsOn (W₁ ⊓ W₁)) * resOperators hW 1 := by
    rw [← map_mul, hτ, map_one, map_one, mul_one]
  obtain ⟨x, hx, hx'⟩ := Types.exists_of_isPullback hp τ (1 : OperatorsOn (W₁ ⊓ W₁)) e
  exact ⟨x, hx, bijective_smul_of_isIso h₁ _ hx'⟩

variable {M : DModule X}

/-- Maps from a glued module to the cokernel of the extension from the first open can be lifted if
the sections over the overlap come from both opens. -/
theorem exists_lift_of_sections (hτ : τ * σ = 1) (hσ : IsUnit σ)
    (hM : ∀ m : M.obj.val.obj (op (W₀ ⊓ W₁)), ∃ a b,
      τ • resHom M.obj inf_le_left a + resHom M.obj inf_le_right b = m) {Q : DModule X}
    {p : (extendAffine h₀).obj M ⟶ Q} [Epi p] (hp : extendUnit h₀ M ≫ p = 0)
    (hQ : IsIso ((openSectionsAdjunction h₁).unit.app Q)) (f : glued h₀ h₁ σ ⟶ Q) :
    ∃ g, g ≫ p = f := by
  obtain ⟨x, hx, hx'⟩ := exists_generator_snd h₀ h₁ hτ hσ
  obtain ⟨m, hm⟩ : ∃ m, (operatorSections W₁).map p m = (operatorSections W₁).map f x := by
    have := (preservesFiniteLimits_and_colimits_operatorSections (X := X) h₁).2
    exact (ModuleCat.epi_iff_surjective ((operatorSections W₁).map p)).1 inferInstance _
  obtain ⟨a, b, rfl⟩ := hM m
  refine ⟨gluedFst h₀ h₁ σ ≫ timesSectionHom h₀ h₀ le_rfl a,
    hom_ext_of_generator h₁ hx'.2 hQ (Eq.trans ?_ hm)⟩
  have hb : (operatorSections W₁).map p (resHom M.obj inf_le_right b) = 0 :=
    congr((operatorSections W₁).map $hp b)
  have ha : (operatorSections W₁).map (timesSectionHom h₀ h₀ le_rfl a) τ =
      τ • resHom M.obj inf_le_left a := by
    refine (timesSection_apply le_rfl a τ).trans ?_
    rw [ringRes_self]
    rfl
  refine Eq.trans ?_ ((map_add ((operatorSections W₁).map p).hom _ _).trans
    ((congrArg (_ + ·) hb).trans (add_zero _))).symm
  exact congrArg ((operatorSections W₁).map p) ((congrArg _ hx).trans ha)

/-- **Extensions of a glued module** vanish in degrees above one, and in degree one if the sections
over the overlap come from both opens. -/
theorem ext_glued_eq_zero [HasExt.{w} (DModule X)] (h : W₀ ⊔ W₁ = ⊤) (hτ : τ * σ = 1)
    (hσ : IsUnit σ) {n : ℕ} (hM : n = 0 → ∀ m : M.obj.val.obj (op (W₀ ⊓ W₁)), ∃ a b,
      τ • resHom M.obj inf_le_left a + resHom M.obj inf_le_right b = m)
    (e : Ext (glued h₀ h₁ σ) M (n + 1)) : e = 0 := by
  obtain ⟨x₀, -, hx₀⟩ := exists_generator_fst h₀ h₁ (σ := σ)
  obtain ⟨x₁, -, hx₁⟩ := exists_generator_snd h₀ h₁ hτ hσ
  have := projective_openSections h₀ hx₀
  have := projective_openSections h₁ hx₁
  have hf : IsIso ((openSections h₀).map (extendUnit h₀ M)) := by
    have := isIso_operatorSections_extendUnit h₀ M le_rfl
    exact inferInstanceAs (IsIso ((operatorsModulesEquiv h₀).functor.map _))
  have hK : IsZero ((openSections h₀).obj (kernel (extendUnit h₀ M))) :=
    (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (openSections h₀) _)
  have hC : IsZero ((openSections h₀).obj (cokernel (extendUnit h₀ M))) :=
    (isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso (openSections h₀) _)
  have hE := isIso_unit_of_hasSectionsOn h₀ (B := (extendAffine h₀).obj M)
    (hasSectionsOn_extendFromOpen _)
  have hK' := isIso_unit_of_isZero h₀ h₁ h hK
  have hC' := isIso_unit_of_isZero h₀ h₁ h hC
  refine ext_eq_zero_of_kernel_cokernel (f := extendUnit h₀ M) (fun _ e => ?_) (fun _ e => ?_)
    (fun _ e => ?_) (fun hn c => ?_) e
  · exact ext_eq_zero_of_isIso_unit h₁ hK' e
  · exact ext_eq_zero_of_isIso_unit h₀ hE e
  · exact ext_eq_zero_of_isIso_unit h₁ hC' e
  · exact exists_lift_of_sections h₀ h₁ hτ hσ (hM hn) (cokernel.condition _) hC' c

end SatakeTheory.CoarseFunctor

end
