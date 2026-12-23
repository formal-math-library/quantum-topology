import Canon.Lemmas.ClassicalLanglands.DModule.Inequality
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Morphism
import Canon.Lemmas.LanglandsStatement.DualResolution
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.ExtensionByZero.ChartCokernel
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.AffineSpaceSupport

/-!
# The dual of a holonomic module on an affine chart

Let `U` be an affine open whose coordinates identify its functions with polynomials and `M` a
holonomic D-module. Then there is a chart module `N` on `U` such that the sections of `M` and `N`,
as modules over the Weyl algebra, the latter turned into a right module, have projective
resolutions of length `n` dual to each other in complementary degrees. This is the datum asked by
`Semipurity.subsingleton_ext_attractingSubspace`.

## Main results

* `DifferentialFrame.exists_of_ringEquiv`: frames transport along ring isomorphisms.
* `Semipurity.exists_dual_chartModule`.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SatakePackage.LanglandsStatement Monodromic

noncomputable section

namespace SatakePackage.DifferentialFrame

open _root_.DifferentialFrame

variable {R : Type u} {D E : Type v} [CommRing R] [Ring D] [Ring E] {n : ℕ}

/-- A frame transported along an isomorphism of rings, with the same derivations. -/
theorem exists_of_ringEquiv (Φ : DifferentialFrame R D n) (e : E ≃+* D) :
    ∃ Ψ : DifferentialFrame R E n, (∀ f, e (Ψ.coeff f) = Φ.coeff f) ∧
      (∀ i, e (Ψ.op i) = Φ.op i) ∧ Ψ.der = Φ.der := by
  let c : R →+* E := e.symm.toRingHom.comp Φ.coeff
  let o : Fin n → E := fun i => e.symm (Φ.op i)
  have ho : ∀ i j, Commute (o i) (o j) := fun i j => (Φ.op_commute i j).map e.symm
  have hnf : ∀ s, normalFormHom c o ho s = e.symm (Φ.nf s) := fun s => by
    induction s using MvPolynomial.induction_on' with
    | monomial α a =>
      rw [nf_monomial, map_mul]
      refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans (congrArg (c a * ·) ?_)
      change evalCommuting o ho _ = e.symm (evalCommuting Φ.op Φ.op_commute _)
      have h : evalCommuting o ho =
          e.symm.toRingHom.toIntAlgHom.comp (evalCommuting Φ.op Φ.op_commute) :=
        MvPolynomial.algHom_ext fun i => by simp [evalCommuting, o]
      rw [h]
      rfl
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  refine ⟨⟨c, Φ.der, o, ho, fun i f => ?_, ?_⟩, fun f => e.apply_symm_apply _,
    fun i => e.apply_symm_apply _, rfl⟩
  · simp only [c, o, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← map_mul, ← map_add, Φ.op_coeff]
  · rw [funext hnf]
    exact e.symm.bijective.comp Φ.nf.bijective

end SatakePackage.DifferentialFrame

namespace SatakePackage.Semipurity

open SatakePackage

section Frame

variable {k R D : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [IsNoetherianRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {w : WeylAlgebra k (Fin n) →+* D} (hw : Function.Bijective w) (hΦ : Φ.IsCoordinate k)
  (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
    IsRegularLocalRing (Localization.AtPrime P))
  (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
    (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))

/-- A module finitely generated after turning sides is finitely generated. -/
theorem finite_of_leftToRight (hw : Function.Bijective w) {L : ModuleCat.{u} D}
    (hL : Module.Finite (WeylAlgebra k (Fin n))ᵐᵒᵖ
      (Weyl.leftToRight.obj ((ModuleCat.restrictScalars w).obj L))) : Module.Finite D L := by
  let τ : (WeylAlgebra k (Fin n))ᵐᵒᵖ →+* D :=
    w.comp (WeylAlgebra.principalAntiautomorphism k (Fin n)).toRingEquiv.toRingHom
  have : RingHomSurjective τ :=
    ⟨hw.surjective.comp (WeylAlgebra.principalAntiautomorphism k (Fin n)).surjective⟩
  let f : Weyl.leftToRight.obj ((ModuleCat.restrictScalars w).obj L) →ₛₗ[τ] L :=
    { toFun := fun y => y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective f fun y => ⟨y, rfl⟩

include hw hΦ hreg hdim in
/-- A module with small characteristic variety over operators isomorphic to a Weyl algebra has a
dual module, with resolutions over the Weyl algebra dual to each other. -/
theorem exists_dual_restrictScalars {C : Type w} [Category.{v} C] {G : C ⥤ ModuleCat.{u} D}
    {P : C → Prop}
    (hG : ∀ L : ModuleCat.{u} D, Module.Finite D L → ∃ N, P N ∧ Nonempty (G.obj N ≅ L))
    {M : ModuleCat.{u} D} (hM : Φ.HasCharDimLE M n) :
    ∃ (N : C) (_ : P N) (S : ProjectiveResolution ((ModuleCat.restrictScalars w).obj M))
      (S' : ProjectiveResolution
        (Weyl.leftToRight.obj ((ModuleCat.restrictScalars w).obj (G.obj N))))
      (θ : ∀ p q : ℕ, p + q = n → (S'.complex.X q ≃ₗ[(WeylAlgebra k (Fin n))ᵐᵒᵖ]
        (S.complex.X p →ₗ[WeylAlgebra k (Fin n)] WeylAlgebra k (Fin n)))),
      (∀ p, Module.Finite (WeylAlgebra k (Fin n)) (S.complex.X p)) ∧
      IsZero (S.complex.X (n + 1)) ∧
      (∀ (p q : ℕ) (h : p + (q + 1) = n) (h' : p + 1 + q = n) (x : S'.complex.X (q + 1)),
        θ (p + 1) q h' ((S'.complex.d (q + 1) q).hom x) =
          dualPrecomp (S.complex.d (p + 1) p).hom (θ p (q + 1) h x)) ∧
      IsZero (S'.complex.X (n + 1)) := by
  obtain ⟨e, rfl⟩ : ∃ e : WeylAlgebra k (Fin n) ≃+* D, e.toRingHom = w :=
    ⟨RingEquiv.ofBijective w hw, rfl⟩
  obtain ⟨Ψ, hc, ho, hder⟩ := Φ.exists_of_ringEquiv e
  have hΨ : Ψ.IsCoordinate k :=
    ⟨fun i r => by rw [hder]; exact hΦ.der_algebraMap i r, by rw [hder]; exact hΦ.span_eq_top⟩
  let : Module (WeylAlgebra k (Fin n)) M := Module.compHom M e.toRingHom
  have hMW : Ψ.HasCharDimLE ((ModuleCat.restrictScalars e.toRingHom).obj M) n :=
    DifferentialFrame.HasCharDimLE.of_ringEquiv (Φ := Ψ) (M := M) e hc ho (fun _ _ => rfl) hM
  obtain ⟨M', hM', S, S', θ, hfin, hS, hθ, hzero⟩ := hMW.exists_dual_resolutions hΨ hreg hdim
  obtain ⟨L, ⟨i⟩⟩ := Weyl.exists_leftToRight_iso M'
  let i' : Weyl.leftToRight.obj ((ModuleCat.restrictScalars e.toRingHom).obj
      ((ModuleCat.restrictScalars e.symm.toRingHom).obj L)) ≅ M' :=
    Weyl.leftToRight.mapIso ((ModuleCat.restrictScalarsComp' _ _ (RingHom.id _)
      (RingHom.ext fun a => (e.symm_apply_apply a).symm)).symm.app L ≪≫
        (ModuleCat.restrictScalarsId' _ rfl).app L) ≪≫ i
  have : Module.Finite (WeylAlgebra k (Fin n))ᵐᵒᵖ M' := hM'.1
  obtain ⟨N, hN, ⟨j⟩⟩ := hG _ (finite_of_leftToRight e.bijective
    (Module.Finite.equiv i'.toLinearEquiv.symm))
  let ι := i'.symm ≪≫ Weyl.leftToRight.mapIso
    ((ModuleCat.restrictScalars e.toRingHom).mapIso j.symm)
  exact ⟨N, hN, S, { complex := S'.complex, π := S'.π ≫ (ChainComplex.single₀ _).map ι.hom },
    θ, hfin, hS, hθ, hzero⟩

end Frame

section Equality

variable {D : Type u}

theorem hasCharDimLE_frameOfEq {R : Type u} [CommRing R] {n : ℕ} {r' r : Ring D}
    {Φ : @DifferentialFrame R D _ r' n} {M : Type v} [AddCommGroup M]
    {m' : @Module D M r'.toSemiring _} {d : ℕ}
    (hM : @DifferentialFrame.HasCharDimLE R D _ r' n Φ M _ m' d) (h : r' = r)
    {m : @Module D M r.toSemiring _}
    (hm : ∀ P x, @HSMul.hSMul D M M (@instHSMul D M m'.toSMul) P x =
      @HSMul.hSMul D M M (@instHSMul D M m.toSMul) P x) : (frameOfEq h Φ).HasCharDimLE M d := by
  subst h
  obtain rfl : m' = m := Module.ext' _ _ hm
  exact hM

/-- A module, over an equal ring structure. -/
@[instance_reducible]
def moduleOfEq {r : Semiring D} {N : Type v} [AddCommMonoid N] (m : Module D N) {r' : Semiring D}
    (h : r' = r) : Module D N where
  smul := m.smul
  one_smul := by subst h; exact m.one_smul
  mul_smul := by subst h; exact m.mul_smul
  smul_zero := m.smul_zero
  smul_add := m.smul_add
  add_smul := by subst h; exact m.add_smul
  zero_smul := by subst h; exact m.zero_smul

theorem finite_moduleOfEq {r : Semiring D} {N : Type v} [AddCommMonoid N] {m : Module D N}
    (hN : Module.Finite D N) {r' : Semiring D} (h : r' = r) :
    @Module.Finite D N r' _ (moduleOfEq m h) := by
  subst h
  exact hN

theorem exists_fun_of_linearEquiv [Semiring D] {A B : Type v} [AddCommMonoid A] [AddCommMonoid B]
    {_ : Module D A} {_ : Module D B} (E : A ≃ₗ[D] B) : ∃ f : A → B, Function.Bijective f ∧
      (∀ x y, f (x + y) = f x + f y) ∧ ∀ (P : D) x, f (P • x) = P • f x :=
  ⟨E, E.bijective, E.map_add, E.map_smul⟩

theorem nonempty_iso_of_bijective [Ring D] {A B : ModuleCat.{v} D} (f : A → B)
    (hf : Function.Bijective f) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (P : D) x, f (P • x) = P • f x) : Nonempty (A ≅ B) :=
  ⟨(LinearEquiv.ofBijective { toFun := f, map_add' := hadd, map_smul' := hsmul } hf).toModuleIso⟩

end Equality

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

theorem hasCharDimLE_sections {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) : (coordinateFrame X hU c).HasCharDimLE ((sectionsAt U).obj M) n :=
  hasCharDimLE_frameOfEq ((isHolonomicDModule_iff.1 hM).2 ⟨U, hU⟩ n c) (sections_ring_eq X U)
    (m := ((sectionsAt U).obj M).isModule) fun _ _ => rfl

include hU c in
theorem exists_isChartModule_iso [IsNoetherianRing Γ(X.left, U)]
    (L : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))
    (hL : Module.Finite ((differentialOperatorSheaf X).obj.obj (op U)) L) :
    ∃ N : SheafOfModules.{u} (differentialOperatorSheaf X), IsChartModule U N ∧
      Nonempty ((sectionsAt U).obj N ≅ L) := by
  let := moduleOfEq L.isModule (sections_semiring_eq X U)
  obtain ⟨N, hN, ⟨E⟩⟩ := @exists_isChartModule_linearEquiv k _ _ X U _ hU
    (isNoetherianRing_differentialOperatorsOn U hU c) L _ this (finite_moduleOfEq hL _)
  obtain ⟨f, hf, hadd, hsmul⟩ := exists_fun_of_linearEquiv E
  exact ⟨N, hN, nonempty_iso_of_bijective (A := (sectionsAt U).obj N) f hf hadd hsmul⟩

variable (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))

include hpoly in
/-- The sections on the chart of a module with small characteristic variety have a dual chart
module, with resolutions over the Weyl algebra dual to each other. -/
theorem exists_dual_chartModule {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) :
    ∃ (N : SheafOfModules.{u} (differentialOperatorSheaf X)) (_ : IsChartModule U N)
      (R : ProjectiveResolution ((weylRestrict hU c).obj ((sectionsAt U).obj M)))
      (R' : ProjectiveResolution
        (Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N))))
      (θ : ∀ p q : ℕ, p + q = n → (R'.complex.X q ≃ₗ[(WeylAlgebra k (Fin n))ᵐᵒᵖ]
        (R.complex.X p →ₗ[WeylAlgebra k (Fin n)] WeylAlgebra k (Fin n)))),
      (∀ p, Module.Finite (WeylAlgebra k (Fin n)) (R.complex.X p)) ∧
      IsZero (R.complex.X (n + 1)) ∧
      (∀ (p q : ℕ) (h : p + (q + 1) = n) (h' : p + 1 + q = n) (x : R'.complex.X (q + 1)),
        θ (p + 1) q h' ((R'.complex.d (q + 1) q).hom x) =
          dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) h x)) ∧
      IsZero (R'.complex.X (n + 1)) := by
  have := smooth_sections (k := k) hU
  have : IsNoetherianRing Γ(X.left, U) := isNoetherianRing_sections hU
  have : IsRegularRing Γ(X.left, U) := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  have hΦ := isCoordinate_differentialFrameOn hU c
  exact exists_dual_restrictScalars (Φ := coordinateFrame X hU c)
    (weylSections_bijective hU c hpoly)
    ⟨hΦ.der_algebraMap, hΦ.span_eq_top⟩ (fun P _ => inferInstance)
    (fun P _ => c.height_add_ringKrullDim_quotient_mvPolynomial P)
    (exists_isChartModule_iso hU c) (hasCharDimLE_sections hU c hM)

end SatakePackage.Semipurity
