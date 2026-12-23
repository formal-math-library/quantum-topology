import Canon.Lemmas.LanglandsTheory.DetRatio.InclusionClasses
import Canon.Lemmas.MainEquivalence.RootRatio.ScalarLaws

/-!
# Scalars of maps of determinant lines in another generator on the disc

The frames on the disc are read in a generator of the line bundle that twists the bundles.  In
another generator the scalars are those of the frames multiplied by the quotient.

## Main results

* `MainEquivalence.RootRatio.IsFrameScalar.twist`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)}
  {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)} {T T' : DiscTwist c g} {E F G : c.Side}
  {V : FDComod.{u, u} k H} {M M₁ M₂ p q : ℕ} {W : (testScheme R).left.affineOpens}

variable (c) in
/-- The functions on the whole disc. -/
abbrev DiscFunctions : CommRingCat.{u} :=
  Γ(c.D.left, (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).1)

variable (c) in
/-- Their restriction to an open of the disc. -/
def wholeRes (A : c.D.left.Opens) : DiscFunctions c →+* Γ(c.D.left, A) :=
  resDisc c fun _ _ => _root_.trivial

/-- Restrictions restrict. -/
theorem resDisc_wholeRes {A B : c.D.left.Opens} (h : B ≤ A) (η : DiscFunctions c) :
    resDisc c h (wholeRes c A η) = wholeRes c B η := by
  simp only [resDisc, wholeRes, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Restrictions restrict, in the sheaf of functions. -/
theorem map_wholeRes {A B : c.D.left.Opens} (h : B ≤ A) (η : DiscFunctions c) :
    c.D.left.presheaf.map (homOfLE h).op (wholeRes c A η) = wholeRes c B η :=
  resDisc_wholeRes h η

variable (T T') in
/-- A function on the disc is the quotient of two generators. -/
def DiscTwist.IsQuotient (η : DiscFunctions c) : Prop :=
  T'.unit₀ = wholeRes c _ η * T.unit₀ ∧ T'.unit₁ = wholeRes c _ η * T.unit₁

/-- The value in another generator. -/
theorem discValue_mul {U : X.left.Opens} (η : DiscFunctions c) (e : Γ(c.D.left, discOver c U))
    (s : Γ(bundle F V, box X.hom (testScheme R) U W.1)) :
    discValue F V (wholeRes c _ η * e) W.1 s =
      wholeRes c (c.j.left ⁻¹ᵁ box X.hom (testScheme R) U W.1) η • discValue F V e W.1 s := by
  rw [discValue_apply, discValue_apply, map_mul, mul_smul, resDisc_wholeRes]

/-- The class of a pair in another generator. -/
theorem IsTwistedClass.mul {η : DiscFunctions c} (h : T.IsQuotient T' η)
    {p : Γ(bundle F V, box X.hom (testScheme R) U₀.1 W.1) ×
      Γ(bundle F V, box X.hom (testScheme R) U₁.1 W.1)}
    {n : Γ(F.Q.associatedBundle V, (discBase c W).1)} (hn : IsTwistedClass E M T p n) :
    IsTwistedClass E M T' p (wholeRes c (discBase c W).1 η • n) := by
  refine ⟨?_, ?_⟩
  · rw [h.1, discValue_mul, Scheme.Modules.res_smul, map_wholeRes, ← smul_sub]
    exact Submodule.smul_mem _ _ hn.1
  · rw [h.2, discValue_mul, Scheme.Modules.res_smul, map_wholeRes, ← smul_sub]
    exact Submodule.smul_mem _ _ hn.2

variable [IsSeparated X.hom] {hcov : U₀.1 ⊔ U₁.1 = ⊤} {hF : E.IsLattice F V M M₁}
  {hG : E.IsLattice G V M M₂} {L : StackLine (bunStack X (hopfGroup k H))} {ev : TwistedEval V g L}
  {v : Fin p → SideSections F V} {u : Fin q → SideSections G V}
  {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)} {t : R}

variable (hcov hF W) in
/-- The classes in two generators correspond by multiplication. -/
theorem exists_twistEquiv {η : DiscFunctions c} (h : T.IsQuotient T' η) :
    ∃ ε : ClassModule c E F V M W ≃ₗ[Γ((testScheme R).left, W.1)] ClassModule c E F V M W,
      (∀ x, (twistedClasses T' hcov hF).cls x = ε ((twistedClasses T hcov hF).cls x)) ∧
      ∀ s : SideSections F V, ε (frameClass E M W s) = frameClass E M W (η • s) := by
  obtain ⟨ε, hε⟩ := exists_classesEquiv (twistedClasses (W := W) T hcov hF)
    (twistedClasses T' hcov hF)
  refine ⟨ε, hε, fun s => ?_⟩
  obtain ⟨x, hx⟩ := (twistedClasses (W := W) T hcov hF).surjective (frameClass E M W s)
  rw [← hx, ← hε]
  obtain ⟨n, hn⟩ := exists_isTwistedClass T hcov hF x
  have e := (twistedClass_eq T hcov hF x hn).symm.trans hx
  rw [frameClass, ← sub_eq_zero, ← map_sub, classMk_eq_zero] at e
  refine (twistedClass_eq T' hcov hF x (hn.mul h)).trans ?_
  rw [frameClass, Scheme.Modules.res_smul, ← sub_eq_zero, ← map_sub, classMk_eq_zero]
  have e' := Submodule.smul_mem _ (wholeRes c (discBase c W).1 η) e
  rw [smul_sub] at e'
  exact e'

/-- The map of determinant lines in another generator. -/
theorem classLine_twist {η : DiscFunctions c} (h : T.IsQuotient T' η)
    {β δ : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W)}
    (hβ : IsClassBasis E M v β) (hδ : IsClassBasis E M (fun i => η • v i) δ) (ω) :
    classLine (twistedClasses T' hcov hF) δ ω = classLine (twistedClasses T hcov hF) β ω := by
  refine (exists_twistEquiv W hcov hF h).elim fun ε hε => ?_
  have e : δ = β.map ε := Basis.eq_of_apply_eq fun i => by
    rw [hδ, Basis.map_apply, hβ, hε.2]
  rw [e]
  exact classLine_congr (twistedClasses T hcov hF) β (twistedClasses T' hcov hF) ε hε.1 ω

/-- **In another generator the scalars are those of the multiplied frames.** -/
theorem IsFrameScalar.twist {η : DiscFunctions c} (h : T.IsQuotient T' η) (hv : IsFrame E M v)
    (hu : IsFrame E M u) (hs : IsFrameScalar T hcov hF hG ev v u a t) :
    IsFrameScalar T' hcov hF hG ev (fun i => η • v i) (fun i => η • u i) a t :=
  fun W δ δ' hδ hδ' => by
    obtain ⟨β, hβ⟩ := hv W
    obtain ⟨β', hβ'⟩ := hu W
    refine isScalarAt_iff.2 fun r x => ?_
    have e₁ : frameValue T' hcov hF ev δ r x = frameValue T hcov hF ev β r x :=
      congrArg (fun z => z.1 r) (classLine_twist (hcov := hcov) (hF := hF) h hβ hδ
        (ev.eval (sidePoint F) W x))
    have e₂ : frameValue T' hcov hG ev δ' r (a x) = frameValue T hcov hG ev β' r (a x) :=
      congrArg (fun z => z.1 r) (classLine_twist (hcov := hcov) (hF := hG) h hβ' hδ'
        (ev.eval (sidePoint G) W (a x)))
    rw [e₁, e₂]
    exact isScalarAt_iff.1 (hs W β β' hβ hβ') r x

end MainEquivalence.RootRatio

end
