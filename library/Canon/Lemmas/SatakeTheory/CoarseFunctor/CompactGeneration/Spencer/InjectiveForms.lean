import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeForms
import Canon.Lemmas.ClassicalLanglands.DeRham.Coregular
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamFrame
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.OperatorExtension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeCoordinates

/-!
# Forms with values in injective modules over the operators

Let `S → C` be a smooth map of smooth algebras over a field `k` of characteristic zero and `h` a Lie
ring of derivations of `C` over `S` whose extension of scalars are all of them.  Closed forms of
positive degree on `h` with values in an injective module over the operators of `C` are exact: the
cohomology of `h` is derived from the functor of elements killed by the derivations over `S`.

Near each prime there are coordinates, whose derivations are a regular sequence on the right of the
operators, so they are coregular on injective modules.  An injective module is a retract of a
product of injective modules over localisations.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.exists_smul_eq_of_injective`: injective modules are coregular.
* `SatakeTheory.CoarseFunctor.Spencer.exists_diff_eq_of_injective`: closed forms are exact.
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands DerivedGeometry KaehlerDifferential
open ClassicalLanglands.SixOperations.RightQuotient
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Spencer

/-- **Injective modules are coregular**: if right multiplications by commuting elements form a
regular sequence on a ring, each of the elements maps the joint kernel of the earlier ones in an
injective module onto itself. -/
theorem exists_smul_eq_of_injective {D : Type u} [Ring D] {d : ℕ} {a : Fin d → D}
    (hc : ∀ i i', Commute (a i) (a i')) (ha : SixOperations.RightQuotient.IsRightRegular a)
    (J : ModuleCat.{u} D) [Injective J] (l : Fin d) (x : J) (hx : ∀ i < l, a i • x = 0) :
    ∃ y : J, (∀ i < l, a i • y = 0) ∧ a l • y = x := by
  let f : ModuleCat.of D (D ⧸ leftIdeal a l) ⟶ ModuleCat.of D (D ⧸ leftIdeal a l) :=
    ModuleCat.ofHom (mulRight a hc l l)
  have : Mono f := (ModuleCat.mono_iff_injective f).2 (injective_mulRight a hc (ha l))
  let g : ModuleCat.of D (D ⧸ leftIdeal a l) ⟶ J := ModuleCat.ofHom <|
    (leftIdeal a l).liftQ (LinearMap.toSpanSingleton D J x) <| Submodule.span_le.2 <| by
      rintro _ ⟨i, hi, rfl⟩
      exact hx i hi
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Injective.comp_factorThru g f))
    (Submodule.Quotient.mk 1)
  have hφ (i : Fin d) : a i • (Injective.factorThru g f).hom (Submodule.Quotient.mk 1) =
      (Injective.factorThru g f).hom (Submodule.Quotient.mk (a i)) := by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  refine ⟨(Injective.factorThru g f).hom (Submodule.Quotient.mk 1), fun i hi => ?_, ?_⟩
  · have h₀ : (Submodule.Quotient.mk (a i) : D ⧸ leftIdeal a l) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, hi, rfl⟩)
    exact (hφ i).trans ((congrArg _ h₀).trans (map_zero _))
  · rw [hφ]
    refine Eq.trans (congrArg (Injective.factorThru g f).hom ?_) (h.trans (one_smul D x))
    exact congrArg Submodule.Quotient.mk (one_mul (a l)).symm

section Local

open SatakeTheory.CoarseFunctor.Point DeRhamForm

variable {k S B : Type u} [Field k] [CharZero k] [CommRing S] [CommRing B] [Algebra k S]
  [Algebra k B] [Algebra S B] [IsScalarTower k S B] {r n : ℕ} (d : CoordinateSystem S B (Fin r))
  (c : CoordinateSystem k B (Fin n)) {e : Fin r → Fin n} (he : Function.Injective e)
  (hde : ∀ l b, c.deriv (e l) b = d.deriv l b) (J : ModuleCat.{u} (differentialOperators k B))
  [Injective J]

include he hde in
/-- Closed forms along a smooth map with coordinates, with values in an injective module over the
operators, are exact. -/
theorem exists_diff_eq_of_coordinates {p : ℕ}
    {θ : Derivation S B B [⋀^Fin (p + 1)]→ₗ[B] (relativeAction k S B).Connection J}
    (hθ : diff (p + 1) θ = 0) : ∃ η, diff p η = θ := by
  have hd (l : Fin r) : derivationBasis d.basis l = d.deriv l :=
    Derivation.ext fun b => derivationBasis_apply _ _ _
  have hop (l : Fin r) : c.derivOperator (e l) = relativeOperator k S B (d.deriv l) :=
    Subtype.ext (LinearMap.ext fun b => hde l b)
  refine exists_diff_eq_of_coregular (derivationBasis d.basis) (fun i j => ?_)
    (fun l x hx => ?_) θ hθ
  · rw [hd, hd]
    exact Derivation.ext fun b => Derivation.commutator_apply b |>.trans
      (sub_eq_zero.2 (d.deriv_commute i j b))
  · have hlie (i : Fin r) (y : (relativeAction k S B).Connection J) :
        ⁅derivationBasis d.basis i, y⁆ = c.derivOperator (e i) • y := by
      rw [hd, hop]
      rfl
    simp only [hlie] at hx ⊢
    exact exists_smul_eq_of_injective (commute_ops c.differentialFrame e)
      (isRightRegular_op c.differentialFrame e he) J l x hx

variable {h : Type u} [LieRing h] [Module k h] [LieRingModule h k] [LieRinehartRing k h]
  {ρ : FieldAction k h (differentialOperators k B)}
  (hρ : ∀ a, ρ.coeff a = algebraMap k (differentialOperators k B) a)
  {g : h →ₗ[k] Derivation S B B} (hg : ∀ y, ρ.field y = relativeOperator k S B (g y)) {m : ℕ}
  (b : Module.Basis (Fin m) k h) (b' : Module.Basis (Fin m) B (Derivation S B B))
  (hb : ∀ i, b' i = g (b i))

include he hde hρ hg hb in
/-- Closed forms on a Lie ring of derivations along a smooth map with coordinates, with values in an
injective module over the operators, are exact. -/
theorem exists_diff_eq_of_constant {p : ℕ} {θ : h [⋀^Fin (p + 1)]→ₗ[k] ρ.Connection J}
    (hθ : diff (p + 1) θ = 0) : ∃ η, diff p η = θ := by
  let N := (relativeAction k S B).Connection J
  let : Module k N := Module.compHom N (algebraMap k B)
  have : IsScalarTower k B N := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let f : ρ.Connection J ≃ₗ[k] N :=
    { AddEquiv.refl J with
      map_smul' := fun a x => congrArg (fun P : differentialOperators k B => P • (x : J))
        ((hρ a).trans ((mulOperator (k := k) (A := B)).commutes a).symm) }
  have hgl (x y : h) : g ⁅x, y⁆ = ⁅g x, g y⁆ := Derivation.ext fun a => by
    have e := ρ.field_lie x y
    rw [hg, hg, hg] at e
    exact LinearMap.congr_fun (congrArg Subtype.val
      (e.trans ((relativeAction k S B).field_lie (g x) (g y)).symm)) a
  have hf (x : h) (n : ρ.Connection J) : f ⁅x, n⁆ = ⁅g x, f n⁆ :=
    congrArg (fun P : differentialOperators k B => P • (n : J)) (hg x)
  obtain ⟨η, hη⟩ := exists_diff_eq_of_coordinates d c he hde J
    (θ := extendForm f.toLinearMap b b' θ) (by
      rw [← extendForm_diff g f.toLinearMap b b' hb hgl hf, hθ, map_zero])
  let η' := f.symm.toLinearMap.compAlternatingMap (pullForm g η)
  refine ⟨η', AlternatingMap.ext fun v => f.injective ?_⟩
  refine (diff_map f.toLinearMap.toAddMonoidHom g hgl hf p η' η
    (fun v => f.apply_symm_apply (η fun i => g (v i))) v).trans ?_
  rw [hη]
  exact extendForm_apply g f.toLinearMap b b' hb θ v

end Local

section Global

open SatakeTheory.CoarseFunctor.Point DeRhamForm

variable {k S C h : Type u} [Field k] [CharZero k] [CommRing S] [Algebra k S] [Algebra.Smooth k S]
  [CommRing C] [Algebra k C] [Algebra S C] [IsScalarTower k S C] [Algebra.Smooth S C]
  [LieRing h] [Module k h] [FiniteDimensional k h] [LieRingModule h k] [LieRinehartRing k h]
  {ρ : FieldAction k h (differentialOperators k C)}
  (hρ : ∀ a, ρ.coeff a = algebraMap k (differentialOperators k C) a)
  {κ : h →ₗ[k] Derivation S C C} (hκ : IsBaseChange C κ)
  (hρκ : ∀ y, ρ.field y = relativeOperator k S C (κ y))
  (I : ModuleCat.{u} (differentialOperators k C)) [Injective I]

include hρ hκ hρκ in
/-- **Forms with values in an injective module over the operators.**  Let the derivations of `C`
over `S` be the extension of scalars of a Lie ring `h` of them.  Closed forms of positive degree on
`h` with values in an injective module over the operators of `C` are exact. -/
theorem exists_diff_eq_of_injective {p : ℕ} {θ : h [⋀^Fin (p + 1)]→ₗ[k] ρ.Connection I}
    (hθ : diff (p + 1) θ = 0) : ∃ η, diff p η = θ := by
  have : Algebra.Smooth k C := .comp k S C
  choose f hf H using fun p : PrimeSpectrum C =>
    exists_relative_coordinates (k := k) (S := S) p.asIdeal
  have (i : PrimeSpectrum C) : Algebra.FormallyEtale C (Localization.Away (f i)) :=
    .of_isLocalization (Submonoid.powers (f i))
  obtain ⟨J, hJ, u, r, hu, hr, hru⟩ := exists_retraction (k := k)
    (S := fun p : PrimeSpectrum C => Localization.Away (f p)) (eq_zero_of_forall_tmul_eq_zero hf) I
  let ρ' (i : PrimeSpectrum C) :
      FieldAction k h (differentialOperators k (Localization.Away (f i))) :=
    mapRing ρ (extendOperator k C (Localization.Away (f i)))
  let U (i : PrimeSpectrum C) : ρ.Connection I →ₗ[k] (ρ' i).Connection (J i) :=
    { toFun := fun x => (ρ' i).toConnection (u i (ρ.toConnection.symm x))
      map_add' := fun x y => by simp
      map_smul' := fun a x => hu i (ρ.coeff a) x }
  have hloc (i : PrimeSpectrum C) : ∃ η, diff p η = (U i).compAlternatingMap θ := by
    obtain ⟨r, n, d, c, e, he, hde, -⟩ := H i (Localization.Away (f i))
    obtain ⟨g, b', hb, hg⟩ := exists_basis_localization (Submonoid.powers (f i))
      (Localization.Away (f i)) hκ (Module.finBasis k h)
    have := hJ i
    refine exists_diff_eq_of_constant d c he hde (J i) (ρ := ρ' i) (fun a => ?_) (fun y => ?_)
      (Module.finBasis k h) b' hb (AlternatingMap.ext fun v => ?_)
    · exact (congrArg _ (hρ a)).trans (extendOperator_eq fun c =>
        ((IsScalarTower.toAlgHom k C (Localization.Away (f i))).toLinearMap.map_smul a c).symm)
    · exact (congrArg _ (hρκ y)).trans (extendOperator_eq fun c => hg y c)
    · refine (diff_map (U i).toAddMonoidHom id (fun _ _ => rfl) (fun y x => hu i (ρ.field y) x)
        (p + 1) θ ((U i).compAlternatingMap θ) (fun _ => rfl) v).symm.trans ?_
      rw [hθ]
      exact map_zero (U i)
  choose η hη using hloc
  let _ (i : PrimeSpectrum C) : Module (differentialOperators k C) (J i) :=
    Module.compHom (J i) (extendOperator k C (Localization.Away (f i)))
  let η' : h [⋀^Fin p]→ₗ[k] ρ.Connection (∀ i, J i) :=
    { toFun := fun v i => η i v
      map_update_add' := fun v j x y => funext fun i => (η i).map_update_add v j x y
      map_update_smul' := fun v j a x => funext fun i => (η i).map_update_smul v j a x
      map_eq_zero_of_eq' := fun v j j' h h' => funext fun i => (η i).map_eq_zero_of_eq v h h' }
  let R : ρ.Connection (∀ i, J i) →ₗ[k] ρ.Connection I :=
    { toFun := fun x => r x
      map_add' := fun x y => map_add r x y
      map_smul' := fun a x => hr (ρ.coeff a) x }
  refine ⟨R.compAlternatingMap η', AlternatingMap.ext fun v => ?_⟩
  refine (diff_map R.toAddMonoidHom id (fun _ _ => rfl) (fun y x => hr (ρ.field y) x) p η'
    (R.compAlternatingMap η') (fun _ => rfl) v).symm.trans ?_
  refine Eq.trans (congrArg R (funext fun i => ?_)) (hru (θ v))
  exact (diff_map (N := ρ.Connection (∀ i, J i)) (N' := (ρ' i).Connection (J i))
    (Pi.evalAddMonoidHom (fun i => (J i : Type u)) i) id (fun _ _ => rfl) (fun _ _ => rfl) p η'
    (η i) (fun _ => rfl) v).trans (DFunLike.congr_fun (hη i) v)

end Global

end SatakeTheory.CoarseFunctor.Spencer
