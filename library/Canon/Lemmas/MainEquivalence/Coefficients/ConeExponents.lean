import Canon.Lemmas.MainEquivalence.Coefficients.ConeHomology
import Canon.Lemmas.MainEquivalence.Coefficients.LineKernel
import Canon.Lemmas.MainEquivalence.VacuumFibre.IntegralExponents

/-!
# Complexes with integral exponents

Let `e` be an element of a ring `D`. A complex of modules over `D` has integral exponents for `e`
if each vector in its cohomology is killed by a product of elements `e - n`, where the `n` are
integers.

## Main definitions and results

* `SatakeTheory.MainEquivalence.integralExponents`: these complexes.
* `SatakeTheory.MainEquivalence.integralExponents_coneDerived`: cones of a scalar.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits DerivedGeometry DerivedCategory

namespace SatakeTheory.MainEquivalence

variable {D D' : Type u} [Ring D] [Ring D'] {ρ : D' →+* D} {q z : D} {e : D'} {m : ℤ}

namespace HasExponents

variable {U V W : Type*} [AddCommGroup U] [Module D U] [AddCommGroup V] [Module D' V]
  [AddCommGroup W] [Module D W]

/-- Exponents can be seen after an injective map. -/
theorem of_smul {f : V →+ W} {e' : D} (hf : ∀ y, f (e • y) = e' • f y)
    (hf' : Function.Injective f) {x : V}
    (H : HasExponents .univ (Module.toModuleEnd ℤ W e') (f x)) :
    HasExponents .univ (Module.toModuleEnd ℤ V e) x :=
  H.of_map (f := f.toIntLinearMap) 0 (fun y => by rw [zero_smul, add_zero]; exact hf y)
    (fun _ _ => Set.mem_univ _) hf'

/-- Isomorphic modules have the same exponents. -/
theorem of_iso {V W : ModuleCat.{u} D} (i : V ≅ W) {e : D} {x : V}
    (H : HasExponents .univ (Module.toModuleEnd ℤ W e) (i.hom x)) :
    HasExponents .univ (Module.toModuleEnd ℤ V e) x :=
  H.of_smul (f := i.hom.hom.toAddMonoidHom) (i.hom.hom.map_smul e) i.toLinearEquiv.injective

/-- The exponents of an extension of a kernel of `q` by a cokernel of `q`. -/
theorem of_exact_smul (h : m • (q * z) = m • (z * q + 1)) {f : U →+ V} {g : V →+ W}
    (hf : ∀ y, f (ρ e • y) = e • f y) (hg : ∀ y, g (e • y) = ρ e • g y)
    (hqf : ∀ y, f (q • y) = 0) (hqg : ∀ y, q • g y = 0) (hfg : ∀ y, g y = 0 → ∃ x, f x = y)
    (hU : ∀ x, HasExponents .univ (Module.toModuleEnd ℤ U (ρ e + m • (z * q))) x) {x : V}
    (hW : HasExponents .univ (Module.toModuleEnd ℤ W (ρ e + m • (z * q))) (g x)) :
    HasExponents .univ (Module.toModuleEnd ℤ V e) x := by
  refine .of_exact (f := f.toIntLinearMap) (g := g.toIntLinearMap)
    (τ := Module.toModuleEnd ℤ _ (ρ e + m • (z * q)))
    (η := Module.toModuleEnd ℤ _ (ρ e + m • (z * q))) m (fun y => ?_) (fun y => ?_) hfg hU hW
  · show f ((ρ e + m • (z * q)) • y) + m • f y = e • f y
    have h₁ : m • (z * q) = q * m • z - m • 1 := by
      rw [mul_smul_comm, h, smul_add, add_sub_cancel_right]
    rw [h₁, add_smul, sub_smul, map_add, map_sub, mul_smul, hqf, hf, zero_sub, smul_assoc,
      one_smul, map_zsmul, neg_add_cancel_right]
  · show g (e • y) = (ρ e + m • (z * q)) • g y
    rw [add_smul, smul_assoc, mul_smul, hqg, smul_zero, smul_zero, add_zero, hg]

end HasExponents

variable [HasDerivedCategory.{w} (ModuleCat.{u} D)] [HasDerivedCategory.{w'} (ModuleCat.{u} D')]

/-- Complexes such that all vectors in the cohomology have integral exponents for an element. -/
def integralExponents (e : D) : ObjectProperty (DerivedCategory (ModuleCat.{u} D)) := fun M =>
  ∀ p (x : (homologyFunctor (ModuleCat.{u} D) p).obj M),
    HasExponents .univ (Module.toModuleEnd ℤ _ e) x

instance (e : D) : (integralExponents e).IsClosedUnderIsomorphisms where
  of_iso i H p _ := .of_iso ((homologyFunctor _ p).mapIso i.symm) (H p _)

/-- The exponents of a complex. -/
theorem integralExponents_Q_iff {K : CochainComplex (ModuleCat.{u} D) ℤ} {e : D} :
    integralExponents e (Q.obj K) ↔
      ∀ p (x : K.homology p), HasExponents .univ (Module.toModuleEnd ℤ _ e) x :=
  ⟨fun H p _ => .of_iso ((homologyFunctorFactors _ p).symm.app K) (H p _),
    fun H p _ => .of_iso ((homologyFunctorFactors _ p).app K) (H p _)⟩

/-- The exponents of the translates of a complex. -/
theorem integralExponents_shift_iff {M : DerivedCategory (ModuleCat.{u} D)} {e : D} (n : ℤ) :
    integralExponents e ((shiftFunctor _ n).obj M) ↔ integralExponents e M := by
  let i (p : ℤ) : (homologyFunctor (ModuleCat.{u} D) p).obj ((shiftFunctor _ n).obj M) ≅
      (homologyFunctor _ (n + p)).obj M := ((homologyFunctor _ 0).shiftIso n p (n + p) rfl).app M
  refine ⟨fun H p x => ?_, fun H p _ => .of_iso (i p) (H _ _)⟩
  obtain ⟨p, rfl⟩ : ∃ q, p = n + q := ⟨p - n, by abel⟩
  exact .of_iso (i p).symm (H p _)

/-- Exponents and restriction of scalars. -/
theorem integralExponents_restrictScalars_iff {M : DerivedCategory (ModuleCat.{u} D)} :
    integralExponents e ((ModuleCat.restrictScalars.{u} ρ).mapDerivedCategory.obj M) ↔
      integralExponents (ρ e) M := by
  let R := ModuleCat.restrictScalars.{u} ρ
  let K := Q.objPreimage M
  let j := Q.objObjPreimageIso M
  rw [← (integralExponents e).prop_iff_of_iso (R.mapDerivedCategoryFactors.symm.app K ≪≫
    R.mapDerivedCategory.mapIso j), ← (integralExponents (ρ e)).prop_iff_of_iso j]
  refine integralExponents_Q_iff.trans (Iff.trans ?_ integralExponents_Q_iff.symm)
  let i (p : ℤ) := mapHomology R K p
  exact ⟨fun H p x => .of_smul (f := (i p).inv.hom.toAddMonoidHom)
      (fun y => (i p).inv.hom.map_smul e y) (i p).symm.toLinearEquiv.injective (H p _),
    fun H p x => .of_smul (f := (i p).hom.hom.toAddMonoidHom) ((i p).hom.hom.map_smul e)
      (i p).toLinearEquiv.injective (H p _)⟩

/-- **The exponents of the cone of a scalar.** -/
theorem integralExponents_coneDerived (hq : ∀ r, Commute (ρ r) q)
    (h : m • (q * z) = m • (z * q + 1)) {M : DerivedCategory (ModuleCat.{u} D)}
    (H : integralExponents (ρ e + m • (z * q)) M) :
    integralExponents e ((coneDerived (scalarTransformation.{u} ρ q hq)).obj M) := by
  let u := scalarTransformation.{u} ρ q hq
  let K := Q.objPreimage M
  let j := Q.objObjPreimageIso M
  refine (integralExponents e).prop_of_iso
    ((coneDerivedFactors u).symm.app K ≪≫ (coneDerived u).mapIso j)
    (integralExponents_Q_iff.2 fun p x => ?_)
  have H' := integralExponents_Q_iff.1 ((integralExponents _).prop_of_iso j.symm H)
  obtain ⟨d, ⟨w₁, -⟩, ⟨w₂, h₂⟩, w₃, -⟩ := exists_exact_toConeHomology u K p
  let c := (toConeHomology (scalarTransformation.{u} ρ q hq) K p).hom
  exact .of_exact_smul h (f := c.toAddMonoidHom) (g := d.hom.toAddMonoidHom) (c.map_smul e)
    (d.hom.map_smul e) (fun y => ConcreteCategory.congr_hom w₁ y)
    (fun y => ConcreteCategory.congr_hom w₃ y) ((ShortComplex.moduleCat_exact_iff _).1 h₂) (H' p)
    (H' (p + 1) _)

end SatakeTheory.MainEquivalence

end
