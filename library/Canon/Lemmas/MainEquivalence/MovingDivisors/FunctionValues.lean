import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.GlobalPoints
import Canon.Lemmas.MainEquivalence.Push.LineSections
import Canon.Lemmas.MainEquivalence.Zeros.LineFunctions

/-!
# Maps to affine schemes and global functions

A map from a scheme `W` to an affine scheme is an algebra map to the global functions of `W`.  The
function of a map to the affine line that comes from an affine scheme is the value of the algebra
map.

## Main results

* `MainEquivalence.exists_toSpecFunctions_comp`, `MainEquivalence.eq_of_toSpecFunctions_comp`
* `MainEquivalence.coordinateOfMap_comp_symm`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open scoped MonObj

namespace MainEquivalence

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {W : Over (Spec (CommRingCat.of k))}

/-- Maps to affine schemes come from algebra maps to the global functions. -/
theorem exists_toSpecFunctions_comp (x : W ⟶ (Spec (.of A)).asOver (Spec (.of k))) :
    ∃ φ : A →ₐ[k] globalFunctions W, toSpecFunctions W ≫ algHomEquivSpec φ = x := by
  let a : CommRingCat.of A ⟶ Γ(W.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ x.left.appTop
  refine ⟨{ a.hom with commutes' := fun c => ?_ },
    Over.OverMorphism.ext (toSpecΓ_map_appTop x.left)⟩
  have e : CommRingCat.ofHom (algebraMap k (globalFunctions W)) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.hom.appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  have h : CommRingCat.ofHom (algebraMap k A) ≫ a =
      CommRingCat.ofHom (algebraMap k (globalFunctions W)) := by
    refine Eq.trans ?_ e.symm
    refine (Scheme.ΓSpecIso_inv_naturality_assoc (CommRingCat.ofHom (algebraMap k A)) _).trans ?_
    refine congrArg ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ ·) ?_
    exact (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop (Over.w x))
  exact congrArg (fun f => f.hom c) h

/-- Algebra maps to the global functions are determined by their maps of schemes. -/
theorem eq_of_toSpecFunctions_comp {φ ψ : A →ₐ[k] globalFunctions W}
    (h : toSpecFunctions W ≫ algHomEquivSpec φ = toSpecFunctions W ≫ algHomEquivSpec ψ) :
    φ = ψ := by
  have key (a : CommRingCat.of A ⟶ Γ(W.left, ⊤)) :
      (Scheme.ΓSpecIso (.of A)).inv ≫ (W.left.toSpecΓ ≫ Spec.map a).appTop = a := by simp
  let a : CommRingCat.of A ⟶ Γ(W.left, ⊤) := CommRingCat.ofHom φ.toRingHom
  let b : CommRingCat.of A ⟶ Γ(W.left, ⊤) := CommRingCat.ofHom ψ.toRingHom
  have h' : W.left.toSpecΓ ≫ Spec.map a = W.left.toSpecΓ ≫ Spec.map b := congrArg (·.left) h
  have e : a = b := (key a).symm.trans
    ((congrArg (fun f => _ ≫ Scheme.Hom.appTop f) h').trans (key b))
  exact AlgHom.ext fun x => congrArg (fun f => f.hom x) e

/-- The function of a map to the affine line that comes from an algebra map. -/
theorem coordinateOfMap_toSpecFunctions_comp
    (φ : AddMonoidAlgebra k ℕ →ₐ[k] globalFunctions W) :
    coordinateOfMap (toSpecFunctions W ≫ algHomEquivSpec φ) = φ (.single 1 1) :=
  congrArg (fun f => f.hom (AddMonoidAlgebra.single (1 : ℕ) (1 : k)))
    (SplitTorus.ΓSpecIso_inv_toSpecΓ_SpecMap (CommRingCat.ofHom φ.toRingHom))

/-- The function of a map to the affine line that comes from an affine scheme. -/
theorem coordinateOfMap_comp_symm (ψ : A →ₐ[k] globalFunctions W) (a : A) :
    coordinateOfMap ((toSpecFunctions W ≫ algHomEquivSpec ψ) ≫
      (lineMonoidEquiv (k := k)).symm a) = ψ a := by
  obtain ⟨f, hf⟩ := algHomEquivSpec.surjective ((lineMonoidEquiv (k := k)).symm a)
  have ha : f (.single 1 1) = a := by
    rw [← lineMonoidEquiv_algHomEquivSpec, hf, MulEquiv.apply_symm_apply]
  rw [← hf, Category.assoc, ← algHomEquivSpec_comp, ← ha, coordinateOfMap_toSpecFunctions_comp]
  rfl

/-- The function of a power. -/
theorem coordinateOfMap_pow (f : W ⟶ lineMonoid k) (n : ℕ) :
    coordinateOfMap (f ^ n) = coordinateOfMap f ^ n := by
  induction n with
  | zero =>
    obtain ⟨g, hg⟩ := exists_coordinateOfMap_eq (Z := W) 1
    have h := coordinateOfMap_mul g 1
    rw [mul_one, hg, one_mul] at h
    rw [pow_zero, pow_zero, h]
  | succ n h => rw [pow_succ, pow_succ, coordinateOfMap_mul, h]

/-- Functions that generate the unit ideal do so after an inverse image. -/
theorem span_coordinateOfMap {I : Type*} {r : I → A} (hr : Ideal.span (Set.range r) = ⊤)
    (x : W ⟶ (Spec (.of A)).asOver (Spec (.of k))) :
    Ideal.span (Set.range fun q => coordinateOfMap (x ≫ lineMonoidEquiv.symm (r q))) = ⊤ := by
  obtain ⟨ψ, rfl⟩ := exists_toSpecFunctions_comp x
  let f : A →+* Γ(W.left, ⊤) := ψ.toRingHom
  have h : (fun q => coordinateOfMap ((toSpecFunctions W ≫ algHomEquivSpec ψ) ≫
      (lineMonoidEquiv (k := k)).symm (r q))) = f ∘ r :=
    funext fun q => coordinateOfMap_comp_symm ψ _
  rw [h, Set.range_comp, ← Ideal.map_span, hr, Ideal.map_top]

end MainEquivalence
