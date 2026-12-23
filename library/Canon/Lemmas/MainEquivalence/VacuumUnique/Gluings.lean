import Canon.Lemmas.MainEquivalence.VacuumUnique.RootElements
import Canon.Lemmas.MainEquivalence.VacuumUnique.TorusBundleMaps
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Gluings by root elements along an isogeny

An isogeny takes the gluings of bundles by root elements to such gluings, with functions that differ
by constants.  Constant points of the torus change these functions by characters.

## Main results

* `LanglandsStatement.TorusFrame.gluesSame_smul`: constant points of the torus.
* `MainEquivalence.VacuumUnique.TorusBundleMap.comap_gluing`: gluings along an isogeny.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open scoped TensorProduct
open Multiplicative (ofAdd)

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F)

/-- Constant points of the torus change the functions of a gluing by characters. -/
theorem gluesSame_smul {ι Y : Type u} [AddCommGroup Y] (D : CellDatum k H ι Λ Y) {R : Type u}
    [CommRing R] [Algebra k R] {n : ℕ} (j : Fin n → ι) (f : Fin n → w.curve.A) (x : Fin n → R)
    (z : Multiplicative Λ →* kˣ) : w.curve.GluesSame (w.gluing D j f x)
      (w.gluing D j (fun t => (z (ofAdd (D.P.root (j t))) : k) • f t) x) := by
  let s (B : Type u) [CommRing B] [Algebra k B] : Multiplicative Λ →* B :=
    ((algebraMap k B : k →* B).comp (Units.coeHom k)).comp z
  have hs {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (g : B →ₐ[k] B') :
      pointsMap k H g (D.tor (s B)) = D.tor (s B') :=
    (D.map_tor g _).trans (congrArg D.tor (MonoidHom.ext fun _ => g.commutes _))
  refine ⟨(D.tor (s _))⁻¹, D.tor (s _), ?_⟩
  have e : (List.ofFn fun t =>
      D.x (j t) (x t ⊗ₜ[k] ((z (ofAdd (D.P.root (j t))) : k) • f t))).prod =
        D.tor (s _) * (List.ofFn fun t => D.x (j t) (x t ⊗ₜ[k] f t)).prod * (D.tor (s _))⁻¹ := by
    refine Eq.symm ((map_list_prod (MulAut.conj (D.tor (s _))) _).trans ?_)
    rw [List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun t => (D.tor_x _ _ _).trans ?_))
    rw [TensorProduct.tmul_smul, Algebra.smul_def]
    rfl
  rw [map_inv, hs, hs, gluing, gluing, e]
  simp only [mul_assoc, D.tor_comm _ (s _), inv_mul_cancel_left]

end LanglandsStatement.TorusFrame

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  {X₁ X₂ : Type u} [AddCommGroup X₁] [AddCommGroup X₂]
  [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}
  {F₁ : SchemeTorsor P₁.toBorelTorus.torusGroup X} {F₂ : SchemeTorsor P₂.toBorelTorus.torusGroup X}
  [IsSmoothProjectiveCurve X.hom]

/-- The image of a gluing along an isogeny. -/
theorem TorusBundleMap.comap_gluing (h : IsIsogeny P₁ P₂ φ f) (q : TorusBundleMap f F₁ F₂)
    (w : TorusFrame F₁)
    {ι₁ ι₂ Y₁ Y₂ : Type u} [AddCommGroup Y₁] [AddCommGroup Y₂] {D₁ : CellDatum k H₁ ι₁ X₁ Y₁}
    {D₂ : CellDatum k H₂ ι₂ X₂ Y₂} (hD₁ : D₁.torus = P₁.torus) (hD₂ : D₂.torus = P₂.torus)
    {R : Type u} [CommRing R] [Algebra k R] {n : ℕ} {i : Fin n → ι₁} {j : Fin n → ι₂}
    {c : Fin n → k} (hc : ∀ t {R : Type u} [CommRing R] [Algebra k R] (r : R),
      Points.comap φ (D₁.x (i t) r) = D₂.x (j t) (c t • r)) (v : Fin n → w.curve.A)
    (x : Fin n → R) :
    Points.comap φ (w.gluing D₁ i v x) = (q.frame w).gluing D₂ j (fun t => c t • v t) x := by
  rw [TorusFrame.gluing, TorusFrame.gluing, map_mul, map_list_prod, List.map_ofFn]
  refine congrArg₂ (· * ·) (congrArg List.prod (congrArg List.ofFn (funext fun t => ?_))) ?_
  · refine (hc t _).trans (congrArg _ ?_)
    exact (TensorProduct.tmul_smul _ _ _).symm
  · refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
    have h₁ : D₁.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (D₂.torus a) := by
      rw [hD₁, hD₂, h.torus_apply]
    exact (congrArg (AddMonoidAlgebra.lift k _ X₁ _) h₁).trans
      (AlgHom.congr_fun (lift_comp_mapDomainBialgHom k f _) _)

end MainEquivalence.VacuumUnique

end
