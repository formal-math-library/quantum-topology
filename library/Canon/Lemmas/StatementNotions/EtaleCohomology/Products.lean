/-
Flasque complexes of functors on algebras: finite products.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Framework
import Mathlib.Algebra.Algebra.Pi

/-!
# Values of flasque complexes at finite products

A flasque complex takes every finite product of algebras to the product of its values.

## Main results

* `EtaleCohomology.FlasqueComplex.bijective_map_algEquiv`: values at isomorphic algebras.
* `EtaleCohomology.FlasqueComplex.bijective_pi`: values at finite products.
-/

universe u

open Function

namespace StatementNotions.EtaleCohomology.FlasqueComplex

variable {k : Type u} [CommRing k] (J : FlasqueComplex k) (n : ℕ)

/-- The map of an isomorphism of algebras is bijective. -/
theorem bijective_map_algEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (e : R ≃ₐ[k] S) : Bijective (J.map n (e : R →ₐ[k] S)) := by
  refine bijective_iff_has_inverse.2 ⟨J.map n (e.symm : S →ₐ[k] R), fun x => ?_, fun x => ?_⟩
  · rw [← J.map_comp, AlgEquiv.symm_comp, J.map_id]
  · rw [← J.map_comp, AlgEquiv.comp_symm, J.map_id]

/-- A flasque complex takes finite products to products. -/
theorem bijective_pi {ι : Type u} [Finite ι] (R : ι → Type u) [∀ i, CommRing (R i)]
    [∀ i, Algebra k (R i)] :
    Bijective fun (x : J.obj n (∀ i, R i)) i => J.map n (Pi.evalAlgHom k R i) x := by
  induction ι using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    have h := J.bijective_map_algEquiv n (AlgEquiv.piCongrLeft k R e)
    have h1 : ∀ a x, J.map n (Pi.evalAlgHom k R (e a)) (J.map n
        (AlgEquiv.piCongrLeft k R e : (∀ a, R (e a)) →ₐ[k] ∀ b, R b) x) =
        J.map n (Pi.evalAlgHom k (fun a => R (e a)) a) x := fun a x => by
      rw [← J.map_comp]
      congr 2
      refine AlgHom.ext fun y => ?_
      exact Equiv.piCongrLeft_apply_apply R e y a
    refine ⟨(injective_iff_map_eq_zero (AddMonoidHom.pi fun i =>
      J.map n (Pi.evalAlgHom k R i))).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨x, rfl⟩ := h.2 x
      rw [(injective_iff_map_eq_zero (AddMonoidHom.pi fun i =>
        J.map n (Pi.evalAlgHom k (fun a => R (e a)) i))).1 (ih _).1 x (funext fun a =>
          (h1 a x).symm.trans (congrFun hx (e a))), map_zero]
    · obtain ⟨x, hx⟩ := (ih fun a => R (e a)).2 fun a => y (e a)
      refine ⟨J.map n (AlgEquiv.piCongrLeft k R e : (∀ a, R (e a)) →ₐ[k] ∀ b, R b) x,
        funext fun b => ?_⟩
      obtain ⟨a, rfl⟩ := e.surjective b
      exact (h1 a x).trans (congrFun hx a)
  | h_empty =>
    have h := (J.isFlasque n).bijective_prod (∀ i, R i) (∀ i, R i)
    have h0 : ∀ x y : J.obj n (∀ i, R i), x = y := fun x y => by
      obtain ⟨z, hz⟩ := h.2 (x, y)
      have h1 : AlgHom.fst k (∀ i, R i) (∀ i, R i) = AlgHom.snd k (∀ i, R i) (∀ i, R i) :=
        AlgHom.ext fun a => Subsingleton.elim _ _
      rw [h1] at hz
      exact (congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz)
    exact ⟨fun x y _ => h0 x y, fun y => ⟨0, funext fun i => i.elim⟩⟩
  | @h_option α _ ih =>
    let e : (∀ i, R i) ≃ₐ[k] R none × ∀ a, R (some a) :=
      AlgEquiv.ofRingEquiv (f := RingEquiv.piOptionEquivProd) fun _ => rfl
    have h := J.bijective_map_algEquiv n e
    have h1 := (J.isFlasque n).bijective_prod (R none) (∀ a, R (some a))
    have h2 := ih fun a => R (some a)
    have h3 : ∀ x, J.map n (AlgHom.fst k (R none) (∀ a, R (some a))) (J.map n
        (e : (∀ i, R i) →ₐ[k] R none × ∀ a, R (some a)) x) =
        J.map n (Pi.evalAlgHom k R none) x := fun x => by
      rw [← J.map_comp]
      rfl
    have h4 : ∀ a x, J.map n (Pi.evalAlgHom k (fun a => R (some a)) a) (J.map n
        (AlgHom.snd k (R none) (∀ a, R (some a))) (J.map n
        (e : (∀ i, R i) →ₐ[k] R none × ∀ a, R (some a)) x)) =
        J.map n (Pi.evalAlgHom k R (some a)) x := fun a x => by
      rw [← J.map_comp, ← J.map_comp]
      rfl
    refine ⟨fun x y hxy => h.1 (h1.1 (Prod.ext ?_ (h2.1 (funext fun a => ?_)))), fun y => ?_⟩
    · exact (h3 x).trans ((congrFun hxy none).trans (h3 y).symm)
    · exact (h4 a x).trans ((congrFun hxy (some a)).trans (h4 a y).symm)
    · obtain ⟨z, hz⟩ := h2.2 fun a => y (some a)
      obtain ⟨w, hw⟩ := h1.2 (y none, z)
      obtain ⟨x, rfl⟩ := h.2 w
      refine ⟨x, funext fun i => ?_⟩
      rcases i with _ | a
      · exact (h3 x).symm.trans (congrArg Prod.fst hw)
      · refine (h4 a x).symm.trans ?_
        exact (congrArg _ (congrArg Prod.snd hw)).trans (congrFun hz a)

end StatementNotions.EtaleCohomology.FlasqueComplex
