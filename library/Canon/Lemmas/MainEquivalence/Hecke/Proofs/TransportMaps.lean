import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointsAlong
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ReachedTransport

/-!
# Chains with a map over an operation

A chain that maps to another over an operation has an image with a map to it that fixes the algebra.
So the two have the same points.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_pointsAlong_transport_transport`: chains that map to a common
  one have images with the same points.
* `SatakeTheory.MainEquivalence.nonempty_pointsAlong_transport`: a chain that maps to another has an
  image with the points of the other.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsTheory LanglandsTheory.Hecke
  LanglandsSpectral SSet DerivedGeometry
open SatakeTheory.LocalHecke

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ τ : FactorisationOperation.{u + 1}} {f : ρ ⟶ τ} {g : σ ⟶ τ}
  {a : (localFibre hL ρ).obj} {b : (localFibre hL σ).obj} {c : (localFibre hL τ).obj}

/-- Maps over the identity of an operation are maps of chains that fix the algebra. -/
theorem exists_hom_of_isMapOver_id {c' : (localFibre hL τ).obj} {m : c.1 ⟶ c'.1}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) (𝟙 τ) m) :
    ∃ l : c ⟶ c', (localFibre hL τ).p.IsHomLift (𝟙 ((localFibre hL τ).p.obj c')) l := by
  obtain ⟨_, _, h, e⟩ := hm
  exact ⟨⟨m, IsHomLift.of_fac' _ _ _ c.2 c'.2 ((congrArg Prod.fst e).trans (by simp))⟩,
    IsHomLift.of_fac' _ _ _ h rfl ((congrArg Prod.snd e).trans (by simp; rfl))⟩

/-- A chain whose image has a map that fixes the algebra has a map over the operation. -/
theorem exists_isMapOver_of_hom (l : (localTransport hL f).obj a ⟶ c)
    [(localFibre hL τ).p.IsHomLift (𝟙 ((localFibre hL τ).p.obj c)) l] :
    ∃ m : a.1 ⟶ c.1, IsMapOver (RootedChainPoint.toBase k H X) f m :=
  ⟨_, ((isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) f a).comp
    (isMapOver_of_fibreHom hL l (IsHomLift.domain_eq _ (𝟙 ((localFibre hL τ).p.obj c)) l)
      ((IsHomLift.fac' _ (𝟙 ((localFibre hL τ).p.obj c)) l).trans (by simp)))).congr
        (Category.comp_id f)⟩

/-- **A chain that maps to another over an operation** has an image with a map to it. -/
theorem exists_transport_hom {m : a.1 ⟶ c.1}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) f m) :
    ∃ l : (localTransport hL f).obj a ⟶ c,
      (localFibre hL τ).p.IsHomLift (𝟙 ((localFibre hL τ).p.obj c)) l := by
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := IsMapOver.existsUnique_factor (g := 𝟙 τ)
    (fun {a b c} => existsUnique_factor_of_leftFibrations hL (a := a) (b := b) (c := c))
    (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) f a)
    (hm.congr (Category.comp_id f).symm)
  exact exists_hom_of_isMapOver_id hL (c := (localTransport hL f).obj a) hχ

/-- **Chains that map to a common one** have images with a map between them. -/
theorem exists_transport_hom_transport {m : a.1 ⟶ c.1}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) f m) {m' : b.1 ⟶ c.1}
    (hm' : IsMapOver (RootedChainPoint.toBase k H X) g m') :
    ∃ l : (localTransport hL f).obj a ⟶ (localTransport hL g).obj b, (localFibre hL τ).p.IsHomLift
      (𝟙 ((localFibre hL τ).p.obj ((localTransport hL g).obj b))) l := by
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := IsMapOver.existsUnique_factor (g := 𝟙 τ)
    (fun {a b c} => existsUnique_factor_of_leftFibrations hL (a := a) (b := b) (c := c))
    (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) g b)
    (hm'.congr (Category.comp_id g).symm)
  obtain ⟨n, hn, -⟩ := hχ.exists_inverse
    (fun {a b c} => existsUnique_factor_of_leftFibrations hL (a := a) (b := b) (c := c))
  exact exists_transport_hom hL (c := (localTransport hL g).obj b)
    ((hm.comp hn).congr (Category.comp_id f))

variable {R : CommAlgCat.{u} k} {φ : (localFibre hL ρ).p.obj a ⟶ R}
  {ψ : (localFibre hL σ).p.obj b ⟶ R} {χ : (localFibre hL τ).p.obj c ⟶ R}

/-- **Chains that map to a common one** have images with the same points. -/
theorem nonempty_pointsAlong_transport_transport {m : a.1 ⟶ c.1}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) f m) {m' : b.1 ⟶ c.1}
    (hm' : IsMapOver (RootedChainPoint.toBase k H X) g m')
    (h : (localFibre hL ρ).p.obj a = (localFibre hL σ).p.obj b) (hφ : eqToHom h ≫ ψ = φ) :
    Nonempty ((pointsAlong a φ).comp (localTransport hL f) ⟶
      (pointsAlong b ψ).comp (localTransport hL g)) := by
  obtain ⟨l, hl⟩ := exists_transport_hom_transport hL hm hm'
  exact nonempty_pointsAlong_natTrans (IsHomLift.of_fac' (localFibre hL τ).p (eqToHom h) l
    ((localTransport hL f).w_obj a) ((localTransport hL g).w_obj b) ((IsHomLift.fac' _
      (𝟙 ((localFibre hL τ).p.obj ((localTransport hL g).obj b))) l).trans (by simp))) hφ

/-- **A chain that maps to another over an operation** has an image with the points of the other. -/
theorem nonempty_pointsAlong_transport {m : a.1 ⟶ c.1}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) f m)
    (h : (localFibre hL ρ).p.obj a = (localFibre hL τ).p.obj c) (hφ : eqToHom h ≫ χ = φ) :
    Nonempty ((pointsAlong a φ).comp (localTransport hL f) ⟶
      (pointsAlong c χ).comp (.id _)) := by
  obtain ⟨l, hl⟩ := exists_transport_hom hL hm
  exact nonempty_pointsAlong_natTrans (G' := .id _)
    (IsHomLift.of_fac' (localFibre hL τ).p (eqToHom h) l ((localTransport hL f).w_obj a) rfl
      ((IsHomLift.fac' _ (𝟙 ((localFibre hL τ).p.obj c)) l).trans (by simp))) hφ

end SatakeTheory.MainEquivalence

end
