import Canon.Lemmas.MainEquivalence.Atlas.CocycleAtlas
import Canon.Lemmas.MainEquivalence.Torsors.RootValues
import Canon.Lemmas.MainEquivalence.VacuumUnique.FactorElements
import Canon.Lemmas.MainEquivalence.VacuumUnique.Gluings
import Canon.Lemmas.MainEquivalence.VacuumUnique.SimpleForms

/-!
# Matching cocycles for a projection of pinned groups

Let a map of torus bundles along the projection of a pinned group to a factor be given. Cocycles of
the positive roots of the factor give functions for the corresponding roots of the group: their root
elements are the same up to a constant point of the torus of the factor, and the extension
characters have the same values on them.

## Main result

* `MainEquivalence.VacuumUnique.exists_matched_cocycles`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open scoped TensorProduct
open Multiplicative (ofAdd)

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {H H' X X' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup X']
  [Module.Free ℤ X'] [Module.Finite ℤ X'] {P : Pinning k H X} {P' : Pinning k H' X'}
  {φ : H' →ₐc[k] H} {f : X' →+ X} {g : X →+ X'}
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {F' : SchemeTorsor P'.toBorelTorus.torusGroup C}
  {χ' : (bunUnipotentStack P'.toBorelTorus C F').toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  [Algebra.FiniteType k H] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  {ι ι' Y Y' : Type u} [AddCommGroup Y] [AddCommGroup Y']
  {D : CellDatum k H ι X Y} {D' : CellDatum k H' ι' X' Y'}

/-- **Matching cocycles**: cocycles of a factor give functions for the roots of the group. -/
theorem exists_matched_cocycles (h : IsFactor P P' φ f g) (h' : IsReductive k H')
    (hD : D.torus = P.torus) (hD' : D'.torus = P'.torus) (w : TorusFrame F)
    (q : TorusBundleMap f F F') (c : (q.frame w).RootCocycles D') {l : ι → Module.Dual k w.curve.A}
    (hl : ∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j))
    (hs : ∀ j, l j ≠ 0 ↔ D.P.root j ∈ P.simpleRoots) {l' : ι' → Module.Dual k w.curve.A}
    (hl' : ∀ j, (q.frame w).coboundaries (D'.P.root j) ≤ LinearMap.ker (l' j))
    (hs' : ∀ j, l' j ≠ 0 ↔ D'.P.root j ∈ P'.simpleRoots)
    (hχ' : IsRootCharacter P' F' χ') :
    ∃ (i : Fin c.number → ι) (v : Fin c.number → w.curve.A) (z : Multiplicative X' →* kˣ),
      (∀ t, D.P.root (i t) = f (D'.P.root (c.index t))) ∧
      (∀ t, l (i t) (v t) = l' (c.index t) (c.value t)) ∧
      (∀ s, D.P.root s ∈ P.positiveRoots → D.P.root s ∈ Set.range f →
        Submodule.span k (v '' {t | i t = s}) ⊔ w.coboundaries (D.P.root s) = ⊤) ∧
      ∀ (t : Fin c.number) {R : Type u} [CommRing R] [Algebra k R] (r : R),
        Points.comap φ (D.x (i t) (r ⊗ₜ[k] v t)) = D'.x (c.index t)
          (r ⊗ₜ[k] ((z (ofAdd (D'.P.root (c.index t))) : k) • c.value t)) := by
  classical
  obtain ⟨κ, _, D₀, b, -, hD₀, -, -, -, -, -, -, -, hR, -⟩ := P'.toBorelTorus.exists_cellDatum h'
  have hpos (t) : f (D'.P.root (c.index t)) ∈ P.positiveRoots :=
    (h.mem_positiveRoots_iff _).2 (c.root_mem t)
  choose i hi using fun α : P'.positiveRoots => D.exists_root_eq hD
    (P.positiveRoots_subset ((h.mem_positiveRoots_iff _).2 α.2))
  choose j hj using fun α : P'.positiveRoots => D'.exists_root_eq hD' (P'.positiveRoots_subset α.2)
  choose u hu hx using fun α => h.exists_comap_x hD h' hD' (i := i α) (j := j α)
    ((congrArg f (hj α)).trans (hi α).symm)
  have hsimple (α : P'.positiveRoots) : D.P.root (i α) ∈ P.simpleRoots ↔
      D'.P.root (j α) ∈ P'.simpleRoots := by
    rw [hi, hj, h.mem_simpleRoots_iff]
  have hlv (α : P'.positiveRoots) : ∃ v : kˣ, D'.P.root (j α) ∈ P'.simpleRoots →
      l' (j α) = (v : k) • l (i α) := by
    by_cases hα : D'.P.root (j α) ∈ P'.simpleRoots
    · obtain ⟨m, hm⟩ := hχ'.exists_ker_eq_coboundaries h' (q.frame w) hα
      have hm' : (q.frame w).coboundaries (D'.P.root (j α)) ≤ LinearMap.ker (l (i α)) := by
        refine le_trans ?_ (hl (i α))
        rw [hi, ← hj]
        exact le_rfl
      obtain ⟨v, hv⟩ := Module.Dual.exists_eq_smul_of_ker_le (hm.le.trans hm')
        (hm.le.trans (hl' (j α))) ((hs _).2 ((hsimple α).2 hα)) ((hs' _).2 hα)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨1, fun h' => (hα h').elim⟩
  choose v hv using hlv
  -- the point of the torus
  obtain ⟨z, hz⟩ : ∃ z : Multiplicative X' →* kˣ, ∀ α : P'.positiveRoots, α.1 ∈ P'.simpleRoots →
      (z (ofAdd α.1) : k) = u α * v α := by
    have hb (s : b.support) : D₀.P.root s ∈ P'.positiveRoots :=
      P'.simpleRoots_subset (hR.image_support ▸ Set.mem_image_of_mem _ s.2)
    obtain ⟨z, hz⟩ := b.exists_hom_units_root fun s =>
      Units.mk0 (u ⟨_, hb s⟩) (hu _) * v ⟨_, hb s⟩
    refine ⟨z, fun α hα => ?_⟩
    obtain ⟨s, hs, hsα⟩ := hR.image_support.symm ▸ hα
    obtain rfl : α = ⟨_, hb ⟨s, hs⟩⟩ := Subtype.ext hsα.symm
    rw [hz ⟨s, hs⟩, Units.val_mul, Units.val_mk0]
  let β (t : Fin c.number) : P'.positiveRoots := ⟨_, c.root_mem t⟩
  have hβ (t) : j (β t) = c.index t := D'.P.root.injective (hj (β t))
  let y (t : Fin c.number) : k := (u (β t))⁻¹ * z (ofAdd (β t).1)
  have hy (t) : y t ≠ 0 := mul_ne_zero (inv_ne_zero (hu _)) (Units.ne_zero _)
  refine ⟨fun t => i (β t), fun t => y t • c.value t, z, fun t => hi (β t), fun t => ?_,
    fun s hs hsf => ?_, fun t R _ _ r => ?_⟩
  · by_cases ht : D'.P.root (j (β t)) ∈ P'.simpleRoots
    · have hyv : y t = v (β t) := by
        simp only [y]
        rw [hz _ (hj (β t) ▸ ht), inv_mul_cancel_left₀ (hu _)]
      rw [← hβ t, hv _ ht, map_smul, LinearMap.smul_apply, hyv]
    · rw [not_not.1 fun h' => ht ((hsimple _).1 ((hs _).1 h')), ← hβ t,
        not_not.1 fun h' => ht ((hs' _).1 h'), LinearMap.zero_apply, LinearMap.zero_apply]
  · obtain ⟨α, hα⟩ := hsf
    have hα' := (h.mem_positiveRoots_iff α).1 (hα ▸ hs)
    let γ : P'.positiveRoots := ⟨α, hα'⟩
    have hsγ : i γ = s := D.P.root.injective ((hi γ).trans hα)
    refine top_unique ((c.span_sup_coboundaries (j γ) ((hj γ).symm ▸ hα')).ge.trans (sup_le_sup
      (Submodule.span_le.2 ?_) ?_))
    · rintro _ ⟨t, ht, rfl⟩
      have ht' : β t = γ := Subtype.ext ((congrArg D'.P.root ht).trans (hj γ))
      exact (Submodule.smul_mem_iff _ (hy t)).1
        (Submodule.subset_span ⟨t, (congrArg i ht').trans hsγ, rfl⟩)
    · rw [hj, ← hα]
      exact le_rfl
  · refine (hx (β t) _).trans ?_
    rw [hβ, ← TensorProduct.tmul_smul, smul_smul, mul_inv_cancel_left₀ (hu _)]

end MainEquivalence.VacuumUnique

end
