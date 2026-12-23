import Canon.Lemmas.MainEquivalence.Regular.Approximation
import Canon.Lemmas.MainEquivalence.Regular.PlaceExpansion
import Canon.MainEquivalence.RationalPoint

/-!
# One element of a Borel subgroup for finitely many places

Points of a Borel subgroup at finitely many places of a curve are, up to integral points, one point
over the field of functions, if their torus parts are so.

## Main results

* `CurveField.exists_dense_expansions`: expansions at finitely many places.
* `HopfAlgebra.CellDatum.exists_forall_inv_mul_mem_integralPoints`
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CurveField HopfAlgebra LaurentSeries WithConv
open Multiplicative (ofAdd)

/-- The functions are Laurent series at finitely many places, of the same orders and dense in the
product. -/
theorem CurveField.exists_dense_expansions {k K : Type*} [Field k] [IsAlgClosed k] [Field K]
    [Algebra k K] [IsCurveField k K] {S : Set (Place k K)} (hS : S.Finite) :
    ∃ e : S → K →ₐ[k] LaurentSeries k, (∀ x, ∀ f ≠ 0, (e x f).order = ord x.1 f) ∧
      ∀ (r : S → LaurentSeries k) (n : ℤ), ∃ a, ∀ x, e x a - r x ∈ degreeGE n := by
  have := hS.to_subtype
  choose e he using fun x : S => exists_laurentExpansion x.1
  exact ⟨e, he, CurveField.exists_forall_sub_mem_degreeGE (x := fun x : S => x.1)
    Subtype.val_injective (fun z f hf => (mem_ring_iff_of_order (he z)).1 hf) fun z => by
      obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one z.1
      exact ⟨π, (he z π hπ0).trans hπ⟩⟩

/-- There are functions of given orders at finitely many places. -/
theorem CurveField.exists_forall_ord_eq {k K : Type*} [Field k] [IsAlgClosed k] [Field K]
    [Algebra k K] [IsCurveField k K] {S : Set (Place k K)} (hS : S.Finite) (n : Place k K → ℤ) :
    ∃ f : Kˣ, ∀ x ∈ S, ord x (f : K) = n x := by
  have := hS.to_subtype
  obtain ⟨e, he, hd⟩ := exists_dense_expansions hS
  obtain ⟨f, hf⟩ := LaurentSeries.exists_forall_order_eq hd fun x => n x.1
  exact ⟨f, fun x hx => (he ⟨x, hx⟩ f f.ne_zero).symm.trans (hf ⟨x, hx⟩)⟩

namespace HopfAlgebra

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {x : Place k F}

/-- A point whose values have no pole at a place is integral. -/
theorem mem_integralPoints_of_forall {g : Points k H F} (h : ∀ a, g.toAlgHom a ∈ x.ring) :
    g ∈ integralPoints k H x := by
  let g' : H →ₐ[k] x.ring :=
    { toRingHom := g.toAlgHom.toRingHom.codRestrict x.ring.toSubring h
      commutes' c := Subtype.ext (g.toAlgHom.commutes c) }
  exact ⟨Points.ofAlgHom k H g', Units.ext (WithConv.ext (AlgHom.ext fun _ => rfl))⟩

namespace CellDatum

variable {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y)

/-- Torus points with the same orders differ by an integral point. -/
theorem inv_tor_mul_tor_mem_integralPoints {t τ : Multiplicative Λ →* F}
    (h : ∀ χ, ord x (t χ) = ord x (τ χ)) :
    (D.tor t)⁻¹ * D.tor τ ∈ integralPoints k H x := by
  have h0 (χ) : t χ ≠ 0 := (t.toHomUnits χ).ne_zero
  have h1 (χ) : τ χ ≠ 0 := (τ.toHomUnits χ).ne_zero
  let s : Multiplicative Λ →* x.ring :=
    { toFun χ := ⟨τ χ * (t χ)⁻¹, (mem_ring_iff x (mul_ne_zero (h1 χ) (inv_ne_zero (h0 χ)))).2 (by
        rw [ord_mul x (h1 χ) (inv_ne_zero (h0 χ)), ord_inv, h, add_neg_cancel])⟩
      map_one' := Subtype.ext (by simp)
      map_mul' χ χ' := Subtype.ext (by
        change τ (χ * χ') * (t (χ * χ'))⁻¹ = τ χ * (t χ)⁻¹ * (τ χ' * (t χ')⁻¹)
        rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm]) }
  refine ⟨D.tor s, (D.map_tor _ s).trans (eq_inv_mul_of_mul_eq ((torusPoint_mul D.torus _ _).symm
    |>.trans (congrArg _ (MonoidHom.ext fun χ => ?_))))⟩
  exact (mul_comm _ _).trans (inv_mul_cancel_right₀ (h0 χ) (τ χ))

/-- Maps of algebras keep products of root points. -/
theorem pointsMap_mem_rootSubgroup {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) {I : Set ι} {g : Points k H R} (hg : g ∈ D.rootSubgroup I) :
    pointsMap k H φ g ∈ D.rootSubgroup I := by
  refine (Subgroup.closure_le ((D.rootSubgroup I).comap (pointsMap k H φ))).2 ?_ hg
  rintro _ ⟨i, hi, r, rfl⟩
  change pointsMap k H φ (D.x i r) ∈ D.rootSubgroup I
  exact D.map_x φ i r ▸ D.x_mem_rootSubgroup hi _

variable [IsAlgClosed k] [Algebra.FiniteType k H] [IsCurveField k F]

/-- **One point over the function field for finitely many places.** -/
theorem exists_forall_inv_mul_mem_integralPoints {S : Set (Place k F)} (hS : S.Finite) (I : Set ι)
    {v : Place k F → Points k H F} (hv : ∀ x, v x ∈ D.rootSubgroup I)
    {τ : Place k F → Multiplicative Λ →* F} {t : Multiplicative Λ →* F}
    (ht : ∀ x ∈ S, ∀ χ, ord x (t χ) = ord x (τ x χ)) :
    ∃ m ∈ D.rootSubgroup (R := F) I, ∀ x ∈ S,
      (m * D.tor t)⁻¹ * (v x * D.tor (τ x)) ∈ integralPoints k H x := by
  have := hS.to_subtype
  obtain ⟨e, he, hd⟩ := exists_dense_expansions hS
  obtain ⟨m, hm, h⟩ := D.exists_mem_rootSubgroup_forall hd I
    (fun z => D.pointsMap_mem_rootSubgroup (e z) (hv z)) fun z => pointsMap k H (e z) (D.tor t)
  refine ⟨m, hm, fun x hx => ?_⟩
  have h₁ : (D.tor t)⁻¹ * (m⁻¹ * v x) * D.tor t ∈ integralPoints k H x := by
    refine mem_integralPoints_of_forall fun a => (mem_ring_iff_of_order (he ⟨x, hx⟩)).2 ?_
    have h' := h ⟨x, hx⟩
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at h'
    exact toAlgHom_mem_degreeGE h' a
  convert mul_mem h₁ (D.inv_tor_mul_tor_mem_integralPoints (ht x hx)) using 1
  group

end CellDatum

end HopfAlgebra
