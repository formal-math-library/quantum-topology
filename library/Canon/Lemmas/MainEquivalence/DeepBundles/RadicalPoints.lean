import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.SatakeTheory.Parabolic.Layer

/-!
# The unipotent radical twisted by a torsor

Let `M` be the subgroup of an affine group that is fixed by a cocharacter. Every torsor under `M`
twists the unipotent radical of the attractor. The points of the twisted radical over the torsor are
points of the radical itself.

## Main definitions

* `MainEquivalence.radicalPoints`: the points of the twisted radical.
* `MainEquivalence.unipotentPart`: a point of the twisted radical as a point of the radical.

## Main results

* `MainEquivalence.mem_twistedPoints_iff`: twisted points are tested at one universal pair.
* `MainEquivalence.Points.comap_leviHom_eq_one_iff`: the points of the unipotent radical.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic WithConv
open scoped TensorProduct

namespace MainEquivalence

section Generic

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {B : Type u} [CommRing B] [Algebra k B]

/-- The point of the structure group in the functions on the product of a torsor with it. -/
def structurePoint (V : AffineTorsor k L B) : Points k L (V ⊗[k] L) :=
  Points.ofAlgHom k L Algebra.TensorProduct.includeRight

/-- Twisted points are tested at the universal pair of a point of the torsor and a point of the
group. -/
theorem mem_twistedPoints_iff {i : H →ₐc[k] L} {r : L →ₐc[k] H} {V : AffineTorsor k L B}
    {g : Points k H V.A} : g ∈ twistedPoints i r V ↔ Points.comap r g = 1 ∧
      pointsMap k H V.isAlgebraCoaction.algHom g = (Points.comap i (structurePoint V))⁻¹ *
        pointsMap k H Algebra.TensorProduct.includeLeft g * Points.comap i (structurePoint V) := by
  have hρ : V.isAlgebraCoaction.algHom =
      V.act Algebra.TensorProduct.includeLeft (structurePoint V) :=
    V.isAlgebraCoaction.algHom_eq_act
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h C _ _ x t ↦ ?_⟩
  · rw [hρ, mul_assoc, ← h, inv_mul_cancel_left]
  · let χ : V ⊗[k] L →ₐ[k] C := Algebra.TensorProduct.lift x (pointHom t) fun _ _ ↦ Commute.all _ _
    have hx : χ.comp Algebra.TensorProduct.includeLeft = x := AlgHom.ext fun a ↦ by simp [χ]
    have ht : pointsMap k L χ (structurePoint V) = t :=
      Points.toAlgHom_injective (AlgHom.ext fun a ↦ by
        change χ (1 ⊗ₜ a) = _
        simp [χ]
        rfl)
    have h' := congrArg (pointsMap k H χ) h
    rw [map_mul, map_mul, map_inv, pointsMap_pointsMap_apply, pointsMap_pointsMap_apply, hρ,
      V.comp_act, hx, Points.pointsMap_comap, ht] at h'
    rw [h', mul_assoc, mul_inv_cancel_left]

end Generic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ) {B : Type u} [CommRing B] [Algebra k B]

/-- Points of a closed subgroup of a closed subgroup are points of the group. -/
theorem subgroupPoints_comap_inclusionHom {I J : Ideal H} [I.IsHopfIdeal k] [J.IsHopfIdeal k]
    (hIJ : I ≤ J) (g : Points k (H ⧸ J) B) :
    subgroupPoints I (Points.comap (inclusionHom (k := k) hIJ) g) = subgroupPoints J g :=
  rfl

/-- The points of the unipotent radical of the attractor are the points of the attractor with
trivial image in the fixed subgroup. -/
theorem Points.comap_leviHom_eq_one_iff {g : Points k (H ⧸ attractorIdeal T l) B} :
    Points.comap (leviHom T l) g = 1 ↔ ∃ u : Points k (H ⧸ unipotentIdeal T l) B,
      Points.comap (inclusionHom (k := k) (attractorIdeal_le_unipotentIdeal T l)) u = g := by
  have h : Points.comap (leviHom T l) g = 1 ↔ contract T l 0 g = 1 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine (pointHom_leviAlgHom T l g a).symm.trans ?_
      refine (congrArg (fun p ↦ pointHom p (Ideal.Quotient.mk _ a)) h).trans ?_
      rw [pointHom_one, counit_mk]
      refine Eq.trans ?_ (pointHom_one _).symm
      rw [counit_mk]
    · refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine (pointHom_leviAlgHom T l g a).trans ?_
      rw [h, pointHom_one, counit_mk]
      refine Eq.trans ?_ (pointHom_one _).symm
      rw [counit_mk]
  rw [h, ← forall_unipotentIdeal_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨u, hu⟩ := exists_subgroupPoints_eq (unipotentIdeal T l) h
    exact ⟨u, subgroupPoints_injective _
      ((subgroupPoints_comap_inclusionHom (attractorIdeal_le_unipotentIdeal T l) u).trans hu)⟩
  · rintro ⟨u, rfl⟩ a ha
    exact subgroupPoints_vanish (unipotentIdeal T l) u ha

variable {T l} {V : AffineTorsor k (H ⧸ fixedIdeal T l) B}

/-- Different points of the unipotent radical are different points of the attractor. -/
theorem injective_comap_unipotent : Function.Injective fun u : Points k (H ⧸ unipotentIdeal T l) B ↦
    Points.comap (inclusionHom (k := k) (attractorIdeal_le_unipotentIdeal T l)) u :=
  fun u v h ↦ subgroupPoints_injective (unipotentIdeal T l) <|
    ((subgroupPoints_comap_inclusionHom (attractorIdeal_le_unipotentIdeal T l) u).symm.trans
      (congrArg (subgroupPoints (attractorIdeal T l)) h)).trans
        (subgroupPoints_comap_inclusionHom (attractorIdeal_le_unipotentIdeal T l) v)

variable (V) in
/-- The points of the unipotent radical of an attractor twisted by a torsor under the fixed
subgroup, over the torsor. -/
abbrev radicalPoints : Subgroup (Points k (H ⧸ attractorIdeal T l) V) :=
  twistedPoints (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l)) (leviHom T l) V

/-- A point of the twisted radical as a point of the radical. -/
def unipotentPart : radicalPoints V →* Points k (H ⧸ unipotentIdeal T l) V :=
  MonoidHom.mk' (fun g ↦ ((Points.comap_leviHom_eq_one_iff T l).1 g.2.1).choose) fun g h ↦
    injective_comap_unipotent (by
      dsimp only
      rw [map_mul, ((Points.comap_leviHom_eq_one_iff T l).1 g.2.1).choose_spec,
        ((Points.comap_leviHom_eq_one_iff T l).1 h.2.1).choose_spec,
        ((Points.comap_leviHom_eq_one_iff T l).1 (g * h).2.1).choose_spec]
      rfl)

/-- The defining property of `unipotentPart`. -/
theorem comap_unipotentPart (g : radicalPoints V) :
    Points.comap (inclusionHom (k := k) (attractorIdeal_le_unipotentIdeal T l)) (unipotentPart g) =
      (g : Points k (H ⧸ attractorIdeal T l) V) :=
  ((Points.comap_leviHom_eq_one_iff T l).1 g.2.1).choose_spec

/-- The points of the twisted radical are natural. -/
theorem unipotentPart_mapTwisted {B' : Type u} [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
    {V' : AffineTorsor k (H ⧸ fixedIdeal T l) B'} (φ : AffineTorsor.Hom ψ V V')
    (g : radicalPoints V) :
    unipotentPart (mapTwisted φ g) = pointsMap k _ φ.toAlgHom (unipotentPart g) :=
  injective_comap_unipotent (by
    dsimp only
    rw [comap_unipotentPart, ← Points.pointsMap_comap, comap_unipotentPart]
    rfl)

end MainEquivalence
