/-
Two frames of a torsor with connection that differ by a cocharacter.
-/
import Canon.Lemmas.LanglandsTheory.LoopPosition.Cartan
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.MainEquivalence.Separated.ConnectionElement
import Canon.Lemmas.SatakeTheory.Parabolic.IsParabolic

/-!
# Frames that differ by a cocharacter

Two torsors with connection over a ring `O` with a variable `t` become one over a larger ring, where
`t` is invertible.  If frames of theirs differ there by the value at `t` of a cocharacter `l`, the
connection of the first one lies at `t = 0` in the attractor of `l`, a parabolic subgroup.

## Main definitions

* `MainEquivalence.IsHorizontalOver`: points that are horizontal over the base.

## Main results

* `MainEquivalence.pointHom_conj_cocharacterUnitPoint`: conjugation by a cocharacter.
* `MainEquivalence.exists_isConnectionAt_attractor`: the connection at `t = 0`.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra LanglandsTheory SatakeTheory.Parabolic TrivSqZeroExt WithConv

namespace MainEquivalence

section Conjugation

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) (l : Λ →+ ℤ)
  {R : Type u} [CommRing R] [Algebra k R]

/-- The value of a cocharacter at a unit is a point of the torus. -/
theorem cocharacterUnitPoint_eq (v : Rˣ) : cocharacterUnitPoint P l v =
    torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
      (HopfAlgebra.cocharacterPoint l.toIntLinearMap v) := by
  refine Points.toAlgHom_injective ?_
  rw [cocharacterUnitPoint, torusPoint, torusPoint, Points.toAlgHom_ofAlgHom,
    Points.toAlgHom_ofAlgHom]
  have h : (AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ v))).comp
      (AddMonoidAlgebra.mapDomainBialgHom k l : AddMonoidAlgebra k Λ →ₐ[k] LaurentPolynomial k) =
      AddMonoidAlgebra.lift k R Λ (HopfAlgebra.cocharacterPoint l.toIntLinearMap v) :=
    algHom_ext_single fun x => by
      simp [HopfAlgebra.cocharacterPoint, -LaurentPolynomial.single_eq_C_mul_T]
  exact congrArg (fun f => f.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) h

/-- The zero cocharacter. -/
theorem cocharacterUnitPoint_zero (v : Rˣ) : cocharacterUnitPoint P 0 v = 1 := by
  rw [cocharacterUnitPoint_eq, ← torusPoint_one P.torus]
  exact congrArg _ (MonoidHom.ext fun x => by simp [HopfAlgebra.cocharacterPoint])

/-- The inverse of the value of a cocharacter. -/
theorem inv_cocharacterUnitPoint (v : Rˣ) :
    (cocharacterUnitPoint P l v)⁻¹ = cocharacterUnitPoint P l v⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, cocharacterUnitPoint_eq, cocharacterUnitPoint_eq, ← torusPoint_mul]
  refine Eq.trans (congrArg _ ?_) (torusPoint_one _)
  refine MonoidHom.ext fun x => ?_
  change ((v ^ l x.toAdd : Rˣ) : R) * ((v⁻¹ ^ l x.toAdd : Rˣ) : R) = 1
  rw [← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one]

/-- **Conjugation by a cocharacter** multiplies the functions of degree `x` by a power. -/
theorem pointHom_conj_cocharacterUnitPoint (v : Rˣ) (c : Points k H R) {x : Λ} {h : H}
    (hh : h ∈ (innerAction P.torus).grading x) :
    pointHom ((cocharacterUnitPoint P l v)⁻¹ * c * cocharacterUnitPoint P l v) h =
      pointHom c h * ((v⁻¹ ^ l x : Rˣ) : R) := by
  have h1 : (cocharacterUnitPoint P l v)⁻¹ * c * cocharacterUnitPoint P l v =
      (innerAction P.torus).act (HopfAlgebra.cocharacterPoint l.toIntLinearMap v⁻¹) c := by
    conv_lhs => rw [← inv_inv (cocharacterUnitPoint P l v), inv_cocharacterUnitPoint, inv_inv,
      cocharacterUnitPoint_eq]
    rfl
  rw [h1, (innerAction P.torus).pointHom_act_apply, (innerAction P.torus).mem_grading.1 hh,
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rfl

/-- A cocharacter at a constant unit has the same value at both displacements. -/
theorem pointsMap_flow_cocharacterUnitPoint {D : Derivation k R R} {v : Rˣ} (hv : D v = 0) :
    pointsMap k H (flow D) (cocharacterUnitPoint P l v) =
      pointsMap k H (inlAlgHom k R R) (cocharacterUnitPoint P l v) := by
  rw [pointsMap_cocharacterUnitPoint, pointsMap_cocharacterUnitPoint]
  refine congrArg _ (Units.ext ?_)
  change flow D v = inl (v : R)
  rw [flow_apply, hv, inr_zero, add_zero]

end Conjugation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S S₁ S' : Type u} [CommRing S]
  [Algebra k S] [CommRing S₁] [Algebra k S₁] [CommRing S'] [Algebra k S'] {φ : S →ₐ[k] S'}
  {φ₁ : S₁ →ₐ[k] S'} {T : AffineTorsor k H S} {T' : AffineTorsor k H S₁} {U : AffineTorsor k H S'}
  {O F E : Type u} [CommRing O] [Algebra k O] [CommRing F] [Algebra k F] [CommRing E] [Algebra k E]
  {d : Derivation k S S} {D : Derivation k O O} {x : T.A →ₐ[k] O}

/-- A point is horizontal over the base if it carries the derivation of the base to that of its
values. -/
def IsHorizontalOver (x : T.A →ₐ[k] O) (d : Derivation k S S) (D : Derivation k O O) : Prop :=
  ∀ s, D (x (algebraMap S T.A s)) = x (algebraMap S T.A (d s))

namespace IsHorizontalOver

/-- Translates of horizontal points are horizontal. -/
theorem act (hx : IsHorizontalOver x d D) (g : WithConv (H →ₐ[k] O)) :
    IsHorizontalOver (T.isAlgebraCoaction.act x g) d D := fun s => by
  rw [T.isAlgebraCoaction.act_algebraMap T.isTorsor.isInvariantOver,
    T.isAlgebraCoaction.act_algebraMap T.isTorsor.isInvariantOver, hx]

/-- Images of horizontal points are horizontal. -/
theorem comp (hx : IsHorizontalOver x d D) {D' : Derivation k F F} {i : O →ₐ[k] F}
    (hi : ∀ a, D' (i a) = i (D a)) : IsHorizontalOver (i.comp x) d D' := fun s => by
  rw [AlgHom.comp_apply, hi, hx, AlgHom.comp_apply]

/-- The connection element of a horizontal point of a torsor with connection. -/
theorem existsUnique (hx : IsHorizontalOver x d D) {δ : Derivation k T.A T.A}
    (hδ : T.IsConnectionOver d δ) :
    ∃! c : Points k H (DualNumber O), IsConnectionAt T.isAlgebraCoaction δ D x c :=
  existsUnique_isConnectionAt T.isTorsor fun s => by rw [hx, hδ.apply_algebraMap]

end IsHorizontalOver

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) (l : Λ →+ ℤ) (m : AffineTorsor.Hom φ T U) (n : AffineTorsor.Hom φ₁ T' U)
  {d₁ : Derivation k S₁ S₁} {d' : Derivation k S' S'} {δ : Derivation k T.A T.A}
  {δ' : Derivation k T'.A T'.A} {δ'' : Derivation k U.A U.A} (hδ : T.IsConnectionOver d δ)
  (hδ' : T'.IsConnectionOver d₁ δ') (hδ'' : U.IsConnectionOver d' δ'')
  (hm : ∀ a, m.toAlgHom (δ a) = δ'' (m.toAlgHom a))
  (hn : ∀ a, n.toAlgHom (δ' a) = δ'' (n.toAlgHom a)) {D' : Derivation k F F}
  {D₀ : Derivation k E E} {i : O →ₐ[k] F} (hi : Function.Injective i)
  (hiD : ∀ a, D' (i a) = i (D a)) {q : O →ₐ[k] E} (hqD : ∀ a, D₀ (q a) = q (D a))
  {t : O} (hqt : q t = 0) (htD : D t = 0) {v : Fˣ} (hv : i t = v) {y : T'.A →ₐ[k] O}
  {z : U.A →ₐ[k] F}

include hi hqt hv in
/-- If two points over dual numbers are conjugate by a cocharacter at a variable, one of them lies
at the centre in the attractor of the cocharacter. -/
private theorem map_eq_zero_of_mem_attractorIdeal {c c' : Points k H (DualNumber O)}
    (h : pointsMap k H (DualNumber.mapAlgHom i 1) c =
      (cocharacterUnitPoint P l (Units.map (inlHom F F : F →* DualNumber F) v))⁻¹ *
        pointsMap k H (DualNumber.mapAlgHom i 1) c' *
          cocharacterUnitPoint P l (Units.map (inlHom F F : F →* DualNumber F) v)) {a : H}
    (ha : a ∈ attractorIdeal (innerAction P.torus) l) :
    pointHom (pointsMap k H (DualNumber.mapAlgHom q 1) c) a = 0 := by
  have hinj : Function.Injective (DualNumber.mapAlgHom i 1) := fun a b h =>
    TrivSqZeroExt.ext (hi (by simpa using congrArg fst h)) (hi (by simpa using congrArg snd h))
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, ha⟩ := ha
    have h1 : DualNumber.mapAlgHom i 1 (pointHom c a) =
        DualNumber.mapAlgHom i 1 (pointHom c' a * inl t ^ (-l w).toNat) := by
      have h2 := congrArg (pointHom · a) h
      rw [pointHom_conj_cocharacterUnitPoint P l _ _ ha] at h2
      have hit : DualNumber.mapAlgHom i 1 (inl t) = inl (v : F) := by
        ext <;> simp [hv]
      rw [map_mul, map_pow, hit]
      refine h2.trans (congrArg (_ * ·) ?_)
      rw [inv_zpow, ← zpow_neg, ← Int.toNat_of_nonneg (neg_nonneg.2 hw.le), zpow_natCast,
        Int.toNat_natCast, Units.val_pow_eq_pow_val]
      rfl
    change DualNumber.mapAlgHom q 1 (pointHom c a) = 0
    have hqt' : DualNumber.mapAlgHom q 1 (inl t) = 0 := by ext <;> simp [hqt]
    rw [hinj h1, map_mul, map_pow, hqt', zero_pow (by omega), mul_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]

include hδ hδ' hδ'' hm hn hi hiD hqD hqt htD hv in
/-- **Frames of two torsors with connection that differ by a cocharacter** at a variable: the
connection of the first one lies at the centre in the attractor of the cocharacter. -/
theorem exists_isConnectionAt_attractor (hx : IsHorizontalOver x d D) (hy : IsHorizontalOver y d₁ D)
    (hz : IsHorizontalOver z d' D') (hzx : z.comp m.toAlgHom = i.comp x)
    (hzy : z.comp n.toAlgHom = T'.isAlgebraCoaction.act (i.comp y)
      (cocharacterUnitPoint P l v : Points k H F)) :
    ∃ c : Points k H (DualNumber E), IsConnectionAt T.isAlgebraCoaction δ D₀ (q.comp x) c ∧
      ∀ a ∈ attractorIdeal (innerAction P.torus) l, pointHom c a = 0 := by
  obtain ⟨c, hc, -⟩ := hx.existsUnique hδ
  obtain ⟨c', hc', -⟩ := hy.existsUnique hδ'
  obtain ⟨c'', hc'', -⟩ := hz.existsUnique hδ''
  have e₁ : c'' = pointsMap k H (DualNumber.mapAlgHom i 1) c :=
    ((hx.comp hiD).existsUnique hδ).unique
      (hzx ▸ hc''.comp_right m.isEquivariant hm) (hc.comp_left i hiD)
  have hDv : D' v = 0 := by rw [← hv, hiD, htD, map_zero]
  have e₂ : c'' = (cocharacterUnitPoint P l (Units.map (inlHom F F : F →* DualNumber F) v))⁻¹ *
      pointsMap k H (DualNumber.mapAlgHom i 1) c' *
        cocharacterUnitPoint P l (Units.map (inlHom F F : F →* DualNumber F) v) := by
    have h1 := (hc'.comp_left i hiD).act hδ'.isEquivariant (cocharacterUnitPoint P l v)
    rw [← hzy, pointsMap_flow_cocharacterUnitPoint P l hDv, pointsMap_cocharacterUnitPoint] at h1
    exact ((((hy.comp hiD).act (cocharacterUnitPoint P l v : Points k H F)).existsUnique
      hδ').unique (hzy ▸ hc''.comp_right n.isEquivariant hn) (hzy ▸ h1))
  exact ⟨_, hc.comp_left q hqD, fun a ha =>
    map_eq_zero_of_mem_attractorIdeal P l hi hqt hv (e₁.symm.trans e₂) ha⟩

end MainEquivalence

end
