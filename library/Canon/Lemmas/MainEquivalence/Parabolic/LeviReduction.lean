import Canon.Lemmas.MainEquivalence.Parabolic.BorelSplitting
import Canon.Lemmas.MainEquivalence.Parabolic.RationalReduction
import Canon.Lemmas.MainEquivalence.Regular.BorelForm
import Canon.Lemmas.SatakeTheory.Parabolic.Inner
import Canon.MainEquivalence.BundleDegrees

/-!
# Bundles of large degree come from a Levi subgroup

A bundle on a curve is given by points of a Borel subgroup at the places. Let `l` be a coweight that
is not positive on the positive roots. If the degrees are large on the roots on which `l` is
negative, then the bundle comes from one for the centraliser of `l`, with the same degrees.

## Main results

* `SatakeTheory.Parabolic.x_mem_range`, `SatakeTheory.Parabolic.tor_mem_range`: points of the
  centraliser.
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_levi`: the bundle for the
  centraliser.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra LanglandsSpectral PositiveGradedBialgebra
open SatakeTheory.Parabolic TensorProduct WithConv
open ClassicalLanglands.Picard (TwoChartCurve)

namespace SatakeTheory.Parabolic

variable {k H X R : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [AddCommGroup Y] [CommRing R] [Algebra k R]

/-- The points of the fixed subgroup are those with constant orbit. -/
theorem mem_range_fixedIdeal_iff {T : CharacterAction k H X} {l : X →+ ℤ} {g : Points k H R} :
    g ∈ (subgroupPoints (R := R) (fixedIdeal T l)).range ↔
      orbit T l g = pointsMap k H (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) g := by
  have h := forall_fixedIdeal_iff T l g
  refine ⟨?_, fun h' => exists_subgroupPoints_eq _ (h.2 fun a => congrArg (pointHom · a) h')⟩
  rintro ⟨m, rfl⟩
  exact Units.ext (WithConv.ext (AlgHom.ext (h.1 fun a ha => subgroupPoints_vanish _ m ha)))

variable (D : CellDatum k H ι X Y) {l : X →+ ℤ}

/-- Points of the torus are points of the centraliser of a cocharacter. -/
theorem tor_mem_range (t : Multiplicative X →* R) :
    D.tor t ∈ (subgroupPoints (R := R) (fixedIdeal (innerAction D.torus) l)).range := by
  rw [mem_range_fixedIdeal_iff, D.map_tor]
  change D.tor _ * pointsMap k H _ (D.tor t) * (D.tor _)⁻¹ = _
  rw [D.map_tor, D.tor_comm, mul_inv_cancel_right]

/-- Root points of a root on which a cocharacter vanishes are points of its centraliser. -/
theorem x_mem_range {i : ι} (hi : l (D.P.root i) = 0) (r : R) :
    D.x i r ∈ (subgroupPoints (R := R) (fixedIdeal (innerAction D.torus) l)).range := by
  rw [mem_range_fixedIdeal_iff, D.map_x]
  change D.tor (cocharacterPoint l R) * pointsMap k H _ (D.x i r) * (D.tor _)⁻¹ = _
  rw [D.map_x, D.tor_x]
  congr 1
  change LaurentPolynomial.T (l (D.P.root i)) * _ = _
  rw [hi, LaurentPolynomial.T_zero, one_mul]

end SatakeTheory.Parabolic

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {C : TwoChartCurve k} {T : TwoChartTorsor H C k} {ψ : k ⊗[k] C.A →ₐ[k] F} {s : T.RationalPoint ψ}

/-- Points of the group over the ring of a place keep regular points. -/
theorem IsRegularAt.act {x : Place k F} (hs : s.IsRegularAt x) {g : Points k H F}
    (hg : g ∈ integralPoints k H x) : (s.act g).IsRegularAt x := by
  obtain ⟨g, rfl⟩ := hg
  have key {B : Type u} [CommRing B] [Algebra k B] {φ : B →ₐ[k] k ⊗[k] C.A} {E : AffineTorsor k H B}
      (f : AffineTorsor.Hom φ E T.P) (hf : ∀ a, s.eval (f.toAlgHom a) ∈ x.ring) (a : E.A) :
      T.P.act s.eval (pointsMap k H (IsScalarTower.toAlgHom k x.ring F) g) (f.toAlgHom a) ∈
        x.ring := by
    let s' : E.A →ₐ[k] x.ring :=
      { toRingHom := (s.eval.comp f.toAlgHom).toRingHom.codRestrict x.ring.toSubring hf
        commutes' c := Subtype.ext ((s.eval.comp f.toAlgHom).commutes c) }
    have h : (T.P.act s.eval (pointsMap k H (IsScalarTower.toAlgHom k x.ring F) g)).comp
        f.toAlgHom = (IsScalarTower.toAlgHom k x.ring F).comp (E.act s' g) := by
      rw [f.act_comp, E.comp_act]
      rfl
    exact (DFunLike.congr_fun h a : _ = _) ▸ (E.act s' g a).2
  exact ⟨fun hx => key T.ι₀ (hs.1 hx), fun hx => key T.ι₁ (hs.2 hx)⟩

variable {ι Y : Type*} {X : Type u} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
  {b : D.P.Base} {β β' : D.BorelForm F b}

theorem _root_.HopfAlgebra.CellDatum.BorelForm.Joined.symm (h : β.Joined β') : β'.Joined β := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p⁻¹, fun x => ?_⟩
  convert inv_mem (hp x) using 1
  group

/-- Joined families are those of one torsor. -/
theorem exists_forall_isRegularAt_of_joined (hβ : ∀ x, (s.act (β.point x)).IsRegularAt x)
    (h : β'.Joined β) : ∃ s' : T.RationalPoint ψ, ∀ x, (s'.act (β'.point x)).IsRegularAt x := by
  obtain ⟨p, hp⟩ := h
  refine ⟨s.act p, fun x => ?_⟩
  convert (hβ x).act (hp x) using 1
  simp only [act, ← T.P.act_mul]
  congr 2
  group

/-- **Bundles of large degree come from a Levi subgroup**, with the same degrees. -/
theorem exists_levi [IsAlgClosed k] [CharZero k] [IsCurveField k F] [Finite ι] [D.P.IsReduced]
    (hψ : TwoChartCurve.IsFunctionField ψ) (hβ : ∀ x, (s.act (β.point x)).IsRegularAt x)
    {l : X →+ ℤ} (hl : ∀ i, b.IsPos i → l (D.P.root i) ≤ 0)
    (hdeg : ∀ i, l (D.P.root i) < 0 → 2 * (genus k F : ℤ) - 2 < β.degree (D.P.root i)) :
    ∃ U : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k,
      Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T U) ∧
      D.HasDegrees b (Bialgebra.Quotient.mkBialgHom (R := k) _) ψ U β.degree := by
  obtain ⟨β', h, htor, hβ'⟩ := β.exists_joined_of_dominant (l := -l)
    (fun i hi => neg_nonneg.2 (hl i hi)) fun i hi => hdeg i (neg_pos.1 hi)
  obtain ⟨s', hs'⟩ := exists_forall_isRegularAt_of_joined hβ h
  have hm (x) : β'.point x ∈
      (subgroupPoints (R := F) (fixedIdeal (innerAction D.torus) l)).range := by
    refine mul_mem ((Subgroup.closure_le _).2 ?_ (hβ' x)) (tor_mem_range D _)
    rintro _ ⟨i, hi, r, rfl⟩
    exact x_mem_range D (neg_eq_zero.1 hi.2) r
  choose m hm using hm
  obtain ⟨U, r, t, -, ht⟩ := exists_familyAlong
    (π := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction D.torus) l)) hψ
    Ideal.Quotient.mk_surjective s' m fun x => by
      have h := hs' x
      rw [← hm] at h
      exact h
  refine ⟨U, ⟨r⟩, t, β', m, ?_, fun x => ⟨hm x, ht x⟩⟩
  ext χ
  change -∑ᶠ x, ord x (β'.torus x _) = _
  rw [htor]
  rfl

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint
