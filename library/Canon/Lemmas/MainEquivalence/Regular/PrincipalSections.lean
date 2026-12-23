import Canon.Lemmas.MainEquivalence.Parabolic.LeviReduction
import Canon.Lemmas.MainEquivalence.Regular.FieldSlice
import Canon.Lemmas.MainEquivalence.Regular.OppositeDegrees
import Canon.Lemmas.MainEquivalence.Regular.OppositeForms
import Canon.Lemmas.MainEquivalence.Regular.RegularForm
import Canon.Lemmas.MainEquivalence.Regular.VerticalBracket
import Canon.Lemmas.MainEquivalence.Torsors.OppositeBase
import Canon.Lemmas.MainEquivalence.Torsors.PositiveRoots

/-!
# Sections of the adjoint bundle with a principal covector

A nilpotent covector of a torsor on a curve is not zero at the simple roots and zero at all higher
ones, in the frame of a Borel form. If the degrees of this form are large, the covector has weight 2
for a section of the adjoint bundle: minus the sum of the positive coroots plus nilpotent terms.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_vertical_lie_eq`: Borel forms whose
  degrees are maximal among those of the opposite forms.
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_vertical_lie_eq_of_degree`: Borel
  forms with the degrees of the differentials.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra KaehlerDifferential TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra.AffineTorsor (verticalValue verticalValue_act verticalValue_lie_eq)

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H F X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] [Field F] [Algebra k F] [IsCurveField k F]
  {C : TwoChartCurve k} [IsDedekindDomain (k ⊗[k] C.A₀)] [IsDedekindDomain (k ⊗[k] C.A₁)]
  {ψ : k ⊗[k] C.A →ₐ[k] F} {T : TwoChartTorsor H C k} {ι : Type u} {Y : Type*} [AddCommGroup X]
  [Module.Finite ℤ X] [AddCommGroup Y] [Fintype ι] {D : CellDatum k H ι X Y} [D.P.IsReduced]
  {b : D.P.Base} (hψ : TwoChartCurve.IsFunctionField ψ) (hG : IsReductive k H)
  (hD : Function.Surjective D.torus) {s : T.RationalPoint ψ}
  {Φ : tangentSpace k H F →ₗ[F] Ω[F⁄k]} {η : Ω[F⁄k]} (hη : η ≠ 0)
  {σ : F ⊗[k] Module.Dual k (PointDerivation k H)}
  (hσ : ∀ v, coadjointValue σ v • η = Φ (tangentBaseChange (Algebra.ofId k F) (toTangent v)))
  (hN : IsNilpotentCoadjoint σ) (h₁ : ∀ p, b.height p = 1 → Φ ((D.isRootHom p).rootTangent F) ≠ 0)
  (h₀ : ∀ p, 1 < b.height p → Φ ((D.isRootHom p).rootTangent F) = 0) {β : D.BorelForm F b}
  (hβ : ∀ x, (s.act (β.point x)).IsRegularAt x)

include hψ hG hD hη hσ hN h₁ h₀ hβ in
/-- **A section of the adjoint bundle for which a nilpotent covector has weight 2.** No Borel form
for the opposite base, in a frame in which the covector is the sum over the simple roots, may have a
larger degree than the given one. -/
theorem exists_vertical_lie_eq {χ : X} (hχ : ∀ i ∈ b.support, 0 < D.P.coroot' i χ)
    (hdeg : ∀ q ∈ D.rootSubgroup {i | b.IsPos i}, (∀ c a,
        Φ (tangentAdjoint q (bigCellTangent D.isRootHom (c, a))) =
          ∑ p with b.height p = 1, a p • Φ ((D.isRootHom p).rootTangent F)) →
      ∀ b' : D.P.Base, (∀ i, b'.IsPos i ↔ ¬ b.IsPos i) → ∀ β' : D.BorelForm F b',
        (∀ x, ((s.act q).act (β'.point x)).IsRegularAt x) → β'.degree χ ≤ β.degree χ) :
    ∃ κ : T.P.vertical,
      (∃ κ₀ : T.P₀.vertical, ∀ a, κ.1 (T.ι₀.toAlgHom a) = T.ι₀.toAlgHom (κ₀.1 a)) ∧
      (∃ κ₁ : T.P₁.vertical, ∀ a, κ.1 (T.ι₁.toAlgHom a) = T.ι₁.toAlgHom (κ₁.1 a)) ∧
      (∃ a : ι → F, (∀ i, ¬ b.IsPos i → a i = 0) ∧ verticalValue s.eval κ =
        bigCellTangent D.isRootHom (-(Int.castAddHom F).comp (D.level b), a)) ∧
      ∀ κ' : T.P.vertical,
        Φ (verticalValue s.eval ⁅κ, κ'⁆) = (2 : F) • Φ (verticalValue s.eval κ') := by
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  -- the form as a multiple of `η`
  let ε : F ≃ₗ[F] Ω[F⁄k] := .ofBijective (LinearMap.toSpanSingleton F _ η)
    ⟨smul_left_injective F hη, exists_smul_eq_of_ne_zero hη⟩
  let φ : tangentSpace k H F →ₗ[F] F := ε.symm.toLinearMap ∘ₗ Φ
  have hε (v) : Φ v = φ v • η := (ε.apply_symm_apply (Φ v)).symm
  obtain ⟨v, hφ⟩ := hG.exists_forall_eq_trace_mul (D := D) hV φ
  have hv : IsNilpotent (V.tangentMat v) :=
    (hG.isNilpotentCoadjoint_iff_isNilpotent (D := D) hV fun ξ ↦ by
      rw [← hφ]
      exact smul_left_injective F hη ((hσ ξ).trans (hε _))).1 hN
  -- a frame in which the form is the sum over the simple roots
  obtain ⟨q, hq, hφq⟩ := V.exists_apply_tangentAdjoint_eq_sum (b := b) hG hV hφ hv
    (fun p hp h ↦ h₁ p hp (by rw [hε, h, zero_smul]))
    fun p hp ↦ (smul_eq_zero.1 ((hε _).symm.trans (h₀ p hp))).resolve_right hη
  have hΦq (c a) : Φ (tangentAdjoint q (bigCellTangent D.isRootHom (c, a))) =
      ∑ p with b.height p = 1, a p • Φ ((D.isRootHom p).rootTangent F) := by
    simp only [hε, hφq, Finset.sum_smul, smul_smul, mul_comm]
  -- the frame differs from regular ones by points of the torus
  obtain ⟨b', hb'⟩ := b.exists_isPos_iff_not
  obtain ⟨β', hβ'⟩ := (s.act q).exists_borelForm (D := D) b'
  have hact (g g' : Points k H F) : (s.act g).act g' = s.act (g * g') := by
    simp only [act, T.P.act_mul]
  have hreg (x) : (s.act (q * D.tor (β.torus x))).IsRegularAt x := by
    have h := β.inv_point_mul_tor_mem hD V hb' hq (β' := β')
      (fun x ↦ (hβ x).inv_mul_mem (hact q _ ▸ hβ' x)) hχ (hdeg q hq hΦq b' hb' β' hβ') x
    have h' := (hβ' x).act h
    rwa [hact, hact, mul_assoc, mul_inv_cancel_left] at h'
  -- the section
  let l : X →+ ℤ := D.level b
  have hint (x : Place k F) : tangentAdjoint (q * D.tor (β.torus x))
      (tangentBaseChange (IsScalarTower.toAlgHom k x.ring F)
        (torusTangent D.torus (-(Int.castAddHom x.ring).comp l))) =
      tangentAdjoint q (torusTangent D.torus (-(Int.castAddHom F).comp l)) := by
    have h : ((IsScalarTower.toAlgHom k x.ring F : x.ring →+ F)).comp
        (-(Int.castAddHom x.ring).comp l) = -(Int.castAddHom F).comp l := by
      ext m
      simp
    rw [tangentMap_torusTangent, h, tangentAdjoint_mul]
    exact congrArg (tangentAdjoint q) (tangentAdjoint_torusPoint_torusTangent D.torus _ _)
  obtain ⟨κ, hκ, hκ₀, hκ₁⟩ := s.exists_vertical hψ fun x ↦ ⟨_, hreg x, _, hint x⟩
  refine ⟨κ, hκ₀, hκ₁, ?_, fun κ' ↦ ?_⟩
  · obtain ⟨w, hw, hqw⟩ := V.exists_tangentAdjoint_eq_add b hq
      (v := torusTangent D.torus (-(Int.castAddHom F).comp l)) (m := 0) fun i j h ↦ by
        rw [V.tangentMat_torusTangent] at h
        obtain rfl : i = j := of_not_not fun h₀ ↦ h (Matrix.diagonal_apply_ne _ h₀)
        rw [sub_self]
    obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq w
    obtain ⟨hc, ha⟩ := V.coord_eq_zero_of_mem_raising b hw
    refine ⟨a, fun i hi ↦ ha i ?_, ?_⟩
    · have h : b.height i ≤ 0 := not_lt.1 hi
      omega
    · rw [hκ, hqw, hc (by norm_num), bigCellTangent_apply, bigCellTangent_apply, map_zero, zero_add]
  · have hval (κ : T.P.vertical) := verticalValue_act s.eval q κ
    obtain ⟨c', a', hκ'⟩ := D.exists_bigCellTangent_eq (verticalValue (T.P.act s.eval q) κ')
    have h := verticalValue_lie_eq V (κ := κ) (s := T.P.act s.eval q)
      ((tangentAdjoint_inv_tangentAdjoint q _).symm.trans ((congrArg _ ((hval κ).trans hκ)).trans
        (tangentAdjoint_inv_tangentAdjoint q _))) hκ'.symm
    rw [← hval, ← hval κ', h, ← hκ', hΦq, hΦq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hl : -(-(Int.castAddHom F).comp l) (D.P.root p) = 2 := by
      simp [l, D.level_root, (Finset.mem_filter.1 hp).2]
    rw [hl, mul_smul]

include hψ hG hD hη hσ hN h₁ h₀ hβ in
/-- **A section of the adjoint bundle for which a nilpotent covector has weight 2**, if the given
Borel form has at least the degree of the differentials at the simple roots. -/
theorem exists_vertical_lie_eq_of_degree (hΦ : s.IsIntegralForm Φ)
    (hdeg : ∀ i ∈ b.support, 2 * genus k F - 2 ≤ β.degree (D.P.root i)) :
    ∃ κ : T.P.vertical,
      (∃ κ₀ : T.P₀.vertical, ∀ a, κ.1 (T.ι₀.toAlgHom a) = T.ι₀.toAlgHom (κ₀.1 a)) ∧
      (∃ κ₁ : T.P₁.vertical, ∀ a, κ.1 (T.ι₁.toAlgHom a) = T.ι₁.toAlgHom (κ₁.1 a)) ∧
      (∃ a : ι → F, (∀ i, ¬ b.IsPos i → a i = 0) ∧ verticalValue s.eval κ =
        bigCellTangent D.isRootHom (-(Int.castAddHom F).comp (D.level b), a)) ∧
      ∀ κ' : T.P.vertical,
        Φ (verticalValue s.eval ⁅κ, κ'⁆) = (2 : F) • Φ (verticalValue s.eval κ') := by
  classical
  obtain ⟨n, hn⟩ := b.exists_sum_isPos_eq
  refine s.exists_vertical_lie_eq hψ hG hD hη hσ hN h₁ h₀ hβ
    (χ := ∑ᶠ (i) (_ : b.IsPos i), D.P.root i) (fun i hi ↦ ?_) fun q _ hq b' hb' β' hβ' ↦ ?_
  · have h := b.flip.toLinearMap_root_sum_posCoroot i
    simp only [b.isPos_flip_iff] at h
    refine (h.trans ?_).symm ▸ (two_pos : (0 : ℤ) < 2)
    rw [b.flip.height_one_of_mem_support hi, mul_one]
  · rw [hn, map_sum, map_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_nsmul, map_nsmul]
    refine nsmul_le_nsmul_right (le_trans ?_ (hdeg i i.2)) _
    obtain ⟨m, -, V, -⟩ := exists_weightRep D.torus
    have hi := b.height_one_of_mem_support i.2
    have hb (p : ι) (h : b.height p = 1) : b'.height p = -1 := by
      rw [RootPairing.Base.height_eq_neg hb', h]
    refine degree_root_le V (hΦ.act q) hβ' (hb i hi) ?_ fun c a ha ↦ ?_
    · have h := hq 0 (Pi.single i 1)
      simp only [bigCellTangent_apply, map_zero, zero_add, Pi.single_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mem_filter, true_and, hi]
        at h
      exact h ▸ h₁ i hi
    · exact (hq c a).trans (Finset.sum_eq_zero fun p hp ↦ by
        rw [ha p (by rw [hb p (Finset.mem_filter.1 hp).2]; norm_num), zero_smul])

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint
