/-
Line bundles over the moduli space whose products with their inverses have algebraic sections.
-/
import Canon.Lemmas.QuantumRep.AnalyticSections.LineOfProducts
import Canon.Lemmas.FurtherProofs.TwistedModuli.Proofs.ModuliVariety

/-!
# Line bundles with enough products of sections are powers of the prequantum line bundle

Let `S` be a set of sections without common zero of a line bundle over the moduli space and `T` one
of its inverse, both given as functions on the circle bundle of the prequantum line bundle `L`.  If
the products `s t` are holomorphic sections of a power of `L`, then the line bundle is a power of
`L`.

## Main result

* `QuantumRep.SUn.QuantumModuli.exists_trivialisation`
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Filter FlatConnection
open StatementNotions StatementNotions.SchemePoints QuantumRep.AnalyticSections FurtherTheory
open FurtherTheory.Faithful
open scoped Manifold MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n}

/-- **A line bundle with enough products of sections is a power of the prequantum line bundle**: a
function `τ` without zeros takes its sections, times those of one power, to sections of another. The
sections of the first power have no common zero. -/
theorem exists_trivialisation (Q : QuantumModuli g n d) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {m : ℕ+} {S T : Set (Q.Total → ℂ)}
    (hST : ∀ s ∈ S, ∀ t ∈ T, s * t ∈ Q.globalSections m h hh) (hS : ∀ p, ∃ s ∈ S, s p ≠ 0)
    (hT : ∀ p, ∃ t ∈ T, t p ≠ 0) :
    ∃ (q r : ℕ+) (τ : Q.Total → ℂ), (∀ p, τ p ≠ 0) ∧
      (∀ p, ∃ u ∈ Q.globalSections q h hh, u p ≠ 0) ∧
        ∀ s ∈ S, ∀ u ∈ Q.globalSections q h hh, s * u * τ ∈ Q.globalSections r h hh := by
  obtain ⟨X, L, Φ, U, hP, _, hX, hΦ, hU, ⟨hL, hgen⟩, ⟨v, hv⟩, -⟩ := Q.exists_moduliVariety hh
  have := CautisKamnitzer.isProper_of_isProjectiveOverComplex hP
  have := connectedSpace_moduli (d := d) Q.two_le_genus Q.rank_pos
  obtain ⟨ρ, hρ⟩ := (LaszloCone.hasConeCharts (d := d) Q.two_le_genus Q.rank_pos).dense.nonempty
  have hU₀ : (U : Set X.left).Nonempty := ⟨basePoint (Φ.symm ρ), mem_pointsIn_iff.1
    ((hU _).2 (by rwa [Φ.apply_symm_apply]))⟩
  have hU' (p) (hp : p ∈ pointsIn U) := (hU p).1 hp
  have hx : Function.Surjective fun p => Φ.symm (Q.proj p) :=
    Φ.symm.surjective.comp Q.isQuotientMap_proj.surjective
  obtain ⟨w, hw⟩ := hv.exists_tensorPower hL.1 Φ hΦ m
  have hM := isInvertible_tensorPower hL.1 m
  obtain ⟨N, σ, hN, hσ⟩ := hw.exists_line_of_products hx hM (S := S) (T := T) (fun s t => by
    have h1 := hST s s.2 t t.2
    rwa [← hw.range_eq_globalSections hX hM Φ hΦ hU₀ hU'] at h1) hS hT
  -- the class of the line bundle is a power
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1
    (hgen ▸ Subgroup.mem_top (Scheme.LineClass.mk N hN) : _ ∈ Subgroup.zpowers _)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (isAmple_quantumModuli Q h hh)
  obtain ⟨q, hKq, r, hr⟩ : ∃ q : ℕ+, K ≤ q ∧ ∃ r : ℕ+, (r : ℤ) = q + j := by
    refine ⟨K + j.natAbs.succPNat, (PNat.lt_add_right _ _).le,
      ⟨((K + j.natAbs.succPNat : ℕ+) + j : ℤ).toNat, ?_⟩, ?_⟩ <;>
    simp only [PNat.mk_coe, PNat.add_coe, Nat.succPNat_coe] <;> omega
  obtain ⟨hq, hq'⟩ := exists_mk_tensorPower_eq hL.1 q
  obtain ⟨_, hr'⟩ := exists_mk_tensorPower_eq hL.1 r
  obtain ⟨e⟩ : Nonempty (tensorPower L r ≅ tensorObj N (tensorPower L q)) := by
    refine Scheme.LineClass.mk_eq_mk_iff.1 (hr'.trans ?_ : _ = Scheme.LineClass.mk _
      (hN.tensorObj hq))
    rw [← zpow_natCast, hr, add_comm, zpow_add, hj, zpow_natCast, ← hq']
    rfl
  -- the values of the sections of the powers and of the product
  obtain ⟨u, hu⟩ := hv.exists_tensorPower hL.1 Φ hΦ q
  obtain ⟨w', hw'⟩ := hv.exists_tensorPower hL.1 Φ hΦ r
  obtain ⟨v', hv'⟩ := exists_isAnalyticLine_of_iso hw' e
  have hur := hu.range_eq_globalSections hX hq Φ hΦ hU₀ hU'
  have H (p : Q.Total) : ∃ (k : S × T) (b : Γ(tensorPower L q, ⊤)), k.1.1 p ≠ 0 ∧ k.2.1 p ≠ 0 ∧
      u b p ≠ 0 := by
    obtain ⟨s, hs, hsp⟩ := hS p
    obtain ⟨t, ht, htp⟩ := hT p
    obtain ⟨F, hF, hFp⟩ := (hK q hKq).1 p
    obtain ⟨b, rfl⟩ := hur.ge hF
    exact ⟨(⟨s, hs⟩, ⟨t, ht⟩), b, hsp, htp, hFp⟩
  choose k b hks hkt hb using H
  let τ (p : Q.Total) : ℂ := v' (tmul (σ (k p)) (b p)) p / ((k p).1.1 p * u (b p) p)
  -- near every point the products of the generators generate the product
  have hloc (p : Q.Total) : ∃ W : X.left.Opens, Φ.symm (Q.proj p) ∈ pointsIn W ∧
      IsGenerator (tensorPower L q) ((tensorPower L q).res (le_top : W ≤ ⊤) (b p)) ∧
        IsGenerator N (N.res (le_top : W ≤ ⊤) (σ (k p))) ∧ ∀ l : S × T, ∃ f : Γ(X.left, W),
          f • N.res (le_top : W ≤ ⊤) (σ (k p)) = N.res (le_top : W ≤ ⊤) (σ l) ∧
            evalOrZero f (Φ.symm (Q.proj p)) * (k p).1.1 p = l.1.1 p := by
    obtain ⟨W, hpW, h1, h2⟩ := hσ (k p) p (hks p) (hkt p)
    have hpb : Φ.symm (Q.proj p) ∈ pointsIn (nonvanishingLocus _ (b p)) := by
      have h3 := (hu.apply_eq_zero_iff hq (b p) p).trans
        (Checks.AmpleSections.pullbackSec_eq_zero_iff hq _ _)
      rw [apply_closedPoint] at h3
      exact mem_pointsIn_iff.2 (not_not.1 fun h4 => hb p (h3.2 h4))
    have h3 := (isGenerator_res_nonvanishingLocus hq (b p)).res (inf_le_right : W ⊓ _ ≤ _)
    have h4 := h1.res (inf_le_left : W ⊓ nonvanishingLocus _ (b p) ≤ W)
    rw [res_res] at h3 h4
    have hp : Φ.symm (Q.proj p) ∈ pointsIn (W ⊓ nonvanishingLocus _ (b p)) := by
      rw [pointsIn_inf]
      exact ⟨hpW, hpb⟩
    refine ⟨_, hp, h3, h4, fun l => ?_⟩
    obtain ⟨f, hf, hfp⟩ := h2 l
    refine ⟨X.left.presheaf.map (homOfLE inf_le_left).op f, ?_, by rwa [evalOrZero_res _ _ hp]⟩
    have h5 := congrArg (N.res (inf_le_left : W ⊓ nonvanishingLocus _ (b p) ≤ W)) hf
    rw [res_smul, res_res, res_res] at h5
    exact h5.symm
  have hτ (l : S × T) (c : Γ(tensorPower L q, ⊤)) (p : Q.Total) :
      v' (tmul (σ l) c) p = l.1.1 p * u c p * τ p := by
    obtain ⟨W, hp, hbW, hσW, h1⟩ := hloc p
    obtain ⟨f, hf, hfp⟩ := h1 l
    obtain ⟨f', hf'⟩ := (hbW _ le_rfl).2 ((tensorPower L q).res le_top c)
    dsimp only at hf'
    rw [res_self] at hf'
    have h2 : (f * f') • (tensorObj N (tensorPower L q)).res (le_top : W ≤ ⊤)
        (tmul (σ (k p)) (b p)) = (tensorObj N (tensorPower L q)).res le_top (tmul (σ l) c) := by
      refine Eq.trans ?_ (res_tmul le_top (σ l) c).symm
      refine Eq.trans ?_ (congrArg₂ tmul hf hf')
      rw [smul_tmul_left, tmul_smul_right, smul_smul]
      exact congrArg _ (res_tmul le_top (σ (k p)) (b p))
    rw [value_eq_mul hv'.smul le_top le_top h2 hp, value_eq_mul hu.smul le_top le_top hf' hp,
      evalOrZero_mul _ _ hp, ← hfp]
    have h3 := hks p
    have h4 := hb p
    simp only [τ]
    field_simp
  refine ⟨q, r, τ, fun p => div_ne_zero ?_ (mul_ne_zero (hks p) (hb p)), (hK q hKq).1,
    fun s hs F hF => ?_⟩
  · obtain ⟨W, hp, hbW, hσW, -⟩ := hloc p
    have h1 := hv'.ne_zero _ (hσW.tmul hbW) p hp
    rwa [← res_tmul, hv'.res _ _ hp] at h1
  · obtain ⟨c, rfl⟩ := hur.ge hF
    obtain ⟨p, -⟩ := Q.isQuotientMap_proj.surjective ρ
    obtain ⟨t, ht, -⟩ := hT p
    rw [← hv'.range_eq_globalSections hX (hN.tensorObj hq) Φ hΦ hU₀ hU']
    exact ⟨tmul (σ (⟨s, hs⟩, ⟨t, ht⟩)) c, funext (hτ _ c)⟩

end QuantumRep.SUn.QuantumModuli
