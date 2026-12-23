/-
The cusps of a marked lattice vertex have translations.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Bridge.CuspTranslations
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.CuspVector
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeMembers
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Elementary

/-!
# Translations at the cusps of a marked lattice

The even part of an end of a marked lattice vertex is commutative.  So an even element that keeps
the heights of a chart commutes with two independent translations there, and is a translation
itself: a certificate with marks gives what the completeness of the exact tests asks of the cusps.

## Main results

* `LowDimensionalTopology.exists_horizontal_of_isTranslation`.
* `LowDimensionalTopology.LatticeData.IsCertificate.exists_translation`.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord DihedralGroup
open LowDimensionalTopology.GraphSystems
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

universe u

/-- **A translation at the vector of a chart is horizontal in the chart**, by the part of its
vector across the null vector. -/
theorem exists_horizontal_of_isTranslation {a g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2} {c : ℝ}
    (hc : c ≠ 0) {b : ℝ × EuclideanSpace ℝ (Fin 3)} (hb : lorentzProd b (cuspVector a c) = 0)
    (hg : IsTranslation (cuspVector a c) b g) :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (μ : ℝ),
      b = linearRep a⁻¹ (c⁻¹ • horizontalVector v) + μ • cuspVector a c ∧
      ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x) := by
  set w := linearRep a b with hw
  have hbw : b = linearRep a⁻¹ w := (linearRep_inv_apply a b).symm
  have hw0 : lorentzProd w (infinityVector 2) = 0 := by
    rw [hbw, cuspVector, lorentzProd_linearRep, map_smul, smul_eq_mul] at hb
    exact (mul_eq_zero.1 hb).resolve_left hc
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => c * w.2 i.castSucc with hv
  have hdec : w = c⁻¹ • horizontalVector v + (w.1 / c) • (c • infinityVector 2) := by
    rw [smul_smul, div_mul_cancel₀ _ hc]
    simp [lorentzProd_apply, infinityVector, EuclideanSpace.inner_single_right, sub_eq_zero,
      -Fin.reduceLast] at hw0
    refine Prod.ext (by simp [horizontalVector, infinityVector]) ?_
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [horizontalVector, infinityVector, -Fin.reduceLast] using hw0.symm
    · simp [horizontalVector, infinityVector, hv, hc, -Fin.reduceLast]
  have hperp : lorentzProd (c⁻¹ • horizontalVector v) (c • infinityVector 2) = 0 := by
    simp [lorentzProd_horizontalVector_infinityVector]
  refine ⟨v, w.1 / c, ?_, fun x => ?_⟩
  · rw [hbw, cuspVector, ← map_smul (linearRep a⁻¹) (w.1 / c), ← map_add, ← hdec]
  refine dist_eq_zero.1 (cosh_injOn dist_nonneg (le_refl (0 : ℝ)) ?_)
  suffices e : hyperboloid (a (g x)) = hyperboloid (similarity 1 one_pos (.refl ℝ _) v (a x)) by
    rw [cosh_zero, ← lorentzProd_hyperboloid, e, lorentzProd_hyperboloid, dist_self, cosh_zero]
  rw [← linearRep_hyperboloid, ← linearRep_hyperboloid g, hg, linearRep_translate, ← hw,
    cuspVector, linearRep_apply_inv_apply, linearRep_hyperboloid,
    hyperboloid_similarity_one hc]
  set z := hyperboloid (a x)
  rw [hdec]
  simp only [translate, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, lorentzProd_horizontalVector_infinityVector, isFutureNull_infinityVector.1,
    lorentzProd_comm (infinityVector 2) (horizontalVector v)]
  module

namespace LatticeData.IsCertificate

variable {G : Type u} {J : Type*} [Group G] [Finite J] {X : MarkedVertex G}
  {D : LatticeData G J} {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

omit [Finite J] in
/-- The even parts of the ends are commutative. -/
theorem commute_of_mem_stab (hm : D.Marks X.ends X.mark)
    (heven : ∀ e ∈ X.ends, match X.mark e with
      | .inl f => ∀ y, X.parity (f y) = 1
      | .inr f => (∀ t, X.parity (f (t, 1)) = 1) ∧
          ∀ j, X.parity (f (1, sr j)) = Multiplicative.ofAdd 1)
    {j : J} {p q : G} (hp : p ∈ D.stab j) (hq : q ∈ D.stab j) (hp' : X.parity p = 1)
    (hq' : X.parity q = 1) : Commute p q := by
  obtain ⟨e, he, x, hx⟩ := hm.surj j
  have hmem : ∀ {z}, z ∈ D.stab j → x * z * x⁻¹ ∈ (X.mark e).range := fun {z} hz => by
    rw [hx, show x⁻¹ * (x * z * x⁻¹) * x = z by group]
    exact hz
  have hpar : ∀ {z}, X.parity z = 1 → X.parity (x * z * x⁻¹) = 1 := fun {z} hz => by simp [hz]
  suffices key : Commute (x * p * x⁻¹) (x * q * x⁻¹) from (Commute.conj_iff x).1 key
  have hev := heven e he
  have hp1 := hmem hp
  have hq1 := hmem hq
  have hp2 := hpar hp'
  have hq2 := hpar hq'
  generalize x * p * x⁻¹ = p₁ at hp1 hp2 ⊢
  generalize x * q * x⁻¹ = q₁ at hq1 hq2 ⊢
  generalize X.mark e = me at hp1 hq1 hev
  rcases me with f | f
  · obtain ⟨s, rfl⟩ := hp1
    obtain ⟨t, rfl⟩ := hq1
    exact (Commute.all s t).map f
  · have hrot : ∀ w : AnnulusEnd, X.parity (f w) = 1 → ∃ i, w.2 = r i := by
      rintro ⟨t, i | i⟩ h
      · exact ⟨i, rfl⟩
      · rw [show ((t, sr i) : AnnulusEnd) = (t, 1) * (1, sr i) by simp, map_mul, map_mul, hev.1,
          hev.2, one_mul] at h
        exact absurd h (by decide)
    obtain ⟨⟨s, w⟩, rfl⟩ := hp1
    obtain ⟨⟨t, w'⟩, rfl⟩ := hq1
    obtain ⟨i, rfl⟩ := hrot _ hp2
    obtain ⟨i', rfl⟩ := hrot _ hq2
    refine Commute.map (show ((s, r i) : AnnulusEnd) * (t, r i') = (t, r i') * (s, r i) from ?_) f
    simp [mul_comm, add_comm]

/-- **The cusps of a marked certified lattice have translations.** -/
theorem exists_translation (h : D.IsCertificate ρ X.parity.ker) [X.parity.ker.FiniteIndex]
    (htf : ∀ g ∈ X.parity.ker, IsOfFinOrder g → g = 1) (hm : D.Marks X.ends X.mark)
    (heven : ∀ e ∈ X.ends, match X.mark e with
      | .inl f => ∀ y, X.parity (f y) = 1
      | .inr f => (∀ t, X.parity (f (t, 1)) = 1) ∧
          ∀ j, X.parity (f (1, sr j)) = Multiplicative.ofAdd 1)
    (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) :
    ∀ g ∈ cuspStab (X.parity.ker.map ρ) a, (∀ x, (a (g x)).height = (a x).height) →
      ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x) := by
  rintro _ ⟨⟨u, hu, rfl⟩, hmem⟩ hh
  rcases eq_or_ne u 1 with rfl | hu1
  · exact ⟨0, fun x => ext_horiz (by simp) (by simp)⟩
  have hΓ := h.isTorsionFreeLattice htf
  have hρ1 : ρ u ≠ 1 := fun e => hu1 (h.injective (e.trans (map_one ρ).symm))
  obtain ⟨s, hs, L, w, hT⟩ := exists_eq_similarity_of_boundaryMap_infty
    (g := a * ρ u * a⁻¹) (by
      have := boundaryMap_mem_fixedBoundary_conj (a := a) hmem
      rwa [boundaryMap_cuspPoint] at this)
  have hT' : ∀ x, a (ρ u x) = similarity s hs L w (a x) := fun x => by
    rw [← hT]
    simp
  obtain rfl : s = 1 := by
    have := hh (a.symm (mk' 0 1 one_pos))
    rw [hT', height_similarity, IsometryEquiv.apply_symm_apply, height_mk', mul_one] at this
    exact this
  suffices hL : ∀ x, L x = x from ⟨w, fun x => by
    rw [hT']
    exact ext_horiz (by simp [hL]) (by simp)⟩
  -- the cusp of the chart is that of a translate of a cusp of the lattice
  have huu : u * u ≠ 1 := fun e => hu1 (htf u hu (isOfFinOrder_iff_pow_eq_one.2
    ⟨2, two_pos, by rw [pow_two, e]⟩))
  have hmem2 : cuspPoint a ∈ fixedBoundary (ρ (u * u)) := by
    rw [mem_fixedBoundary] at hmem ⊢
    rw [map_mul, boundaryMap_mul, hmem, hmem]
  obtain ⟨v, hv⟩ := exists_translation_of_mem_cuspStab (Γ := Subgroup.zpowers (ρ (u * u)))
    (fun g hg => hΓ.free g ((Subgroup.zpowers_le.2
      (Subgroup.mem_map_of_mem ρ (X.parity.ker.mul_mem hu hu))) hg))
    (by
      rintro _ ⟨k, rfl⟩
      exact ⟨ρ u ^ k, by rw [← (Commute.refl (ρ u)).mul_zpow, ← map_mul]⟩)
    a ⟨Subgroup.mem_zpowers _, hmem2⟩ fun x => by
      rw [map_mul, IsometryEquiv.mul_apply, hh, hh]
  obtain ⟨j, γ, hjγ⟩ := h.exists_nullAt_orthogonal htf (X.parity.ker.mul_mem hu hu) huu
    (isFutureNull_cuspVector a one_pos) (isTranslation_cuspVector one_pos hv)
  obtain ⟨r, hr, hnr⟩ := (h.nullAt_isFutureNull j γ).exists_smul_eq
    (isFutureNull_cuspVector a one_pos) hjγ
  have hn : D.nullAt ρ j γ = cuspVector a r⁻¹ := by
    rw [cuspVector, map_smul, ← show cuspVector a 1 = linearRep a⁻¹ (infinityVector 2) by
      rw [cuspVector, one_smul], hnr, inv_smul_smul₀ hr.ne']
  have hu' : γ⁻¹ * u * γ ∈ D.stab j := by
    rw [h.mem_stab_iff]
    have hfix : linearRep (ρ u) (D.nullAt ρ j γ) = D.nullAt ρ j γ := by
      rw [hn]
      exact linearRep_cuspVector hh _
    rw [nullAt] at hfix ⊢
    rw [map_mul, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hfix,
      ← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
      one_apply_eq_self]
  have hpar : X.parity (γ⁻¹ * u * γ) = 1 := by simp [MonoidHom.mem_ker.1 hu]
  -- two translations at this cusp that commute with the element
  have hsnd : X.parity (D.sndGen j * D.sndGen j) = 1 := by
    have key : ∀ t : Multiplicative (ZMod 2), t * t = 1 := by decide
    rw [map_mul, key]
  have hsndmem : D.sndGen j * D.sndGen j ∈ D.stab j :=
    (D.stab j).mul_mem (Subgroup.subset_closure (.inl (.inr rfl)))
      (Subgroup.subset_closure (.inl (.inr rfl)))
  have hfstmem : D.fstGen j ∈ D.stab j := Subgroup.subset_closure (.inl (.inl rfl))
  have hmove : ∀ (p : G) (b : ℝ × EuclideanSpace ℝ (Fin 3)), p ∈ D.stab j → X.parity p = 1 →
      lorentzProd b (D.null j) = 0 → IsTranslation (D.null j) b (ρ p) →
      ∃ (z : EuclideanSpace ℝ (Fin 2)) (μ : ℝ), linearRep (ρ γ) b =
        linearRep a⁻¹ (r⁻¹⁻¹ • horizontalVector z) + μ • cuspVector a r⁻¹ ∧ L z = z := by
    intro p b hp hp' hperp htr
    have htr' := htr.conj (ρ γ)
    rw [show linearRep (ρ γ) (D.null j) = cuspVector a r⁻¹ from hn] at htr'
    obtain ⟨z, μ, hz, hmap⟩ := exists_horizontal_of_isTranslation (inv_ne_zero hr.ne')
      (by rw [← show linearRep (ρ γ) (D.null j) = cuspVector a r⁻¹ from hn,
        lorentzProd_linearRep, hperp]) htr'
    refine ⟨z, μ, hz, ?_⟩
    have hc : Commute (γ⁻¹ * u * γ) p := commute_of_mem_stab hm heven hu' hp hpar hp'
    have hc' : u * (γ * p * γ⁻¹) = γ * p * γ⁻¹ * u := by
      rw [show u = γ * (γ⁻¹ * u * γ) * γ⁻¹ by group,
        show γ * (γ⁻¹ * u * γ) * γ⁻¹ * (γ * p * γ⁻¹) = γ * (γ⁻¹ * u * γ * p) * γ⁻¹ by group, hc.eq]
      group
    have hpt := congrArg (fun g => horiz (a (g (a.symm (mk' 0 1 one_pos))))) (congrArg ρ hc')
    simp only [map_mul, map_inv, IsometryEquiv.mul_apply] at hpt
    have hmap' : ∀ x, a (ρ γ (ρ p ((ρ γ)⁻¹ x))) = similarity 1 one_pos (.refl ℝ _) z (a x) :=
      fun x => by simpa [IsometryEquiv.mul_apply] using hmap x
    rw [hT', hmap', hmap', hT'] at hpt
    simp only [horiz_similarity, one_smul, IsometryEquiv.apply_symm_apply, horiz_mk',
      LinearIsometryEquiv.coe_refl, id_eq, map_zero, zero_add] at hpt
    rw [add_comm w z] at hpt
    exact add_right_cancel hpt
  obtain ⟨z₁, μ₁, hb₁, hz₁⟩ := hmove _ _ hfstmem (MonoidHom.mem_ker.1 (h.fstGen_mem j))
    (h.fstVec_perp j) (h.isTranslation_fst j)
  obtain ⟨z₂, μ₂, hb₂, hz₂⟩ := hmove _ (D.sndVec j + D.sndVec j) hsndmem hsnd
    (by simp [h.sndVec_perp j]) (by
      rw [map_mul]
      exact (h.isTranslation_snd j).mul (h.isFutureNull j).1 (h.sndVec_perp j) (h.sndVec_perp j)
        (h.isTranslation_snd j))
  have hli : LinearIndependent ℝ ![z₁, z₂] := by
    have hg : 0 < gram (linearRep (ρ γ) (D.fstVec j))
        (linearRep (ρ γ) (D.sndVec j + D.sndVec j)) := by
      have := h.gram_pos j
      simp only [gram, lorentzProd_linearRep, map_add, LinearMap.add_apply] at this ⊢
      linarith
    rw [hb₁, hb₂] at hg
    simp only [gram, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      cuspVector, lorentzProd_linearRep, lorentzProd_horizontalVector,
      lorentzProd_horizontalVector_infinityVector, isFutureNull_infinityVector.1,
      lorentzProd_comm (infinityVector 2) (horizontalVector _), mul_zero, add_zero, inv_inv] at hg
    refine (LinearIndependent.pair_iff' fun e => ?_).2 fun t ht => ?_
    · rw [e] at hg
      simp at hg
    · subst ht
      simp only [real_inner_smul_left, real_inner_smul_right] at hg
      ring_nf at hg
      exact lt_irrefl _ hg
  exact fun x => LinearMap.congr_fun (LinearMap.ext_on_range
    (hli.span_eq_top_of_card_eq_finrank (by simp))
    (f := L.toLinearEquiv.toLinearMap) (g := LinearMap.id)
    (Fin.forall_fin_two.2 ⟨hz₁, hz₂⟩)) x

end LatticeData.IsCertificate

end LowDimensionalTopology
