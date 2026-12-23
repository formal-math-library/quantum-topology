/-
The reflections of a lattice vertex centralised by surfaces.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.AllMirrors
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Bridge.CuspSubgroups
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Bridge.CuspTranslations
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.CuspVector
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeMembers

/-!
# The reflections of a lattice vertex centralised by surfaces

A commutative subgroup that is not cyclic meets a conjugate of the stabiliser of a cusp, as the
squares of its elements translate at a common point at infinity.  An element that commutes with it
lies in that stabiliser, so an odd involution that does so is at an annular end, where its even
centraliser is cyclic.  So a reflection centralised by a surface has genus two or more.

## Main results

* `LowDimensionalTopology.LatticeData.IsCertificate.exists_conj_mem_stab_of_commute`.
* `LowDimensionalTopology.LatticeData.IsCertificate.hasMirrorPlaces`.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel DihedralGroup
open LowDimensionalTopology.GraphSystems

noncomputable section

namespace LowDimensionalTopology.LatticeData.IsCertificate

variable {G J : Type*} [Group G] [Finite J] {D : LatticeData G J}
  {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G}

/-- **A commutative subgroup that is not cyclic meets a cusp.** -/
theorem exists_conj_mem_stab_of_commute [K.Normal] [K.FiniteIndex] (h : D.IsCertificate ρ K)
    (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1) {C : Subgroup G} (hCK : C ≤ K)
    (hcomm : ∀ a ∈ C, ∀ b ∈ C, Commute a b) (hcyc : ¬ IsCyclic C) :
    ∃ u ∈ C, u ≠ 1 ∧ ∃ (j : J) (γ : G), γ⁻¹ * u * γ ∈ D.stab j := by
  set r := ρ.comp K.subtype
  have hr : Function.Injective r := h.injective.comp Subtype.val_injective
  have hΓ : IsTorsionFreeLattice r.range := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact h.isTorsionFreeLattice htf
  obtain ⟨a, ha⟩ := exists_cuspPoint_of_commute hr hΓ (C.subgroupOf K)
    (fun g hg g' hg' => Subtype.ext (hcomm _ hg _ hg').eq)
    fun hc => hcyc ((Subgroup.subgroupOfEquivOfLe hCK).isCyclic.1 hc)
  obtain ⟨c, hc, hc1⟩ : ∃ c ∈ C, c ≠ 1 := by
    by_contra! hC
    have : Subsingleton C := ⟨fun x y => Subtype.ext ((hC x x.2).trans (hC y y.2).symm)⟩
    exact hcyc inferInstance
  have hne : c * c ≠ 1 := fun he => hc1 (htf c (hCK hc)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two, he]⟩))
  have hcc : c * c ∈ C := C.mul_mem hc hc
  set τ := r ⟨c * c, hCK hcc⟩ with hτ
  have hτ1 : τ ≠ 1 := fun he => hne (congrArg Subtype.val (hr (he.trans (map_one r).symm)))
  have hfix : fixedBoundary τ = {cuspPoint a} :=
    ha _ hcc fun he => hne (congrArg Subtype.val he)
  have hτΓ : τ ∈ cuspStab r.range a := ⟨⟨_, rfl⟩, by rw [hfix]; rfl⟩
  obtain ⟨L, b, hL⟩ := height_apply_of_mem_cuspStab (fun g hg g' hg' hg1 hg1' ξ h1 h2 =>
    fixedBoundary_eq_of_mem hΓ.free hΓ.finite_le hg hg' hg1 hg1' h1 h2) hτΓ hτ1
    (hfix ▸ Set.subsingleton_singleton) hτΓ
  -- the squares of the elements of the subgroup are translations
  let sq : C →* G :=
    { toFun := fun x => (x : G) * x
      map_one' := one_mul 1
      map_mul' := fun x y => by
        simp only [Subgroup.coe_mul, mul_assoc]
        rw [← mul_assoc (y : G) x, (hcomm y y.2 x x.2).eq, mul_assoc] }
  have hle : (ρ.comp sq).range ≤ r.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, hCK (C.mul_mem x.2 x.2)⟩, rfl⟩
  obtain ⟨v, hv⟩ := exists_translation_of_mem_cuspStab (Γ := (ρ.comp sq).range)
    (fun g hg x hx => hΓ.free g (hle hg) x hx)
    (by rintro _ ⟨x, rfl⟩; exact ⟨ρ x, (map_mul ρ _ _).symm⟩) a (g := τ)
    ⟨⟨⟨c, hc⟩, rfl⟩, hτΓ.2⟩ fun x => by rw [hL, height_similarity, one_mul]
  have htr := isTranslation_cuspVector one_pos hv
  have hn := isFutureNull_cuspVector a one_pos
  obtain ⟨j, γ, hjγ⟩ := h.exists_nullAt_orthogonal htf (hCK hcc) hne hn htr
  obtain ⟨s, hs, he⟩ := (h.nullAt_isFutureNull j γ).exists_smul_eq hn hjγ
  have h1 := htr.linearRep_null hn.1 (lorentzProd_translationVector_cuspVector a 1 v)
  rw [he, map_smul] at h1
  refine ⟨c * c, hcc, hne, j, γ, h.mem_stab_iff.2 ?_⟩
  have h2 : linearRep τ (D.nullAt ρ j γ) = D.nullAt ρ j γ := smul_right_injective _ hs.ne' h1
  simp only [nullAt, hτ, r, MonoidHom.comp_apply, Subgroup.coe_subtype] at h2 ⊢
  rw [map_mul, map_mul, mul_apply_eq_comp, map_mul, map_mul, mul_apply_eq_comp, h2, map_inv,
    linearRep_inv_apply]

variable {X : MarkedVertex G}

/-- **The reflections of a lattice vertex centralised by surfaces have places.** -/
theorem hasMirrorPlaces [X.parity.ker.FiniteIndex] (h : D.IsCertificate ρ X.parity.ker)
    (htf : ∀ g ∈ X.parity.ker, IsOfFinOrder g → g = 1) (hm : D.Marks X.ends X.mark)
    (hev : ∀ e ∈ X.ends, match X.mark e with
      | .inl f => ∀ y, X.parity (f y) = 1
      | .inr f => (∀ t, X.parity (f (t, 1)) = 1) ∧
          ∀ i, X.parity (f (1, sr i)) = Multiplicative.ofAdd 1)
    (hall : ∀ g, g * g = 1 → X.parity g ≠ 1 → ∃ j ∈ X.mirrors, IsConj g (X.mirror j)) :
    HasMirrorPlaces X := by
  intro x hx hodd g hg hsurface
  by_cases hg2 : 2 ≤ g
  · exact Or.inl ⟨hg2, hall x hx hodd⟩
  obtain rfl : g = 1 := by omega
  exfalso
  obtain ⟨ψ⟩ := hsurface
  set C := Subgroup.centralizer {x} ⊓ X.parity.ker
  have hC : ∀ z, z ∈ C ↔ Commute z x ∧ X.parity z = 1 := fun z => by
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, MonoidHom.mem_ker]
    rfl
  have hcyc : ¬ IsCyclic C := fun hc => by
    obtain ⟨t, ht⟩ := hc.exists_generator
    exact (isEmpty_surface_equiv_of_zpowers ht one_pos).false ψ
  obtain ⟨u, hu, hu1, j, γ, hj⟩ := h.exists_conj_mem_stab_of_commute htf inf_le_right
    (fun a ha b hb => by
      have := (commute_surfaceGroup_one (ψ ⟨a, ha⟩) (ψ ⟨b, hb⟩)).map ψ.symm.toMonoidHom
      simpa [commute_iff_eq, Subtype.ext_iff] using this) hcyc
  obtain ⟨e, he, y, hy⟩ := hm.surj j
  -- everything is carried into the end
  set w := γ * y⁻¹ with hw
  have huw : w⁻¹ * u * w ∈ (X.mark e).range := by
    rw [hy, hw, show y⁻¹ * ((γ * y⁻¹)⁻¹ * u * (γ * y⁻¹)) * y = γ⁻¹ * u * γ by group]
    exact hj
  have hconj : ∀ z, X.parity (w⁻¹ * z * w) = X.parity z := fun z => by
    rw [map_mul, map_mul, map_inv, mul_comm _ (X.parity z), inv_mul_cancel_right]
  have hin : ∀ z, Commute z u → w⁻¹ * z * w ∈ (X.mark e).range := fun z hz => by
    by_contra hout
    refine hu1 ?_
    have := h.eq_one_of_mem_two_ends htf hm he he (g := w⁻¹ * z * w) (fun _ => hout) huw (by
      rw [show (w⁻¹ * z * w)⁻¹ * (w⁻¹ * u * w) * (w⁻¹ * z * w) = w⁻¹ * (z⁻¹ * (u * z)) * w by
        group, ← hz.eq, inv_mul_cancel_left]
      exact huw) ((hconj u).trans ((hC u).1 hu).2)
    rw [show u = w * (w⁻¹ * u * w) * w⁻¹ by group, this]
    group
  have hxr := hin x ((hC u).1 hu).1.symm
  rcases hf : X.mark e with f | f <;> rw [hf] at hxr <;> obtain ⟨p, hp⟩ := hxr
  · have := hev e he
    rw [hf] at this
    exact hodd ((hconj x).symm.trans (hp ▸ this p))
  · have hev' := hev e he
    have hinj := hm.injective e he
    rw [hf] at hev' hinj
    obtain ⟨hev₁, hev₂⟩ := hev'
    have hsplit : ∀ q : AnnulusEnd, X.parity (f q) = X.parity (f (1, q.2)) := fun q => by
      rw [show f q = f (q.1, 1) * f (1, q.2) by
        rw [← map_mul]
        exact congrArg f (Prod.ext (mul_one q.1).symm (one_mul q.2).symm), map_mul, hev₁, one_mul]
    have hp2 : p * p = 1 := hinj (by
      rw [map_mul, map_one, hp, show w⁻¹ * x * w * (w⁻¹ * x * w) = w⁻¹ * (x * x) * w by group,
        hx, mul_one, inv_mul_cancel])
    have hp1 : X.parity (f p) ≠ 1 := by rw [hp, hconj]; exact hodd
    obtain ⟨i, hi⟩ : ∃ i, p.2 = sr i := by
      rcases hd : p.2 with k | k
      · refine absurd ?_ hp1
        have h2 := congrArg Prod.snd hp2
        simp only [Prod.snd_mul, Prod.snd_one, hd, r_mul_r] at h2
        rw [show (1 : DihedralGroup 0) = r 0 from rfl, r.injEq] at h2
        obtain rfl : k = 0 := by simp only [ZMod] at k h2 ⊢; omega
        rw [hsplit, hd]
        exact hev₁ 1
      · exact ⟨k, rfl⟩
    -- the even centraliser lies in the translations along the reflection
    refine hcyc ?_
    let ι : Multiplicative ℤ →* G :=
      ((MulAut.conj w).toMonoidHom.comp f).comp (MonoidHom.inl _ _)
    have hle : C ≤ Subgroup.zpowers (ι (Multiplicative.ofAdd 1)) := fun z hz => by
      obtain ⟨hzx, hz1⟩ := (hC z).1 hz
      have hzr := hin z (by
        have := (commute_surfaceGroup_one (ψ ⟨z, hz⟩) (ψ ⟨u, hu⟩)).map ψ.symm.toMonoidHom
        simpa [commute_iff_eq, Subtype.ext_iff] using this)
      rw [hf] at hzr
      obtain ⟨q, hq⟩ := hzr
      have hqp : q * p = p * q := hinj (by
        rw [map_mul, map_mul, hq, hp,
          show w⁻¹ * z * w * (w⁻¹ * x * w) = w⁻¹ * (z * x) * w by group, hzx.eq]
        group)
      have hq2 : q.2 = 1 := by
        rcases hd : q.2 with k | k
        · have h2 := congrArg Prod.snd hqp
          simp only [Prod.snd_mul, hd, hi, r_mul_sr, sr_mul_r, sr.injEq] at h2
          obtain rfl : k = 0 := by simp only [ZMod] at k h2 ⊢; omega
          rfl
        · exfalso
          have := (congrArg X.parity hq).trans ((hconj z).trans hz1)
          rw [hsplit, hd, hev₂] at this
          exact absurd this (by decide)
      refine ⟨q.1.toAdd, ?_⟩
      show ι (Multiplicative.ofAdd 1) ^ _ = z
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
      simp only [ι, MonoidHom.comp_apply, MonoidHom.inl_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      rw [show ((q.1, 1) : AnnulusEnd) = q from Prod.ext rfl hq2.symm, hq]
      group
    exact (Subgroup.subgroupOfEquivOfLe hle).isCyclic.1 inferInstance

end LowDimensionalTopology.LatticeData.IsCertificate
