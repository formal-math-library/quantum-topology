/-
The signature of a doubled pairing.
-/
import Canon.Lemmas.TopologicalTheories.CG.Locality.ComplexSignature
import Canon.Lemmas.TopologicalFour.LTwoSignature.ControlledForm

/-!
# The signature of a doubled pairing

Let `d` be a differential on a finite complex over `ℂ` with a hermitian pairing `φ` and a hermitian
`ψ` such that `φ ψ φ` is homotopic to `φ`.  On the cocycles of the complex plus its dual the doubled
pairing has twice the signature of `φ` on the cocycles.

## Main results

* `FarTopology.CG.signatureOn_doubledPairing`.
-/

open Matrix Complex
open TopologicalFour.LTwo (HermitianPair doubledPairing doubledDifferential)

noncomputable section

namespace FarTopology.CG

variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- The real form of a block matrix on a pair of vectors. -/
theorem realForm_fromBlocks_elim (A B C D : Matrix J J ℂ) (x y x' y' : J → ℂ) :
    realForm (fromBlocks A B C D) (Sum.elim x y) (Sum.elim x' y') =
      (star x ⬝ᵥ A *ᵥ x').re + (star x ⬝ᵥ B *ᵥ y').re +
        (star y ⬝ᵥ C *ᵥ x').re + (star y ⬝ᵥ D *ᵥ y').re := by
  rw [realForm_apply, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [show star (Sum.elim x y) = Sum.elim (star x) (star y) from
    funext fun i => by cases i <;> rfl, sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
  simp only [add_re]
  ring

/-- A vector orthogonal to the kernel of `d` lies in the image of the adjoint. -/
theorem exists_conjTranspose_mulVec_eq {d : Matrix J J ℂ} {v : J → ℂ}
    (h : ∀ x, d *ᵥ x = 0 → (star v ⬝ᵥ x).re = 0) : ∃ w, v = dᴴ *ᵥ w := by
  let L : (J → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => star v ⬝ᵥ x
      map_add' := dotProduct_add _
      map_smul' := fun c x => dotProduct_smul c _ x }
  have hker : LinearMap.ker d.mulVecLin ≤ LinearMap.ker L := fun x hx => by
    have hx0 : d *ᵥ x = 0 := hx
    have h1 := h x hx0
    have h2 := h (Complex.I • x) (by rw [mulVec_smul, hx0, smul_zero])
    rw [dotProduct_smul, smul_eq_mul, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub,
      neg_eq_zero] at h2
    exact Complex.ext h1 h2
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℂ (J → ℂ), g ∘ₗ d.mulVecLin = L := by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (((LinearMap.ker d.mulVecLin).liftQ L hker).comp
      d.mulVecLin.quotKerEquivRange.symm.toLinearMap)
    refine ⟨g, LinearMap.ext fun x => ?_⟩
    have hgx := LinearMap.congr_fun hg ⟨d *ᵥ x, LinearMap.mem_range_self d.mulVecLin x⟩
    refine hgx.trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
    erw [LinearMap.quotKerEquivRange_symm_apply_image d.mulVecLin x]
    rfl
  refine ⟨fun i => star (g (Pi.single i 1)), ?_⟩
  have hw : ∀ x, L x = ∑ i, (d *ᵥ x) i * g (Pi.single i 1) := fun x => by
    rw [← hg, LinearMap.comp_apply]
    show g (d *ᵥ x) = _
    conv_lhs => rw [pi_eq_sum_univ' (d *ᵥ x)]
    simp [map_sum]
  funext i
  have hi := congrArg star (hw (Pi.single i 1))
  have hL : L (Pi.single i 1) = star (v i) := by
    show star v ⬝ᵥ Pi.single i 1 = _
    simp
  rw [hL, star_star] at hi
  rw [hi, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_single_one, star_mul']
  rfl

variable {d φ ψ H : Matrix J J ℂ}

/-- **The signature of a doubled pairing on the cocycles.** -/
theorem signatureOn_doubledPairing (h : HermitianPair d φ ψ)
    (hH : φ * ψ * φ - φ = dᴴ * H + H * d) :
    (realForm (doubledPairing φ ψ)).signatureOn (cycles (doubledDifferential d)) =
      2 * (realForm φ).signatureOn (cycles d) := by
  classical
  have hφ : φ.IsHermitian := h.star_φ
  have hψ : ψ.IsHermitian := h.star_ψ
  have hD : (doubledPairing φ ψ).IsHermitian :=
    (TopologicalFour.LTwo.hermitianPair_doubled h).star_φ
  have hc : ∀ {x : J → ℂ}, d *ᵥ x = 0 → dᴴ *ᵥ (φ *ᵥ x) = 0 := fun {x} hx => by
    rw [mulVec_mulVec, show dᴴ * φ = φ * d from h.chain_φ, ← mulVec_mulVec, hx, mulVec_zero]
  have hdd : ∀ w, dᴴ *ᵥ (dᴴ *ᵥ w) = 0 := fun w => by
    rw [mulVec_mulVec, ← conjTranspose_mul, h.mul_dd, conjTranspose_zero, zero_mulVec]
  -- the homotopy is invisible between cocycles
  have hzero : ∀ {a b : J → ℂ}, d *ᵥ a = 0 → d *ᵥ b = 0 →
      star a ⬝ᵥ (φ * ψ * φ - φ) *ᵥ b = 0 := fun {a b} ha hb => by
    rw [hH, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hb, mulVec_zero, add_zero,
      dotProduct_mulVec, ← star_mulVec, ha, star_zero, zero_dotProduct]
  let Q := realForm (doubledPairing φ ψ)
  let Z := cycles d
  let p : (Z × Z × (J → ℂ)) →ₗ[ℝ] (J ⊕ J → ℂ) :=
    (LinearEquiv.sumArrowLequivProdArrow J J ℝ ℂ).symm.toLinearMap.comp
      (((Z.subtype).comp (LinearMap.fst ℝ _ _)).prod
        (((φ.mulVecLin.restrictScalars ℝ).comp
            ((Z.subtype).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)))) +
          ((dᴴ).mulVecLin.restrictScalars ℝ).comp ((LinearMap.snd ℝ _ _).comp
            (LinearMap.snd ℝ _ _))))
  have hp : ∀ a b w, p (a, b, w) =
      Sum.elim (a : J → ℂ) (φ *ᵥ (b : J → ℂ) + dᴴ *ᵥ w) := fun _ _ _ => rfl
  have hsub : LinearMap.range p ≤ cycles (doubledDifferential d) := by
    rintro _ ⟨⟨a, b, w⟩, rfl⟩
    rw [hp, mem_cycles, doubledDifferential, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
      mem_cycles.1 a.2, mulVec_add, hc b.2, hdd]
    exact funext fun i => by cases i <;> rfl
  have hval : ∀ (a b : Z) w, Q (p (a, b, w)) (p (a, b, w)) =
      realForm φ (a : J → ℂ) a + realForm φ (b : J → ℂ) b := fun a b w => by
    rw [hp, show Q = realForm (fromBlocks φ (1 - φ * ψ) (1 - ψ * φ) ψ) from rfl,
      realForm_fromBlocks_elim]
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    replace ha : d *ᵥ a = 0 := ha
    replace hb : d *ᵥ b = 0 := hb
    have hd0 : ∀ {u : J → ℂ}, d *ᵥ u = 0 → ∀ z, star u ⬝ᵥ dᴴ *ᵥ z = 0 := fun {u} hu z => by
      rw [dotProduct_mulVec, ← star_mulVec, hu, star_zero, zero_dotProduct]
    have hψd : d *ᵥ (ψ *ᵥ (φ *ᵥ b)) = 0 := by
      rw [mulVec_mulVec, show d * ψ = ψ * dᴴ from h.chain_ψ, ← mulVec_mulVec, hc hb, mulVec_zero]
    have hψd' : ∀ z, d *ᵥ (ψ *ᵥ (dᴴ *ᵥ z)) = 0 := fun z => by
      rw [mulVec_mulVec, show d * ψ = ψ * dᴴ from h.chain_ψ, ← mulVec_mulVec, hdd, mulVec_zero]
    have hψa : d *ᵥ (ψ *ᵥ (φ *ᵥ a)) = 0 := by
      rw [mulVec_mulVec, show d * ψ = ψ * dᴴ from h.chain_ψ, ← mulVec_mulVec, hc ha, mulVec_zero]
    have h1 : star a ⬝ᵥ (1 - φ * ψ) *ᵥ (φ *ᵥ b + dᴴ *ᵥ w) = 0 := by
      have e : (1 - φ * ψ) *ᵥ (φ *ᵥ b + dᴴ *ᵥ w) =
          -((φ * ψ * φ - φ) *ᵥ b) + (dᴴ *ᵥ w - φ *ᵥ (ψ *ᵥ (dᴴ *ᵥ w))) := by
        simp only [sub_mulVec, one_mulVec, mulVec_add, ← mulVec_mulVec]
        abel
      have e' : star a ⬝ᵥ φ *ᵥ (ψ *ᵥ (dᴴ *ᵥ w)) = star (ψ *ᵥ (φ *ᵥ a)) ⬝ᵥ dᴴ *ᵥ w := by
        rw [star_mulVec, star_mulVec, hψ.eq, hφ.eq, ← dotProduct_mulVec, ← dotProduct_mulVec]
      rw [e, dotProduct_add, dotProduct_neg, hzero ha hb, dotProduct_sub, hd0 ha, e', hd0 hψa]
      simp
    have h2 : star (φ *ᵥ b + dᴴ *ᵥ w) ⬝ᵥ (1 - ψ * φ) *ᵥ a = 0 := by
      rw [star_dotProduct, star_mulVec, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
        hφ.eq, hψ.eq, ← dotProduct_mulVec, h1, star_zero]
    have h3 : (star (φ *ᵥ b + dᴴ *ᵥ w) ⬝ᵥ ψ *ᵥ (φ *ᵥ b + dᴴ *ᵥ w)) = star b ⬝ᵥ φ *ᵥ b := by
      rw [star_add, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add]
      have e1 : star (φ *ᵥ b) ⬝ᵥ ψ *ᵥ (φ *ᵥ b) = star b ⬝ᵥ φ *ᵥ b := by
        rw [star_mulVec, hφ.eq, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
          ← sub_eq_zero, ← dotProduct_sub, ← sub_mulVec, hzero hb hb]
      have e2 : ∀ z, d *ᵥ z = 0 → star (dᴴ *ᵥ w) ⬝ᵥ z = 0 := fun z hz => by
        rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, hz, dotProduct_zero]
      have e3 : star (φ *ᵥ b) ⬝ᵥ ψ *ᵥ (dᴴ *ᵥ w) = 0 := by
        rw [dotProduct_mulVec, ← hψ.eq, ← star_mulVec, hd0 hψd]
      rw [e1, e2 _ hψd, e2 _ (hψd' w), e3]
      simp
    rw [h1, h2, h3]
    simp [realForm_apply]
  -- the subspace contains its orthogonal among the cocycles
  let Q' := Q.restrict (cycles (doubledDifferential d))
  let p' := p.codRestrict (cycles (doubledDifferential d)) fun x =>
    hsub (LinearMap.mem_range_self p x)
  have hQ' : Q'.IsSymm := ⟨fun u v => (realForm_isSymm hD).eq _ _⟩
  have horth : Q'.orthogonal (LinearMap.range p') ≤ LinearMap.range p' := by
    rintro ⟨u, hu⟩ hort
    obtain ⟨x, y, rfl⟩ : ∃ x y, u = Sum.elim x y :=
      ⟨u ∘ Sum.inl, u ∘ Sum.inr, (Sum.elim_comp_inl_inr u).symm⟩
    have hu' : d *ᵥ x = 0 ∧ dᴴ *ᵥ y = 0 := by
      rw [mem_cycles, doubledDifferential, fromBlocks_mulVec] at hu
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add] at hu
      exact ⟨funext fun i => congrFun hu (Sum.inl i), funext fun i => congrFun hu (Sum.inr i)⟩
    have key : ∀ z, d *ᵥ z = 0 → (star (y - φ *ᵥ (ψ *ᵥ y)) ⬝ᵥ z).re = 0 := fun z hz => by
      have hψφz : d *ᵥ (ψ *ᵥ (φ *ᵥ z)) = 0 := by
        rw [mulVec_mulVec, show d * ψ = ψ * dᴴ from h.chain_ψ, ← mulVec_mulVec, hc hz,
          mulVec_zero]
      have hz' : d *ᵥ (z - ψ *ᵥ (φ *ᵥ z)) = 0 := by rw [mulVec_sub, hz, hψφz, sub_zero]
      have hv := hort (p' (⟨_, hz'⟩, 0, 0)) (LinearMap.mem_range_self p' _)
      replace hv : Q (p (⟨_, hz'⟩, 0, 0)) (Sum.elim x y) = 0 := hv
      rw [(realForm_isSymm hD).eq, hp, doubledPairing, realForm_fromBlocks_elim] at hv
      simp only [Submodule.coe_zero, mulVec_zero, add_zero, dotProduct_zero, zero_re] at hv
      have e1 : star x ⬝ᵥ φ *ᵥ (z - ψ *ᵥ (φ *ᵥ z)) = 0 := by
        rw [mulVec_sub, dotProduct_sub, mulVec_mulVec, mulVec_mulVec, ← dotProduct_sub,
          ← sub_mulVec, show φ - φ * ψ * φ = -(φ * ψ * φ - φ) by abel,
          neg_mulVec, dotProduct_neg, hzero hu'.1 hz, neg_zero]
      rw [e1, zero_re, zero_add, sub_mulVec, one_mulVec] at hv
      have e2 : (ψ * φ) *ᵥ (z - ψ *ᵥ (φ *ᵥ z)) = ψ *ᵥ ((φ - φ * ψ * φ) *ᵥ z) := by
        simp only [mulVec_sub, sub_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      have e3 : star y ⬝ᵥ (ψ *ᵥ ((φ - φ * ψ * φ) *ᵥ z)) = 0 := by
        have hψy : d *ᵥ (ψ *ᵥ y) = 0 := by
          rw [mulVec_mulVec, show d * ψ = ψ * dᴴ from h.chain_ψ, ← mulVec_mulVec, hu'.2,
            mulVec_zero]
        rw [dotProduct_mulVec, ← hψ.eq, ← star_mulVec, hψ.eq,
          show φ - φ * ψ * φ = -(φ * ψ * φ - φ) by abel, neg_mulVec, dotProduct_neg,
          hzero hψy hz, neg_zero]
      rw [e2, dotProduct_sub, e3, sub_zero, dotProduct_sub] at hv
      rw [star_sub, sub_dotProduct, star_mulVec, star_mulVec, hφ.eq, hψ.eq, ← dotProduct_mulVec,
        ← dotProduct_mulVec]
      exact hv
    obtain ⟨w, hw⟩ := exists_conjTranspose_mulVec_eq key
    have hψy : d *ᵥ (ψ *ᵥ y) = 0 := by
      rw [mulVec_mulVec, show d * ψ = ψ * dᴴ from h.chain_ψ, ← mulVec_mulVec, hu'.2, mulVec_zero]
    exact ⟨(⟨x, hu'.1⟩, ⟨ψ *ᵥ y, hψy⟩, w), Subtype.ext (by
      show p (⟨x, hu'.1⟩, ⟨ψ *ᵥ y, hψy⟩, w) = Sum.elim x y
      rw [hp, ← hw, add_sub_cancel])⟩
  have hA := signatureOn_eq_of_orthogonal_le hQ' horth
  have htop : Q'.signatureOn ⊤ = Q.signatureOn (cycles (doubledDifferential d)) :=
    LinearMap.BilinForm.signatureOn_eq_of_pullback Q' Q (p := LinearMap.id)
      (p' := (cycles (doubledDifferential d)).subtype) LinearMap.range_id
      (Submodule.range_subtype _) fun _ => rfl
  -- the value splits
  let B₂ : LinearMap.BilinForm ℝ ((J → ℂ) × (J → ℂ)) :=
    (realForm φ).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) +
      (realForm φ).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)
  have hB₂ : B₂.IsSymm := ⟨fun u v => by
    show realForm φ u.1 v.1 + realForm φ u.2 v.2 = realForm φ v.1 u.1 + realForm φ v.2 u.2
    rw [(realForm_isSymm hφ).eq, (realForm_isSymm hφ).eq u.2]⟩
  have h2 : Q'.signatureOn (LinearMap.range p') = B₂.signatureOn (Z.prod Z) :=
    LinearMap.BilinForm.signatureOn_eq_of_pullback Q' B₂ (p := p')
      (p' := (Z.subtype.comp (LinearMap.fst ℝ _ _)).prod
        (Z.subtype.comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)))) rfl
      (by
        refine le_antisymm ?_ fun u hu => ⟨(⟨u.1, hu.1⟩, ⟨u.2, hu.2⟩, 0), rfl⟩
        rintro _ ⟨⟨a, b, w⟩, rfl⟩
        exact ⟨a.2, b.2⟩) fun ⟨a, b, w⟩ => hval a b w
  have hsplit : Z.prod Z = Z.map (LinearMap.inl ℝ _ _) ⊔ Z.map (LinearMap.inr ℝ _ _) := by
    rw [Submodule.map_inl, Submodule.map_inr, Submodule.prod_sup_prod, sup_bot_eq, bot_sup_eq]
  have h3 : B₂.signatureOn (Z.prod Z) = 2 * (realForm φ).signatureOn Z := by
    rw [hsplit, LinearMap.BilinForm.signatureOn_sup hB₂ (by
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
      simp [B₂]), two_mul]
    congr 1
    · exact LinearMap.BilinForm.signatureOn_eq_of_pullback B₂ (realForm φ)
        (p := (LinearMap.inl ℝ _ _).comp Z.subtype) (p' := Z.subtype)
        (by rw [LinearMap.range_comp, Z.range_subtype]) Z.range_subtype fun u => by simp [B₂]
    · exact LinearMap.BilinForm.signatureOn_eq_of_pullback B₂ (realForm φ)
        (p := (LinearMap.inr ℝ _ _).comp Z.subtype) (p' := Z.subtype)
        (by rw [LinearMap.range_comp, Z.range_subtype]) Z.range_subtype fun u => by simp [B₂]
  rw [← htop, ← hA, h2, h3]

end FarTopology.CG
