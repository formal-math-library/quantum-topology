/-
The signature of complex hermitian matrices as a signature functional.
-/
import Canon.Lemmas.CassonGordon.Signature.SignatureOn
import Canon.Lemmas.TopologicalFour.LTwoSignature.Local

/-!
# The signature of a complex matrix through its real form

A complex matrix `A` gives the real form `(u, v) ↦ re (ū A v)` on complex vectors.  The signature
of this form is twice the hermitian signature; it is a signature functional in the sense of the
locality theorem.  For the chain form `[[φ, d⋆], [d, 0]]` it is the signature of `φ` on the
kernel of `d`.

## Main definitions

* `FarTopology.CG.realForm`: the real form of a complex matrix.
* `FarTopology.CG.complexFunctional`: its signature as a signature functional.

## Main results

* `FarTopology.CG.signatureOn_eq_of_orthogonal_le`: a subspace containing its orthogonal carries
  the signature, also of a degenerate form.
* `FarTopology.CG.sig_chainForm`: the signature of a chain form.
-/

open Matrix Complex Module
open TopologicalFour.LTwo (SignatureFunctional)

noncomputable section

namespace FarTopology.CG

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A subspace which contains its orthogonal carries the whole signature. -/
theorem signatureOn_eq_of_orthogonal_le {H : Type*} [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ H] {B : LinearMap.BilinForm ℝ H} (hB : B.IsSymm) {A : Submodule ℝ H}
    (hA : B.orthogonal A ≤ A) : B.signatureOn A = B.signatureOn ⊤ := by
  have hrad : ∀ r ∈ LinearMap.ker B, ∀ x, B r x = 0 ∧ B x r = 0 := fun r hr x => by
    have h : B r x = 0 := by rw [LinearMap.mem_ker.1 hr, LinearMap.zero_apply]
    exact ⟨h, by rw [hB.eq]; exact h⟩
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker B)
  let π : H →ₗ[ℝ] C := C.projectionOnto (LinearMap.ker B) hC.symm
  have hfix : ∀ y : C, π (y : H) = y := Submodule.projectionOnto_apply_left hC.symm
  have hπ : ∀ x, x - (π x : H) ∈ LinearMap.ker B := fun x => by
    refine (Submodule.projectionOnto_apply_eq_zero_iff hC.symm).1 ?_
    show π (x - π x) = 0
    rw [map_sub, hfix, sub_self]
  have hval : ∀ x y, B x y = B.restrict C (π x) (π y) := fun x y => by
    have h₁ := (hrad _ (hπ x) y).1
    have h₂ := (hrad _ (hπ y) (π x : H)).2
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h₁
    rw [map_sub, sub_eq_zero] at h₂
    exact h₁.trans h₂
  have hs : (B.restrict C).IsSymm := ⟨fun x y => hB.eq (x : H) y⟩
  have hnd : (B.restrict C).Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hs.isRefl).2 fun x hx => ?_
    have h : (x : H) ∈ LinearMap.ker B := LinearMap.mem_ker.2 <| LinearMap.ext fun y => by
      rw [hval, hfix]
      exact hx _
    exact Subtype.ext ((Submodule.disjoint_def.1 hC.disjoint) _ h x.2)
  have h₁ : B.signatureOn A = (B.restrict C).signatureOn (A.map π) :=
    LinearMap.BilinForm.signatureOn_eq_of_pullback B (B.restrict C) (p := A.subtype)
      (p' := π.comp A.subtype) A.range_subtype (by rw [LinearMap.range_comp, A.range_subtype])
      fun x => hval _ _
  have h₂ : B.signatureOn ⊤ = (B.restrict C).signatureOn ⊤ :=
    LinearMap.BilinForm.signatureOn_eq_of_pullback B (B.restrict C) (p := LinearMap.id) (p' := π)
      LinearMap.range_id (LinearMap.range_eq_top.2 fun y => ⟨_, hfix y⟩) fun x => hval _ _
  rw [h₁, h₂]
  refine LinearMap.BilinForm.signatureOn_eq_top hs hnd fun y hy => ?_
  refine ⟨y, hA fun x hx => ?_, hfix y⟩
  show B x y = 0
  rw [hval, hfix]
  exact hy (π x) (Submodule.mem_map_of_mem hx)

/-- The real form `(u, v) ↦ re (ū A v)` of a complex matrix. -/
def realForm (A : Matrix ι ι ℂ) : LinearMap.BilinForm ℝ (ι → ℂ) :=
  LinearMap.mk₂ ℝ (fun u v => (star u ⬝ᵥ A *ᵥ v).re)
    (fun u u' v => by rw [star_add, add_dotProduct, add_re])
    (fun r u v => by
      rw [show star (r • u) = (r : ℂ) • star u by ext i; simp [Complex.real_smul],
        smul_dotProduct, smul_eq_mul, re_ofReal_mul, smul_eq_mul])
    (fun u v v' => by rw [mulVec_add, dotProduct_add, add_re])
    (fun r u v => by
      rw [show r • v = (r : ℂ) • v from funext fun i => Complex.real_smul, mulVec_smul,
        dotProduct_smul, smul_eq_mul, re_ofReal_mul, smul_eq_mul])

/-- The value of the real form. -/
theorem realForm_apply (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    realForm A u v = (star u ⬝ᵥ A *ᵥ v).re := rfl

/-- A hermitian matrix gives a symmetric real form. -/
theorem realForm_isSymm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (realForm A).IsSymm :=
  ⟨fun u v => by
    rw [realForm_apply, realForm_apply, star_dotProduct (v := u), star_mulVec, hA.eq,
      ← dotProduct_mulVec]
    exact conj_re _⟩

/-- The real form of the negative matrix. -/
theorem realForm_neg (A : Matrix ι ι ℂ) : realForm (-A) = -realForm A :=
  LinearMap.ext fun u => LinearMap.ext fun v => by
    simp [realForm_apply, neg_mulVec]

/-- The real form of a congruent matrix is the pull-back. -/
theorem realForm_congr (A : Matrix ι ι ℂ) (G : Matrix ι κ ℂ) (u v : κ → ℂ) :
    realForm (Gᴴ * A * G) u v = realForm A (G *ᵥ u) (G *ᵥ v) := by
  rw [realForm_apply, realForm_apply, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

/-- The signature of complex matrices through their real forms, as a signature functional. -/
def complexFunctional : SignatureFunctional ℂ where
  sig A := ((realForm A).signatureOn ⊤ : ℤ)
  congr {ι} _ _ A G _ hG := by
    refine congrArg (fun n : ℤ => (n : ℝ)) (LinearMap.BilinForm.signatureOn_eq_of_pullback _ _
      (p := LinearMap.id) (p' := (G.mulVecLin).restrictScalars ℝ) LinearMap.range_id ?_
      fun x => realForm_congr A G x x)
    refine LinearMap.range_eq_top.2 fun x => ?_
    obtain ⟨u, rfl⟩ := hG
    exact ⟨(↑u⁻¹ : Matrix ι ι ℂ) *ᵥ x, by
      simp [mulVec_mulVec]⟩
  reindex {ι κ} _ _ _ _ e A _ := by
    refine congrArg (fun n : ℤ => (n : ℝ)) (LinearMap.BilinForm.signatureOn_eq_of_pullback _ _
      (p := LinearMap.id) (p' := (LinearEquiv.funCongrLeft ℝ ℂ e).toLinearMap) LinearMap.range_id
      (LinearEquiv.range _) fun x => ?_)
    show (star x ⬝ᵥ A.submatrix e.symm e.symm *ᵥ x).re = (star (x ∘ e) ⬝ᵥ A *ᵥ (x ∘ e)).re
    congr 1
    simp only [dotProduct, mulVec, submatrix_apply]
    refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
    simp only [Pi.star_apply, Function.comp_apply, Equiv.symm_apply_apply]
    exact congrArg _ (Fintype.sum_equiv e _ _ fun j => by simp)
  fromBlocks {ι κ} _ _ _ _ A D hA hD := by
    have hH : (fromBlocks A 0 0 D).IsHermitian := hA.fromBlocks conjTranspose_zero hD
    have hval : ∀ x y : ι ⊕ κ → ℂ, realForm (fromBlocks A 0 0 D) x y =
        realForm A (x ∘ Sum.inl) (y ∘ Sum.inl) + realForm D (x ∘ Sum.inr) (y ∘ Sum.inr) :=
      fun x y => by
        simp only [realForm_apply, ← add_re, dotProduct, mulVec, Fintype.sum_sum_type,
          fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
          Pi.star_apply, Function.comp_apply]
    let e : ((ι → ℂ) × (κ → ℂ)) ≃ₗ[ℝ] (ι ⊕ κ → ℂ) :=
      (LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℂ).symm
    let i₁ : (ι → ℂ) →ₗ[ℝ] (ι ⊕ κ → ℂ) := e.toLinearMap.comp (LinearMap.inl ℝ _ _)
    let i₂ : (κ → ℂ) →ₗ[ℝ] (ι ⊕ κ → ℂ) := e.toLinearMap.comp (LinearMap.inr ℝ _ _)
    have hl : ∀ u, i₁ u ∘ Sum.inl = u ∧ i₁ u ∘ Sum.inr = 0 := fun u => ⟨rfl, rfl⟩
    have hr : ∀ u, i₂ u ∘ Sum.inl = 0 ∧ i₂ u ∘ Sum.inr = u := fun u => ⟨rfl, rfl⟩
    have htop : LinearMap.range i₁ ⊔ LinearMap.range i₂ = ⊤ := by
      rw [LinearMap.range_comp, LinearMap.range_comp, ← Submodule.map_sup,
        LinearMap.sup_range_inl_inr, Submodule.map_top, LinearEquiv.range]
    show (((realForm (fromBlocks A 0 0 D)).signatureOn ⊤ : ℤ) : ℝ) =
      (((realForm A).signatureOn ⊤ : ℤ) : ℝ) + (((realForm D).signatureOn ⊤ : ℤ) : ℝ)
    rw [← Int.cast_add, ← htop, LinearMap.BilinForm.signatureOn_sup (realForm_isSymm hH) ?_]
    · rw [LinearMap.BilinForm.signatureOn_eq_of_pullback _ (realForm A) (p := i₁)
          (p' := LinearMap.id) rfl LinearMap.range_id fun u => by
            rw [hval, (hl u).1, (hl u).2]; simp,
        LinearMap.BilinForm.signatureOn_eq_of_pullback _ (realForm D) (p := i₂)
          (p' := LinearMap.id) rfl LinearMap.range_id fun u => by
            rw [hval, (hr u).1, (hr u).2]; simp]
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      rw [hval, (hl u).1, (hl u).2, (hr v).1, (hr v).2]
      simp
  neg A _ := by
    rw [realForm_neg, LinearMap.BilinForm.signatureOn_neg, Int.cast_neg]

/-- The value of the functional. -/
theorem sig_eq [DecidableEq ι] (A : Matrix ι ι ℂ) :
    complexFunctional.sig A = (((realForm A).signatureOn ⊤ : ℤ) : ℝ) := rfl

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The cochains killed by a differential, as a real subspace. -/
def cycles (d : Matrix J J ℂ) : Submodule ℝ (J → ℂ) :=
  LinearMap.ker (d.mulVecLin.restrictScalars ℝ)

omit [DecidableEq J] in
/-- Membership in the kernel. -/
theorem mem_cycles {d : Matrix J J ℂ} {u : J → ℂ} : u ∈ cycles d ↔ d *ᵥ u = 0 := Iff.rfl

omit [DecidableEq J] in
/-- **The signature of a chain form is that of the pairing on the kernel of the differential.** -/
theorem sig_chainForm {φ : Matrix J J ℂ} (hφ : φ.IsHermitian) (d : Matrix J J ℂ) :
    (realForm (fromBlocks φ dᴴ d 0)).signatureOn ⊤ = (realForm φ).signatureOn (cycles d) := by
  have hH : (fromBlocks φ dᴴ d 0).IsHermitian :=
    hφ.fromBlocks (conjTranspose_conjTranspose d) isHermitian_zero
  let e : ((J → ℂ) × (J → ℂ)) ≃ₗ[ℝ] (J ⊕ J → ℂ) :=
    (LinearEquiv.sumArrowLequivProdArrow J J ℝ ℂ).symm
  have hval : ∀ a b x y : J → ℂ, realForm (fromBlocks φ dᴴ d 0) (e (a, b)) (e (x, y)) =
      realForm φ a x + (star (d *ᵥ a) ⬝ᵥ y).re + (star b ⬝ᵥ d *ᵥ x).re := fun a b x y => by
    show (star (Sum.elim a b) ⬝ᵥ fromBlocks φ dᴴ d 0 *ᵥ Sum.elim x y).re = _
    rw [fromBlocks_mulVec, realForm_apply, star_mulVec, ← dotProduct_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero]
    rw [show star (Sum.elim a b) = Sum.elim (star a) (star b) from
      funext fun i => by cases i <;> rfl, sumElim_dotProduct_sumElim, dotProduct_add]
    simp only [add_re]
  let A : Submodule ℝ (J ⊕ J → ℂ) :=
    ((cycles d).prod ⊤).map (e : ((J → ℂ) × (J → ℂ)) →ₗ[ℝ] (J ⊕ J → ℂ))
  have hA : (realForm (fromBlocks φ dᴴ d 0)).orthogonal A ≤ A := by
    intro w hw
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective w
    refine ⟨(a, b), ⟨?_, Submodule.mem_top⟩, rfl⟩
    refine mem_cycles.2 ?_
    have h := hw (e (0, d *ᵥ a)) ⟨(0, d *ᵥ a), ⟨Submodule.zero_mem _, Submodule.mem_top⟩, rfl⟩
    replace h : realForm (fromBlocks φ dᴴ d 0) (e (0, d *ᵥ a)) (e (a, b)) = 0 := h
    rw [(realForm_isSymm hH).eq, hval] at h
    simp only [map_zero, mulVec_zero, dotProduct_zero, Complex.zero_re, zero_add, add_zero] at h
    simp only [dotProduct, Pi.star_apply, re_sum] at h
    have hn : ∀ z : ℂ, (star z * z).re = normSq z := fun z => by
      rw [normSq_apply]; simp
    simp only [hn] at h
    exact funext fun i => normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => normSq_nonneg _).1 h i (Finset.mem_univ i))
  rw [← signatureOn_eq_of_orthogonal_le (realForm_isSymm hH) hA]
  refine LinearMap.BilinForm.signatureOn_eq_of_pullback _ _
    (p := e.toLinearMap.comp ((cycles d).prod ⊤).subtype)
    (p' := (cycles d).subtype.comp ((LinearMap.fst ℝ _ _).comp ((cycles d).prod ⊤).subtype
      |>.codRestrict (cycles d) fun x => x.2.1)) ?_ ?_ fun x => ?_
  · rw [LinearMap.range_comp, Submodule.range_subtype]
  · refine le_antisymm ?_ fun u hu => ⟨⟨(u, 0), hu, Submodule.mem_top⟩, rfl⟩
    rintro _ ⟨x, rfl⟩
    exact x.2.1
  · obtain ⟨⟨a, b⟩, ha, -⟩ := x
    show realForm (fromBlocks φ dᴴ d 0) (e (a, b)) (e (a, b)) = realForm φ a a
    rw [hval, mem_cycles.1 ha]
    simp

end FarTopology.CG
