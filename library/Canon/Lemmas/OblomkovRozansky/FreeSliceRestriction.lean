/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ExteriorMoves
import Canon.Lemmas.OblomkovRozansky.FreeSliceEuler

/-!
# Restricting forms to the section of a free slice

Forms fixed by the strongly acting group in a weight restrict to such forms on the section, and a
form on the section lifts to one with no generators of the first copy: read it at the point of the
section, translate it back and multiply it by a monomial in the diagonal of the map to `B`.

## Main definitions

* `MatrixFactorization.BorelSpace.IsWeightForm`: a fixed form in a weight.
* `MatrixFactorization.BorelSpace.FreeSlice.IsSection.lift`: the lift.

## Main results

* `MatrixFactorization.BorelSpace.FreeSlice.IsSection.pull_lift`: it is a right inverse of the
  restriction.
* `MatrixFactorization.BorelSpace.FreeSlice.IsSection.isWeightForm_lift`: it keeps weights.
-/

noncomputable section

open Matrix OblomkovRozansky

namespace MatrixFactorization

namespace Forms

variable {I J : Type*} [LinearOrder I] [LinearOrder J] {e : I → J}

/-- The coefficient of the image of a monomial under a map increasing on it is one. -/
theorem reindexCoeff_image {A : Finset I} (h : StrictMonoOn e A) :
    reindexCoeff e A (A.image e) = 1 := by
  induction A using Finset.induction_on_min with
  | empty => simp [reindexCoeff, monomialImage_empty, single_apply_self]
  | insert a A ha ih =>
    have hlt : ∀ y ∈ A.image e, e a < y := by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      exact h (Finset.mem_insert_self a A) (Finset.mem_insert_of_mem hb) (ha b hb)
    have hne : e a ∉ A.image e := fun hm => lt_irrefl _ (hlt _ hm)
    rw [Finset.image_insert, reindexCoeff, monomialImage_insert e ha, ext_apply,
      if_pos (Finset.mem_insert_self _ _), Finset.erase_insert hne,
      shuffle_of_forall_lt (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hlt), one_smul]
    exact ih (h.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))

end Forms

namespace BorelSpace

variable {n ℓ : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)}

/-- A form that the strongly acting group and the parity change by a character of the torus and
the parity: a form fixed by `G` in that weight. -/
def IsWeightForm {S : BorelSpace G R₀ n ℓ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W)
    (χ : ScaledTorus n ℓ × ℤˣ →* ℂˣ) (m : Finset (Root n ℓ) → S.Point → W) : Prop :=
  (∀ s : StrongGroup G n ℓ, S.formRep ρ s m = (χ (s.2, 1) : ℂ) • m) ∧
    Forms.totalSign σ m = (χ (1, -1) : ℂ) • m

namespace FreeSlice

variable {S : BorelSpace G R₀ n 2} {S' : BorelSpace G' R₀' n 1} {γ : FreeSlice S}
  {ψ : CopyMap S' S} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G n 2) W}

/-! ### Monomials in the diagonal -/

variable (γ) in
/-- A monomial in the diagonal of the map to `B`. -/
def diagonalMonomial (e : Fin n → ℤ) (z : S.Point) : ℂ :=
  ∏ i, (γ.diagonal z i : ℂ) ^ e i

theorem coe_diagonal (z : S.Point) (i : Fin n) :
    (γ.diagonal z i : ℂ) = (γ.back z : GL (Fin n) ℂ).val i i :=
  rfl

theorem diagonalMonomial_mem (e : Fin n → ℤ) : γ.diagonalMonomial e ∈ S.ring := by
  rw [show γ.diagonalMonomial e = ∏ i, fun z => (γ.diagonal z i : ℂ) ^ e i from
    funext fun z => by rw [Finset.prod_apply]; rfl]
  refine prod_mem fun i _ => ?_
  rcases e i with k | k
  · convert S.ring.pow_mem (γ.back_regular i i) k using 1
    funext z
    simp [coe_diagonal]
  · convert S.ring.pow_mem (γ.backInv_regular i) (k + 1) using 1
    funext z
    simp [coe_diagonal]

theorem diagonalMonomial_mem_unipotentFixed (e : Fin n → ℤ) :
    (⟨γ.diagonalMonomial e, diagonalMonomial_mem e⟩ : S.ring) ∈ unipotentFixed := by
  intro b hb z
  show γ.diagonalMonomial e _ = γ.diagonalMonomial e z
  simp only [diagonalMonomial]
  refine Finset.prod_congr rfl fun i _ => congrArg (fun x : ℂ => x ^ e i) ?_
  rw [coe_diagonal, coe_diagonal, γ.back_smul]
  show ((1 * γ.back z * b⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val i i = _
  rw [one_mul, borel_diag_mul, show ((b⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val i i = 1 by
    simpa [hb i] using borel_diag_mul_inv b i, mul_one]

theorem diagonalMonomial_eq_one {z : S.Point} (h : γ.back z = 1) (e : Fin n → ℤ) :
    γ.diagonalMonomial e z = 1 :=
  Finset.prod_eq_one fun i _ => by simp [coe_diagonal, h]

theorem diagonal_strongIncl_inv_smul (s : StrongGroup G n 2) (z : S.Point) :
    γ.diagonal ((strongIncl G n 2 s)⁻¹ • z) = γ.diagonal z * (s.2.1 0 * (s.2.1 1)⁻¹) := by
  funext i
  refine Units.ext ?_
  have hb : γ.back ((strongIncl G n 2 s)⁻¹ • z) =
      borelDiag (s.2.1 1)⁻¹ * γ.back z * borelDiag (s.2.1 0) := by
    rw [← map_inv (strongIncl G n 2), γ.back_smul]
    show borelDiag (s⁻¹.2.1 1) * γ.back z * (borelDiag (s⁻¹.2.1 0))⁻¹ = _
    rw [← map_inv borelDiag (s⁻¹.2.1 0)]
    simp
  rw [coe_diagonal, hb, borel_diag_mul, borel_diag_mul]
  simp only [coe_borelDiag, Matrix.diagonal_apply_eq, Pi.inv_apply, Pi.mul_apply, Units.val_mul,
    coe_diagonal]
  ring

/-! ### The section -/

namespace IsSection

variable (hψ : γ.IsSection ψ)
include hψ

theorem retract_mem_range (z : S.Point) : γ.retract z ∈ Set.range ψ.toFun := by
  rw [hψ.range_eq]
  exact ⟨γ.frame_retract z, γ.back_retract z⟩

/-- The point of the source over the point of the section under a point. -/
def sectionPoint (z : S.Point) : S'.Point :=
  (hψ.retract_mem_range z).choose

theorem toFun_sectionPoint (z : S.Point) : ψ.toFun (hψ.sectionPoint z) = γ.retract z :=
  (hψ.retract_mem_range z).choose_spec

theorem sectionPoint_toFun (y : S'.Point) : hψ.sectionPoint (ψ.toFun y) = y := by
  refine hψ.injective ?_
  rw [hψ.toFun_sectionPoint, retract, hψ.move_toFun, one_smul]

theorem back_toFun (y : S'.Point) : γ.back (ψ.toFun y) = 1 := by
  have h : ψ.toFun y ∈ {p | γ.frame p = 1 ∧ γ.back p = 1} := hψ.range_eq ▸ Set.mem_range_self y
  exact h.2

theorem comp_sectionPoint_mem {a : S'.Point → ℂ} (ha : a ∈ S'.ring) :
    (fun z => a (hψ.sectionPoint z)) ∈ S.ring := by
  obtain ⟨b, hb, hba⟩ := hψ.exists_extend a ha
  convert γ.comp_retract_mem hb using 1
  funext z
  rw [← hψ.toFun_sectionPoint, hba]

theorem proj_eq_groupHom (h : EquivGroup G n 2) :
    γ.proj h = ψ.groupHom ((1 : G'), fun _ => h.2.1 1, h.2.2) :=
  Prod.ext (hψ.groupPart_eq ((1 : G'), fun _ => h.2.1 1, h.2.2)).symm rfl

theorem strongHom_left (g : G') : ψ.strongHom (g, 1, 1) = (1 : StrongGroup G n 2) :=
  Prod.ext ((hψ.groupPart_eq _).trans (by simp [strongIncl])) rfl

omit hψ in
theorem isRootFixed {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ} {σ : W →ₗ[ℂ] W}
    {m : Finset (Root n 2) → S.Point → W} (hm : IsWeightForm ρ σ χ m) : ψ.IsRootFixed ρ m := by
  intro r t T
  have h := congrFun (hm.1 (ψ.groupPart (rootSubgroup r t), 1, 1)) T
  have h1 : monomialWeight G T
      ((ψ.groupPart (rootSubgroup r t), 1, 1) : StrongGroup G n 2) = 1 := by
    simp [monomialWeight, rootWeight]
  have hinc : strongIncl G n 2 ((ψ.groupPart (rootSubgroup r t), 1, 1) : StrongGroup G n 2) =
      ψ.rootPart r t :=
    Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)
  rw [formRep, h1, hinc, Units.val_one, one_smul, Pi.smul_apply,
    show χ (((ψ.groupPart (rootSubgroup r t), 1, 1) : StrongGroup G n 2).2, 1) = 1 from map_one χ,
    Units.val_one, one_smul] at h
  exact h

omit hψ in
/-- Weight forms restrict to weight forms. -/
theorem isWeightForm_pull {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ} {σ : W →ₗ[ℂ] W}
    {m : Finset (Root n 2) → S.Point → W} (hm : IsWeightForm ρ σ χ m) :
    IsWeightForm (ψ.pullRep ρ) σ (χ.comp (signedTorusMap ψ.torusHom)) (ψ.pull m) := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [ψ.pull_formRep, hm.1, _root_.map_smul]
    rfl
  · rw [← ψ.pull_totalSign, hm.2, _root_.map_smul, MonoidHom.comp_apply]
    congr 3

/-- The lift of a form on the section. -/
def lift (ρ : Representation ℂ (EquivGroup G n 2) W) (e : Fin n → ℤ) :
    (Finset (Root n 1) → S'.Point → W) →ₗ[ℂ] Finset (Root n 2) → S.Point → W where
  toFun m T z :=
    if ∀ a ∈ T, a.copy = 1 then
      γ.diagonalMonomial e z • ρ (γ.move z)⁻¹ (m (T.image ψ.rootMap) (hψ.sectionPoint z))
    else 0
  map_add' m m' := funext fun T => funext fun z => by
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c m := funext fun T => funext fun z => by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_comm c]

theorem lift_apply (e : Fin n → ℤ) (m : Finset (Root n 1) → S'.Point → W)
    (T : Finset (Root n 2)) (z : S.Point) :
    hψ.lift ρ e m T z = if ∀ a ∈ T, a.copy = 1 then
      γ.diagonalMonomial e z • ρ (γ.move z)⁻¹ (m (T.image ψ.rootMap) (hψ.sectionPoint z))
    else 0 :=
  rfl

theorem lift_mem_cochains (hρ : IsRationalRep R₀ ρ) (e : Fin n → ℤ)
    {m : Finset (Root n 1) → S'.Point → W} (hm : m ∈ S'.cochains W) :
    hψ.lift ρ e m ∈ S.cochains W := fun T => by
  by_cases h : ∀ a ∈ T, a.copy = 1
  · rw [show hψ.lift ρ e m T = fun z =>
        γ.diagonalMonomial e z • ρ (γ.move z)⁻¹ (m (T.image ψ.rootMap) (hψ.sectionPoint z)) from
      funext fun z => (hψ.lift_apply e m T z).trans (if_pos h)]
    exact smul_mem_regularMaps (diagonalMonomial_mem e) (γ.twist_mem hρ
      (comp_mem_regularMaps hψ.sectionPoint (fun _ => hψ.comp_sectionPoint_mem) (hm _)))
  · rw [show hψ.lift ρ e m T = 0 from
      funext fun z => (hψ.lift_apply e m T z).trans (if_neg h)]
    exact zero_mem _

omit hψ in
theorem rootMap_injOn {A : Finset (Root n 2)} (h : ∀ a ∈ A, a.copy = 1) :
    StrictMonoOn ψ.rootMap A := by
  intro a ha b hb hab
  have hmove : ∀ c ∈ A, c = (ψ.rootMap c).moveTo 1 := fun c hc => Root.ext (h c hc) rfl rfl
  rw [hmove a ha, hmove b hb] at hab
  exact (Root.moveTo_strictMono 1).lt_iff_lt.1 hab

/-- **The lift is a right inverse of the restriction.** -/
theorem pull_lift (e : Fin n → ℤ) (m : Finset (Root n 1) → S'.Point → W) :
    ψ.pull (hψ.lift ρ e m) = m := by
  funext T y
  rw [Forms.reindex_apply]
  set A₀ := T.image fun a => a.moveTo (1 : Fin 2) with hA₀
  have h₀ : ∀ a ∈ A₀, a.copy = 1 := fun a ha => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    rfl
  have himg : A₀.image ψ.rootMap = T := by
    rw [hA₀, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := T)]
    exact Finset.image_congr fun a _ => Root.ext (Subsingleton.elim (α := Fin 1) _ _) rfl rfl
  rw [Finset.sum_eq_single A₀ (fun A _ hA => ?_) fun h => absurd (Finset.mem_univ A₀) h]
  · rw [hψ.lift_apply, if_pos h₀, himg, hψ.sectionPoint_toFun, hψ.move_toFun,
      diagonalMonomial_eq_one (hψ.back_toFun y), one_smul, inv_one, map_one, Module.End.one_apply,
      ← himg, Forms.reindexCoeff_image (rootMap_injOn h₀), one_smul]
  · by_cases hc : Forms.reindexCoeff ψ.rootMap A T = 0
    · rw [hc, zero_smul]
    rw [hψ.lift_apply, if_neg, smul_zero]
    intro h
    refine hA ?_
    rw [hA₀, (Forms.eq_image_of_reindexCoeff_ne_zero _ hc).1, Finset.image_image]
    exact ((Finset.image_congr (g := id) fun a ha =>
      (Root.ext (h a ha).symm rfl rfl : (ψ.rootMap a).moveTo (1 : Fin 2) = a)).trans
        Finset.image_id).symm

/-- **The lift keeps weights**, for the exponents of the weight on the first copy. -/
theorem isWeightForm_lift {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ} {e : Fin n → ℤ}
    (he : ∀ c : Fin n → ℂˣ, χ ((fun k => if k = 0 then c else 1, 1, 1), 1) = ∏ i, c i ^ e i)
    {σ : W →ₗ[ℂ] W} (hσ : ∀ h w, σ (ρ h w) = ρ h (σ w))
    {m : Finset (Root n 1) → S'.Point → W}
    (hm : IsWeightForm (ψ.pullRep ρ) σ (χ.comp (signedTorusMap ψ.torusHom)) m) :
    IsWeightForm ρ σ χ (hψ.lift ρ e m) := by
  refine ⟨fun s => funext fun T => funext fun z => ?_, funext fun T => funext fun z => ?_⟩
  swap
  · simp only [Forms.totalSign, hψ.lift_apply, Pi.smul_apply]
    split_ifs with hT
    · have h := congrFun (congrFun hm.2 (T.image ψ.rootMap)) (hψ.sectionPoint z)
      simp only [Forms.totalSign, Pi.smul_apply] at h
      rw [Finset.card_image_of_injOn (rootMap_injOn hT).injOn] at h
      rw [_root_.map_smul, hσ, smul_comm, ← _root_.map_smul, h, _root_.map_smul, smul_comm,
        MonoidHom.comp_apply, show signedTorusMap ψ.torusHom (1, -1) =
          ((1, -1) : ScaledTorus n 2 × ℤˣ) from Prod.ext (map_one ψ.torusHom) rfl]
    · rw [map_zero, smul_zero, smul_zero]
  simp only [formRep, Pi.smul_apply, mapRep_apply, hψ.lift_apply]
  split_ifs with hT
  swap
  · rw [map_zero, smul_zero, smul_zero]
  set h := strongIncl G n 2 s with hh
  let s' : StrongGroup G' n 1 := (1, fun _ => s.2.1 1, s.2.2)
  have hproj : γ.proj h = ψ.groupHom (strongIncl G' n 1 s') := by
    rw [hψ.proj_eq_groupHom]
    rfl
  have hσz : hψ.sectionPoint (h⁻¹ • z) = (strongIncl G' n 1 s')⁻¹ • hψ.sectionPoint z := by
    refine hψ.injective ?_
    rw [ψ.toFun_smul, map_inv, hψ.toFun_sectionPoint, hψ.toFun_sectionPoint, γ.retract_smul,
      map_inv, hproj]
  have hmove : h * (γ.move (h⁻¹ • z))⁻¹ = (γ.move z)⁻¹ * γ.proj h := by
    have h1 := γ.move_smul h (h⁻¹ • z)
    rw [smul_inv_smul] at h1
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h1, mul_inv_cancel_right]
  have hweight : monomialWeight G T s = monomialWeight G' (T.image ψ.rootMap) s' := by
    rw [monomialWeight, monomialWeight, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply,
      Finset.prod_image (rootMap_injOn hT).injOn]
    refine Finset.prod_congr rfl fun a ha => ?_
    simp [rootWeight, s', hT a ha]
  have hfac : γ.diagonalMonomial e (h⁻¹ • z) * (χ (signedTorusMap ψ.torusHom (s'.2, 1)) : ℂ) =
      (χ (s.2, 1) : ℂ) * γ.diagonalMonomial e z := by
    set c := s.2.1 0 * (s.2.1 1)⁻¹ with hc
    have hs : ((s.2, 1) : ScaledTorus n 2 × ℤˣ) =
        ((fun k => if k = 0 then c else 1, 1, 1), 1) * signedTorusMap ψ.torusHom (s'.2, 1) := by
      refine Prod.ext (Prod.ext (funext fun k => ?_) (one_mul _).symm) (one_mul _).symm
      fin_cases k <;> simp [hc, s', CopyMap.torusHom]
    rw [hs, map_mul, he, Units.val_mul, diagonalMonomial, hh, diagonal_strongIncl_inv_smul,
      diagonalMonomial]
    simp only [Pi.mul_apply, Units.val_mul, mul_zpow, Finset.prod_mul_distrib, Units.coe_prod,
      Units.val_zpow_eq_zpow_val, ← hc]
    ring
  have hm' := congrFun (congrFun (hm.1 s') (T.image ψ.rootMap)) (hψ.sectionPoint z)
  simp only [formRep, Pi.smul_apply, mapRep_apply, MonoidHom.coe_comp, Function.comp_apply] at hm'
  rw [_root_.map_smul, ← Module.End.mul_apply, ← map_mul, hmove, map_mul, Module.End.mul_apply,
    hproj, hweight, smul_comm, ← _root_.map_smul, hσz, hm', _root_.map_smul, smul_smul, smul_smul,
    hfac]

end IsSection

end FreeSlice

end BorelSpace

end MatrixFactorization
