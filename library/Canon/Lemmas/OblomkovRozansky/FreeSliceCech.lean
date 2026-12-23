/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechExact
import Canon.Lemmas.OblomkovRozansky.CechMap
import Canon.Lemmas.OblomkovRozansky.FreeSliceExactness
import Canon.OblomkovRozansky.ClosureInvariants

/-!
# Čech homology and the section of a free slice

Restricting the fixed cochains of a factorisation of zero on a free slice to the section is onto in
every weight that is monomial on the torus of the first copy, and a cycle that restricts to zero is
a boundary.  So the cone of the restriction is exact in these weights and the restriction is an
isomorphism on Čech homology.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.BorelSpace.FreeSlice.IsSection.nonempty_homology_equiv`.
-/

noncomputable section

open LocalizedCech MvPolynomial OblomkovRozansky

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace EquivariantFactorization

open BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (P : MixedFactorization S F) {ι : Type}
  (φ : S.CoverFamily ι) {χ : ScaledTorus n ℓ × ℤˣ →* ℂˣ}

/-- A vector of a weight of the Čech module is a weight form. -/
theorem isWeightForm_of_mem_weightSpace {m : (P.cechModule φ).carrier}
    (hm : m ∈ (P.cechModule φ).weightSpace χ) : IsWeightForm P.rep P.sign χ m.1 := by
  have h : ∀ x, (P.fixedAction x m).1 = (χ x : ℂ) • m.1 := fun x =>
    congrArg Subtype.val (hm x)
  refine ⟨fun s => ?_, ?_⟩
  · have hs : s = ((1, s.2) : StrongGroup G n ℓ) * (s.1, 1, 1) :=
      Prod.ext (one_mul _).symm (mul_one _).symm
    conv_lhs => rw [hs, formRep_mul, m.2.2 s.1]
    exact (P.fixedAction_one_right s.2 m).symm.trans (h (s.2, 1))
  · refine (Eq.trans ?_ (P.fixedAction_neg_one 1 m).symm).trans (h (1, -1))
    rw [map_one, Module.End.one_apply]

/-- A regular weight form is fixed by the strongly acting group. -/
theorem mem_fixedCochains_of_isWeightForm {m : Finset (Root n ℓ) → S.Point → P.carrier}
    (hmc : m ∈ S.cochains P.carrier) (hm : IsWeightForm P.rep P.sign χ m) :
    m ∈ S.fixedCochains P.rep :=
  ⟨hmc, fun g => by
    rw [hm.1, show ((((g, 1, 1) : StrongGroup G n ℓ).2, (1 : ℤˣ)) :
      ScaledTorus n ℓ × ℤˣ) = 1 from rfl, map_one, Units.val_one, one_smul]⟩

/-- A weight form of the Čech module is a vector of that weight. -/
theorem mem_weightSpace_of_isWeightForm (m : (P.cechModule φ).carrier)
    (hm : IsWeightForm P.rep P.sign χ m.1) : m ∈ (P.cechModule φ).weightSpace χ := by
  rintro ⟨s, u⟩
  refine Subtype.ext ?_
  show (P.fixedAction (s, u) m).1 = (χ (s, u) : ℂ) • m.1
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact (P.fixedAction_one_right s m).trans (hm.1 ((1 : G), s))
  · refine (P.fixedAction_neg_one s m).trans ?_
    rw [hm.2, map_smul,
      show formsAction S P.rep s m.1 = (χ (s, 1) : ℂ) • m.1 from hm.1 ((1 : G), s), smul_smul,
      ← Units.val_mul, ← map_mul]
    simp

end EquivariantFactorization

namespace BorelSpace

variable {G' : Type} [Group G'] {R₀' : Subalgebra ℂ (G' → ℂ)}

/-- A fixed cochain is fixed by the parts of the roots in the strongly acting group. -/
theorem CopyMap.isRootFixed_of_mem_fixedCochains {ℓ' : ℕ} {S' : BorelSpace G' R₀' n ℓ'}
    {S : BorelSpace G R₀ n ℓ} (ψ : CopyMap S' S) {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.fixedCochains ρ) : ψ.IsRootFixed ρ m := fun r t T => by
  have h := congrFun (hm.2 (ψ.groupPart (rootSubgroup r t))) T
  have h1 : monomialWeight G T
      ((ψ.groupPart (rootSubgroup r t), 1, 1) : StrongGroup G n ℓ) = 1 := by
    simp [monomialWeight, rootWeight]
  have hinc : strongIncl G n ℓ ((ψ.groupPart (rootSubgroup r t), 1, 1) : StrongGroup G n ℓ) =
      ψ.rootPart r t :=
    Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)
  rwa [formRep, h1, hinc, Units.val_one, one_smul] at h

namespace FreeSlice.IsSection

variable {S : BorelSpace G R₀ n 2} {S' : BorelSpace G' R₀' n 1} {γ : FreeSlice S}
  {ψ : CopyMap S' S} (hψ : γ.IsSection ψ) (P : MixedFactorization S fun _ => 0)
  (hlift : ∀ w, ∃ f ∈ regularMaps S.ring P.carrier,
    (∀ (r : Root n 1) t, S.mapRep P.rep (ψ.rootPart r t) f = f) ∧ ∀ z, f (ψ.toFun z) = w)
  {ι : Type} (φ : S.CoverFamily ι)

include hψ

/-- Fixed forms restrict to fixed forms. -/
theorem pull_mem_fixedCochains {m : Finset (Root n 2) → S.Point → P.carrier}
    (hm : m ∈ S.fixedCochains P.rep) : ψ.pull m ∈ S'.fixedCochains (ψ.pullRep P.rep) :=
  ⟨ψ.pull_mem_cochains hm.1, fun g => by
    rw [ψ.pull_formRep, hψ.strongHom_left, formRep_one]⟩

/-- Restricting fixed forms to the section, as a map of modules with weights. -/
def cechRestrict : (P.cechModule φ).carrier →ₗ[MvPolynomial ι ℂ]
    ((ψ.pullbackObj P hlift).cechModule (CoverFamily.pull ψ φ)).carrier :=
  let g : (P.cechModule φ).carrier →
      ((ψ.pullbackObj P hlift).cechModule (CoverFamily.pull ψ φ)).carrier :=
    fun m => ⟨ψ.pull m.1, hψ.pull_mem_fixedCochains P m.2⟩
  { toFun := g
    map_add' := fun m m' => Subtype.ext (map_add ψ.pull m.1 m'.1)
    map_smul' := fun p m => by
      show g (p • m) = p • g m
      induction p using MvPolynomial.induction_on generalizing m with
      | C a =>
        rw [show (C a : MvPolynomial ι ℂ) = algebraMap ℂ _ a from rfl, algebraMap_smul,
          algebraMap_smul]
        exact Subtype.ext (_root_.map_smul ψ.pull a m.1)
      | add p q hp hq =>
        rw [add_smul, add_smul, ← hp, ← hq]
        exact Subtype.ext (map_add ψ.pull _ _)
      | mul_X p i hp =>
        rw [mul_smul, mul_smul, hp]
        congr 1
        refine Subtype.ext ?_
        show ψ.pull ((X i : MvPolynomial ι ℂ) • m).1 = _
        rw [P.cechModule_smul_X φ i m, (ψ.pullbackObj P hlift).cechModule_smul_X _ i,
          ψ.pull_potentialMul]
        rfl }

theorem cechRestrict_apply (m : (P.cechModule φ).carrier) :
    (hψ.cechRestrict P hlift φ m).1 = ψ.pull m.1 :=
  rfl

theorem cechRestrict_differential (m : (P.cechModule φ).carrier) :
    hψ.cechRestrict P hlift φ ((P.cechModule φ).differential m) =
      ((ψ.pullbackObj P hlift).cechModule (CoverFamily.pull ψ φ)).differential
        (hψ.cechRestrict P hlift φ m) :=
  Subtype.ext (ψ.totalOp_pull P (ψ.isRationalRep_pullRep P.rational) (fun _ _ _ => rfl) rfl m.2.1
    (ψ.isRootFixed_of_mem_fixedCochains m.2)).symm

/-- **Restricting to the section is an isomorphism on Čech homology**, in a weight that is
monomial on the torus of the first copy, on a cover with such weights. -/
theorem nonempty_homology_equiv [Fintype ι] [LinearOrder ι]
    (hφ : ∀ i, ∃ e : Fin n → ℤ, ∀ c : Fin n → ℂˣ,
      φ.weight i (fun k => if k = 0 then c else 1, 1, 1) = ∏ j, c j ^ e j)
    {w : ScaledTorus n 2 × ℤˣ →* ℂˣ} {f : Fin n → ℤ}
    (hw : ∀ c : Fin n → ℂˣ, w ((fun k => if k = 0 then c else 1, 1, 1), 1) = ∏ j, c j ^ f j) :
    Nonempty ((P.cechModule φ).Homology Finset.univ w ≃ₗ[ℂ]
      ((ψ.pullbackObj P hlift).cechModule (CoverFamily.pull ψ φ)).Homology Finset.univ
        (w.comp (signedTorusMap ψ.torusHom))) := by
  let M' := (ψ.pullbackObj P hlift).cechModule (CoverFamily.pull ψ φ)
  have hsqP : (P.cechModule φ).differential * (P.cechModule φ).differential = 0 :=
    LinearMap.ext fun m => Subtype.ext ((P.total_total m.1 m.2.1).trans
      (funext fun T => funext fun z => zero_smul ℂ _))
  have hsqQ : M'.differential * M'.differential = 0 :=
    LinearMap.ext fun m => Subtype.ext (((ψ.pullbackObj P hlift).total_total m.1 m.2.1).trans
      (funext fun T => funext fun z => zero_smul ℂ _))
  choose e he using hφ
  have hweight : ∀ (J : Finset ι) (j : ℤ) (k : ℕ) x,
      (w.comp (signedTorusMap ψ.torusHom) * degreeCharacter n 1 (-1) ^ j *
        WeightedModule.weightProd (CoverFamily.pull ψ φ).signedWeight J ^ k) x =
      (w * degreeCharacter n 2 (-1) ^ j *
        WeightedModule.weightProd φ.signedWeight J ^ k) (signedTorusMap ψ.torusHom x) :=
    fun J j k x => by
      simp [WeightedModule.weightProd, CoverFamily.signedWeight, CoverFamily.pull,
        degreeCharacter, CopyMap.torusHom]
  have hexp : ∀ (J : Finset ι) (j : ℤ) (k : ℕ) (c : Fin n → ℂˣ),
      (w * degreeCharacter n 2 (-1) ^ j * WeightedModule.weightProd φ.signedWeight J ^ k)
        ((fun l => if l = 0 then c else 1, 1, 1), 1) =
        ∏ l, c l ^ (f l + k * ∑ i ∈ J, e i l) := fun J j k c => by
    simp only [WeightedModule.weightProd, MonoidHom.mul_apply, MonoidHom.zpow_apply,
      MonoidHom.pow_apply, MonoidHom.finsetProd_apply, CoverFamily.signedWeight,
      MonoidHom.comp_apply, MonoidHom.coe_fst, hw, he]
    rw [show degreeCharacter n 2 (-1)
        ((fun l : Fin 2 => if l = 0 then c else 1, 1, 1), (1 : ℤˣ)) = 1 by
          simp [degreeCharacter],
      one_zpow, mul_one, Finset.prod_comm, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [zpow_add, mul_comm (k : ℤ), zpow_mul, zpow_natCast]
    congr 2
    exact (map_sum (AddMonoidHom.mk' (fun a : ℤ => Additive.ofMul (c l ^ a))
      fun a b => congrArg Additive.ofMul (zpow_add (c l) a b)) (fun i => e i l) J).symm
  refine WeightedModule.IsExactConeOn.nonempty_homology_equiv
    (f := hψ.cechRestrict P hlift φ) hsqP hsqQ
    (fun J _ j k => ⟨fun m hm => ?_, fun a ha b hb hda hab => ?_⟩)
    (hψ.cechRestrict_differential P hlift φ)
  · exact M'.weightSpace_congr (fun x => (hweight J j k x).symm)
      ((ψ.pullbackObj P hlift).mem_weightSpace_of_isWeightForm _ _
        (FreeSlice.IsSection.isWeightForm_pull (P.isWeightForm_of_mem_weightSpace φ hm)))
  set χ := w * degreeCharacter n 2 (-1) ^ j * WeightedModule.weightProd φ.signedWeight J ^ k
    with hχ
  have h₁ : ∀ y, (w * degreeCharacter n 2 (-1) ^ (j + 1) *
      WeightedModule.weightProd φ.signedWeight J ^ k) y = (χ * degreeCharacter n 2 (-1)) y :=
    fun y => by simp [χ, zpow_add_one, mul_right_comm, ← mul_assoc]
  have hbw : IsWeightForm (ψ.pullRep P.rep) P.sign ((w * degreeCharacter n 2 (-1) ^ (j + 1) *
      WeightedModule.weightProd φ.signedWeight J ^ k).comp (signedTorusMap ψ.torusHom)) b.1 :=
    (ψ.pullbackObj P hlift).isWeightForm_of_mem_weightSpace _
      (M'.weightSpace_congr (fun x => hweight J (j + 1) k x) hb)
  have hσ : ∀ h v, P.sign (P.rep h v) = P.rep h (P.sign v) := fun h v => P.sign_rep h v
  set b₀ := hψ.lift P.rep (fun l => f l + k * ∑ i ∈ J, e i l) b.1
  have hb₀ := hψ.isWeightForm_lift (hexp J (j + 1) k) hσ hbw
  have hb₀c : b₀ ∈ S.cochains P.carrier := hψ.lift_mem_cochains P.rational _ b.2.1
  let a₁ : (P.cechModule φ).carrier :=
    ⟨b₀, P.mem_fixedCochains_of_isWeightForm hb₀c hb₀⟩
  have hfa₁ : hψ.cechRestrict P hlift φ a₁ = b := Subtype.ext (hψ.pull_lift _ b.1)
  have ha₁ : a₁ ∈ (P.cechModule φ).weightSpace (χ * degreeCharacter n 2 (-1)) :=
    (P.cechModule φ).weightSpace_congr h₁ (P.mem_weightSpace_of_isWeightForm φ a₁ hb₀)
  set r := a - (P.cechModule φ).differential a₁ with hr
  have hrw : r ∈ (P.cechModule φ).weightSpace χ :=
    sub_mem ha ((P.cechModule φ).differential_mem_weightSpace ha₁)
  have hr0 : hψ.cechRestrict P hlift φ r = 0 := by
    rw [hr, map_sub, hψ.cechRestrict_differential, hfa₁, hab, sub_self]
  have hrd : (P.cechModule φ).differential r = 0 := by
    rw [hr, map_sub, hda, ← Module.End.mul_apply, hsqP, LinearMap.zero_apply, sub_zero]
  obtain ⟨y, hyc, hy, hy0, hdy⟩ := hψ.exists_total_eq P (χ := χ)
    (e := fun l => f l + k * ∑ i ∈ J, e i l) (hexp J j k) r.2.1
    (P.isWeightForm_of_mem_weightSpace φ hrw)
    ((hψ.cechRestrict_apply P hlift φ r).symm.trans (congrArg Subtype.val hr0))
    (congrArg Subtype.val hrd)
  let a₂ : (P.cechModule φ).carrier := ⟨y, P.mem_fixedCochains_of_isWeightForm hyc hy⟩
  have hfa₂ : hψ.cechRestrict P hlift φ a₂ = 0 := Subtype.ext hy0
  refine ⟨a₁ + a₂, (P.cechModule φ).weightSpace_congr (fun z => (h₁ z).symm)
      (add_mem ha₁ (P.mem_weightSpace_of_isWeightForm φ a₂ hy)), 0, Submodule.zero_mem _, ?_, ?_⟩
  · rw [map_add, show (P.cechModule φ).differential a₂ = r from Subtype.ext hdy, hr,
      add_sub_cancel]
  · rw [map_add, hfa₁, hfa₂, add_zero, map_zero, add_zero]

end FreeSlice.IsSection

end BorelSpace

end MatrixFactorization
