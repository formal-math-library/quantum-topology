/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechExact
import Canon.Lemmas.OblomkovRozansky.CechMap
import Canon.Lemmas.OblomkovRozansky.FrameMinors
import Canon.Lemmas.OblomkovRozansky.Markov.TorsorClearing

/-!
# Forgetting the first row of a copy

Let a map of spaces permute the copies, let the group of the first row of the copy `k` — its first
torus coordinate and the roots `(k, 0, j)` — act trivially below and simply transitively on the
fibres, with a regular section and coordinates for the roots.  Then pulling back a factorisation on
which this group acts trivially is an isomorphism on the Čech homology in the weights trivial on
the torus coordinate: a form with roots of the row is cleared from the top by a translation
primitive, and what is left is invariant, so comes from below.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.rowGroup`: the group of a first row.
* `MatrixFactorization.BorelSpace.CopyMap.IsRowTorsor`: such a map.

## Main results

* `MatrixFactorization.BorelSpace.CopyMap.IsRowTorsor.nonempty_homology_equiv`.
-/

noncomputable section

open LocalizedCech MvPolynomial

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The group of the first row of a copy. -/
def rowGroup (G : Type) [Group G] (n : ℕ) (k : Fin ℓ) : Subgroup (EquivGroup G (n + 1) ℓ) :=
  Subgroup.closure (Set.range (fun t => torusIncl G (n + 1) ℓ (rowTorus k t)) ∪
    ⋃ j : Fin n, Set.range fun t => rootSubgroup (Root.firstRow k j) t)

theorem torusIncl_rowTorus_mem (k : Fin ℓ) (t : ℂˣ) :
    torusIncl G (n + 1) ℓ (rowTorus k t) ∈ rowGroup G n k :=
  Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)

theorem rootSubgroup_firstRow_mem (k : Fin ℓ) (j : Fin n) (t : ℂ) :
    rootSubgroup (Root.firstRow k j) t ∈ rowGroup G n k :=
  Subgroup.subset_closure (Or.inr (Set.mem_iUnion.2 ⟨j, t, rfl⟩))

namespace BorelSpace

variable {S' S : BorelSpace G R₀ (n + 1) ℓ}

namespace CopyMap

variable (φ : CopyMap S' S)

/-- Translating a form and carrying it to the source commute. -/
theorem formRep_pull {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G (n + 1) ℓ) W) (s : StrongGroup G (n + 1) ℓ)
    (m : Finset (Root (n + 1) ℓ) → S.Point → W) :
    S'.formRep (φ.pullRep ρ) s (φ.pull m) = φ.pull (S.formRep ρ (φ.strongHom s) m) := by
  funext T z
  have hz : φ.toFun ((strongIncl G (n + 1) ℓ s)⁻¹ • z) =
      (strongIncl G (n + 1) ℓ (φ.strongHom s))⁻¹ • φ.toFun z := by
    rw [φ.toFun_smul, map_inv, φ.groupHom_strongIncl]
  simp only [formRep, Pi.smul_apply, mapRep_apply, pull, Forms.reindex_apply, map_sum,
    Finset.smul_sum, _root_.map_smul, hz, MonoidHom.coe_comp, Function.comp_apply,
    φ.groupHom_strongIncl]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : Forms.reindexCoeff φ.rootMap A T = 0
  · simp [h]
  · rw [φ.monomialWeight_rootMap h, smul_comm]

/-- The parity and carrying a form to the source commute. -/
theorem totalSign_pull {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : W →ₗ[ℂ] W)
    (m : Finset (Root (n + 1) ℓ) → S.Point → W) :
    Forms.totalSign σ (φ.pull m) = φ.pull (Forms.totalSign σ m) := by
  funext T z
  simp only [Forms.totalSign, pull, Forms.reindex_apply, map_sum, Finset.smul_sum, _root_.map_smul]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : Forms.reindexCoeff φ.rootMap A T = 0
  · simp [h]
  · rw [(Forms.eq_image_of_reindexCoeff_ne_zero _ h).2, smul_comm]

/-- The copy `k` is forgotten up to its first row, on which its group acts simply transitively
along the fibres. -/
structure IsRowTorsor (k : Fin ℓ) : Prop where
  groupPart_eq : φ.groupPart = MonoidHom.fst _ _
  copies_bijective : Function.Bijective φ.copies
  row_smul : ∀ h ∈ rowGroup G n k, ∀ p : S.Point, φ.groupHom h • p = p
  exists_coordinates : ∃ u : Fin n → S'.Point → ℂ, (∀ j, u j ∈ S'.leftInvariants) ∧
    ∀ i j t z, u i ((rootSubgroup (Root.firstRow k j) t : EquivGroup G (n + 1) ℓ)⁻¹ • z) =
      u i z + if i = j then t else 0
  exists_section : ∃ σ : S.Point → S'.Point, (∀ a ∈ S'.ring, (fun p => a (σ p)) ∈ S.ring) ∧
    (∀ p, φ.toFun (σ p) = p) ∧ ∀ z, ∃ h ∈ rowGroup G n k, h • σ (φ.toFun z) = z

namespace IsRowTorsor

variable {φ} {k : Fin ℓ} (hφ : φ.IsRowTorsor k)
include hφ

/-- The strong group goes to the strong group by permuting the tori. -/
theorem strongHom_eq (s : StrongGroup G (n + 1) ℓ) :
    φ.strongHom s = (s.1, φ.torusHom s.2) := by
  refine Prod.ext ?_ rfl
  show φ.groupPart (strongIncl G (n + 1) ℓ s) = s.1
  rw [hφ.groupPart_eq]
  rfl

theorem torusHom_surjective : Function.Surjective φ.torusHom := fun s => by
  let e := Equiv.ofBijective _ hφ.copies_bijective
  refine ⟨(fun k => s.1 (e.symm k), s.2), Prod.ext (funext fun k => ?_) rfl⟩
  exact congrArg s.1 (e.symm_apply_apply k)

theorem isRootFixed {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G (n + 1) ℓ) W)
    (m : Finset (Root (n + 1) ℓ) → S.Point → W) : φ.IsRootFixed ρ m := fun r t T => by
  rw [CopyMap.rootPart, hφ.groupPart_eq,
    show ((MonoidHom.fst G _ (rootSubgroup r t : EquivGroup G (n + 1) ℓ), 1, 1) :
      EquivGroup G (n + 1) ℓ) = 1 from rfl, map_one, Module.End.one_apply]

/-- Carrying forms to the source has a left inverse, which is a right inverse on the forms that
come by the section. -/
theorem exists_inverse {W : Type*} [AddCommGroup W] [Module ℂ W] :
    ∃ (σ : S.Point → S'.Point)
      (back : (Finset (Root (n + 1) ℓ) → S'.Point → W) →ₗ[ℂ]
        Finset (Root (n + 1) ℓ) → S.Point → W),
      (∀ z, ∃ h ∈ rowGroup G n k, h • σ (φ.toFun z) = z) ∧
      (∀ r ∈ S'.cochains W, back r ∈ S.cochains W) ∧
      (∀ m, back (φ.pull m) = m) ∧
      ∀ r : Finset (Root (n + 1) ℓ) → S'.Point → W,
        φ.pull (back r) = fun T z => r T (σ (φ.toFun z)) := by
  obtain ⟨σ, hσ, hφσ, hz⟩ := hφ.exists_section
  let e := Equiv.ofBijective _ hφ.copies_bijective
  let g : Root (n + 1) ℓ → Root (n + 1) ℓ := fun r => r.moveTo (e.symm r.copy)
  have hgl : g ∘ φ.rootMap = id := funext fun a =>
    Root.ext' (e.symm_apply_apply a.copy) rfl rfl
  have hgr : φ.rootMap ∘ g = id := funext fun a => Root.ext' (e.apply_symm_apply a.copy) rfl rfl
  refine ⟨σ, Forms.reindex g σ, hz, fun r hr T => ?_, fun m => ?_, fun r => ?_⟩
  · rw [show Forms.reindex g σ r T = ∑ A, Forms.reindexCoeff g A T • fun p => r A (σ p) from
      funext fun p => by rw [Finset.sum_apply, Forms.reindex_apply]; rfl]
    exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (comp_mem_regularMaps σ hσ (hr A))
  · rw [pull, Forms.reindex_reindex, hgl, show φ.toFun ∘ σ = id from funext hφσ, Forms.reindex_id]
  · rw [pull, Forms.reindex_reindex, hgr]
    funext T z
    conv_rhs => rw [← Forms.reindex_id r]
    simp only [Forms.reindex_apply, Function.comp_apply, id]

variable {P : MixedFactorization S (0 : S.Point → ℂ)}
  (hP : ∀ h ∈ rowGroup G n k, P.rep (φ.groupHom h) = 1)
include hP

/-- A form fixed by the torus coordinate has no roots of the row when carried to the source. -/
theorem pull_apply_eq_zero {m : Finset (Root (n + 1) ℓ) → S.Point → P.carrier}
    (hm : ∀ t, formsAction S P.rep (φ.torusHom (rowTorus k t)) m = m)
    {T : Finset (Root (n + 1) ℓ)} (hT : (Root.firstRowPart k T).Nonempty) : φ.pull m T = 0 := by
  funext z
  refine eq_zero_of_rowTorus_smul (Finset.card_pos.2 hT).ne' fun t => ?_
  have ht := torusIncl_rowTorus_mem (G := G) (n := n) k t
  have h := congrFun (congrFun ((φ.formRep_pull P.rep ((1 : G), rowTorus k t) m).trans
    (congrArg φ.pull (show S.formRep P.rep (φ.strongHom ((1 : G), rowTorus k t)) m = m by
      rw [hφ.strongHom_eq]; exact hm t))) T) z
  rw [formRep, monomialWeight_rowTorus, Pi.smul_apply, mapRep_apply] at h
  refine Eq.trans ?_ h
  congr 1
  show φ.pull m T z = P.rep (φ.groupHom (torusIncl G (n + 1) ℓ (rowTorus k t)))
    (φ.pull m T ((torusIncl G (n + 1) ℓ (rowTorus k t))⁻¹ • z))
  rw [hP _ ht, Module.End.one_apply]
  simp only [pull, Forms.reindex_apply, φ.toFun_smul, map_inv, inv_smul_eq_iff.2
    (hφ.row_smul _ ht (φ.toFun z)).symm]

/-- The differential carried to the source has no roots of the row. -/
theorem pull_diff_apply_eq_zero {T : Finset (Root (n + 1) ℓ)}
    (hT : (Root.firstRowPart k T).Nonempty) : φ.pull P.diff T = 0 := by
  funext z
  refine LinearMap.ext fun w => eq_zero_of_rowTorus_smul (Finset.card_pos.2 hT).ne' fun t => ?_
  have ht := torusIncl_rowTorus_mem (G := G) (n := n) k t
  have h := (φ.isHomogeneous_pull P.homogeneous).equivariant ((1 : G), rowTorus k t) T z w
  have hrep : φ.pullRep P.rep (strongIncl G (n + 1) ℓ ((1 : G), rowTorus k t)) = 1 := hP _ ht
  rw [hrep, Module.End.one_apply, Module.End.one_apply, monomialWeight_rowTorus] at h
  rw [show (((1 : G), rowTorus (n := n) k t) : StrongGroup G (n + 1) ℓ).2.2.2 = 1 from rfl,
    Units.val_one, one_zpow, mul_one] at h
  refine h.symm.trans ?_
  simp only [pull, Forms.reindex_apply, φ.toFun_smul,
    show φ.groupHom (strongIncl G (n + 1) ℓ ((1 : G), rowTorus k t)) • φ.toFun z = φ.toFun z from
      hφ.row_smul _ ht (φ.toFun z)]

omit hφ in
/-- A regular map killed by the row and fixed by its torus coordinate is constant along the
fibres. -/
theorem apply_section_eq {σ : S.Point → S'.Point}
    (hσ : ∀ z, ∃ h ∈ rowGroup G n k, h • σ (φ.toFun z) = z) {f : S'.Point → P.carrier}
    (hf : f ∈ regularMaps S'.ring P.carrier)
    (hlie : ∀ j, S'.lie (φ.pullRep P.rep) (Root.firstRow k j) f = 0)
    (htorus : ∀ t, S'.mapRep (φ.pullRep P.rep) (torusIncl G (n + 1) ℓ (rowTorus k t)) f = f)
    (z : S'.Point) : f (σ (φ.toFun z)) = f z := by
  obtain ⟨h, hh, hhz⟩ := hσ z
  have hfix : S'.mapRep (φ.pullRep P.rep) h f = f := by
    let H : Subgroup (EquivGroup G (n + 1) ℓ) :=
      { carrier := {h | S'.mapRep (φ.pullRep P.rep) h f = f}
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one, Module.End.one_apply]
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_mul, Module.End.mul_apply, hb, ha]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          conv_lhs => rw [← ha, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Module.End.one_apply] }
    suffices hH : rowGroup G n k ≤ H from hH hh
    rw [rowGroup, Subgroup.closure_le]
    rintro g (⟨t, rfl⟩ | hg)
    · exact htorus t
    · obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.1 hg
      exact mapRep_rootSubgroup_eq_self (φ.isRationalRep_pullRep P.rational) _ hf (hlie j) t
  have h' := congrFun hfix z
  rw [mapRep_apply, show φ.pullRep P.rep h = 1 from hP h hh, Module.End.one_apply] at h'
  rwa [inv_smul_eq_iff.2 hhz.symm] at h'

/-- A form without roots of the row, killed by them and fixed by the torus coordinate, is
carried from the target by the section. -/
theorem pull_back_eq {σ : S.Point → S'.Point}
    (hσ : ∀ z, ∃ h ∈ rowGroup G n k, h • σ (φ.toFun z) = z)
    {hlift : ∀ w, ∃ f ∈ regularMaps S.ring P.carrier,
      (∀ (r : Root (n + 1) ℓ) t, S.mapRep P.rep (φ.rootPart r t) f = f) ∧
        ∀ z, f (φ.toFun z) = w}
    {r : Finset (Root (n + 1) ℓ) → S'.Point → P.carrier} (hr : r ∈ S'.cochains P.carrier)
    (htorus : ∀ t, formsAction S' (φ.pullRep P.rep) (rowTorus k t) r = r)
    (hr0 : ∀ T, (Root.firstRowPart k T).Nonempty → r T = 0)
    (hcl : ∀ T, (Root.firstRowPart k T).Nonempty → (φ.pullbackObj P hlift).total r T = 0) :
    (fun T z => r T (σ (φ.toFun z))) = r := by
  funext T z
  by_cases hT : (Root.firstRowPart k T).Nonempty
  · rw [hr0 T hT]
    rfl
  refine apply_section_eq hP hσ (hr T) (fun j => ?_) (fun t => ?_) z
  · exact (φ.pullbackObj P hlift).lie_firstRow_eq_zero k
      (fun A hA => hφ.pull_diff_apply_eq_zero hP hA) hr0 hcl hT j
  · have h' := congrFun (htorus t) T
    rw [formsAction_apply, monomialWeight_rowTorus, Finset.not_nonempty_iff_eq_empty.1 hT,
      Finset.card_empty, pow_zero, Units.val_one, one_smul] at h'
    exact h'

omit hP

/-- Fixed forms carried to the source are fixed. -/
theorem pull_mem_fixedCochains {m : Finset (Root (n + 1) ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.fixedCochains P.rep) : φ.pull m ∈ S'.fixedCochains (φ.pullRep P.rep) :=
  ⟨φ.pull_mem_cochains hm.1, fun g => (φ.formRep_pull P.rep (g, 1, 1) m).trans
    (congrArg φ.pull (by
      rw [hφ.strongHom_eq]
      exact hm.2 g))⟩

variable (hlift : ∀ w, ∃ f ∈ regularMaps S.ring P.carrier,
  (∀ (r : Root (n + 1) ℓ) t, S.mapRep P.rep (φ.rootPart r t) f = f) ∧ ∀ z, f (φ.toFun z) = w)
  {ι : Type} (c : S.CoverFamily ι)

/-- Carrying forms to the source, as a map of modules with weights. -/
def cechPull : (P.cechModule c).carrier →ₗ[MvPolynomial ι ℂ]
    ((φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)).carrier :=
  let g : (P.cechModule c).carrier →
      ((φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)).carrier :=
    fun m => ⟨φ.pull m.1, hφ.pull_mem_fixedCochains m.2⟩
  { toFun := g
    map_add' := fun m m' => Subtype.ext (map_add φ.pull m.1 m'.1)
    map_smul' := fun p m => by
      show g (p • m) = p • g m
      induction p using MvPolynomial.induction_on generalizing m with
      | C a =>
        rw [show (C a : MvPolynomial ι ℂ) = algebraMap ℂ _ a from rfl,
          algebraMap_smul, algebraMap_smul]
        exact Subtype.ext (_root_.map_smul φ.pull a m.1)
      | add p q hp hq =>
        rw [add_smul, add_smul, ← hp, ← hq]
        exact Subtype.ext (map_add φ.pull _ _)
      | mul_X p i hp =>
        rw [mul_smul, mul_smul, hp]
        congr 1
        refine Subtype.ext ?_
        show φ.pull ((X i : MvPolynomial ι ℂ) • m).1 = _
        rw [P.cechModule_smul_X c i m, (φ.pullbackObj P hlift).cechModule_smul_X _ i]
        funext T z
        refine (Forms.reindex_apply φ.rootMap φ.toFun _ T z).trans ?_
        show _ = (c.fn i : S.Point → ℂ) (φ.toFun z) • φ.pull m.1 T z
        refine Eq.trans ?_ ((congrArg _ (Forms.reindex_apply φ.rootMap φ.toFun _ T z)).trans
          Finset.smul_sum).symm
        exact Finset.sum_congr rfl fun A _ =>
          smul_comm (Forms.reindexCoeff φ.rootMap A T) ((c.fn i : S.Point → ℂ) (φ.toFun z))
            (m.1 A (φ.toFun z)) }

theorem cechPull_differential (m : (P.cechModule c).carrier) :
    hφ.cechPull hlift c ((P.cechModule c).differential m) =
      ((φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)).differential
        (hφ.cechPull hlift c m) :=
  Subtype.ext (φ.totalOp_pull P (φ.isRationalRep_pullRep P.rational) (fun _ _ _ => rfl) rfl m.2.1
    (hφ.isRootFixed _ _)).symm

theorem cechPull_injective : Function.Injective (hφ.cechPull hlift c) := fun m m' h => by
  obtain ⟨σ, back, -, -, hbp, -⟩ := hφ.exists_inverse (W := P.carrier)
  refine Subtype.ext ?_
  rw [← hbp m.1, ← hbp m'.1]
  exact congrArg back (congrArg Subtype.val h)

theorem cechPull_action (x : ScaledTorus (n + 1) ℓ × ℤˣ) (m : (P.cechModule c).carrier) :
    ((φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)).action x (hφ.cechPull hlift c m) =
      hφ.cechPull hlift c ((P.cechModule c).action (signedTorusMap φ.torusHom x) m) := by
  obtain ⟨s, v⟩ := x
  refine Subtype.ext ?_
  show ((φ.pullbackObj P hlift).fixedAction (s, v) (hφ.cechPull hlift c m)).1 =
    φ.pull (P.fixedAction (φ.torusHom s, v) m).1
  have key : ∀ M, formsAction S' (φ.pullRep P.rep) s (φ.pull M) =
      φ.pull (formsAction S P.rep (φ.torusHom s) M) := fun M =>
    (φ.formRep_pull P.rep ((1 : G), s) M).trans (by rw [hφ.strongHom_eq]; rfl)
  rcases Int.units_eq_one_or v with rfl | rfl
  · exact (((φ.pullbackObj P hlift).fixedAction_one_right s (hφ.cechPull hlift c m)).trans
      (key m.1)).trans (congrArg φ.pull (P.fixedAction_one_right (φ.torusHom s) m).symm)
  · exact ((((φ.pullbackObj P hlift).fixedAction_neg_one s (hφ.cechPull hlift c m)).trans
      (congrArg _ (φ.totalSign_pull P.sign m.1))).trans (key _)).trans
        (congrArg φ.pull (P.fixedAction_neg_one (φ.torusHom s) m).symm)

include hP in
/-- A pair killed by the cone of carrying to the source is a boundary, in any weight trivial on
the torus coordinate of the row. -/
theorem exists_cone_eq {v : ScaledTorus (n + 1) ℓ × ℤˣ →* ℂˣ}
    (hv : ∀ t, v (φ.torusHom (rowTorus k t), 1) = 1) {a : (P.cechModule c).carrier}
    (ha : a ∈ (P.cechModule c).weightSpace v)
    {b : ((φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)).carrier}
    (hb : b ∈ ((φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)).weightSpace
      ((v * degreeCharacter (n + 1) ℓ (-1)).comp (signedTorusMap φ.torusHom)))
    (hab : hφ.cechPull hlift c a =
      ((φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)).differential b) :
    ∃ a' ∈ (P.cechModule c).weightSpace (v * degreeCharacter (n + 1) ℓ (-1)),
      ∃ h ∈ ((φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)).weightSpace
          ((v * degreeCharacter (n + 1) ℓ (-1)).comp (signedTorusMap φ.torusHom) *
            degreeCharacter (n + 1) ℓ (-1)),
        (P.cechModule c).differential a' = a ∧
          hφ.cechPull hlift c a' +
              ((φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)).differential h = b := by
  let M' := (φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)
  have hsq : M'.differential * M'.differential = 0 :=
    LinearMap.ext fun m => Subtype.ext (((φ.pullbackObj P hlift).total_total m.1 m.2.1).trans
      (funext fun T => funext fun z => zero_smul ℂ _))
  obtain ⟨σ, back, hz, hback, hbp, hpb⟩ := hφ.exists_inverse (W := P.carrier)
  obtain ⟨u, hu, hshift⟩ := hφ.exists_coordinates
  have hδ : ∀ t, degreeCharacter (n + 1) ℓ (-1) (φ.torusHom (rowTorus k t), (1 : ℤˣ)) = 1 :=
    fun t => by simp [degreeCharacter, rowTorus, CopyMap.torusHom]
  have hclosed : ∀ T, (Root.firstRowPart k T).Nonempty →
      (φ.pullbackObj P hlift).total b.1 T = 0 := fun T hT => by
    refine (congrFun (congrArg Subtype.val hab) T).symm.trans ?_
    refine hφ.pull_apply_eq_zero hP (fun t => ?_) hT
    have h := (P.cechModule c).mem_weightSpace.1 ha (φ.torusHom (rowTorus k t), 1)
    rw [hv t, Units.val_one, one_smul] at h
    exact (P.fixedAction_one_right _ _).symm.trans (congrArg Subtype.val h)
  obtain ⟨h, hh, hhe⟩ := (φ.pullbackObj P hlift).exists_clearing k (CoverFamily.pull φ c) hu
    hshift (fun A hA => hφ.pull_diff_apply_eq_zero hP hA) hsq hb hclosed
  have hrw : b - M'.differential h ∈ M'.weightSpace _ :=
    sub_mem hb (M'.differential_mem_weightSpace hh)
  have hrd : M'.differential (b - M'.differential h) = M'.differential b := by
    rw [map_sub, ← Module.End.mul_apply, hsq, LinearMap.zero_apply, sub_zero]
  have hpull : φ.pull (back (b - M'.differential h).1) = (b - M'.differential h).1 :=
    (hpb _).trans (hφ.pull_back_eq hP hz (hlift := hlift) (b - M'.differential h).2.1 (fun t => by
      have h1 := M'.mem_weightSpace.1 hrw (rowTorus k t, 1)
      have hv1 : (v * degreeCharacter (n + 1) ℓ (-1)).comp (signedTorusMap φ.torusHom)
          (rowTorus k t, (1 : ℤˣ)) = 1 := by
        show (v * degreeCharacter (n + 1) ℓ (-1)) (φ.torusHom (rowTorus k t), 1) = 1
        rw [MonoidHom.mul_apply, hv t, hδ t, one_mul]
      rw [hv1, Units.val_one, one_smul] at h1
      exact ((φ.pullbackObj P hlift).fixedAction_one_right _ _).symm.trans
        (congrArg Subtype.val h1))
      hhe fun T hT => (congrFun (congrArg Subtype.val hrd) T).trans (hclosed T hT))
  have hfix : back (b - M'.differential h).1 ∈ S.fixedCochains P.rep :=
    ⟨hback _ (b - M'.differential h).2.1, fun g => by
      have h1 := φ.formRep_pull P.rep (g, 1, 1) (back (b - M'.differential h).1)
      rw [hpull, show S'.formRep (φ.pullRep P.rep) (g, 1, 1) (b - M'.differential h).1 =
          (b - M'.differential h).1 from (b - M'.differential h).2.2 g, hφ.strongHom_eq] at h1
      have h2 := congrArg back h1
      rw [hbp] at h2
      exact h2.symm⟩
  let a' : (P.cechModule c).carrier := ⟨back (b - M'.differential h).1, hfix⟩
  have hfa : hφ.cechPull hlift c a' = b - M'.differential h := Subtype.ext hpull
  refine ⟨a', fun y => hφ.cechPull_injective hlift c ?_, h, hh,
    hφ.cechPull_injective hlift c ?_, ?_⟩
  · obtain ⟨y, v'⟩ := y
    obtain ⟨s, rfl⟩ := hφ.torusHom_surjective y
    rw [show ((φ.torusHom s, v') : ScaledTorus (n + 1) ℓ × ℤˣ) =
        signedTorusMap φ.torusHom (s, v') from rfl, ← hφ.cechPull_action, hfa, hrw (s, v'),
      LinearMap.map_smul_of_tower, hfa]
    rfl
  · rw [hφ.cechPull_differential, hfa, hrd, hab]
  · rw [hfa, sub_add_cancel]

include hP in
/-- **Pulling back along a torsor of a first row is an isomorphism on Čech homology**, in the
weights trivial on the first torus coordinate of the row. -/
theorem nonempty_homology_equiv [Fintype ι] [LinearOrder ι]
    (hc : ∀ i t, c.weight i (φ.torusHom (rowTorus k t)) = 1)
    (w : ScaledTorus (n + 1) ℓ × ℤˣ →* ℂˣ) (hw : ∀ t, w (φ.torusHom (rowTorus k t), 1) = 1) :
    Nonempty ((P.cechModule c).Homology Finset.univ w ≃ₗ[ℂ]
      ((φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)).Homology Finset.univ
        (w.comp (signedTorusMap φ.torusHom))) := by
  let M' := (φ.pullbackObj P hlift).cechModule (CoverFamily.pull φ c)
  have hsqP : (P.cechModule c).differential * (P.cechModule c).differential = 0 :=
    LinearMap.ext fun m => Subtype.ext ((P.total_total m.1 m.2.1).trans
      (funext fun T => funext fun z => zero_smul ℂ _))
  have hsqQ : M'.differential * M'.differential = 0 :=
    LinearMap.ext fun m => Subtype.ext (((φ.pullbackObj P hlift).total_total m.1 m.2.1).trans
      (funext fun T => funext fun z => zero_smul ℂ _))
  have hweight : ∀ (J : Finset ι) (j : ℤ) (e : ℕ) x,
      (w.comp (signedTorusMap φ.torusHom) * degreeCharacter (n + 1) ℓ (-1) ^ j *
        WeightedModule.weightProd (CoverFamily.pull φ c).signedWeight J ^ e) x =
      (w * degreeCharacter (n + 1) ℓ (-1) ^ j *
        WeightedModule.weightProd c.signedWeight J ^ e) (signedTorusMap φ.torusHom x) :=
    fun J j e x => by
      simp [WeightedModule.weightProd, CoverFamily.signedWeight, CoverFamily.pull,
        degreeCharacter, CopyMap.torusHom]
  have hδ : ∀ t, degreeCharacter (n + 1) ℓ (-1) (φ.torusHom (rowTorus k t), (1 : ℤˣ)) = 1 :=
    fun t => by simp [degreeCharacter, rowTorus, CopyMap.torusHom]
  refine WeightedModule.IsExactConeOn.nonempty_homology_equiv (f := hφ.cechPull hlift c) hsqP hsqQ
    (fun J _ j e => ⟨fun m hm x => ?_, fun a ha b hb _ hab => ?_⟩)
    (hφ.cechPull_differential hlift c)
  · rw [hφ.cechPull_action, hm]
    refine (LinearMap.map_smul_of_tower (hφ.cechPull hlift c) _ m).trans ?_
    exact congrArg (fun a : ℂˣ => (a : ℂ) • hφ.cechPull hlift c m) (hweight J j e x).symm
  · have hv : ∀ t, (w * degreeCharacter (n + 1) ℓ (-1) ^ j *
        WeightedModule.weightProd c.signedWeight J ^ e) (φ.torusHom (rowTorus k t), 1) = 1 :=
      fun t => by
        rw [MonoidHom.mul_apply, MonoidHom.mul_apply, hw]
        simp [WeightedModule.weightProd, CoverFamily.signedWeight, hc, hδ]
    have h₁ : ∀ y, (w * degreeCharacter (n + 1) ℓ (-1) ^ (j + 1) *
        WeightedModule.weightProd c.signedWeight J ^ e) y =
          (w * degreeCharacter (n + 1) ℓ (-1) ^ j * WeightedModule.weightProd c.signedWeight J ^ e *
            degreeCharacter (n + 1) ℓ (-1)) y := fun y => by
      simp [zpow_add_one, mul_right_comm, ← mul_assoc]
    obtain ⟨a', ha', h, hh, hda, hfa⟩ := hφ.exists_cone_eq hP hlift c hv ha (b := b)
      (M'.weightSpace_congr (fun x => (hweight J (j + 1) e x).trans (h₁ _)) hb) hab
    refine ⟨a', (P.cechModule c).weightSpace_congr (fun y => (h₁ y).symm) ha', h,
      M'.weightSpace_congr (fun x => ?_) hh, hda, hfa⟩
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, ← h₁, ← hweight]
    simp [zpow_add_one, mul_right_comm, ← mul_assoc, show j + 2 = j + 1 + 1 by ring]

end IsRowTorsor

end CopyMap

end BorelSpace

end MatrixFactorization
