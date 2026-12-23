/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCech
import Canon.Lemmas.OblomkovRozansky.FixedPart
import Canon.Lemmas.OblomkovRozansky.RationalWeights
import Canon.Lemmas.OblomkovRozansky.StrongTrivialisation
import Canon.MatrixFactorization.Equivariant.Linear
import Canon.MatrixFactorization.Equivariant.Tensor
import Canon.MatrixFactorization.Equivariant.Weight

/-!
# The Čech complex of a factorisation on a semi-invariant cover

A finite family of regular functions on a space with an action of `G × B^ℓ × T_sc` that are fixed
by `G` and by the root subgroups and change by characters of the torus cuts out an invariant open
set with a cover by principal opens.  The cochains of an equivariant factorisation that `G` fixes,
with the total operator, the torus and the parity, then form a module with weights, so the
hypercohomology of the factorisation on this open set is the homology of its Čech complex in the
weights of a degree.

## Main definitions

* `MatrixFactorization.BorelSpace.CoverFamily`: such a family.
* `MatrixFactorization.EquivariantFactorization.cechModule`: the module with weights.
* `MatrixFactorization.cochainDegree`: the weight of a degree and parity.
-/

noncomputable section

open LocalizedCech MvPolynomial

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The weight of degree `q^q t^t` and parity `ε` on a Čech complex: one index shifts it by the
weight of the differential. -/
def cochainDegree (n ℓ : ℕ) (q t : ℤ) (ε : ZMod 2) : ScaledTorus n ℓ × ℤˣ →* ℂˣ where
  toFun x := x.1.2.1 ^ (-q) * x.1.2.2 ^ (-1 - t) *
    Units.map (Int.castRingHom ℂ).toMonoidHom x.2 ^ (ε.val + 1)
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_zpow, mul_pow]
    ac_rfl

theorem cochainDegree_apply (q t : ℤ) (ε : ZMod 2) (s : ScaledTorus n ℓ) (u : ℤˣ) :
    (cochainDegree n ℓ q t ε (s, u) : ℂ) =
      (s.2.1 : ℂ) ^ (-q) * (s.2.2 : ℂ) ^ (-1 - t) * ((u : ℤ) : ℂ) ^ (ε.val + 1) := by
  simp [cochainDegree]

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ)

/-- The regular functions fixed by `G` and by the root subgroups. -/
def rootInvariants : Subalgebra ℂ (S.Point → ℂ) where
  carrier := {a | a ∈ S.leftInvariants ∧
    ∀ (r : Root n ℓ) (t : ℂ) z, a ((rootSubgroup r t : EquivGroup G n ℓ) • z) = a z}
  mul_mem' ha hb := ⟨S.leftInvariants.mul_mem ha.1 hb.1, fun r t z => by simp [ha.2, hb.2]⟩
  add_mem' ha hb := ⟨S.leftInvariants.add_mem ha.1 hb.1, fun r t z => by simp [ha.2, hb.2]⟩
  algebraMap_mem' c := ⟨S.leftInvariants.algebraMap_mem c, fun _ _ _ => rfl⟩

/-- A finite family of functions fixed by `G` and the root subgroups, semi-invariant for the
torus. -/
structure CoverFamily (ι : Type) where
  /-- The functions. -/
  fn : ι → S.rootInvariants
  /-- The characters by which translation changes them. -/
  weight : ι → ScaledTorus n ℓ →* ℂˣ
  fn_smul : ∀ i s z,
    (fn i : S.Point → ℂ) ((torusIncl G n ℓ s)⁻¹ • z) = (weight i s : ℂ) * (fn i : S.Point → ℂ) z

variable {S} {ι : Type}

/-- The characters on the torus with the parity. -/
def CoverFamily.signedWeight (φ : S.CoverFamily ι) (i : ι) : ScaledTorus n ℓ × ℤˣ →* ℂˣ :=
  (φ.weight i).comp (MonoidHom.fst _ _)

/-- The values of a polynomial in the indices. -/
def CoverFamily.eval (φ : S.CoverFamily ι) : MvPolynomial ι ℂ →ₐ[ℂ] S.rootInvariants :=
  MvPolynomial.aeval φ.fn

variable (S) in
/-- The cochains fixed by `G`. -/
def fixedCochains {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) :
    Submodule ℂ (Finset (Root n ℓ) → S.Point → W) where
  carrier := {m | m ∈ S.cochains W ∧ ∀ g : G, S.formRep ρ (g, 1, 1) m = m}
  add_mem' hm hm' := ⟨add_mem hm.1 hm'.1, fun g => by rw [formRep_add, hm.2, hm'.2]⟩
  zero_mem' := ⟨zero_mem _, fun g => funext fun T => by simp [formRep]⟩
  smul_mem' c _ hm := ⟨Submodule.smul_mem _ c hm.1, fun g => by rw [formRep_smul, hm.2]⟩

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}

theorem formsAction_mem_fixedCochains (s : ScaledTorus n ℓ) :
    ∀ m ∈ S.fixedCochains ρ, formsAction S ρ s m ∈ S.fixedCochains ρ := fun m hm => by
  refine ⟨formsAction_mem_cochains ρ s m hm.1, fun g => ?_⟩
  show S.formRep ρ (g, 1, 1) (S.formRep ρ ((1 : G), s) m) = S.formRep ρ ((1 : G), s) m
  have hmul : ∀ (a b : StrongGroup G n ℓ) (x : Finset (Root n ℓ) → S.Point → W),
      S.formRep ρ (a * b) x = S.formRep ρ a (S.formRep ρ b x) := fun a b x => funext fun T => by
    simp only [formRep, map_mul, Units.val_mul, Module.End.mul_apply, map_smul, smul_smul]
  conv_rhs => rw [← hm.2 g, ← hmul]
  rw [← hmul]
  congr 1
  exact Prod.ext (by simp) (by simp [Prod.ext_iff])

/-- The fixed cochains are the sum of their weight spaces. -/
theorem iSup_weightVectors_fixedCochains (hρ : IsRationalRep R₀ ρ) :
    ⨆ c, weightVectors (restrictAction (formsAction S ρ) _
      (formsAction_mem_fixedCochains (ρ := ρ))) c = ⊤ := by
  refine iSup_weightVectors_restrictAction _ _ fun m hm => ?_
  have h := OblomkovRozansky.orbit_mem_span_characters
    (iSup_weightVectors_cochainAction (S := S) hρ) (⟨m, hm.1⟩ : S.cochains W)
  have hspan : ∀ f ∈ Submodule.span ℂ {f : ScaledTorus n ℓ → S.cochains W |
      ∃ (c : ScaledTorus n ℓ →* ℂ) (w : S.cochains W), f = fun s => c s • w},
      (fun s => (f s : Finset (Root n ℓ) → S.Point → W)) ∈ Submodule.span ℂ
        {f : ScaledTorus n ℓ → Finset (Root n ℓ) → S.Point → W |
          ∃ (c : ScaledTorus n ℓ →* ℂ) (w : Finset (Root n ℓ) → S.Point → W),
            f = fun s => c s • w} := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨c, w, rfl⟩ := hf
      exact Submodule.subset_span ⟨c, w, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add f g _ _ hf hg => exact add_mem hf hg
    | smul a f _ hf => exact Submodule.smul_mem _ a hf
  exact hspan _ h

/-- A function fixed by `G` times a fixed cochain is fixed. -/
theorem potentialMul_mem_fixedCochains {f : S.Point → ℂ} (hf : f ∈ S.leftInvariants)
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.fixedCochains ρ) :
    S.potentialMul f m ∈ S.fixedCochains ρ := by
  refine ⟨fun T => smul_mem_regularMaps hf.1 (hm.1 T), fun g => funext fun T => funext fun z => ?_⟩
  have h := congrFun (congrFun (hm.2 g) T) z
  simp only [formRep, Pi.smul_apply, mapRep_apply, potentialMul] at h ⊢
  rw [strongIncl_left] at h ⊢
  rw [map_smul, smul_comm, h, Prod.inv_mk, Prod.inv_mk, inv_one, inv_one]
  congr 1
  exact hf.2 g⁻¹ z

end BorelSpace

namespace EquivariantFactorization

open BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (P : MixedFactorization S F)

theorem total_mem_fixedCochains {m : Finset (Root n ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.fixedCochains P.rep) : P.total m ∈ S.fixedCochains P.rep := by
  refine ⟨P.total_mem_cochains hm.1, fun g => ?_⟩
  have e₁ := ceOn_formRep ((g, 1, 1) : StrongGroup G n ℓ) P.rational Finset.univ hm.1
  have e₂ := act_formRep ((g, 1, 1) : StrongGroup G n ℓ) P.sign_sign P.homogeneous m
  rw [hm.2 g] at e₁ e₂
  rw [EquivariantFactorization.total, totalOp, ce, formRep_add]
  simp only [Prod.snd_one, Units.val_one, one_zpow, one_smul] at e₁ e₂
  rw [← e₁, ← e₂]

theorem totalSign_mem_fixedCochains {m : Finset (Root n ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.fixedCochains P.rep) : Forms.totalSign P.sign m ∈ S.fixedCochains P.rep := by
  refine ⟨totalSign_mem_cochains _ hm.1, fun g => funext fun T => funext fun z => ?_⟩
  have h := congrFun (congrFun (hm.2 g) T) z
  simp only [formRep, Pi.smul_apply, mapRep_apply, Forms.totalSign] at h ⊢
  rw [map_smul, ← P.sign_rep, smul_comm, ← map_smul P.sign, h]

/-- The total operator is linear over the functions fixed by the root subgroups. -/
theorem total_potentialMul {f : S.Point → ℂ} (hf : f ∈ S.rootInvariants)
    {m : Finset (Root n ℓ) → S.Point → P.carrier} (hm : m ∈ S.cochains P.carrier) :
    P.total (S.potentialMul f m) = S.potentialMul f (P.total m) := by
  have hfm : Forms.single ∅ f ∈ S.cochains ℂ :=
    single_mem_cochains _ (regularMaps_complex.2 hf.1.1)
  have hce : S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) (Forms.single ∅ f) = 0 := by
    rw [ce, ceOn_single_empty]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) a f = 0 := by
      have e : (fun t => S.mapRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)
          (rootSubgroup a t) f) = fun _ => f := by
        funext t z
        show f ((rootSubgroup a t)⁻¹ • z) = f z
        rw [rootSubgroup_inv]
        exact hf.2 a (-t) z
      rw [lie, e, curveDeriv_const]
    rw [h0, show Forms.single (∅ : Finset (Root n ℓ)) (0 : S.Point → ℂ) = 0 from
      funext fun T => by simp [Forms.single]]
    simp [Forms.ext]
  have hts : Forms.totalSign LinearMap.id (Forms.single (∅ : Finset (Root n ℓ)) f) =
      Forms.single ∅ f := by
    simp [Forms.totalSign_single]
  rw [show S.potentialMul f m = Forms.scalarMul (Forms.single ∅ f) m from
    (Forms.single_empty_scalarMul f m).symm, EquivariantFactorization.total,
    totalOp_scalarMul P.rational P.sign_sign P.homogeneous.parity hfm hm, hce, hts,
    show Forms.scalarMul (0 : Finset (Root n ℓ) → S.Point → ℂ) m = 0 from Forms.zero_mul _ _ _,
    zero_add, Forms.single_empty_scalarMul]
  rfl

theorem total_formsAction (s : ScaledTorus n ℓ) {m : Finset (Root n ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.cochains P.carrier) :
    P.total (formsAction S P.rep s m) = (s.2.2 : ℂ) • formsAction S P.rep s (P.total m) := by
  have e := act_formRep ((1 : G), s) P.sign_sign P.homogeneous m
  rw [zpow_one] at e
  show P.total (S.formRep P.rep ((1 : G), s) m) = (s.2.2 : ℂ) •
    S.formRep P.rep ((1 : G), s) (P.total m)
  rw [EquivariantFactorization.total, totalOp, totalOp, ce, ce, formRep_add, smul_add,
    ceOn_formRep _ P.rational _ hm, e]

/-- The parity of the fixed cochains. -/
def fixedSign : Module.End ℂ (S.fixedCochains P.rep) where
  toFun m := ⟨Forms.totalSign P.sign m.1, P.totalSign_mem_fixedCochains m.2⟩
  map_add' m m' := Subtype.ext (Forms.totalSign_add _ _ _)
  map_smul' c m := Subtype.ext (funext fun T => funext fun z => by
    simp [Forms.totalSign, smul_comm c])

theorem fixedSign_mul_self : P.fixedSign * P.fixedSign = 1 :=
  LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => by
    simp [fixedSign, Forms.totalSign, smul_smul, P.sign_sign, ← mul_pow])

theorem commute_fixedSign (s : ScaledTorus n ℓ) :
    Commute P.fixedSign
      (restrictAction (formsAction S P.rep) _ formsAction_mem_fixedCochains s) :=
  LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => by
    simp [fixedSign, Forms.totalSign, restrictAction, formsAction_apply, P.sign_rep, smul_smul,
      mul_comm])

/-- The torus and the parity on the fixed cochains. -/
def fixedAction : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ (S.fixedCochains P.rep) :=
  signedAction (restrictAction (formsAction S P.rep) _ formsAction_mem_fixedCochains)
    P.fixedSign P.fixedSign_mul_self P.commute_fixedSign

theorem fixedAction_one_right (s : ScaledTorus n ℓ) (m : S.fixedCochains P.rep) :
    (P.fixedAction (s, 1) m : Finset (Root n ℓ) → S.Point → P.carrier) =
      formsAction S P.rep s m.1 := by
  rw [fixedAction, signedAction_one_right]
  rfl

theorem fixedAction_neg_one (s : ScaledTorus n ℓ) (m : S.fixedCochains P.rep) :
    (P.fixedAction (s, -1) m : Finset (Root n ℓ) → S.Point → P.carrier) =
      formsAction S P.rep s (Forms.totalSign P.sign m.1) := by
  rw [fixedAction, signedAction_neg_one]
  rfl

variable {ι : Type} (φ : S.CoverFamily ι)

/-- The fixed cochains as a module over the polynomials in the indices of a family. -/
def fixedScalars : MvPolynomial ι ℂ →+* Module.End ℂ (S.fixedCochains P.rep) where
  toFun p :=
    { toFun := fun m =>
        ⟨S.potentialMul (φ.eval p : S.Point → ℂ) m.1,
          potentialMul_mem_fixedCochains (φ.eval p).2.1 m.2⟩
      map_add' := fun m m' => Subtype.ext (funext fun T => funext fun z => smul_add _ _ _)
      map_smul' := fun c m => Subtype.ext (funext fun T => funext fun z => smul_comm _ c _) }
  map_one' := LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => by
    simp [potentialMul])
  map_mul' p q := LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => by
    simp [potentialMul, mul_smul])
  map_zero' := LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => by
    simp [potentialMul])
  map_add' p q := LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => by
    simp [potentialMul, add_smul])

/-- The fixed cochains with the total operator, as a module with weights. -/
def cechModule : WeightedModule φ.signedWeight (degreeCharacter n ℓ (-1)) where
  carrier := S.fixedCochains P.rep
  module := Module.compHom _ (P.fixedScalars φ)
  scalarTower := by
    let := Module.compHom (S.fixedCochains P.rep) (P.fixedScalars φ)
    refine ⟨fun c p m => Subtype.ext (funext fun T => funext fun z => ?_)⟩
    show ((φ.eval (c • p) : S.rootInvariants) : S.Point → ℂ) z • m.1 T z =
      c • ((φ.eval p : S.rootInvariants) : S.Point → ℂ) z • m.1 T z
    rw [map_smul, smul_smul]
    rfl
  action := P.fixedAction
  action_smul := by
    rintro ⟨s, u⟩ i m
    refine Subtype.ext (funext fun T => funext fun z => ?_)
    show (P.fixedAction (s, u) (P.fixedScalars φ (X i) m)).1 T z =
      (φ.weight i s : ℂ) • (φ.eval (X i) : S.Point → ℂ) z • (P.fixedAction (s, u) m).1 T z
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [fixedAction_one_right, formsAction_apply, Pi.smul_apply, mapRep_apply]
      simp [fixedScalars, potentialMul, CoverFamily.eval, φ.fn_smul, smul_smul, mul_comm,
        mul_left_comm, mul_assoc]
    · simp only [fixedAction_neg_one, formsAction_apply, Pi.smul_apply, mapRep_apply,
        Forms.totalSign]
      simp [fixedScalars, potentialMul, CoverFamily.eval, φ.fn_smul, smul_smul, mul_comm,
        mul_left_comm, mul_assoc]
  differential :=
    letI := Module.compHom (S.fixedCochains P.rep) (P.fixedScalars φ)
    { toFun := fun m => ⟨P.total m.1, P.total_mem_fixedCochains m.2⟩
      map_add' := fun m m' => Subtype.ext (P.total_add m.2.1 m'.2.1)
      map_smul' := fun p m => Subtype.ext (P.total_potentialMul (φ.eval p).2 m.2.1) }
  differential_action := by
    rintro ⟨s, u⟩ m
    refine Subtype.ext ?_
    rcases Int.units_eq_one_or u with rfl | rfl
    · show P.total (P.fixedAction (s, 1) m).1 = _
      rw [fixedAction_one_right, P.total_formsAction s m.2.1, SetLike.val_smul,
        fixedAction_one_right]
      simp [degreeCharacter]
    · show P.total (P.fixedAction (s, -1) m).1 = _
      rw [fixedAction_neg_one, P.total_formsAction s (totalSign_mem_cochains _ m.2.1),
        SetLike.val_smul, fixedAction_neg_one]
      show (s.2.2 : ℂ) • _ = _ • formsAction S P.rep s (Forms.totalSign P.sign (P.total m.1))
      rw [P.totalSign_total m.2.1, map_neg, smul_neg, ← neg_smul]
      simp [degreeCharacter]
  iSup_weightVectors := iSup_weightVectors_signedAction _ _ _
    (iSup_weightVectors_fixedCochains P.rational)

end EquivariantFactorization

end MatrixFactorization
