/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CechUnitTwist
import Canon.Lemmas.OblomkovRozansky.GeneratorEquations
import Canon.Lemmas.OblomkovRozansky.KoszulQuotientTensor
import Canon.Lemmas.OblomkovRozansky.KnorrerSwitch
import Canon.Lemmas.OblomkovRozansky.Markov.UnitBaseSpaces

/-!
# The Markov step for the empty word

Against every factorisation of rank `n + 1` the unit of rank `n + 1` behaves as the unit of rank
`n` over the locus of the last strands: both are augmented to the locus of the unit of rank
`n + 1`, and the bottoms differ by the character of an invertible semi-invariant function there.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.isBlockInduced_unit`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace TensorProduct
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization.BorelSpace.CopyMap

/-- A form carried along a map keeping every root. -/
theorem pull_apply_of_rootMap_eq {n ℓ : ℕ} {G G' : Type} [Group G] [Group G']
    {R₀ : Subalgebra ℂ (G → ℂ)} {R₀' : Subalgebra ℂ (G' → ℂ)} {S' : BorelSpace G' R₀' n ℓ}
    {S : BorelSpace G R₀ n ℓ} (φ : CopyMap S' S) (hφ : φ.rootMap = id) {W : Type*}
    [AddCommGroup W] [Module ℂ W] (m : Finset (Root n ℓ) → S.Point → W) (T : Finset (Root n ℓ))
    (z : S'.Point) : φ.pull m T z = m T (φ.toFun z) := by
  show Forms.reindex φ.rootMap φ.toFun m T z = _
  rw [hφ, Forms.reindex_apply]
  have h := congrFun (congrFun (Forms.reindex_id fun A (_ : Unit) => m A (φ.toFun z)) T) ()
  rwa [Forms.reindex_apply] at h

end MatrixFactorization.BorelSpace.CopyMap

namespace OblomkovRozansky

variable {n : ℕ}

/-- The group preserves the degree of the monomials of the unit: `μ` is central and scales the
generators. -/
theorem repr_rep_unit_eq_zero
    {X : MixedFactorization (configurationSpace n 2) (potential n)}
    {e : Module.Basis (Finset (Root n 2)) ℂ X.carrier}
    (hrep : ∀ s A, X.rep (strongIncl (GL (Fin n) ℂ) n 2 s) (e A) =
      ((unitBottom s * ∏ a ∈ A, unitRowWeight a s : ℂˣ) : ℂ) • e A)
    (h : EquivGroup (GL (Fin n) ℂ) n 2) {A A' : Finset (Root n 2)} (hA : A.card ≠ A'.card) :
    e.repr (X.rep h (e A)) A' = 0 := by
  let s : StrongGroup (GL (Fin n) ℂ) n 2 := (1, 1, (1, Units.mk0 (2 : ℂ) two_ne_zero))
  have hs : strongIncl (GL (Fin n) ℂ) n 2 s = (1, 1, (1, Units.mk0 (2 : ℂ) two_ne_zero)) :=
    Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)
  have hcomm : Commute (strongIncl (GL (Fin n) ℂ) n 2 s) h := by
    rw [hs]
    exact Prod.ext (by simp) (Prod.ext (by simp) (mul_comm _ _))
  let K : ℂ := (unitBottom s : ℂˣ)
  have hχ : ∀ B : Finset (Root n 2),
      ((unitBottom s * ∏ a ∈ B, unitRowWeight a s : ℂˣ) : ℂ) = K * 2 ^ B.card := fun B => by
    rw [Units.val_mul, Units.coe_prod, Finset.prod_congr rfl fun a _ =>
      show (unitRowWeight a s : ℂ) = 2 by unfold unitRowWeight; split_ifs <;> simp [s],
      Finset.prod_const]
  have hcoord : ∀ u, e.repr (X.rep (strongIncl (GL (Fin n) ℂ) n 2 s) u) A' =
      K * 2 ^ A'.card * e.repr u A' := fun u => by
    refine LinearMap.congr_fun (f := e.coord A' ∘ₗ X.rep (strongIncl (GL (Fin n) ℂ) n 2 s))
      (g := (K * 2 ^ A'.card) • e.coord A') (e.ext fun B => ?_) u
    by_cases hB : B = A'
    · subst hB
      simp [hrep, hχ]
    · simp [hrep, hχ, Finsupp.single_eq_of_ne (Ne.symm hB)]
  have key := hcoord (X.rep h (e A))
  rw [← Module.End.mul_apply, ← map_mul, hcomm.eq, map_mul, Module.End.mul_apply, hrep, hχ,
    map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at key
  by_contra hne
  have h2 : ((2 ^ A.card : ℕ) : ℂ) = ((2 ^ A'.card : ℕ) : ℂ) := by
    push_cast
    exact mul_left_cancel₀ (Units.ne_zero _) (mul_right_cancel₀ hne key)
  exact hA (Nat.pow_right_injective le_rfl (Nat.cast_injective h2))

namespace Markov

/-- The roots of rank `n + 1` of one copy: those of the first row and those of rank `n`. -/
def rootSuccEquiv (n : ℕ) : Fin n ⊕ Root n 1 ≃ Root (n + 1) 1 :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨0, 0, j.succ, Fin.succ_pos j⟩) Root.succ) <| by
    refine ⟨?_, fun r => ?_⟩
    · rintro (i | a) (j | b) h
      · exact congrArg Sum.inl (Fin.succ_injective _ (congrArg Root.col h))
      · exact absurd (congrArg Root.row h).symm (Fin.succ_ne_zero _)
      · exact absurd (congrArg Root.row h) (Fin.succ_ne_zero _)
      · exact congrArg Sum.inr (Root.succ_injective h)
    · by_cases hr : r.row = 0
      · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt r.row_lt_col)
        exact ⟨.inl j, Root.ext (Subsingleton.elim _ _) hr.symm hj⟩
      · obtain ⟨a, ha⟩ := Root.exists_succ_eq hr
        exact ⟨.inr a, ha⟩

theorem rootSuccEquiv_inl (j : Fin n) :
    rootSuccEquiv n (.inl j) = ⟨0, 0, j.succ, Fin.succ_pos j⟩ :=
  rfl

theorem rootSuccEquiv_inr (a : Root n 1) : rootSuccEquiv n (.inr a) = a.succ :=
  rfl

theorem lowerCount_add_one (n : ℕ) : lowerCount (n + 1) = n + lowerCount n := by
  rw [← card_root_one, ← Fintype.card_congr (rootSuccEquiv n), Fintype.card_sum, Fintype.card_fin,
    card_root_one]

/-- The bottoms differ by the character of the semi-invariant function. -/
theorem unitBottom_eq_ratioShift_mul (s : ScaledTorus (n + 1) 2) :
    unitBottom (n := n + 1) (((1 : GL (Fin (n + 1)) ℂ), s) : StrongGroup _ _ 2) =
      ratioShift n (torusIncl _ (n + 1) 2 s) *
        (unitBottom (n := n) (dropStrong (GL (Fin n) ℂ) n 2
            (((1 : GL (Fin n) ℂ), s) : StrongGroup _ _ 2)) *
          bottomRatio n ((1 : GL (Fin (n + 1)) ℂ), s)) := by
  have hcopy : ∀ k i, copyEntry (GL (Fin (n + 1)) ℂ) k i (torusIncl _ (n + 1) 2 s) = s.1 k i :=
    fun k i => copyEntry_strongIncl k i _
  rw [unitBottom, unitBottom, ← (rootSuccEquiv n).prod_comp, Fintype.prod_sum_type,
    lowerCount_add_one]
  simp only [rootSuccEquiv_inl, rootSuccEquiv_inr, Root.succ,
    dropStrong, MonoidHom.coe_mk, OneHom.coe_mk, ratioShift, bottomRatio,
    MonoidHom.finsetProd_apply, MonoidHom.div_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MonoidHom.pow_apply, hcopy, torusEntry_apply, scaleCharacter_apply, muCharacter_apply,
    div_eq_mul_inv, _root_.mul_inv_rev, inv_inv, Finset.prod_mul_distrib, mul_add, pow_add,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib]
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.coe_prod,
    inv_pow]
  field_simp
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _)]

theorem ratioShift_left (g : GL (Fin (n + 1)) ℂ) :
    ratioShift n ((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) = 1 := by
  simp [ratioShift, MonoidHom.finsetProd_apply, copyEntry]

theorem diagonalRatio_mem :
    diagonalRatio ∈ (unitStrands n).rootInvariants := by
  refine ⟨⟨?_, fun g z => ?_⟩, fun r t z => ?_⟩
  · refine ⟨fun z => ∏ j : Fin n, transition z.config j.succ j.succ *
      (backTransition z.config).val 0 0, ?_, rfl⟩
    rw [show (fun z : FramedPoint (n + 1) 2 => ∏ j : Fin n, transition z.config j.succ j.succ *
        (backTransition z.config).val 0 0) =
      ∏ j : Fin n, fun z => transition z.config j.succ j.succ *
        (backTransition z.config).val 0 0 from funext fun z => by simp [Finset.prod_apply]]
    refine Subalgebra.prod_mem _ fun j _ => mul_mem
      (config_mem_framedRing (transition_mem j.succ j.succ).1)
      (config_mem_framedRing (a := fun w => (backTransition w).val 0 0) ?_)
    simpa [backTransition] using
      matrixMul_mem (gInv_mem_configRing 1) (g_mem_configRing (n := n + 1) (ℓ := 2) 0) 0 0
  · rw [diagonalRatio_smul, ratioShift_left, Units.val_one, one_mul]
  · rw [diagonalRatio_smul, map_rootSubgroup_eq_one, Units.val_one, one_mul]

theorem diagonalRatioInv_mem :
    diagonalRatioInv ∈ (unitStrands n).rootInvariants := by
  have hinv : ∀ (s : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) (z : (unitStrands n).Point),
      ratioShift n s = 1 → diagonalRatioInv (s • z) = diagonalRatioInv z := fun s z hs => by
    have h1 := diagonalRatio_mul_inv (s • z)
    rw [diagonalRatio_smul, hs, Units.val_one, one_mul] at h1
    exact (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1)
      (h1.trans (diagonalRatio_mul_inv z).symm))
  refine ⟨⟨?_, fun g z => hinv _ z (ratioShift_left g)⟩,
    fun r t z => hinv _ z (map_rootSubgroup_eq_one _ r t)⟩
  refine ⟨fun z => ∏ j : Fin n, (backTransition z.config).val j.succ j.succ *
    transition z.config 0 0, ?_, rfl⟩
  rw [show (fun z : FramedPoint (n + 1) 2 => ∏ j : Fin n,
      (backTransition z.config).val j.succ j.succ * transition z.config 0 0) =
    ∏ j : Fin n, fun z => (backTransition z.config).val j.succ j.succ *
      transition z.config 0 0 from funext fun z => by simp [Finset.prod_apply]]
  refine Subalgebra.prod_mem _ fun j _ => mul_mem
    (config_mem_framedRing (a := fun w => (backTransition w).val j.succ j.succ) ?_)
    (config_mem_framedRing (transition_mem 0 0).1)
  simpa [backTransition] using matrixMul_mem (gInv_mem_configRing 1)
    (g_mem_configRing (n := n + 1) (ℓ := 2) 0) j.succ j.succ

theorem potential_swap_eq_zero (z : (unitStrands n).Point) :
    potential (n + 1) (((forgetVector (n + 1) 2).comp (framedSwap (n + 1))).toFun z.1) =
      (0 : (unitStrands n).Point → ℂ) z := by
  have h := potential_framedSwap z.1
  rwa [show potential (n + 1) ((forgetVector (n + 1) 2).toFun z.1) = 0 from
    potential_eq_zero_of_mem_unitLocus z.2, zero_add] at h

/-- A factorisation of rank `n + 1` on the exchanged copies over the locus of the unit. -/
def unitTrace (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) :
    MixedFactorization (unitStrands n) (0 : (unitStrands n).Point → ℂ) :=
  EquivariantFactorization.ofPotentialEqObj potential_swap_eq_zero
    ((frameObj (φ := (forgetVector (n + 1) 2).comp (framedSwap (n + 1))) rfl E).restrict
      (framedLocus (unitLocus (n + 1))))

variable (n) in
/-- The minors of the frame of the second copy over the locus of the unit. -/
def unitCover : (unitStrands n).CoverFamily (ChartIndex (n + 1)) :=
  (frameCover 1).along Subtype.val (fun _ _ => rfl) fun a ha => ⟨a, ha, rfl⟩

theorem along_strandsCover :
    (strandsCover n).along unitToStrands unitToStrands_smul
        (fun _ => comp_unitToStrands_mem) = unitCover n :=
  rfl

/-- The unit of rank `n + 1` against a factorisation is that factorisation over the locus. -/
theorem nonempty_cyclicObj_unit
    {U' : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
    (hU' : IsUnitFactorization U')
    (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) :
    ∃ c : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 →* ℂˣ,
      (∀ s, c (torusIncl _ (n + 1) 2 s) =
        (unitBottom (((1 : GL (Fin (n + 1)) ℂ), s) : StrongGroup _ _ 2))⁻¹) ∧
      ∀ d, Nonempty (((cyclicObj U' E).cechModule (frameCover 1)).Homology Finset.univ d ≃ₗ[ℂ]
        ((unitTrace E).cechModule (unitCover n)).Homology Finset.univ
          (d * twistCharacter (c.comp (torusIncl _ (n + 1) 2)) (lowerCount (n + 1)))) := by
  obtain ⟨e, hrep, hsign, hlow, hzero⟩ := hU'
  have hid : ∀ T z, (frameObj (φ := forgetVector (n + 1) 2) rfl U').diff T z =
      U'.diff T z.config := fun T z =>
    (forgetVector (n + 1) 2).pull_apply_of_rootMap_eq rfl U'.diff T z
  have hrow : ∀ (a : Root (n + 1) 2) (z : (unitStrands n).Point),
      unitRow a z.1.config = 0 := fun a z => z.2 a
  obtain ⟨π, c, hc, hQ⟩ := exists_isKoszulQuotient_tensor
    (A := frameObj (φ := forgetVector (n + 1) 2) rfl U')
    (B := frameObj (φ := (forgetVector (n + 1) 2).comp (framedSwap (n + 1))) rfl E)
    potential_framedSwap (Q := unitTrace E) (j := Subtype.val) (fun _ _ => rfl)
    (fun a ha => ⟨a, ha, rfl⟩) (fun a ⟨b, hb, hba⟩ => ⟨b, hb, fun z => congrFun hba z⟩)
    (row := fun a => framedInvariant ⟨unitRow a, unitRow_mem a⟩) (p := lowerCount (n + 1)) e
    hrow (fun h A A' hA => repr_rep_unit_eq_zero hrep h hA)
    (fun g => (congrArg (fun x => U'.rep x (e ∅)) (strongIncl_left g).symm).trans
      ((hrep _ ∅).trans (by simp [unitBottom]; rfl)))
    hsign (fun z A A' hA => by
      rw [hid]
      exact hlow z.config A A' hA)
    (fun T hT z A A' hA => by
      rw [hid]
      exact hzero T hT z.config A A' hA)
    (LinearEquiv.refl ℂ _) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
  refine ⟨c, fun s => ?_, fun d => ?_⟩
  · have h := (hc (torusIncl _ (n + 1) 2 s)).symm.trans
      (hrep (((1 : GL (Fin (n + 1)) ℂ), s) : StrongGroup _ _ 2) ∅)
    rw [Finset.prod_empty, mul_one] at h
    exact inv_eq_iff_eq_inv.1 (Units.ext (smul_left_injective ℂ (e.ne_zero ∅) h))
  · refine hQ.nonempty_homology (framedSection 0) (Z := framedLocus (unitLocus (n + 1))) ?_
      (fun z hz => (⟨⟨z, hz⟩, rfl⟩ : ∃ w : (unitStrands n).Point, w.1 = z)) (frameCover 1) d
    exact isRelativePresentation_framed (0 : Fin 2)
      (isRelativePresentation_unitRows (n := n + 1) (r := id) Function.injective_id (Z₁ := ⊤)
        fun z => ⟨fun _ a ha => absurd ⟨a, rfl⟩ ha, fun _ => trivial⟩)

theorem groupMap_framedBlock_left (g : GL (Fin (n + 1)) ℂ) :
    dropHom (GL (Fin n) ℂ) n 2 ((framedBlock n).groupHom
      ((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2)) = 1 := by
  refine Prod.ext ?_ (Prod.ext (funext fun _ => map_one borelDropFirst) rfl)
  show (borelDropFirst (1 : borelSubgroup (n + 1)) : GL (Fin n) ℂ) = 1
  rw [map_one]
  rfl

/-- The differential of the block and the line. -/
theorem blockLine_diff_tmul (X : MixedFactorization (configurationSpace n 2) (potential n))
    (T : Finset (Root (n + 1) 2)) (z : (framedStrands n).Point) (w : X.carrier)
    (v : (ratioObj n).carrier) :
    (EquivariantFactorization.tensorObj (blockPullback X) (ratioObj n)).diff T z (w ⊗ₜ v) =
      (∑ B, Forms.reindexCoeff Root.succ B T • X.diff B ((framedBlock n).toFun z) w) ⊗ₜ v := by
  have h : (blockPullback X).diff T z = inflateForms X.diff T ((framedBlock n).toFun z) :=
    (framedBlock n).pull_apply_of_rootMap_eq (W := X.carrier →ₗ[ℂ] X.carrier) rfl
      (inflateForms X.diff) T z
  have h' : inflateForms X.diff T ((framedBlock n).toFun z) w =
      ∑ B, Forms.reindexCoeff Root.succ B T • X.diff B ((framedBlock n).toFun z) w := by
    simp only [inflateForms, Forms.reindex_apply, id_eq, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← h', ← h]
  show (blockPullback X).diff T z w ⊗ₜ[ℂ] v +
    ((blockPullback X).sign ^ ((1 : ℤ) + T.card).natAbs) w ⊗ₜ[ℂ] (0 : (ratioObj n).carrier) = _
  rw [TensorProduct.tmul_zero, add_zero]
  rfl

/-- A basis tensored with a line. -/
def lineBasis {κ W L : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup L] [Module ℂ L]
    (e : Module.Basis κ ℂ W) (b : Module.Basis Unit ℂ L) : Module.Basis κ ℂ (W ⊗[ℂ] L) :=
  (e.tensorProduct b).reindex (Equiv.prodUnique κ Unit)

theorem lineBasis_apply {κ W L : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup L]
    [Module ℂ L] (e : Module.Basis κ ℂ W) (b : Module.Basis Unit ℂ L) (A : κ) :
    lineBasis e b A = e A ⊗ₜ b () := by
  simp [lineBasis]

theorem lineBasis_repr_tmul {κ W L : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup L]
    [Module ℂ L] (e : Module.Basis κ ℂ W) (b : Module.Basis Unit ℂ L) (w : W) (v : L) (A : κ) :
    (lineBasis e b).repr (w ⊗ₜ v) A = e.repr w A * b.repr v () := by
  rw [lineBasis, Module.Basis.repr_reindex_apply]
  simp [Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

/-- The rank `n` torus of a torus of rank `n + 1`. -/
theorem dropHom_framedBlock_torusIncl (s : ScaledTorus (n + 1) 2) :
    dropHom (GL (Fin n) ℂ) n 2 ((framedBlock n).groupHom
      (torusIncl (GL (Fin (n + 1)) ℂ) (n + 1) 2 s)) = strongIncl _ n 2
        (dropStrong (GL (Fin n) ℂ) n 2 (((borelDropFirst (borelDiag (s.1 1)) : GL (Fin n) ℂ), s) :
          StrongGroup _ _ 2)) :=
  dropHom_strongIncl (G := GL (Fin n) ℂ) (n := n) (ℓ := 2)
    ((borelDropFirst (borelDiag (s.1 1)) : GL (Fin n) ℂ), s)

/-- The unit of rank `n` at the block, tensored with the line, as a stabilisation. -/
theorem exists_blockLine_basis
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) :
    let A₀ := EquivariantFactorization.tensorObj (blockPullback U) (ratioObj n)
    ∃ e' : Module.Basis (Finset (Root n 2)) ℂ A₀.carrier,
      (∀ h C C', C.card ≠ C'.card → e'.repr (A₀.rep h (e' C)) C' = 0) ∧
      (∀ g : GL (Fin (n + 1)) ℂ,
        A₀.rep ((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) (e' ∅) = e' ∅) ∧
      (∀ C, A₀.sign (e' C) = (-1 : ℂ) ^ (lowerCount n + C.card) • e' C) ∧
      (∀ z C C', C'.card < C.card → e'.repr (A₀.diff ∅ z (e' C)) C' =
        koszulCoeff (fun a => (blockRow a : (framedStrands n).Point → ℂ)) z C C') ∧
      (∀ T, T ≠ ∅ → ∀ z C C', C'.card < C.card ∨ C' = ∅ →
        e'.repr (A₀.diff T z (e' C)) C' = 0) ∧
      ∀ s, e'.repr (A₀.rep (torusIncl _ (n + 1) 2 s) (e' ∅)) ∅ =
        ((unitBottom (n := n) (dropStrong (GL (Fin n) ℂ) n 2
            (((1 : GL (Fin n) ℂ), s) : StrongGroup _ _ 2)) *
          bottomRatio n ((1 : GL (Fin (n + 1)) ℂ), s) : ℂˣ) : ℂ) := by
  intro A₀
  obtain ⟨e, hrep, hsign, hlow, hzero⟩ := hU
  let b : Module.Basis Unit ℂ (ratioObj n).carrier := Pi.basisFun ℂ Unit
  let e' : Module.Basis (Finset (Root n 2)) ℂ A₀.carrier := lineBasis e b
  have hb : b.repr (b ()) () = 1 := by simp
  have hrepA : ∀ h C, A₀.rep h (e' C) =
      U.rep (dropHom (GL (Fin n) ℂ) n 2 ((framedBlock n).groupHom h)) (e C) ⊗ₜ
        (((bottomRatio n (strongProj _ (n + 1) 2 h) : ℂˣ) : ℂ) • b ()) := fun h C =>
    (congrArg (A₀.rep h) (lineBasis_apply e b C)).trans
      (congrArg (fun v : (ratioObj n).carrier =>
        U.rep (dropHom (GL (Fin n) ℂ) n 2 ((framedBlock n).groupHom h)) (e C) ⊗ₜ[ℂ] v)
          (funext fun _ => rfl : (ratioObj n).rep h (b ()) =
            ((bottomRatio n (strongProj _ (n + 1) 2 h) : ℂˣ) : ℂ) • b ()))
  have hgradedA : ∀ h C C', C.card ≠ C'.card → e'.repr (A₀.rep h (e' C)) C' = 0 :=
    fun h C C' hC => (congrArg (fun x => e'.repr x C') (hrepA h C)).trans
      ((lineBasis_repr_tmul e b _ _ C').trans
        (by rw [repr_rep_unit_eq_zero hrep _ hC, zero_mul]))
  have hsignA : ∀ C, A₀.sign (e' C) = (-1 : ℂ) ^ (lowerCount n + C.card) • e' C := fun C => by
    refine (congrArg A₀.sign (lineBasis_apply e b C)).trans ?_
    refine Eq.trans ?_ (congrArg (((-1 : ℂ) ^ (lowerCount n + C.card)) • ·)
      (lineBasis_apply e b C)).symm
    exact (congrArg (fun w : U.carrier => w ⊗ₜ[ℂ] b ()) (hsign C)).trans
      (TensorProduct.smul_tmul' _ _ _).symm
  have hdiff : ∀ T (z : (framedStrands n).Point) C C', e'.repr (A₀.diff T z (e' C)) C' =
      ∑ B, Forms.reindexCoeff Root.succ B T *
        e.repr (U.diff B ((framedBlock n).toFun z) (e C)) C' := fun T z C C' => by
    refine (congrArg (fun x => e'.repr x C') ((congrArg (A₀.diff T z)
      (lineBasis_apply e b C)).trans (blockLine_diff_tmul U T z (e C) (b ())))).trans ?_
    refine (lineBasis_repr_tmul e b _ _ C').trans ?_
    rw [hb, mul_one]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
  have hlowA : ∀ z C C', C'.card < C.card → e'.repr (A₀.diff ∅ z (e' C)) C' =
      koszulCoeff (fun a => (blockRow a : (framedStrands n).Point → ℂ)) z C C' :=
          fun z C C' hC => by
    rw [hdiff, Finset.sum_eq_single ∅ (fun B _ hB => ?_) (by simp)]
    · rw [show Forms.reindexCoeff (Root.succ : Root n 2 → Root (n + 1) 2) ∅ ∅ = 1 by
        simp [Forms.reindexCoeff, Forms.single_apply_self], one_mul, hlow _ C C' hC]
      simp only [koszulCoeff, blockRow_apply]
    · rw [Forms.reindexCoeff_eq_zero _ (Or.inr fun h => hB (by simpa using h.symm)), zero_mul]
  have hzeroA : ∀ T, T ≠ ∅ → ∀ z C C', C'.card < C.card ∨ C' = ∅ →
      e'.repr (A₀.diff T z (e' C)) C' = 0 := fun T hT z C C' hC => by
    rw [hdiff]
    refine Finset.sum_eq_zero fun B _ => ?_
    by_cases h : Forms.reindexCoeff (Root.succ : Root n 2 → Root (n + 1) 2) B T = 0
    · rw [h, zero_mul]
    · rw [hzero B (fun hB => hT (by
        rw [(Forms.eq_image_of_reindexCoeff_ne_zero _ h).1, hB, Finset.image_empty])) _ C C' hC,
        mul_zero]
  have hleftA : ∀ g : GL (Fin (n + 1)) ℂ,
      A₀.rep ((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) (e' ∅) = e' ∅ := fun g => by
    refine (hrepA _ ∅).trans (Eq.trans ?_ (lineBasis_apply e b ∅).symm)
    rw [groupMap_framedBlock_left, map_one, Module.End.one_apply,
      show bottomRatio n (strongProj _ (n + 1) 2
        ((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2)) = 1 by
          rw [← strongIncl_left, strongProj_strongIncl]
          exact bottomRatio_mem.1 g, Units.val_one, one_smul]
    rfl
  have hbottom : ∀ s, e'.repr (A₀.rep (torusIncl _ (n + 1) 2 s) (e' ∅)) ∅ =
      ((unitBottom (n := n) (dropStrong (GL (Fin n) ℂ) n 2
          (((1 : GL (Fin n) ℂ), s) : StrongGroup _ _ 2)) *
        bottomRatio n ((1 : GL (Fin (n + 1)) ℂ), s) : ℂˣ) : ℂ) := fun s => by
    refine (congrArg (fun x => e'.repr x ∅) (hrepA _ ∅)).trans
      ((lineBasis_repr_tmul e b _ _ ∅).trans ?_)
    rw [dropHom_framedBlock_torusIncl, hrep, Finset.prod_empty, mul_one,
      show strongProj _ (n + 1) 2 (torusIncl (GL (Fin (n + 1)) ℂ) (n + 1) 2 s) =
        ((1 : GL (Fin (n + 1)) ℂ), s) from strongProj_strongIncl _, Units.val_mul]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
    rfl
  exact ⟨e', hgradedA, hleftA, hsignA, hlowA, hzeroA, hbottom⟩

/-- A factorisation pulled back to the locus of the last strands has its differential. -/
theorem pullbackObj_strandsInclusion_diff {F : (framedSpace (n + 1) 2).Point → ℂ}
    (X : MixedFactorization (framedSpace (n + 1) 2) F) (hlift)
    (T : Finset (Root (n + 1) 2)) (w : (framedStrands n).Point) (v : X.carrier) :
    ((strandsInclusion n).pullbackObj X hlift).diff T w v = X.diff T w.1 v :=
  LinearMap.congr_fun
    ((strandsInclusion n).pull_apply_of_rootMap_eq (W := X.carrier →ₗ[ℂ] X.carrier) rfl X.diff T w)
    v

/-- Over the locus of the unit the exchanged factorisation is the one on the strands. -/
theorem exists_equiv_unitTrace
    (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) (hlift) :
    let B := (strandsInclusion n).pullbackObj
      (frameObj (φ := (forgetVector (n + 1) 2).comp (framedSwap (n + 1))) rfl E) hlift
    ∃ L : B.carrier ≃ₗ[ℂ] (unitTrace E).carrier,
      (∀ h v, (unitTrace E).rep h (L v) = L (B.rep h v)) ∧
      (∀ v, (unitTrace E).sign (L v) = L (B.sign v)) ∧
      ∀ T z v, (unitTrace E).diff T z (L v) = L (B.diff T (unitToStrands z) v) :=
  ⟨LinearEquiv.refl ℂ E.carrier, fun _ _ => rfl, fun _ => rfl, fun T z v =>
    (pullbackObj_strandsInclusion_diff
      (frameObj (φ := (forgetVector (n + 1) 2).comp (framedSwap (n + 1))) rfl E) hlift T
        (unitToStrands z) v).symm⟩

theorem nonempty_blockTrace_unit
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U)
    (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) :
    ∃ c : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 →* ℂˣ,
      (∀ s, c (torusIncl _ (n + 1) 2 s) =
        (unitBottom (n := n) (dropStrong (GL (Fin n) ℂ) n 2
            (((1 : GL (Fin n) ℂ), s) : StrongGroup _ _ 2)) *
          bottomRatio n ((1 : GL (Fin (n + 1)) ℂ), s))⁻¹) ∧
      ∀ d, Nonempty (((blockTrace U E).cechModule (strandsCover n)).Homology Finset.univ d ≃ₗ[ℂ]
        ((unitTrace E).cechModule (unitCover n)).Homology Finset.univ
          (d * twistCharacter (c.comp (torusIncl _ (n + 1) 2)) (lowerCount n))) := by
  obtain ⟨e', hgradedA, hleftA, hsignA, hlowA, hzeroA, hbottom⟩ := exists_blockLine_basis hU
  have hrowj : ∀ (a : Root n 2) (z : (unitStrands n).Point),
      (blockRow a : (framedStrands n).Point → ℂ) (unitToStrands z) = 0 := fun a z => z.2 a.succ
  obtain ⟨L, hLrep, hLsign, hLdiff⟩ := exists_equiv_unitTrace E fun w =>
    ⟨fun _ => w, const_mem_regularMaps w, fun r t => funext fun z => by
      rw [mapRep_apply]
      exact LinearMap.congr_fun ((congrArg E.rep (by rfl)).trans (map_one E.rep)) w, fun _ => rfl⟩
  obtain ⟨π, c, hc, hQ⟩ := exists_isKoszulQuotient_tensor potential_framedBlock_swap
    (Q := unitTrace E) (j := unitToStrands) unitToStrands_smul
    (fun _ => comp_unitToStrands_mem) (fun _ => exists_comp_unitToStrands)
    (row := blockRow) (p := lowerCount n) e' hrowj hgradedA hleftA hsignA hlowA hzeroA
    L hLrep hLsign hLdiff
  have hQ' : IsKoszulQuotient (P := blockTrace U E) unitToStrands _ blockRow π c (lowerCount n) :=
    hQ
  refine ⟨c, fun s => ?_, fun d => ?_⟩
  · have h := congrArg (fun x => e'.repr x ∅) (hc (torusIncl _ (n + 1) 2 s))
    simp only [hbottom, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
    rw [Units.ext h, inv_inv]
  · rw [← along_strandsCover]
    exact hQ'.nonempty_homology ((framedSection 0).restrict (strandsLocus n))
      (isRelativePresentation_blockRows n)
      (fun z hz => (⟨⟨z.1, hz⟩, rfl⟩ : ∃ w, unitToStrands w = z)) (strandsCover n) d

/-- **The Markov step for the empty word.** -/
theorem isBlockInduced_unit
    {U' : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU' : IsUnitFactorization U') (hU : IsUnitFactorization U) : IsBlockInduced U' U := by
  intro E q t ε
  obtain ⟨c, hc, h⟩ := nonempty_cyclicObj_unit hU' E
  obtain ⟨c', hc', h'⟩ := nonempty_blockTrace_unit hU E
  obtain ⟨e₁⟩ := h (cochainDegree (n + 1) 2 q t ε)
  obtain ⟨e₂⟩ := h' (cochainDegree (n + 1) 2 q t (ε + n))
  let χ : ScaledTorus (n + 1) 2 →* ℂˣ := ((ratioShift n).comp (torusIncl _ (n + 1) 2))⁻¹
  have hf : ∀ s (z : (unitStrands n).Point),
      diagonalRatio ((torusIncl _ (n + 1) 2 s)⁻¹ • z) = (χ s : ℂ) * diagonalRatio z := fun s z => by
    rw [diagonalRatio_smul, map_inv]
    rfl
  obtain ⟨e₃⟩ := (unitTrace E).nonempty_cechHomology_unitTwist (unitCover n)
    (f := ⟨diagonalRatio, diagonalRatio_mem⟩) (g := ⟨diagonalRatioInv, diagonalRatioInv_mem⟩)
    diagonalRatio_mul_inv χ hf (cochainDegree (n + 1) 2 q t (ε + n) *
      twistCharacter (c'.comp (torusIncl _ (n + 1) 2)) (lowerCount n))
  have hweight : cochainDegree (n + 1) 2 q t ε *
      twistCharacter (c.comp (torusIncl _ (n + 1) 2)) (lowerCount (n + 1)) =
      cochainDegree (n + 1) 2 q t (ε + n) *
        twistCharacter (c'.comp (torusIncl _ (n + 1) 2)) (lowerCount n) * twistCharacter χ 0 := by
    refine MonoidHom.ext fun ⟨s, u⟩ => Units.ext ?_
    simp only [MonoidHom.mul_apply, Units.val_mul, twistCharacter_apply, cochainDegree_apply,
      MonoidHom.comp_apply, hc, hc', χ, MonoidHom.inv_apply, unitBottom_eq_ratioShift_mul,
      lowerCount_add_one, pow_zero, mul_one, _root_.mul_inv_rev]
    have hu : (((u : ℤ) : ℂ)) ^ (ε.val + 1) * ((u : ℤ) : ℂ) ^ n =
        ((u : ℤ) : ℂ) ^ ((ε + n).val + 1) := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, ← pow_add]
        refine neg_one_pow_congr ?_
        simp only [Nat.even_iff, ZMod.val_add, ZMod.val_natCast]
        omega
    rw [pow_add, ← hu]
    ring
  refine ⟨LinearEquiv.trans e₁ (?_ : _ ≃ₗ[ℂ] _)⟩
  rw [hweight]
  exact e₃.symm.trans e₂.symm

end Markov

end OblomkovRozansky
