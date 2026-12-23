import Canon.Lemmas.Algebra.LeadingKoszul.Complex
import Canon.Lemmas.QuantumGroup.DCK.BracketWeight
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationLeading
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The specialised form has a leading basis over its torus

At a good value `ζ` of the parameter the monomials `ω(E^a) E^b`, followed by a torus element, are
a basis of `U_ζ` with leading products, so the trivial module of `U_ζ` has finite `Ext`.

## Main definitions

* `Uq.specLeadingPBW`: the leading basis over the torus.

## Main results

* `Uq.hasFiniteExt_counitSpec`: the trivial module of `U_ζ` has finite `Ext`.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat

namespace QuantumGroup

namespace Uq

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

section Generic

variable {k : Type} [Field k] {q : kˣ} (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- A torus element moved into a monomial from the left. -/
theorem K_mul_dckMonomial (u : List I) (a b : Fin u.length → ℕ) (μ ν : I →₀ ℤ) :
    K k q (RootDatum.rootLattice C) μ * dckMonomial hC hq u (a, ν, b) =
      ((q ^ (-C.latticeForm (C.wordWeight u a) μ) : kˣ) : k) •
        dckMonomial hC hq u (a, μ + ν, b) := by
  have h := congrArg (chevalleyHom k q (RootDatum.rootLattice C))
    (K_mul_of_mem_gradedPart (monoInc_mem_gradedPart hC hq u a) (-μ))
  rw [map_mul, map_smul, map_mul, chevalleyHom_K, neg_neg, map_neg] at h
  dsimp only [dckMonomial]
  rw [← mul_assoc, ← mul_assoc, h, smul_mul_assoc, smul_mul_assoc, mul_assoc (chevalleyHom k q _ _),
    K_mul_K]

/-- A torus element moved into a monomial from the right. -/
theorem dckMonomial_mul_K (u : List I) (a b : Fin u.length → ℕ) (μ ν : I →₀ ℤ) :
    dckMonomial hC hq u (a, ν, b) * K k q (RootDatum.rootLattice C) μ =
      ((q ^ (-C.latticeForm (C.wordWeight u b) μ) : kˣ) : k) •
        dckMonomial hC hq u (a, ν + μ, b) := by
  have h := K_mul_of_mem_gradedPart (monoInc_mem_gradedPart hC hq u b) μ
  have h' := congrArg (fun z => ((q ^ (-C.latticeForm (C.wordWeight u b) μ) : kˣ) : k) • z) h
  rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul] at h'
  dsimp only [dckMonomial]
  rw [mul_assoc, ← h', mul_smul_comm, ← mul_assoc, mul_assoc (chevalleyHom k q _ _), K_mul_K]

end Generic

variable {k : Type} [Field k] {ζ : kˣ} (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
include hζ

/-- A torus element moved into a monomial of `U_ζ` from the left. -/
theorem K_mul_specMonomial {w : List I} (hw : C.IsLongestWord w) (a b : Fin w.length → ℕ)
    (μ ν : I →₀ ℤ) :
    deConciniKacSpecialization.K k C ζ μ *
        specMonomial hC hζ hw (a, ν, b) =
      ((ζ ^ (-C.latticeForm (C.wordWeight w a) μ) : kˣ) : k) •
        specMonomial hC hζ hw (a, μ + ν, b) := by
  obtain ⟨t, ht, ht'⟩ := exists_regularAt_zpow ζ (-C.latticeForm (C.wordWeight w a) μ)
  rw [← dckLocalMk_localK, specMonomial, specMonomial, ← map_mul, ← ht', ← dckLocalMk_localSMul]
  refine congrArg _ (Subtype.ext ?_)
  rw [MulMemClass.coe_mul, coe_localSMul, ht, coe_localK]
  exact K_mul_dckMonomial hC genericParameter_not_root w a b μ ν

/-- A torus element moved into a monomial of `U_ζ` from the right. -/
theorem specMonomial_mul_K {w : List I} (hw : C.IsLongestWord w) (a b : Fin w.length → ℕ)
    (μ ν : I →₀ ℤ) :
    specMonomial hC hζ hw (a, ν, b) *
        deConciniKacSpecialization.K k C ζ μ =
      ((ζ ^ (-C.latticeForm (C.wordWeight w b) μ) : kˣ) : k) •
        specMonomial hC hζ hw (a, ν + μ, b) := by
  obtain ⟨t, ht, ht'⟩ := exists_regularAt_zpow ζ (-C.latticeForm (C.wordWeight w b) μ)
  rw [← dckLocalMk_localK, specMonomial, specMonomial, ← map_mul, ← ht', ← dckLocalMk_localSMul]
  refine congrArg _ (Subtype.ext ?_)
  rw [MulMemClass.coe_mul, coe_localSMul, ht, coe_localK]
  exact dckMonomial_mul_K hC genericParameter_not_root w a b μ ν

omit hζ in
/-- An exponent on the negative and positive root vectors, as a monomial index without torus. -/
def koszulIndex (w : List I) : (Fin (w.length + w.length) → ℕ) →+
    (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) where
  toFun α := (fun r => α (Fin.castAdd w.length r), 0, fun r => α (Fin.natAdd w.length r))
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (Prod.ext (add_zero (0 : I →₀ ℤ)).symm rfl)

omit hζ [Fintype I] [DecidableEq I] in
/-- The index determines the exponent. -/
theorem koszulIndex_injective (w : List I) : Function.Injective (koszulIndex w) := fun _ _ h =>
  funext fun r => Fin.addCases (fun i => congrFun (congrArg Prod.fst h) i)
    (fun i => congrFun (congrArg (fun p => p.2.2) h) i) r

omit hζ in
/-- The measure of an exponent by which smaller indices descend. -/
def koszulMeasure (C : CartanDatum I) (w : List I) (α : Fin (w.length + w.length) → ℕ) :
    ℕ ×ₗ Lex (Fin w.length → ℕ) ×ₗ Lex (Fin w.length → ℕ) :=
  toLex ((dckHeight C w (koszulIndex w α)).toNat,
    toLex (toLex (koszulIndex w α).1, toLex (koszulIndex w α).2.2))

omit hζ [DecidableEq I] in
/-- The order of an index is decided by the measure. -/
theorem measure_lt_of_dckOrd_lt {w : List I} (hw : C.IsReducedWord w)
    {α β : Fin (w.length + w.length) → ℕ}
    (h : dckOrd C w (koszulIndex w α) < dckOrd C w (koszulIndex w β)) :
    koszulMeasure C w α < koszulMeasure C w β := by
  have hnn : ∀ γ : Fin (w.length + w.length) → ℕ, 0 ≤ dckHeight C w (koszulIndex w γ) := by
    intro γ
    show 0 ≤ height (C.wordWeight w _) + height (C.wordWeight w _)
    refine add_nonneg (height_nonneg ?_) (height_nonneg ?_) <;>
      rw [CartanDatum.wordWeight_apply] <;>
      exact Finset.sum_nonneg fun r _ => nsmul_nonneg
          (CartanDatum.IsReducedWord.wordRoot_nonneg C hw r) _
  by_contra hlt
  rcases lt_or_eq_of_le (not_lt.1 hlt) with hlt' | heq
  · refine lt_asymm h (dckOrd_lt_of_isDckLower ?_)
    simp only [koszulMeasure, Prod.Lex.toLex_lt_toLex, EmbeddingLike.apply_eq_iff_eq] at hlt'
    rcases hlt' with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
    · exact Or.inl (by have := hnn α; have := hnn β; omega)
    · exact Or.inr ⟨by have := hnn α; have := hnn β; omega, Or.inl h2⟩
    · exact Or.inr ⟨by have := hnn α; have := hnn β; omega, Or.inr ⟨h2, h3⟩⟩
  · simp only [koszulMeasure, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at heq
    have : koszulIndex w α = koszulIndex w β :=
      Prod.ext heq.2.1.symm (Prod.ext rfl heq.2.2.symm)
    exact h.ne (by rw [this])

/-- The basis of `U_ζ` by the monomials without torus followed by a torus element. -/
theorem exists_basis_monomial_mul_K {w : List I} (hw : C.IsLongestWord w) :
    ∃ b : Module.Basis ((Fin (w.length + w.length) → ℕ) × (I → ℤ)) k
        (deConciniKacSpecialization k C ζ),
      ∀ p, b p = specMonomial hC hζ hw (koszulIndex w p.1) *
        deConciniKacSpecialization.K k C ζ
          (Finsupp.equivFunOnFinite.symm p.2) := by
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hζ hw
  let e : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) ≃
      (Fin (w.length + w.length) → ℕ) × (I → ℤ) :=
    { toFun := fun q => (Fin.append q.1 q.2.2, ⇑q.2.1)
      invFun := fun p => (fun r => p.1 (Fin.castAdd w.length r),
        Finsupp.equivFunOnFinite.symm p.2, fun r => p.1 (Fin.natAdd w.length r))
      left_inv := fun q => Prod.ext (funext fun r => Fin.append_left _ _ r)
        (Prod.ext (Finsupp.equivFunOnFinite.symm_apply_apply q.2.1)
          (funext fun r => Fin.append_right _ _ r))
      right_inv := fun p => Prod.ext
        (funext fun r => Fin.addCases (fun i => Fin.append_left _ _ i)
          (fun i => Fin.append_right _ _ i) r)
        (Finsupp.equivFunOnFinite.apply_symm_apply p.2) }
  refine ⟨(b.unitsSMul fun q => ζ ^ (-C.latticeForm (C.wordWeight w q.2.2) q.2.1)).reindex e,
    fun p => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.unitsSMul_apply, hb, Units.smul_def]
  show _ • specMonomial hC hζ hw _ = specMonomial hC hζ hw (koszulIndex w p.1) * _
  rw [show koszulIndex w p.1 = (fun r => p.1 (Fin.castAdd w.length r), (0 : I →₀ ℤ),
    fun r => p.1 (Fin.natAdd w.length r)) from rfl, specMonomial_mul_K hC hζ hw, zero_add]
  rfl

/-- **`U_ζ` has a leading basis over its torus.** -/
def specLeadingPBW {w : List I} (hw : C.IsLongestWord w) :
    LeadingPBW k (deConciniKacSpecialization k C ζ)
      (Fin (w.length + w.length)) I
      (ℤ ×ₗ Lex (Fin w.length → ℤ) ×ₗ Lex (Fin w.length → ℤ) ×ₗ
        Lex (Fin (Fintype.card I) → ℤ)) where
  ord := (dckOrd C w).comp (koszulIndex w)
  ord_injective := (dckOrd_injective w).comp (koszulIndex_injective w)
  ord_zero_le α := not_lt.1 fun h => by
    have h' := measure_lt_of_dckOrd_lt hw.1 h
    simp only [koszulMeasure, map_zero, Prod.Lex.toLex_lt_toLex, Int.toNat_zero] at h'
    rcases h' with h1 | ⟨-, h1 | ⟨-, h1⟩⟩
    · exact absurd h1 (Nat.not_lt_zero _)
    all_goals
      obtain ⟨r, -, hr⟩ := h1
      exact absurd hr (Nat.not_lt_zero _)
  wellFounded := Subrelation.wf (fun h => measure_lt_of_dckOrd_lt hw.1 h)
    (InvImage.wf (koszulMeasure C w) wellFounded_lt)
  x α := specMonomial hC hζ hw (koszulIndex w α)
  K :=
    { toFun := fun μ => deConciniKacSpecialization.K k C ζ
        (Finsupp.equivFunOnFinite.symm μ.toAdd)
      map_one' := by
        rw [toAdd_one, ← specHom_K hζ, show Finsupp.equivFunOnFinite.symm (0 : I → ℤ) = 0 from
          Finsupp.ext fun _ => rfl, K_zero, map_one]
      map_mul' := fun μ ν => by
        rw [← specHom_K hζ, ← specHom_K hζ, ← specHom_K hζ, ← map_mul, K_mul_K]
        congr 2
        ext i
        simp }
  twist μ α :=
    ((ζ ^ (-C.latticeForm (C.wordWeight w (koszulIndex w α).1) (Finsupp.equivFunOnFinite.symm μ) +
      C.latticeForm (C.wordWeight w (koszulIndex w α).2.2) (Finsupp.equivFunOnFinite.symm μ)) :
        kˣ) : k)
  x_zero := by
    rw [map_zero, show (0 : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) = (0, 0, 0)
      from rfl, specMonomial_eq_mul hC hζ hw, ← specHom_K hζ, K_zero, map_one]
    simp
  K_mul_x μ α := by
    show deConciniKacSpecialization.K k _ ζ (Finsupp.equivFunOnFinite.symm μ) *
      specMonomial hC hζ hw (_, (0 : I →₀ ℤ), _) = _ • (specMonomial hC hζ hw (_, (0 : I →₀ ℤ), _) *
        deConciniKacSpecialization.K k _ ζ (Finsupp.equivFunOnFinite.symm μ))
    rw [K_mul_specMonomial hC hζ hw, specMonomial_mul_K hC hζ hw, smul_smul, ← Units.val_mul,
      ← zpow_add, add_zero, zero_add]
    congr 3
    simp [koszulIndex]
  basis := (exists_basis_monomial_mul_K hC hζ hw).choose
  basis_apply p := (exists_basis_monomial_mul_K hC hζ hw).choose_spec p
  x_mul α β := by
    refine ⟨((ζ ^ dckTwist C w (koszulIndex w α) (koszulIndex w β) : kˣ) : k), Units.ne_zero _, ?_⟩
    rw [map_add]
    refine Submodule.span_le.2 ?_ (specMonomial_mul_sub_mem hC hζ hw _ _)
    rintro _ ⟨⟨a, ν, b⟩, hc, rfl⟩
    let γ : Fin (w.length + w.length) → ℕ := Fin.append a b
    have hγ : koszulIndex w γ = (a, 0, b) := Prod.ext (funext fun r => Fin.append_left _ _ r)
      (Prod.ext rfl (funext fun r => Fin.append_right _ _ r))
    have hb := (exists_basis_monomial_mul_K hC hζ hw).choose_spec (γ, ⇑ν)
    rw [show Finsupp.equivFunOnFinite.symm (⇑ν) = ν from
      Finsupp.equivFunOnFinite.symm_apply_apply ν, hγ, specMonomial_mul_K hC hζ hw, zero_add,
      ← Units.smul_def, eq_comm, ← eq_inv_smul_iff] at hb
    rw [SetLike.mem_coe, hb, Units.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(γ, ⇑ν), ?_, rfl⟩)
    show dckOrd C w (koszulIndex w γ) <
      dckOrd C w (koszulIndex w α) + dckOrd C w (koszulIndex w β)
    rw [hγ, ← map_add (dckOrd C w)]
    exact dckOrd_lt_of_isDckLower hc

include hC in
/-- **The trivial module of `U_ζ` has finite `Ext`.** -/
theorem hasFiniteExt_counitSpec {w : List I} (hw : C.IsLongestWord w) :
    ModuleCat.HasFiniteExt k (counitSpec k C ζ).augmentationModule :=
  (specLeadingPBW hC hζ hw).hasFiniteExt_augmentationModule (counitSpec k C ζ) fun _ =>
    counitSpec_K _

end Uq

end QuantumGroup
