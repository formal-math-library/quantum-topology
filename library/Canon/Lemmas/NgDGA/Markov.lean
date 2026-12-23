import Canon.Lemmas.Braid.BlockStabilisation
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.NgDGA.BraidTwist
import Canon.Lemmas.NgDGA.Relabel
import Canon.Lemmas.NgDGA.StableEquiv
import Canon.Lemmas.NgDGA.Stabilisation
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Invariance under Markov moves

The algebra of a braid is that of its twist followed by the scaling of the first strand by a
unit depending on the number of strands and the exponent sum. Conjugate braids with one cycle
have tame isomorphic algebras, and a stabilisation changes the algebra by a stabilisation when the
unit changes by the factor of the stabilisation; so Markov equivalent braids with one cycle have
stably equivalent algebras.
-/

open Braid Braid.BraidGroup

namespace NgDGA

/-- The twist of a crossing depends only on the two strands. -/
theorem swapTwist_congr {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    [Fintype ι] {p q p' q' : ι} (hp : p = p') (hq : q = q') (h : p ≠ q) (h' : p' ≠ q') :
    swapTwist R h = swapTwist R h' := by
  subst hp hq; rfl

/-- The shift of the braids on `n` strands by one new first strand. -/
def shiftSucc (n : ℕ) : BraidGroup n →* BraidGroup (n + 1) :=
  BraidGroup.lift (fun i => σ ⟨i.val + 1, by omega⟩)
    (fun i j h => σ_comm (by simp only; omega)) (fun i j h => σ_braid (by simp only; omega))

/-- The shift of a generator. -/
theorem shiftSucc_σ {n : ℕ} (i : Fin (n - 1)) :
    shiftSucc n (σ i) = σ (n := n + 1) ⟨i.val + 1, by omega⟩ :=
  lift_σ _ _ _ i

/-- The Garside elements conjugate the shift into the inclusion. -/
theorem inclSucc_conj_garside {n : ℕ} (γ : BraidGroup n) :
    inclSucc n γ = (garside (n + 1))⁻¹ * shiftSucc n (garside n * γ * (garside n)⁻¹) *
      garside (n + 1) := by
  have h : (MulAut.conj (garside (n + 1))⁻¹).toMonoidHom.comp (shiftSucc n) =
      (inclSucc n).comp (MulAut.conj (garside n)⁻¹).toMonoidHom := by
    ext i
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      shiftSucc_σ, inv_garside_mul_σ_mul_garside, inclSucc_σ]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  have := DFunLike.congr_fun h (garside n * γ * (garside n)⁻¹)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at this
  rw [this]
  congr 1
  group

variable {R : Type*} [CommRing R]

/-- Extending and renumbering as a homomorphism of twists. -/
noncomputable def embedTwist {n : ℕ} (e : Option (Fin n) ≃ Fin (n + 1)) :
    Twist R (Fin n) →* Twist R (Fin (n + 1)) where
  toFun t := t.extend.relabel e
  map_one' := by rw [Twist.extend_one, Twist.relabel_one]
  map_mul' g h := by rw [Twist.extend_mul, Twist.relabel_mul]

/-- A homomorphism of braid groups that shifts the generators as a numbering of the strands does
is carried to the extension of twists. -/
theorem braidTwist_embed {n : ℕ} (e : Option (Fin n) ≃ Fin (n + 1))
    (f : BraidGroup n →* BraidGroup (n + 1))
    (hf : ∀ i : Fin (n - 1), ∃ j : Fin n, f (σ i) = σ (n := n + 1) j ∧
      (e (some ⟨i.val, by omega⟩)).val = j.val ∧ (e (some ⟨i.val + 1, by omega⟩)).val = j.val + 1)
    (γ : BraidGroup n) :
    (braidTwist R (n + 1) (f γ) : Twist R (Fin (n + 1))) =
      ((braidTwist R n γ : Twist R (Fin n))).extend.relabel e := by
  have key : (braidTwist R (n + 1)).comp f = (Units.map (embedTwist e)).comp (braidTwist R n) := by
    refine Braid.BraidGroup.hom_ext fun i => ?_
    obtain ⟨j, hj, h1, h2⟩ := hf i
    ext1
    simp only [MonoidHom.comp_apply, hj, Units.coe_map, embedTwist, MonoidHom.coe_mk, OneHom.coe_mk,
      braidTwist_σ, Twist.extend_swapTwist, Twist.relabel_swapTwist]
    exact swapTwist_congr (Fin.ext h1.symm) (Fin.ext h2.symm) _ _
  exact congrArg Units.val (DFunLike.congr_fun key γ)

/-- The twist of the inverse of a generator. -/
theorem braidTwist_σ_inv {n : ℕ} (i : Fin (n - 1)) :
    (braidTwist R n (σ i)⁻¹ : Twist R (Fin n)) =
      swapTwist R (p := (⟨i.val + 1, by omega⟩ : Fin n)) (q := ⟨i.val, by omega⟩)
        (by simp [Fin.ext_iff]) := by
  rw [map_inv, braidTwist, lift_σ]
  rfl

/-- Scalars on the strands: `c` on the first one and one on the others. -/
def firstScale {n : ℕ} (c : Rˣ) (i : Fin n) : Rˣ := if (i : ℕ) = 0 then c else 1

/-- The product of the scalars. -/
theorem prod_firstScale {n : ℕ} (c : Rˣ) : ∏ i : Fin (n + 1), firstScale c i = c := by
  rw [Fin.prod_univ_succ]
  simp [firstScale]

/-- The product of the scalars of the smaller algebra of a stabilisation. -/
theorem Stab.prod_scale {ι : Type*} [DecidableEq ι] [Fintype ι] {w : Weight R ι} {p : ι}
    (σ : Stab w p) (lam : Option ι → Rˣ) :
    ∏ i, σ.scale lam i = -((∏ a, lam a) * σ.αc * σ.βr⁻¹) := by
  have h : ∀ i ∈ Finset.univ.erase p, σ.scale lam i = lam (some i) :=
    fun i hi => if_neg (Finset.ne_of_mem_erase hi)
  rw [Fintype.prod_option, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase Finset.univ (fun i => lam (some i)) (Finset.mem_univ p),
    Finset.prod_congr rfl h]
  simp only [Stab.scale, Stab.kr, if_true, neg_mul]
  congr 1
  ac_rfl

/-- The differential of the algebra of a braid with a scaling. -/
noncomputable def braidGen (x y x' y' : Rˣ) {n : ℕ} (β : BraidGroup n) (v : Fin n → Rˣ) :
    Gen (Fin n) → Alg R (Fin n) :=
  ((braidTwist R n β : Twist R (Fin n)) * scaleTwist v).dGen
    (braidWeight (x : R) y x' y' n)

variable {x y x' y' : Rˣ}

/-- Tame isomorphic twists have chain equivalent algebras. -/
theorem TameEquiv.chainEquiv {ι : Type*} [DecidableEq ι] [Fintype ι] {w : Weight R ι}
    {t t' : Twist R ι} (h : TameEquiv w t t') :
    ChainEquiv Gen.deg (t.dGen w) Gen.deg (t'.dGen w) := by
  obtain ⟨F, hF, hd⟩ := h
  exact ChainEquiv.of_tame hF hd

/-- For one cycle only the product of the scaling matters. -/
theorem chainEquiv_braidGen_prod {n : ℕ} {β : BraidGroup n}
    (hβ : ∀ a b, (toPerm n β).SameCycle a b) {v v' : Fin n → Rˣ} (h : ∏ i, v i = ∏ i, v' i) :
    ChainEquiv Gen.deg (braidGen x y x' y' β v) Gen.deg (braidGen x y x' y' β v') :=
  (TameEquiv.of_prod_eq β hβ v v' h).chainEquiv

/-- Conjugate braids with one cycle. -/
theorem chainEquiv_braidGen_conj {n : ℕ} (α : BraidGroup n) {β : BraidGroup n}
    (hβ : ∀ a b, (toPerm n β).SameCycle a b) (v : Fin n → Rˣ) :
    ChainEquiv Gen.deg (braidGen x y x' y' β v) Gen.deg (braidGen x y x' y' (α⁻¹ * β * α) v) := by
  have h := (TameEquiv.of_braid (x := (x : R)) (y := y) (x' := x') (y' := y') α
    ((braidTwist R n β : Twist R (Fin n)) * scaleTwist v)
    ((braidTwist_isValid _ _ _ _ β).mul (scaleTwist_isValid _ v))).chainEquiv
  rw [← mul_assoc (braidTwist R n α⁻¹ : Twist R (Fin n)), mul_assoc _ (scaleTwist v),
    scaleTwist_mul_braidTwist, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← map_mul,
    ← map_mul] at h
  exact h.trans (chainEquiv_braidGen_prod ((forall_sameCycle_toPerm_conj α β).2 hβ)
    (Equiv.prod_comp (toPerm n α) v))

/-- A braid times a crossing with the new strand, in the position given by a numbering. -/
theorem stableEquiv_of_stab {n : ℕ} {p : Fin n} (e : Option (Fin n) ≃ Fin (n + 1))
    (σ' : Stab (braidWeight (x : R) y x' y' n) p)
    (hα : ∀ a b, a ≠ b → (braidWeight (x : R) y x' y' (n + 1)).α (e a) (e b) = σ'.weight.α a b)
    (hβ : ∀ a b, a ≠ b → (braidWeight (x : R) y x' y' (n + 1)).β (e a) (e b) = σ'.weight.β a b)
    (γ : BraidGroup n) (hγ : ∀ a b, (toPerm n γ).SameCycle a b) (b : BraidGroup (n + 1))
    (hb : (braidTwist R (n + 1) b : Twist R (Fin (n + 1))) =
      ((braidTwist R n γ : Twist R (Fin n))).extend.relabel e *
        swapTwist R (e.injective.ne (Option.some_ne_none p)))
    (v : Fin (n + 1) → Rˣ) (v' : Fin n → Rˣ)
    (hv : ∏ i, v' i = -((∏ i, v i) * σ'.αc * σ'.βr⁻¹)) :
    StableEquiv Gen.deg (braidGen x y x' y' b v) Gen.deg (braidGen x y x' y' γ v') := by
  have ht := braidTwist_isValid (x : R) y x' y' γ
  have htwist : (Stab.twist (p := p) (v ∘ e) (braidTwist R n γ : Twist R (Fin n))).relabel e =
      (braidTwist R (n + 1) b : Twist R (Fin (n + 1))) * scaleTwist v := by
    rw [Stab.twist, Twist.relabel_mul, Twist.relabel_mul, Twist.relabel_swapTwist,
      Twist.relabel_scaleTwist, hb]
    congr 2
    ext i
    simp
  obtain ⟨F, hF, hd⟩ := σ'.exists_tame_chain (v ∘ e) ht
  have h1 : ChainEquiv Gen.deg
      ((Stab.twist (p := p) (v ∘ e) (braidTwist R n γ : Twist R (Fin n))).dGen σ'.weight)
      Gen.deg (braidGen x y x' y' b v) := by
    refine ChainEquiv.of_equiv (Gen.equiv e) (Gen.deg_map e) fun g => ?_
    rw [braidGen, ← htwist]
    exact Twist.dGen_relabel e _ hα hβ rfl rfl g
  have h2 : ChainEquiv Gen.deg
      ((Stab.twist (p := p) (v ∘ e) (braidTwist R n γ : Twist R (Fin n))).dGen σ'.weight)
      (stabDeg Gen.deg (StabPair.deg (ι := Fin n)))
      (stabGen ((σ'.small (v ∘ e) (braidTwist R n γ : Twist R (Fin n))).dGen
        (braidWeight (x : R) y x' y' n))) := by
    refine (ChainEquiv.of_equiv (stabEquiv (Fin n)).symm (fun g => ?_) fun g => ?_).trans
      (ChainEquiv.of_tame hF hd)
    · rw [← deg_stabEquiv, Equiv.apply_symm_apply]
    · rw [Equiv.apply_symm_apply]
  refine (StableEquiv.of_chainEquiv_stab (h1.symm.trans h2)).trans
    (ChainEquiv.stableEquiv (chainEquiv_braidGen_prod hγ ?_))
  rw [σ'.prod_scale, hv]
  congr 3
  exact Equiv.prod_comp e v

/-- The constants of a positive stabilisation. -/
def stabLast (x y x' y' : Rˣ) (m : ℕ) :
    Stab (braidWeight (x : R) y x' y' (m + 1)) (Fin.last m) where
  αr := y
  αc := x
  βr := y'
  βc := x'
  hαr j _ := by simp [braidWeight, (Fin.le_last j).not_gt]
  hαc i h := by simp [braidWeight, lt_of_le_of_ne (Fin.le_last i) h]
  hβr j _ := by simp [braidWeight, (Fin.le_last j).not_gt]
  hβc i h := by simp [braidWeight, lt_of_le_of_ne (Fin.le_last i) h]
  hδ := add_comm _ _
  hγ := add_comm _ _

/-- The constants of a negative stabilisation, with the new strand first. -/
def stabZero (x y x' y' : Rˣ) (m : ℕ) : Stab (braidWeight (x : R) y x' y' (m + 1)) 0 where
  αr := x
  αc := y
  βr := x'
  βc := y'
  hαr j h := by simp [braidWeight, lt_of_le_of_ne (Fin.zero_le j) h]
  hαc i _ := by simp [braidWeight]
  hβr j h := by simp [braidWeight, lt_of_le_of_ne (Fin.zero_le j) h]
  hβc i _ := by simp [braidWeight]
  hδ := rfl
  hγ := rfl

variable {C : ℕ → ℤ → Rˣ}

/-- The differential of the algebra of a braid, the first strand scaled by `C`. -/
noncomputable def knotGen (x y x' y' : Rˣ) (C : ℕ → ℤ → Rˣ) {n : ℕ} (β : BraidGroup n) :
    Gen (Fin n) → Alg R (Fin n) :=
  braidGen x y x' y' β
    (firstScale (C n (Multiplicative.toAdd (exponentSum n β))))

/-- Conjugation. -/
theorem stableEquiv_knotGen_conj {n : ℕ} (α : BraidGroup n) {β : BraidGroup n}
    (hβ : ∀ a b, (toPerm n β).SameCycle a b) :
    StableEquiv Gen.deg (knotGen x y x' y' C β) Gen.deg (knotGen x y x' y' C (α⁻¹ * β * α)) := by
  rw [knotGen, knotGen, show exponentSum n (α⁻¹ * β * α) = exponentSum n β by
    simp [mul_comm, ← mul_assoc]]
  exact (chainEquiv_braidGen_conj α hβ _).stableEquiv

/-- The cycle of a stabilised braid. -/
theorem forall_sameCycle_stab_iff {n : ℕ} (γ : BraidGroup n) (i : Fin n) (hi : i.val + 1 = n)
    {b : BraidGroup (n + 1)} (hb : b = σ (n := n + 1) i ∨ b = (σ (n := n + 1) i)⁻¹) :
    (∀ a c, (toPerm (n + 1) (inclSucc n γ * b)).SameCycle a c) ↔
      ∀ a c, (toPerm n γ).SameCycle a c := by
  have e : toPerm (n + 1) (inclSucc n γ * b) =
      toPerm (n + 1) (inclSucc n γ) * adjSwap (n + 1) i := by
    rcases hb with rfl | rfl
    · rw [map_mul, toPerm_σ]
    · rw [map_mul, toPerm_σ_inv]
  obtain ⟨h1, h2, h3⟩ := toPerm_inclSucc_mul_adjSwap γ i hi
  rw [e]
  exact Equiv.Perm.forall_sameCycle_iff_of_insert_last h1 h2 h3

/-- Positive stabilisation. -/
theorem stableEquiv_knotGen_pos
    (hC : ∀ m e, C (m + 2) (e + 1) * (-(x * y'⁻¹)) = C (m + 1) e) {m : ℕ}
    {γ : BraidGroup (m + 1)} (hγ : ∀ a b, (toPerm (m + 1) γ).SameCycle a b) :
    StableEquiv Gen.deg
      (knotGen x y x' y' C (inclSucc (m + 1) γ * σ (n := m + 2) (Fin.last m)))
      Gen.deg (knotGen x y x' y' C γ) := by
  refine stableEquiv_of_stab (p := Fin.last m) (finSuccEquivLast (n := m + 1)).symm
    (stabLast x y x' y' m) ?_ ?_ γ hγ _ ?_ _ _ ?_
  · rintro (_ | a) (_ | b) h
    · exact absurd rfl h
    all_goals
      simp [stabLast, Stab.weight, Weight.extend, braidWeight, finSuccEquivLast_symm_none,
        finSuccEquivLast_symm_some, (Fin.le_last _).not_gt]
  · rintro (_ | a) (_ | b) h
    · exact absurd rfl h
    all_goals
      simp [stabLast, Stab.weight, Weight.extend, braidWeight, finSuccEquivLast_symm_none,
        finSuccEquivLast_symm_some, (Fin.le_last _).not_gt]
  · rw [map_mul, Units.val_mul, braidTwist_embed finSuccEquivLast.symm (inclSucc (m + 1)) _ γ,
      braidTwist_σ]
    · congr 1
      exact swapTwist_congr (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) _ _
    · intro i
      exact ⟨⟨i.val, by omega⟩, inclSucc_σ _ i, by simp, by simp⟩
  · rw [prod_firstScale, prod_firstScale, toAdd_exponentSum_inclSucc_mul_σ, ← hC]
    simp [stabLast, mul_assoc]

/-- Negative stabilisation. -/
theorem stableEquiv_knotGen_neg
    (hC : ∀ m e, C (m + 2) (e - 1) * (-(y * x'⁻¹)) = C (m + 1) e) {m : ℕ}
    {γ : BraidGroup (m + 1)} (hγ : ∀ a b, (toPerm (m + 1) γ).SameCycle a b) :
    StableEquiv Gen.deg
      (knotGen x y x' y' C (inclSucc (m + 1) γ * (σ (n := m + 2) (Fin.last m))⁻¹))
      Gen.deg (knotGen x y x' y' C γ) := by
  set Δ := garside (m + 1) with hΔ
  set Δ' := garside (m + 2) with hΔ'
  have hcyc := (forall_sameCycle_stab_iff γ (Fin.last m) rfl (Or.inr rfl)).2 hγ
  set b := shiftSucc (m + 1) (Δ * γ * Δ⁻¹) * (σ (n := m + 2) (0 : Fin (m + 1)))⁻¹ with hbdef
  have hbig : inclSucc (m + 1) γ * (σ (n := m + 2) (Fin.last m))⁻¹ = Δ'⁻¹ * b * Δ' := by
    have hl : σ (n := m + 2) (Fin.last m) = Δ'⁻¹ * σ (n := m + 2) (0 : Fin (m + 1)) * Δ' := by
      rw [hΔ', inv_garside_mul_σ_mul_garside]
      congr 1
    rw [inclSucc_conj_garside, hbdef, hl, hΔ, hΔ']
    group
  have hcb : ∀ a c, (toPerm (m + 2) b).SameCycle a c :=
    (forall_sameCycle_toPerm_conj Δ' b).1 (by rw [← hbig]; exact hcyc)
  have hγ' : ∀ a c, (toPerm (m + 1) (Δ * γ * Δ⁻¹)).SameCycle a c := by
    have := (forall_sameCycle_toPerm_conj Δ⁻¹ γ).2 hγ
    rwa [inv_inv] at this
  have eb : Multiplicative.toAdd (exponentSum (m + 2) b) =
      Multiplicative.toAdd (exponentSum (m + 1) γ) - 1 := by
    have h := congrArg (fun z => Multiplicative.toAdd (exponentSum (m + 2) z)) hbig
    simp only [toAdd_exponentSum_inclSucc_mul_σ_inv] at h
    rw [h, show exponentSum (m + 2) (Δ'⁻¹ * b * Δ') = exponentSum (m + 2) b by
      simp [mul_comm, ← mul_assoc]]
  have e1 : Multiplicative.toAdd (exponentSum (m + 1) (Δ * γ * Δ⁻¹)) =
      Multiplicative.toAdd (exponentSum (m + 1) γ) := by rw [exponentSum_conj]
  have hconj := stableEquiv_knotGen_conj (x := x) (y := y) (x' := x') (y' := y') (C := C) Δ' hcb
  rw [← hbig] at hconj
  have hsmall := stableEquiv_knotGen_conj (x := x) (y := y) (x' := x') (y' := y') (C := C) Δ hγ'
  rw [show Δ⁻¹ * (Δ * γ * Δ⁻¹) * Δ = γ by group] at hsmall
  refine hconj.symm.trans (StableEquiv.trans ?_ hsmall)
  refine stableEquiv_of_stab (p := 0) (finSuccEquiv (m + 1)).symm
    (stabZero x y x' y' m) ?_ ?_ _ hγ' _ ?_ _ _ ?_
  · rintro (_ | a) (_ | c) h
    · exact absurd rfl h
    all_goals
      simp [stabZero, Stab.weight, Weight.extend, braidWeight, finSuccEquiv_symm_none,
        finSuccEquiv_symm_some]
  · rintro (_ | a) (_ | c) h
    · exact absurd rfl h
    all_goals
      simp [stabZero, Stab.weight, Weight.extend, braidWeight, finSuccEquiv_symm_none,
        finSuccEquiv_symm_some]
  · rw [hbdef, map_mul, Units.val_mul,
      braidTwist_embed (finSuccEquiv (m + 1)).symm (shiftSucc (m + 1)) _ (Δ * γ * Δ⁻¹),
      braidTwist_σ_inv]
    · congr 1
    · intro i
      exact ⟨⟨i.val + 1, by omega⟩, shiftSucc_σ i, by simp, by simp⟩
  · rw [prod_firstScale, prod_firstScale, eb, e1, ← hC]
    simp [stabZero, mul_assoc]

/-- Markov equivalent braids, one of which has one cycle, have stably equivalent algebras. -/
theorem stableEquiv_knotGen_of_markovEquiv
    (hpos : ∀ m e, C (m + 2) (e + 1) * (-(x * y'⁻¹)) = C (m + 1) e)
    (hneg : ∀ m e, C (m + 2) (e - 1) * (-(y * x'⁻¹)) = C (m + 1) e)
    {a b : Σ n, BraidGroup n} (h : MarkovEquiv a b) :
    ((∀ i j, (toPerm a.1 a.2).SameCycle i j) ↔ ∀ i j, (toPerm b.1 b.2).SameCycle i j) ∧
      ((∀ i j, (toPerm a.1 a.2).SameCycle i j) →
        StableEquiv Gen.deg (knotGen x y x' y' C a.2) Gen.deg (knotGen x y x' y' C b.2)) := by
  have stab : ∀ a b : Σ n, BraidGroup n, IsStabilisation a b →
      ((∀ i j, (toPerm b.1 b.2).SameCycle i j) ↔ ∀ i j, (toPerm a.1 a.2).SameCycle i j) ∧
        ((∀ i j, (toPerm a.1 a.2).SameCycle i j) →
          StableEquiv Gen.deg (knotGen x y x' y' C b.2) Gen.deg (knotGen x y x' y' C a.2)) := by
    rintro ⟨n, γ⟩ b ⟨i, hi, hb⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2 i.pos
    have hi' : i = Fin.last m := Fin.ext (by simpa using hi)
    subst hi'
    rcases hb with rfl | rfl
    · exact ⟨forall_sameCycle_stab_iff γ _ rfl (Or.inl rfl), stableEquiv_knotGen_pos hpos⟩
    · exact ⟨forall_sameCycle_stab_iff γ _ rfl (Or.inr rfl), stableEquiv_knotGen_neg hneg⟩
  induction h with
  | rel a b h =>
    rcases h with ⟨α, rfl⟩ | h | h
    · exact ⟨(forall_sameCycle_toPerm_conj α a.2).symm, stableEquiv_knotGen_conj α⟩
    · exact ⟨(stab a b h).1.symm, fun hc => ((stab a b h).2 hc).symm⟩
    · exact ⟨(stab b a h).1, fun hc => (stab b a h).2 ((stab b a h).1.1 hc)⟩
  | refl a => exact ⟨Iff.rfl, fun _ => (ChainEquiv.refl _ _).stableEquiv⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun hc => (ih.2 (ih.1.2 hc)).symm⟩
  | trans a b c _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hc => (ih.2 hc).trans (ih'.2 (ih.1.1 hc))⟩

end NgDGA
