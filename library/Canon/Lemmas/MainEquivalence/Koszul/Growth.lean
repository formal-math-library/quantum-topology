import Canon.Lemmas.ClassicalLanglands.Koszul.ShortExact
import Canon.Lemmas.MainEquivalence.Koszul.ConeLength
import Canon.Lemmas.MainEquivalence.Koszul.QuotientRange
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Growth of the Koszul homology of powers

Let `Q` be a finite module over a noetherian algebra `S`, and `y_1, …, y_n` elements of `S` with
`Q / (y) Q` of finite length. The Koszul homology of `y_1 ^ k, …, y_n ^ k` on `Q` has length at
most `C k ^ n`, and below the top degree at most `C k ^ (n - 1)`. By dévissage `Q` is a domain
`S / p`. There the last element is either zero, or may be divided out at the cost of a factor `k`.

## Main results

* `CochainComplex.exists_length_homology_scalarKoszul_pow_le`: the bound.
-/

noncomputable section

open CategoryTheory Limits

universe v u w

/-- The middle of an exact sequence is at most as long as its neighbours together. -/
theorem Module.length_le_add_of_exact {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : N →ₗ[R] M} {g : M →ₗ[R] P}
    (H : Function.Exact f g) : Module.length R M ≤ Module.length R N + Module.length R P := by
  rw [Module.length_eq_add_of_exact (LinearMap.range f).subtype (LinearMap.range f).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)]
  refine add_le_add (Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict)
    (Module.length_le_of_injective (Submodule.liftQ _ g ?_) ?_)
  · exact (LinearMap.exact_iff.1 H).ge
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (LinearMap.exact_iff.1 H).le

namespace CochainComplex

variable (A : Type u) [CommRing A] {S : Type w} [CommRing S] [Algebra A S] {n : ℕ}

section

variable (Q : Type v) [AddCommGroup Q] [Module A Q] [Module S Q] [IsScalarTower A S Q]

/-- Multiplication by a scalar, as a map of modules over the smaller ring. -/
abbrev scalarMap (z : S) : ModuleCat.of A Q ⟶ ModuleCat.of A Q :=
  ModuleCat.ofHom (Algebra.lsmul A A Q z)

theorem scalarMap_comm (z w : S) :
    scalarMap A Q z ≫ scalarMap A Q w = scalarMap A Q w ≫ scalarMap A Q z :=
  ModuleCat.hom_ext (LinearMap.ext fun x => smul_comm w z x)

/-- The Koszul complex of scalars. -/
abbrev scalarKoszul (z : Fin n → S) : CochainComplex (ModuleCat.{v} A) ℤ :=
  koszulComplex n (fun i => scalarMap A Q (z i)) fun _ _ => scalarMap_comm A Q _ _

end

variable {A}
variable {Q₁ Q₂ Q₃ : Type v} [AddCommGroup Q₁] [Module A Q₁] [Module S Q₁] [IsScalarTower A S Q₁]
  [AddCommGroup Q₂] [Module A Q₂] [Module S Q₂] [IsScalarTower A S Q₂]
  [AddCommGroup Q₃] [Module A Q₃] [Module S Q₃] [IsScalarTower A S Q₃]

/-- An exact sequence of modules gives one of Koszul complexes. -/
theorem shortExact_scalarKoszul (z : Fin n → S) {a : Q₁ →ₗ[S] Q₂} {b : Q₂ →ₗ[S] Q₃}
    (ha : Function.Injective a) (hb : Function.Surjective b) (hab : Function.Exact a b) :
    ∃ w', (ShortComplex.mk
      (koszulMap (fun _ _ => scalarMap_comm A Q₁ _ _) (fun _ _ => scalarMap_comm A Q₂ _ _)
        (ModuleCat.ofHom (a.restrictScalars A)) fun i =>
          ModuleCat.hom_ext (LinearMap.ext fun x => a.map_smul (z i) x))
      (koszulMap (fun _ _ => scalarMap_comm A Q₂ _ _) (fun _ _ => scalarMap_comm A Q₃ _ _)
        (ModuleCat.ofHom (b.restrictScalars A)) fun i =>
          ModuleCat.hom_ext (LinearMap.ext fun x => b.map_smul (z i) x)) w').ShortExact := by
  have w₀ : ModuleCat.ofHom (a.restrictScalars A) ≫ ModuleCat.ofHom (b.restrictScalars A) = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun x => hab.apply_apply_eq_zero x)
  refine shortExact_koszulMap _ _ _ _ _ (w := w₀) ?_
  exact
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hab
      mono_f := (ModuleCat.mono_iff_injective _).2 ha
      epi_g := (ModuleCat.epi_iff_surjective _).2 hb }

/-- The Koszul homology of an extension is at most as long as those of its parts. -/
theorem length_homology_scalarKoszul_le_add (z : Fin n → S) {a : Q₁ →ₗ[S] Q₂} {b : Q₂ →ₗ[S] Q₃}
    (ha : Function.Injective a) (hb : Function.Surjective b) (hab : Function.Exact a b) (m : ℤ) :
    Module.length A ((scalarKoszul A Q₂ z).homology m) ≤
      Module.length A ((scalarKoszul A Q₁ z).homology m) +
        Module.length A ((scalarKoszul A Q₃ z).homology m) := by
  obtain ⟨w', h⟩ := shortExact_scalarKoszul (A := A) z ha hb hab
  exact Module.length_le_add_of_exact
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h.homology_exact₂ m))

/-- Quasi-isomorphic complexes have homology of the same length. -/
theorem length_homology_eq_of_quasiIso {K L : CochainComplex (ModuleCat.{v} A) ℤ} (φ : K ⟶ L)
    [QuasiIso φ] (m : ℤ) : Module.length A (K.homology m) = Module.length A (L.homology m) :=
  (asIso (HomologicalComplex.homologyMap φ m)).toLinearEquiv.length_eq

/-- One more scalar at most adds the homology of the next degree. -/
theorem length_homology_scalarKoszul_succ_le (z : Fin (n + 1) → S) (m : ℤ) :
    Module.length A ((scalarKoszul A Q₁ z).homology m) ≤
      Module.length A ((scalarKoszul A Q₁ fun i => z i.castSucc).homology m) +
        Module.length A ((scalarKoszul A Q₁ fun i => z i.castSucc).homology (m + 1)) := by
  refine (length_homology_eq_of_quasiIso (koszulSnocIso _ _).hom m).trans_le ?_
  exact (length_homology_mappingCone _ m).le.trans (add_le_add
    (Module.length_le_of_surjective _ (Submodule.mkQ_surjective _))
    (Module.length_le_of_injective _ (Submodule.subtype_injective _)))

/-- A scalar that is injective may be divided out. -/
theorem length_homology_scalarKoszul_succ_of_exact (z : Fin (n + 1) → S) {b : Q₁ →ₗ[S] Q₂}
    (hz : Function.Injective (Algebra.lsmul S S Q₁ (z (Fin.last n)))) (hb : Function.Surjective b)
    (hab : Function.Exact (Algebra.lsmul S S Q₁ (z (Fin.last n))) b) (m : ℤ) :
    Module.length A ((scalarKoszul A Q₁ z).homology m) =
      Module.length A ((scalarKoszul A Q₂ fun i => z i.castSucc).homology m) := by
  have w₀ : scalarMap A Q₁ (z (Fin.last n)) ≫ ModuleCat.ofHom (b.restrictScalars A) = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun x => hab.apply_apply_eq_zero x)
  obtain ⟨w', h⟩ := shortExact_koszulMap (n := n) (fun i j => scalarMap_comm A Q₁ (z i.castSucc) _)
    (fun i j => scalarMap_comm A Q₁ (z i.castSucc) _)
    (fun i j => scalarMap_comm A Q₂ (z i.castSucc) (z j.castSucc))
    (fun i => scalarMap_comm A Q₁ (z i.castSucc) (z (Fin.last n)))
    (fun i => ModuleCat.hom_ext (LinearMap.ext fun x => b.map_smul (z i.castSucc) x)) (w := w₀)
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hab
      mono_f := (ModuleCat.mono_iff_injective _).2 hz
      epi_g := (ModuleCat.epi_iff_surjective _).2 hb }
  have := mappingCone.quasiIso_descShortComplex h
  refine (length_homology_eq_of_quasiIso (koszulSnocIso _ _).hom m).trans ?_
  exact length_homology_eq_of_quasiIso (mappingCone.descShortComplex (ShortComplex.mk _ _ w')) m

/-- If `y` is injective, the Koszul homology modulo `y ^ k` is at most `k` times as long as that
modulo `y`. -/
theorem length_homology_scalarKoszul_quotient_pow_le (z : Fin n → S) {y : S}
    (hy : Function.Injective (Algebra.lsmul S S Q₁ y)) (k : ℕ) (m : ℤ) :
    Module.length A ((scalarKoszul A
      (Q₁ ⧸ LinearMap.range (Algebra.lsmul S S Q₁ y ^ (k + 1))) z).homology m) ≤
        (k + 1 : ℕ) * Module.length A ((scalarKoszul A
          (Q₁ ⧸ LinearMap.range (Algebra.lsmul S S Q₁ y)) z).homology m) := by
  induction k with
  | zero => rw [zero_add, pow_one, Nat.cast_one, one_mul]
  | succ k ih =>
    have hk : LinearMap.ker (Algebra.lsmul S S Q₁ y ^ (k + 1)) = ⊥ :=
      LinearMap.ker_eq_bot.2 (by rw [Module.End.coe_pow]; exact hy.iterate _)
    obtain ⟨a, b, ha, hb, hab⟩ := Module.End.exists_exact_quotient_range_pow
      (Algebra.lsmul S S Q₁ y) (n := k + 1) (hk.le.trans bot_le)
    refine (length_homology_scalarKoszul_le_add (A := A) z ha hb hab m).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add_left ih _

/-- Without scalars, the homology is the module. -/
theorem length_homology_scalarKoszul_zero (z : Fin 0 → S) (m : ℤ) :
    Module.length A ((scalarKoszul A Q₁ z).homology m) =
      if m = 0 then Module.length A Q₁ else 0 := by
  split_ifs with hm
  · subst hm
    exact (HomologicalComplex.singleObjHomologySelfIso _ 0
      (ModuleCat.of A Q₁)).toLinearEquiv.length_eq
  · rw [Module.length_eq_zero_iff]
    exact ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_homology _ 0 (ModuleCat.of A Q₁) m hm)

/-- The Koszul homology of the zero module vanishes. -/
theorem length_homology_scalarKoszul_of_subsingleton [Subsingleton Q₁] :
    ∀ {n : ℕ} (z : Fin n → S) (m : ℤ), Module.length A ((scalarKoszul A Q₁ z).homology m) = 0
  | 0, z, m => by rw [length_homology_scalarKoszul_zero, Module.length_eq_zero, ite_self]
  | n + 1, z, m => by
    refine le_antisymm ((length_homology_scalarKoszul_succ_le z m).trans_eq ?_) zero_le
    rw [length_homology_scalarKoszul_of_subsingleton, length_homology_scalarKoszul_of_subsingleton,
      add_zero]

/-- Quotients by larger ideals have finite length if those by smaller ones have. -/
theorem isFiniteLength_quotient_of_le {I J : Ideal S} (hIJ : I ≤ J) (h : IsFiniteLength A (S ⧸ I)) :
    IsFiniteLength A (S ⧸ J) :=
  h.of_surjective (f := (Submodule.factor hIJ).restrictScalars A) (Submodule.factor_surjective hIJ)

/-- **Growth of the Koszul homology of powers.** For a finite module over a noetherian algebra, the
Koszul homology of the `k`-th powers of `n` scalars that cut out a finite length grows at most like
`k ^ n`, and below the top degree at most like `k ^ (n - 1)`. -/
theorem exists_length_homology_scalarKoszul_pow_le [IsNoetherianRing S] (y : Fin n → S)
    (Q : Type v) [AddCommGroup Q] [Module A Q] [Module S Q] [IsScalarTower A S Q]
    [hQ : Module.Finite S Q]
    (h : IsFiniteLength A (S ⧸ (Module.annihilator S Q ⊔ Ideal.span (Set.range y)))) :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k → ∀ m : ℤ,
      Module.length A ((scalarKoszul A Q fun i => y i ^ k).homology m) ≤ C * k ^ n ∧
      (m ≠ 0 →
        k * Module.length A ((scalarKoszul A Q fun i => y i ^ k).homology m) ≤ C * k ^ n) := by
  induction n using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime S hQ
    (motive := fun N _ _ _ => ∀ [Module A N] [IsScalarTower A S N],
      IsFiniteLength A (S ⧸ (Module.annihilator S N ⊔ Ideal.span (Set.range y))) →
      ∃ C : ℕ, ∀ k : ℕ, 0 < k → ∀ m : ℤ,
        Module.length A ((scalarKoszul A N fun i => y i ^ k).homology m) ≤ C * k ^ n ∧
        (m ≠ 0 →
          k * Module.length A ((scalarKoszul A N fun i => y i ^ k).homology m) ≤ C * k ^ n))
    ?_ ?_ ?_ h
  · intro N _ _ _ _ _ _ _
    exact ⟨0, fun k _ m => by simp [length_homology_scalarKoszul_of_subsingleton]⟩
  · intro N _ _ _ p e _ _ h
    have hp : Module.annihilator S N = p.1 := by rw [e.annihilator_eq, Ideal.annihilator_quotient]
    cases n with
    | zero =>
      have hN : IsFiniteLength A N :=
        (isFiniteLength_quotient_of_le (J := p.1) (by simp [hp]) h).of_surjective
          (f := e.symm.toLinearMap.restrictScalars A) e.symm.surjective
      obtain ⟨C, hC⟩ := ENat.ne_top_iff_exists.1 (Module.length_ne_top_iff.2 hN)
      refine ⟨C, fun k hk m => ?_⟩
      rw [length_homology_scalarKoszul_zero, ← hC]
      split_ifs with hm <;> simp [hm]
    | succ n =>
      have hJ (J : Ideal S) (hJ : Module.annihilator S N ≤ J) (hy : y (Fin.last n) ∈ J) :
          IsFiniteLength A (S ⧸ (J ⊔ Ideal.span (Set.range fun i : Fin n => y i.castSucc))) := by
        refine isFiniteLength_quotient_of_le (sup_le (le_sup_of_le_left hJ) (Ideal.span_le.2 ?_)) h
        rintro _ ⟨i, rfl⟩
        induction i using Fin.lastCases with
        | last => exact Ideal.mem_sup_left hy
        | cast i => exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
      by_cases hy : y (Fin.last n) ∈ p.1
      · obtain ⟨C, hC⟩ := ih n n.lt_succ_self (fun i => y i.castSucc) N (hJ _ le_rfl (hp ▸ hy))
        refine ⟨2 * C, fun k hk m => ?_⟩
        have hk' : (1 : ℕ∞) ≤ k := Nat.one_le_cast.2 hk
        have : k * Module.length A ((scalarKoszul A N fun i => y i ^ k).homology m) ≤
            (2 * C : ℕ) * k ^ (n + 1) := by
          refine (mul_le_mul_right
            ((length_homology_scalarKoszul_succ_le (fun i => y i ^ k) m).trans
              (add_le_add (hC k hk m).1 (hC k hk (m + 1)).1)) _).trans_eq ?_
          push_cast
          ring
        exact ⟨(le_mul_of_one_le_left zero_le hk').trans this, fun _ => this⟩
      · have hinj : Function.Injective (Algebra.lsmul S S N (y (Fin.last n))) := by
          refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
          obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (e x)
          have hys : y (Fin.last n) * s ∈ p.1 := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hs]
            exact (e.map_smul (y (Fin.last n)) x).symm.trans ((congrArg e hx).trans (map_zero e))
          rw [← map_eq_zero_iff e e.injective, ← hs, Ideal.Quotient.eq_zero_iff_mem]
          exact (p.2.mem_or_mem hys).resolve_left hy
        have hfin := hJ (Module.annihilator S
            (N ⧸ LinearMap.range (Algebra.lsmul S S N (y (Fin.last n)))))
          (LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _)) (by
            refine Module.mem_annihilator.2 fun x => ?_
            obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
            exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)
        obtain ⟨C, hC⟩ := ih n n.lt_succ_self (fun i => y i.castSucc) _ hfin
        refine ⟨C, fun k hk m => ?_⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hk
        have h₁ := length_homology_scalarKoszul_succ_of_exact (A := A) (Q₁ := N)
          (fun i => y i ^ (k + 1)) (b := (LinearMap.range
            (Algebra.lsmul S S N (y (Fin.last n)) ^ (k + 1))).mkQ)
            (by rw [map_pow, Module.End.coe_pow]; exact hinj.iterate _)
            (Submodule.mkQ_surjective _) (by
              rw [map_pow, LinearMap.exact_iff, Submodule.ker_mkQ]) m
        have h₂ := length_homology_scalarKoszul_quotient_pow_le (A := A)
          (fun i : Fin n => y i.castSucc ^ (k + 1)) hinj k m
        rw [h₁]
        refine ⟨h₂.trans ((mul_le_mul_right (hC _ hk m).1 _).trans_eq (by ring)), fun hm => ?_⟩
        exact (mul_le_mul_right (h₂.trans ((hC _ hk m).2 hm)) _).trans_eq (by ring)
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ a b ha hb hab h₁ h₃ _ _ h
    let : Module A N₁ := Module.compHom _ (algebraMap A S)
    let : Module A N₃ := Module.compHom _ (algebraMap A S)
    have : IsScalarTower A S N₁ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower A S N₃ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    obtain ⟨C₁, h₁⟩ := h₁ (isFiniteLength_quotient_of_le
      (sup_le_sup_right (a.annihilator_le_of_injective ha) _) h)
    obtain ⟨C₃, h₃⟩ := h₃ (isFiniteLength_quotient_of_le
      (sup_le_sup_right (b.annihilator_le_of_surjective hb) _) h)
    refine ⟨C₁ + C₃, fun k hk m => ?_⟩
    have := length_homology_scalarKoszul_le_add (A := A) (fun i => y i ^ k) ha hb hab m
    rw [Nat.cast_add, add_mul]
    refine ⟨this.trans (add_le_add (h₁ k hk m).1 (h₃ k hk m).1), fun hm => ?_⟩
    refine (mul_le_mul_right this _).trans ?_
    rw [mul_add]
    exact add_le_add ((h₁ k hk m).2 hm) ((h₃ k hk m).2 hm)

end CochainComplex

end
