import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.CartanExact
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Exactness of the Chevalley–Eilenberg complex from negative weights

Let a Lie–Rinehart ring `L` over `A` act on a module `N` whose elements are killed by powers of an
ideal `m`, and let `ξ` in `L` carry `A` to `m`.  If `ξ` acts with integral generalised eigenvalues,
at least zero on `L / m L` and `m / m²` and negative on the elements that `m` kills, then its Lie
derivative has only negative roots on forms, so that the Chevalley–Eilenberg complex of `N` is
exact, uniformly in the filtration of `N` by the powers of `m`.

## Main results

* `SatakeTheory.CoarseFunctor.Point.exists_applyRoots_torsion`
* `SatakeTheory.CoarseFunctor.Point.hasRoots_lieDeriv`
* `SatakeTheory.CoarseFunctor.Point.exists_diff_eq_of_weights`
-/

universe u v w

open ClassicalLanglands ClassicalLanglands.DeRhamForm

namespace SatakeTheory.CoarseFunctor.Point

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N]

/-- The action of an element of a Lie ring, as an additive map. -/
def lieHom (M : Type*) [AddCommGroup M] [LieRingModule L M] (ξ : L) : M →+ M :=
  AddMonoidHom.mk' (fun m => ⁅ξ, m⁆) (lie_add ξ)

omit [Module A L] [LieRingModule L A] [LieRinehartRing A L] in
@[simp] theorem lieHom_apply (M : Type*) [AddCommGroup M] [LieRingModule L M] (ξ : L) (m : M) :
    lieHom M ξ m = ⁅ξ, m⁆ := rfl

/-- The elements of a module that the `j`-th power of an ideal kills. -/
abbrev powerTorsion (m : Ideal A) (N : Type w) [AddCommGroup N] [Module A N] (j : ℕ) :
    Submodule A N :=
  Submodule.torsionBySet A N (m ^ j : Ideal A)

variable {m : Ideal A} {ξ : L}

/-- A derivation with values in an ideal keeps its powers. -/
theorem lie_mem_pow (hξ : ∀ a : A, ⁅ξ, a⁆ ∈ m) (j : ℕ) {r : A} (hr : r ∈ m ^ j) :
    ⁅ξ, r⁆ ∈ m ^ j := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [pow_succ] at hr ⊢
    refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [LieRinehartRing.leibniz_mul_right]
      exact add_mem (Ideal.mul_mem_mul ha (hξ b)) (Ideal.mul_mem_mul (ih ha) hb)
    · rw [lie_add]
      exact add_mem ha hb

theorem lie_mem_powerTorsion (hξ : ∀ a : A, ⁅ξ, a⁆ ∈ m) {j : ℕ} {n : N}
    (hn : n ∈ powerTorsion m N j) : ⁅ξ, n⁆ ∈ powerTorsion m N j := by
  rw [Submodule.mem_torsionBySet_iff] at hn ⊢
  rintro ⟨r, hr⟩
  have h := IsFlatConnection.lie_smul ξ r n
  have h1 : r • n = 0 := hn ⟨r, hr⟩
  have h2 : ⁅ξ, r⁆ • n = 0 := hn ⟨_, lie_mem_pow hξ j hr⟩
  rw [h1, h2, lie_zero, zero_add] at h
  exact h.symm

/-- The Leibniz rule for a product of functions and an element of the module. -/
theorem lie_prod_smul (ξ : L) : ∀ (j : ℕ) (r : Fin j → A) (n : N),
    ⁅ξ, (∏ i, r i) • n⁆ - ∑ i, (∏ i', Function.update r i ⁅ξ, r i⁆ i') • n = (∏ i, r i) • ⁅ξ, n⁆
  | 0, r, n => by simp
  | j + 1, r, n => by
    have h := lie_prod_smul ξ j (Fin.tail r) n
    rw [← Fin.cons_self_tail r]
    rw [Fin.sum_univ_succ, Fin.update_cons_zero]
    simp only [Fin.cons_succ, ← Fin.cons_update, Fin.prod_univ_succ, Fin.cons_zero, mul_smul]
    rw [IsFlatConnection.lie_smul, ← h, smul_sub, Finset.smul_sum]
    abel

omit [LieRingModule L N] in
/-- An element that all products of `j` elements of an ideal kill is killed by the `j`-th power. -/
theorem mem_powerTorsion_of_prod : ∀ {j : ℕ} {n : N},
    (∀ r : Fin j → m, (∏ i, (r i : A)) • n = 0) → n ∈ powerTorsion m N j
  | 0, n, h => by
    have : n = 0 := by simpa using h Fin.elim0
    exact this ▸ Submodule.zero_mem _
  | j + 1, n, h => by
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨r, hr⟩
    change r • n = 0
    rw [pow_succ'] at hr
    refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) fun a b ha hb => ?_
    · have h' : a • n ∈ powerTorsion m N j := mem_powerTorsion_of_prod fun r => by
        have := h (Fin.cons ⟨a, ha⟩ r)
        rw [Fin.prod_univ_succ] at this
        simp only [Fin.cons_zero, Fin.cons_succ] at this
        rwa [mul_comm, mul_smul] at this
      rw [mul_comm, mul_smul]
      exact (Submodule.mem_torsionBySet_iff _ _).1 h' ⟨b, hb⟩
    · rw [add_smul, ha, hb, add_zero]

/-- **Roots on the filtration by torsion**: negative roots on what the ideal kills and roots at
least zero on the conormal module give negative roots on each step. -/
theorem exists_applyRoots_torsion (hξ : ∀ a : A, ⁅ξ, a⁆ ∈ m) {l₂ l₃ : List ℤ}
    (hl₂ : ∀ a ∈ l₂, 0 ≤ a) (hl₃ : ∀ a ∈ l₃, a < 0)
    (h₂ : ∀ r ∈ m, applyRoots (lieHom A ξ) l₂ r ∈ m ^ 2)
    (h₃ : ∀ n ∈ powerTorsion m N 1, applyRoots (lieHom N ξ) l₃ n = 0) (j : ℕ) :
    ∃ l : List ℤ, (∀ a ∈ l, a < 0) ∧ ∀ n ∈ powerTorsion m N (j + 1),
      applyRoots (lieHom N ξ) l n ∈ powerTorsion m N j := by
  let D : m →+ m := AddMonoidHom.mk' (fun r => ⟨⁅ξ, (r : A)⁆, hξ r⟩) fun a b =>
    Subtype.ext (lie_add ξ (a : A) b)
  obtain ⟨l, hl, h⟩ := exists_applyRoots_slotDerivation (ι := Fin j) (T := lieHom N ξ) D
    (W := ⊥) (fun n hn => by rw [AddSubgroup.mem_bot.1 hn, map_zero]; exact zero_mem _)
    (S₀ := Set.Iio 0) (S₁ := Set.Ici 0)
    (fun a ha b hb => by simp only [Set.mem_Iio, Set.mem_Ici] at *; omega) hl₃ hl₂
  let f : N →+ ((Fin j → m) → N) :=
    { toFun := fun n r => (∏ i, (r i : A)) • n
      map_zero' := funext fun r => smul_zero _
      map_add' := fun n n' => funext fun r => smul_add _ _ _ }
  have hf : ∀ n, f (lieHom N ξ n) = slotDerivation (lieHom N ξ) D (f n) := fun n => by
    ext r
    rw [slotDerivation_apply]
    change (∏ i, (r i : A)) • ⁅ξ, n⁆ = _
    rw [← lie_prod_smul]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => congrArg (· • n) ?_)
    exact Finset.prod_congr rfl fun i' _ =>
      (Function.apply_update (fun _ (x : m) => (x : A)) r i (D (r i)) i').symm
  have hprod : ∀ (i : Fin j) (r : Fin j → m) (y : m),
      ∏ i', ((Function.update r i y i' : m) : A) = y * ∏ i' ∈ Finset.univ \ {i}, (r i' : A) :=
    fun i r y => by
      rw [← Finset.prod_update_of_mem (Finset.mem_univ i) (fun i => (r i : A)) (y : A)]
      exact Finset.prod_congr rfl fun i' _ =>
        Function.apply_update (fun _ (x : m) => (x : A)) r i y i'
  have hmem : ∀ (s : Finset (Fin j)) (r : Fin j → m), ∏ i ∈ s, (r i : A) ∈ m ^ s.card :=
    fun s r => by
      have := Ideal.prod_mem_prod (s := s) (I := fun _ => m) (x := fun i => (r i : A))
        fun i _ => (r i).2
      rwa [Finset.prod_const] at this
  have hcoe : ∀ (l : List ℤ) (r : m), ((applyRoots D l r : m) : A) = applyRoots (lieHom A ξ) l r :=
    fun l r => map_applyRoots (f := m.toAddSubgroup.subtype) (fun _ => rfl) l r
  refine ⟨l, hl, fun n hn => mem_powerTorsion_of_prod fun r => ?_⟩
  have hn' : ∀ a ∈ m ^ (j + 1), a • n = 0 := fun a ha =>
    (Submodule.mem_torsionBySet_iff _ _).1 hn ⟨a, ha⟩
  refine (congrFun (map_applyRoots hf l n) r).trans (h (f n) (fun i x y z => ?_) (fun x => ?_)
    (fun i x => ?_) r)
  · change (∏ i', ((Function.update x i (y + z) i' : m) : A)) • n =
      (∏ i', ((Function.update x i y i' : m) : A)) • n +
        (∏ i', ((Function.update x i z i' : m) : A)) • n
    rw [hprod, hprod, hprod, ← add_smul, ← add_mul]
    rfl
  · refine h₃ _ ((Submodule.mem_torsionBySet_iff _ _).2 ?_)
    rintro ⟨a, ha⟩
    change a • (∏ i, (x i : A)) • n = 0
    rw [smul_smul]
    refine hn' _ ?_
    rw [pow_succ']
    refine Ideal.mul_mem_mul (by simpa using ha) ?_
    simpa using hmem Finset.univ x
  · change (∏ i', ((Function.update x i _ i' : m) : A)) • n = 0
    rw [hprod, hcoe]
    refine hn' _ ?_
    have hc : (Finset.univ \ {i} : Finset (Fin j)).card + 2 = j + 1 := by
      rw [Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]
      have := i.pos
      omega
    rw [← hc, add_comm, pow_add]
    exact Ideal.mul_mem_mul (h₂ _ (x i).2) (hmem _ x)

/-- **The Lie derivative has negative roots on forms**, when its roots are at least zero on
`L / m L` and the conormal module and negative on what the ideal kills. -/
theorem hasRoots_lieDeriv (hξ : ∀ a : A, ⁅ξ, a⁆ ∈ m) {l₁ l₂ l₃ : List ℤ}
    (hl₁ : ∀ a ∈ l₁, 0 ≤ a) (hl₂ : ∀ a ∈ l₂, 0 ≤ a) (hl₃ : ∀ a ∈ l₃, a < 0)
    (h₁ : ∀ x : L, applyRoots (lieHom L ξ) l₁ x ∈ m • (⊤ : Submodule A L))
    (h₂ : ∀ r ∈ m, applyRoots (lieHom A ξ) l₂ r ∈ m ^ 2)
    (h₃ : ∀ n ∈ powerTorsion m N 1, applyRoots (lieHom N ξ) l₃ n = 0) {p j : ℕ}
    {θ : L [⋀^Fin p]→ₗ[A] N} (hθ : θ ∈ formsInto p (powerTorsion m N j)) :
    HasRoots ⊥ (Set.Iio 0) (lieDeriv p ξ) θ := by
  induction j generalizing θ with
  | zero =>
    refine .mem (AddSubgroup.mem_bot.2 (AlternatingMap.ext fun x => ?_))
    have := (Submodule.mem_torsionBySet_iff _ _).1 (hθ x) ⟨1, by simp⟩
    simpa using this
  | succ j ih =>
    obtain ⟨l₀, hl₀, h₀⟩ := exists_applyRoots_torsion hξ hl₂ hl₃ h₂ h₃ j
    obtain ⟨l, hl, h⟩ := exists_applyRoots_slotDerivation (ι := Fin p) (T := lieHom N ξ)
      (lieHom L ξ) (W := (powerTorsion m N j).toAddSubgroup)
      (fun n hn => lie_mem_powerTorsion hξ hn) (S₀ := Set.Iio 0) (S₁ := Set.Ici 0)
      (fun a ha b hb => by simp only [Set.mem_Iio, Set.mem_Ici] at *; omega) hl₀ hl₁
    have hmul : ∀ (x : Fin p → L) (i : Fin p), ∀ y ∈ m • (⊤ : Submodule A L),
        θ (Function.update x i y) ∈ powerTorsion m N j := fun x i y hy => by
      refine Submodule.smul_induction_on hy (fun a ha y _ => ?_) fun y z hy hz => ?_
      · rw [θ.map_update_smul, Submodule.mem_torsionBySet_iff]
        rintro ⟨r, hr⟩
        change r • a • _ = 0
        rw [smul_smul]
        exact (Submodule.mem_torsionBySet_iff _ _).1 (hθ _)
          ⟨r * a, by rw [pow_succ]; exact Ideal.mul_mem_mul hr ha⟩
      · rw [θ.map_update_add]
        exact add_mem hy hz
    let f : (L [⋀^Fin p]→ₗ[A] N) →+ ((Fin p → L) → N) :=
      { toFun := fun θ => θ
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hf : ∀ η, f (lieDeriv p ξ η) = slotDerivation (lieHom N ξ) (lieHom L ξ) (f η) :=
      fun η => funext fun x => (lieDeriv_apply ξ p η x).trans
        (slotDerivation_apply (lieHom N ξ) (lieHom L ξ) (f η) x).symm
    refine (hasRoots_of_applyRoots_mem (W := formsInto p (powerTorsion m N j)) hl
      fun x => ?_).trans fun η hη => ih hη
    have key := h θ (fun i x y z => θ.map_update_add x i y z) (fun x => h₀ _ (hθ x))
      (fun i x => hmul x i _ (h₁ _)) x
    change f (applyRoots (lieDeriv p ξ) l θ) x ∈ _
    rw [map_applyRoots hf]
    exact key

omit [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N]
  [IsFlatConnection A L N] [LieRing L] in
theorem monotone_powerTorsion : Monotone (powerTorsion m N) := fun _ _ h =>
  Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.pow_le_pow_right h)

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N] in
/-- If an increasing sequence of submodules exhausts `N`, one of them contains all values of a form
on a finitely generated module. -/
theorem exists_mem_formsInto [Module.Finite A L] {N' : ℕ → Submodule A N} (hmono : Monotone N')
    (hN : ∀ n : N, ∃ j, n ∈ N' j) {p : ℕ} (θ : L [⋀^Fin p]→ₗ[A] N) :
    ∃ j, θ ∈ formsInto p (N' j) := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' A L
  choose J hJ using hN
  let e := Pi.basisFun A (Fin r)
  let j := Finset.univ.sup fun t : Fin p → Fin r => J (θ fun i => f (e (t i)))
  have h0 : (N' j).mkQ.compMultilinearMap
      (θ.toMultilinearMap.compLinearMap fun _ => f) = 0 := by
    refine Module.Basis.ext_multilinear (fun _ => e) fun t => ?_
    exact (Submodule.Quotient.mk_eq_zero _).2 (hmono (Finset.le_sup (Finset.mem_univ t)) (hJ _))
  refine ⟨j, fun x => ?_⟩
  choose y hy using fun i => hf (x i)
  have := DFunLike.congr_fun h0 y
  have h1 : θ (fun i => f (y i)) ∈ N' j := (Submodule.Quotient.mk_eq_zero _).1 this
  rwa [funext hy] at h1

/-- **The Chevalley–Eilenberg complex is exact, uniformly in the filtration**: if the roots of
`ξ` are at least zero on `L / m L` and the conormal module and negative on what the ideal `m` kills,
then a closed form whose values the `j`-th power of `m` kills is the differential of such a form,
and a closed form of degree zero vanishes. -/
theorem exists_diff_eq_of_weights [Algebra ℚ A] [Module.Finite A L]
    (hN : ∀ n : N, ∃ j, n ∈ powerTorsion m N j) (hξ : ∀ a : A, ⁅ξ, a⁆ ∈ m) {l₁ l₂ l₃ : List ℤ}
    (hl₁ : ∀ a ∈ l₁, 0 ≤ a) (hl₂ : ∀ a ∈ l₂, 0 ≤ a) (hl₃ : ∀ a ∈ l₃, a < 0)
    (h₁ : ∀ x : L, applyRoots (lieHom L ξ) l₁ x ∈ m • (⊤ : Submodule A L))
    (h₂ : ∀ r ∈ m, applyRoots (lieHom A ξ) l₂ r ∈ m ^ 2)
    (h₃ : ∀ n ∈ powerTorsion m N 1, applyRoots (lieHom N ξ) l₃ n = 0) :
    (∀ θ : L [⋀^Fin 0]→ₗ[A] N, diff 0 θ = 0 → θ = 0) ∧
      ∀ (p j : ℕ), ∀ θ ∈ formsInto (L := L) (p + 1) (powerTorsion m N j), diff (p + 1) θ = 0 →
        ∃ θ' ∈ formsInto p (powerTorsion m N j), diff p θ' = θ := by
  let (p : ℕ) : Module ℚ (L [⋀^Fin p]→ₗ[A] N) := Module.compHom _ (algebraMap ℚ A)
  have hinj : ∀ p, Function.Injective (lieDeriv (A := A) (N := N) p ξ) := fun p =>
    injective_of_hasRoots (S := Set.Iio 0) (by simp) fun θ =>
      hasRoots_lieDeriv hξ hl₁ hl₂ hl₃ h₁ h₂ h₃
        (exists_mem_formsInto monotone_powerTorsion hN θ).choose_spec
  refine ⟨fun θ => eq_zero_of_diff_eq_zero (hinj 0), fun p j θ hθ =>
    exists_diff_eq hinj (fun p θ hθ => ?_) hθ⟩
  let V : Submodule ℚ (L [⋀^Fin p]→ₗ[A] N) :=
    { formsInto p (powerTorsion m N j) with
      smul_mem' := fun q θ hθ x => (powerTorsion m N j).smul_mem (algebraMap ℚ A q) (hθ x) }
  exact exists_map_eq_of_hasRoots (S := Set.Iio 0) (by simp) V
    (fun θ hθ x => by
      rw [lieDeriv_apply]
      exact sub_mem (lie_mem_powerTorsion hξ (hθ x)) (sum_mem fun i _ => hθ _))
    (hasRoots_lieDeriv hξ hl₁ hl₂ hl₃ h₁ h₂ h₃ hθ) hθ

end SatakeTheory.CoarseFunctor.Point
