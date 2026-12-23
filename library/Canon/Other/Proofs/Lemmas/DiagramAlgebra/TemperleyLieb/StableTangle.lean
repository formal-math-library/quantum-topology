import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Monoidal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandShift
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Stable Temperley–Lieb tangles

Morphisms of the Temperley–Lieb category that differ by strands added on the right are identified.
Stacking, the right factor first, makes the resulting module an algebra, in which a strand put on
the left, the cup and the cap satisfy the relations of an algebra with a shift, over any ring and
for any loop value.

## Main definitions

* `Canon.TL.StableTangle`: the algebra;
* `Canon.TL.stableOf`: the stable tangle of a morphism;
* `Canon.TL.stableStrands`: its shift, cup and cap.

## Main results

* `Canon.TL.stableOf_comp`, `Canon.TL.sh_stableOf`
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory PlanarMatching

namespace TL

variable {R : Type u} [CommRing R] {δ : R} {n m k p N M P : ℕ}

/-- A morphism between equal numbers of points. -/
def castHom (hn : n = N) (hm : m = M) :
    (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[R] (TLCat.of δ N ⟶ TLCat.of δ M) where
  toFun f := eqToHom (of_congr hn.symm) ≫ f ≫ eqToHom (of_congr hm)
  map_add' f g := by simp
  map_smul' a f := by simp

theorem castHom_rfl (f : TLCat.of δ n ⟶ TLCat.of δ m) : castHom rfl rfl f = f := by
  simp [castHom]

/-- A morphism with `k` strands on its right. -/
def padRight (k : ℕ) (hN : n + k = N) (hM : m + k = M) :
    (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[R] (TLCat.of δ N ⟶ TLCat.of δ M) :=
  castHom hN hM ∘ₗ (tensorHomBilin (δ := δ)).flip (𝟙 (TLCat.of δ k))

theorem padRight_apply (hN : n + k = N) (hM : m + k = M) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    padRight k hN hM f = castHom hN hM (tensorHom δ f (𝟙 (TLCat.of δ k))) := by
  simp [padRight, tensorHom_eq]

theorem padRight_zero (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    padRight 0 (add_zero n) (add_zero m) f = f := by
  rw [padRight_apply, tensorHom_id_zero]
  simp [castHom]

theorem padRight_padRight {k l : ℕ} {N' M' : ℕ} (hN : n + k = N) (hM : m + k = M)
    (hN' : N + l = N') (hM' : M + l = M') (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    padRight l hN' hM' (padRight k hN hM f) = padRight (k + l) (by omega) (by omega) f := by
  subst hN hM hN' hM'
  rw [padRight_apply, padRight_apply, padRight_apply, castHom_rfl, castHom_rfl, tensorHom_assoc,
    tensorHom_id_id]
  rfl

theorem padRight_comp {l : TLCat.of δ m ⟶ TLCat.of δ p} (hN : n + k = N) (hM : m + k = M)
    (hP : p + k = P) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    padRight k hN hP (f ≫ l) = padRight k hN hM f ≫ padRight k hM hP l := by
  subst hN hM hP
  simp [padRight_apply, castHom_rfl, tensorHom_comp]

theorem padRight_id (hN : n + k = N) : padRight k hN hN (𝟙 (TLCat.of δ n)) = 𝟙 _ := by
  subst hN
  simp [padRight_apply, castHom_rfl, tensorHom_id_id]

variable (δ)

/-- All morphisms, by their numbers of points. -/
abbrev TangleSum : Type u :=
  DirectSum (ℕ × ℕ) fun x => (TLCat.of δ x.1 ⟶ TLCat.of δ x.2)

/-- The differences of morphisms and the same morphisms with one more strand on the right. -/
def stableRelations : Submodule R (TangleSum δ) :=
  Submodule.span R {z | ∃ (n m : ℕ) (f : TLCat.of δ n ⟶ TLCat.of δ m),
    z = DirectSum.lof R _ (fun x => (TLCat.of δ x.1 ⟶ TLCat.of δ x.2)) (n + 1, m + 1)
        (tensorHom δ f (𝟙 (TLCat.of δ 1))) -
      DirectSum.lof R _ (fun x => (TLCat.of δ x.1 ⟶ TLCat.of δ x.2)) (n, m) f}

/-- Morphisms up to strands added on the right. -/
def StableTangle : Type u := TangleSum δ ⧸ stableRelations δ

instance : AddCommGroup (StableTangle δ) :=
  inferInstanceAs (AddCommGroup (TangleSum δ ⧸ stableRelations δ))

instance : Module R (StableTangle δ) :=
  inferInstanceAs (Module R (TangleSum δ ⧸ stableRelations δ))

variable {δ}

/-- The stable tangle of a morphism. -/
def stableOf : (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[R] StableTangle δ :=
  (stableRelations δ).mkQ ∘ₗ
    DirectSum.lof R (ℕ × ℕ) (fun x => (TLCat.of δ x.1 ⟶ TLCat.of δ x.2)) (n, m)

theorem stableOf_tensorHom_one (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    stableOf (tensorHom δ f (𝟙 (TLCat.of δ 1))) = stableOf f :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨n, m, f, rfl⟩)

@[simp] theorem stableOf_castHom (hn : n = N) (hm : m = M) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    stableOf (castHom hn hm f) = stableOf f := by
  subst hn hm
  rw [castHom_rfl]

theorem stableOf_padRight (hN : n + k = N) (hM : m + k = M) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    stableOf (padRight k hN hM f) = stableOf f := by
  induction k generalizing N M with
  | zero =>
    subst hN hM
    rw [show padRight 0 rfl rfl f = f from padRight_zero f]
  | succ k ih =>
    rw [← padRight_padRight rfl rfl (l := 1) (by omega) (by omega) (f := f) (k := k),
      padRight_apply, stableOf_castHom, stableOf_tensorHom_one]
    exact ih rfl rfl

/-- A property of all stable tangles holds if it holds on those of morphisms and is additive. -/
theorem stable_induction {motive : StableTangle δ → Prop}
    (of : ∀ n m (f : TLCat.of δ n ⟶ TLCat.of δ m), motive (stableOf f))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y)) (x : StableTangle δ) :
    motive x := by
  obtain ⟨z, rfl⟩ := (stableRelations δ).mkQ_surjective x
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero
  | of i f => exact of i.1 i.2 f
  | add z w hz hw => rw [map_add]; exact add _ _ hz hw

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- A family of maps unchanged by a strand on the right, as a map of stable tangles. -/
def stableLift (φ : ∀ n m, (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[R] V)
    (hφ : ∀ n m f, φ (n + 1) (m + 1) (tensorHom δ f (𝟙 (TLCat.of δ 1))) = φ n m f) :
    StableTangle δ →ₗ[R] V :=
  (stableRelations δ).liftQ (DirectSum.toModule R (ℕ × ℕ) V fun x => φ x.1 x.2) (by
    rw [stableRelations, Submodule.span_le]
    rintro _ ⟨n, m, f, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, DirectSum.toModule_lof]
    exact sub_eq_zero.2 (hφ n m f))

@[simp] theorem stableLift_stableOf (φ : ∀ n m, (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[R] V)
    (hφ : ∀ n m f, φ (n + 1) (m + 1) (tensorHom δ f (𝟙 (TLCat.of δ 1))) = φ n m f)
    (f : TLCat.of δ n ⟶ TLCat.of δ m) : stableLift φ hφ (stableOf f) = φ n m f :=
  DirectSum.toModule_lof R (M := fun x : ℕ × ℕ => (TLCat.of δ x.1 ⟶ TLCat.of δ x.2))
    (φ := fun x => φ x.1 x.2) (n, m) f

/-! ### Stacking -/

/-- Stacking at a common number of strands in the middle. -/
def stackAt {n m p q : ℕ} (k l : ℕ) (h : p + l = m + k) :
    (TLCat.of δ p ⟶ TLCat.of δ q) →ₗ[R] (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[R] StableTangle δ :=
  LinearMap.mk₂ R
    (fun g f => stableOf (padRight k rfl rfl f ≫ padRight l h rfl g))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem stackAt_apply {n m p q : ℕ} {k l : ℕ} (h : p + l = m + k) {N M Q : ℕ} (hN : n + k = N)
    (hM : m + k = M) (hM' : p + l = M) (hQ : q + l = Q) (g : TLCat.of δ p ⟶ TLCat.of δ q)
    (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    stackAt k l h g f = stableOf (padRight k hN hM f ≫ padRight l hM' hQ g) := by
  subst hN hM hQ
  rfl

theorem stackAt_eq {n m p q : ℕ} {k l k' l' : ℕ} (h : p + l = m + k) (h' : p + l' = m + k')
    (g : TLCat.of δ p ⟶ TLCat.of δ q) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    stackAt k l h g f = stackAt k' l' h' g f := by
  suffices ∀ {k l k' l' : ℕ} (h : p + l = m + k) (h' : p + l' = m + k'), k ≤ k' →
      stackAt k l h g f = stackAt k' l' h' g f by
    rcases le_total k k' with hk | hk
    exacts [this h h' hk, (this h' h hk).symm]
  intro k l k' l' h h' hk
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + d := ⟨k' - k, by omega⟩
  obtain rfl : l' = l + d := by omega
  rw [stackAt_apply h rfl rfl h rfl, stackAt_apply h' rfl rfl h' rfl,
    ← stableOf_padRight (k := d) (add_assoc n k d) (add_assoc q l d),
    padRight_comp (add_assoc n k d) (add_assoc m k d) (add_assoc q l d), padRight_padRight,
    padRight_padRight]

theorem tensorHom_one_eq_padRight (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    tensorHom δ f (𝟙 (TLCat.of δ 1)) = padRight 1 rfl rfl f := by
  rw [padRight_apply, castHom_rfl]

theorem stackAt_padRight_right {n m p q k l : ℕ} (h : p + l = m + 1 + k)
    (g : TLCat.of δ p ⟶ TLCat.of δ q) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    stackAt k l h g (tensorHom δ f (𝟙 (TLCat.of δ 1))) =
      stackAt (1 + k) l (h.trans (add_assoc m 1 k)) g f := by
  rw [stackAt_apply h rfl rfl h rfl, tensorHom_one_eq_padRight, padRight_padRight,
    stackAt_apply _ (add_assoc n 1 k).symm (add_assoc m 1 k).symm h rfl]

theorem stackAt_padRight_left {n m p q k l : ℕ} (h : p + 1 + l = m + k)
    (g : TLCat.of δ p ⟶ TLCat.of δ q) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    stackAt k l h (tensorHom δ g (𝟙 (TLCat.of δ 1))) f =
      stackAt k (1 + l) ((add_assoc p 1 l).symm.trans h) g f := by
  rw [stackAt_apply h rfl rfl h rfl, tensorHom_one_eq_padRight, padRight_padRight,
    stackAt_apply _ rfl rfl ((add_assoc p 1 l).symm.trans h) (add_assoc q 1 l).symm]

variable (δ)

/-- Stacking one stable tangle over a morphism. -/
def stackOver (p q : ℕ) :
    (TLCat.of δ p ⟶ TLCat.of δ q) →ₗ[R] StableTangle δ →ₗ[R] StableTangle δ :=
  LinearMap.flip (stableLift (fun n m =>
      LinearMap.flip (stackAt (n := n) (m := m) (q := q) (max m p - m) (max m p - p) (by omega)))
    fun n m f => LinearMap.ext fun g => by
      simp only [LinearMap.flip_apply, stackAt_padRight_right]
      exact stackAt_eq _ _ g f)

/-- Stacking stable tangles, the second first. -/
def stableMul : StableTangle δ →ₗ[R] StableTangle δ →ₗ[R] StableTangle δ :=
  stableLift (stackOver δ) fun p q g => LinearMap.ext fun x => by
    induction x using stable_induction with
    | of n m f =>
      simp only [stackOver, LinearMap.flip_apply, stableLift_stableOf, stackAt_padRight_left]
      exact stackAt_eq _ _ g f
    | zero => simp
    | add x y hx hy => simp [hx, hy]

variable {δ}

theorem stableMul_stableOf {k l : ℕ} (h : m + k = M) (h' : p + l = M) {q : ℕ} (hN : n + k = N)
    (hQ : q + l = P) (g : TLCat.of δ p ⟶ TLCat.of δ q) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    stableMul δ (stableOf g) (stableOf f) =
      stableOf (padRight k hN h f ≫ padRight l h' hQ g) := by
  have h'' : p + l = m + k := h'.trans h.symm
  rw [stableMul, stableLift_stableOf, stackOver, LinearMap.flip_apply, stableLift_stableOf,
    LinearMap.flip_apply, stackAt_eq _ h'' g f, stackAt_apply h'' hN h h' hQ]

/-- Composites are stacked. -/
theorem stableOf_comp (f : TLCat.of δ n ⟶ TLCat.of δ m) (g : TLCat.of δ m ⟶ TLCat.of δ p) :
    stableMul δ (stableOf g) (stableOf f) = stableOf (f ≫ g) := by
  rw [stableMul_stableOf (k := 0) (l := 0) (add_zero m) (add_zero m) (add_zero n) (add_zero p),
    padRight_zero, padRight_zero]

/-- The stable tangle of no strands is a unit. -/
theorem stableMul_one (x : StableTangle δ) :
    stableMul δ x (stableOf (𝟙 (TLCat.of δ 0))) = x ∧
      stableMul δ (stableOf (𝟙 (TLCat.of δ 0))) x = x := by
  induction x using stable_induction with
  | of n m f =>
    constructor
    · rw [stableMul_stableOf (k := n) (l := 0) (zero_add n) (add_zero n) (zero_add n) (add_zero m),
        padRight_id, Category.id_comp, stableOf_padRight]
    · rw [stableMul_stableOf (k := 0) (l := m) (add_zero m) (zero_add m) (add_zero n) (zero_add m),
        padRight_id, Category.comp_id, stableOf_padRight]
  | zero => simp
  | add x y hx hy => simp [hx.1, hx.2, hy.1, hy.2]

theorem stableMul_assoc (x y z : StableTangle δ) :
    stableMul δ (stableMul δ x y) z = stableMul δ x (stableMul δ y z) := by
  induction x using stable_induction with
  | of a b h =>
    induction y using stable_induction with
    | of p q g =>
      induction z using stable_induction with
      | of n m f =>
        obtain ⟨M, hM, hM'⟩ : ∃ M, max m p ≤ M ∧ a ≤ q + (M - p) :=
          ⟨max m p + a, by omega, by omega⟩
        set k := M - m
        set l := M - p
        set Q := q + l
        rw [stableMul_stableOf (k := l) (l := Q - a) (rfl : q + l = Q) (by omega)
            (show p + l = M by omega) rfl,
          stableMul_stableOf (k := k) (l := 0) (show m + k = M by omega) (add_zero M)
            (rfl : n + k = _) (add_zero _), padRight_zero,
          stableMul_stableOf (k := k) (l := l) (show m + k = M by omega) (show p + l = M by omega)
            (rfl : n + k = _) (rfl : q + l = _),
          stableMul_stableOf (k := 0) (l := Q - a) (add_zero Q) (show a + (Q - a) = Q by omega)
            (add_zero _) rfl, padRight_zero, Category.assoc]
      | zero => simp
      | add x y hx hy => simp [hx, hy]
    | zero => simp
    | add x y hx hy => simp [hx, hy]
  | zero => simp
  | add x y hx hy => simp [hx, hy]

instance : Ring (StableTangle δ) :=
  { (inferInstance : AddCommGroup (StableTangle δ)) with
    mul := fun x y => stableMul δ x y
    one := stableOf (𝟙 (TLCat.of δ 0))
    mul_assoc := stableMul_assoc
    one_mul := fun x => (stableMul_one x).2
    mul_one := fun x => (stableMul_one x).1
    left_distrib := fun x y z => map_add (stableMul δ x) y z
    right_distrib := fun x y z => LinearMap.map_add₂ (stableMul δ) x y z
    zero_mul := fun x => LinearMap.map_zero₂ (stableMul δ) x
    mul_zero := fun x => map_zero (stableMul δ x) }

instance : Algebra R (StableTangle δ) :=
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (stableMul δ) r x y)
    fun r x y => map_smul (stableMul δ x) r y

theorem stableTangle_mul_def (x y : StableTangle δ) : x * y = stableMul δ x y := rfl

theorem stableTangle_one_def : (1 : StableTangle δ) = stableOf (𝟙 (TLCat.of δ 0)) := rfl

/-- Composites go to products, the right factor first. -/
theorem stableOf_mul (f : TLCat.of δ n ⟶ TLCat.of δ m) (g : TLCat.of δ m ⟶ TLCat.of δ p) :
    stableOf g * stableOf f = stableOf (f ≫ g) :=
  stableOf_comp f g

theorem stableOf_id (n : ℕ) : stableOf (𝟙 (TLCat.of δ n)) = (1 : StableTangle δ) := by
  rw [stableTangle_one_def, ← stableOf_padRight (zero_add n) (zero_add n) (𝟙 _), padRight_id]

/-! ### A strand on the left -/

/-- A morphism with a strand on its left. -/
def padLeft : (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[R] (TLCat.of δ (1 + n) ⟶ TLCat.of δ (1 + m)) :=
  (tensorHomBilin (δ := δ)) (𝟙 (TLCat.of δ 1))

theorem padLeft_apply (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    padLeft f = tensorHom δ (𝟙 (TLCat.of δ 1)) f := (tensorHom_eq _ _).symm

theorem padLeft_padRight (hN : n + k = N) (hM : m + k = M) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    padLeft (padRight k hN hM f) = padRight k (by omega) (by omega) (padLeft f) := by
  subst hN hM
  rw [padRight_apply, padLeft_apply, castHom_rfl, padRight_apply, padLeft_apply, tensorHom_assoc]
  simp [castHom]

variable (δ)

/-- The shift of stable tangles. -/
def stableShift : StableTangle δ →ₗ[R] StableTangle δ :=
  stableLift (fun _ _ => stableOf ∘ₗ padLeft) fun n m f => by
    simp only [LinearMap.comp_apply]
    rw [tensorHom_one_eq_padRight, padLeft_padRight, stableOf_padRight]

variable {δ}

theorem stableShift_mul (x y : StableTangle δ) :
    stableShift δ (x * y) = stableShift δ x * stableShift δ y := by
  simp only [stableTangle_mul_def]
  induction x using stable_induction with
  | of p q g =>
    induction y using stable_induction with
    | of n m f =>
      rw [stableMul_stableOf (k := p) (l := m) (add_comm m p) rfl (rfl : n + p = _) rfl]
      simp only [stableShift, stableLift_stableOf, LinearMap.comp_apply]
      rw [stableMul_stableOf (k := p) (l := m) (show 1 + m + p = 1 + (p + m) by omega)
        (show 1 + p + m = 1 + (p + m) by omega) (show 1 + n + p = 1 + (n + p) by omega)
        (show 1 + q + m = 1 + (q + m) by omega), ← padLeft_padRight rfl (add_comm m p),
        ← padLeft_padRight rfl rfl, padLeft_apply, padLeft_apply, padLeft_apply, tensorHom_comp,
        Category.id_comp]
    | zero => simp
    | add x y hx hy => simp [hx, hy]
  | zero => simp
  | add x y hx hy => simp [hx, hy]

theorem castHom_diagram (hn : n = N) (hm : m = M) (D : PlanarMatching n m) :
    castHom hn hm (diagram δ D) = diagram δ (D.cast hn hm) :=
  (diagram_cast hn hm D).symm

theorem stableOf_id_zero_tensorHom (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    stableOf (tensorHom δ (𝟙 (TLCat.of δ 0)) f) = stableOf f := by
  rw [id_zero_tensorHom]
  exact stableOf_castHom (zero_add n).symm (zero_add m).symm f

theorem stableShift_stableShift (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    stableShift δ (stableShift δ (stableOf f)) =
      stableOf (tensorHom δ (𝟙 (TLCat.of δ (1 + 1))) f) := by
  simp only [stableShift, stableLift_stableOf, LinearMap.comp_apply, padLeft_apply]
  rw [← tensorHom_id_id, tensorHom_assoc]
  exact (stableOf_castHom (add_assoc 1 1 n).symm (add_assoc 1 1 m).symm _).symm

variable (δ)

/-- A strand on the left, the cup and the cap of stable tangles. -/
def stableStrands : StrandShift δ (StableTangle δ) where
  shift := AlgHom.ofLinearMap (stableShift δ) (by
    rw [stableTangle_one_def, stableShift, stableLift_stableOf, LinearMap.comp_apply,
      padLeft_apply, tensorHom_id_id, stableOf_id, stableTangle_one_def]) stableShift_mul
  cup := stableOf (diagram δ (nestedCup 1))
  cap := stableOf (diagram δ (nestedCap 1))
  cap_mul_cup := by
    rw [stableOf_mul]
    have h : diagram δ (nestedCup 1) ≫ diagram δ (nestedCap 1) = δ • 𝟙 (TLCat.of δ 0) := by
      rw [diagram_comp, show nestedCap 1 = (PlanarMatching.id 1).bend by rw [bend, tensor_id, PlanarMatching.id_comp],
        nestedCup_comp_bend, loopCount_nestedCup_bend, diagram_id]
      have := closureTrace_diagram (δ := δ) (PlanarMatching.id 1)
      rw [diagram_id, closureTrace_id, pow_one] at this
      rw [← this]
    rw [h, map_smul, stableOf_id]
  cap_mul_shift_cup := by
    rw [stableTangle_mul_def, AlgHom.ofLinearMap_apply]
    obtain ⟨h, hl⟩ := id_tensor_nestedCup_comp 1
    rw [stableShift, stableLift_stableOf, LinearMap.comp_apply, padLeft_apply,
      stableMul_stableOf (k := 0) (l := 1) (add_zero _) (show 1 + 1 + 1 = 1 + (1 + 1) from rfl)
        (add_zero _) (rfl : 0 + 1 = _), padRight_zero, padRight_apply, tensorHom_id_diagram,
      tensorHom_diagram_id, castHom_diagram, diagram_comp, hl, h, pow_zero, one_smul,
      ← castHom_diagram, diagram_id, stableOf_castHom, stableOf_id]
  shift_cap_mul_cup := by
    rw [stableTangle_mul_def, AlgHom.ofLinearMap_apply]
    obtain ⟨h, hl⟩ := nestedCup_tensor_id_comp 1
    rw [stableShift, stableLift_stableOf, LinearMap.comp_apply, padLeft_apply,
      stableMul_stableOf (k := 1) (l := 0) (rfl : 1 + 1 + 1 = _) (add_zero _) (rfl : 0 + 1 = _)
        (add_zero _), padRight_zero, padRight_apply, tensorHom_id_diagram, tensorHom_diagram_id,
      castHom_diagram, diagram_comp]
    obtain ⟨e, el⟩ := comp_cast_eq ((nestedCup 1).tensor (PlanarMatching.id 1))
      ((PlanarMatching.id 1).tensor (nestedCap 1)) (rfl : 0 + 1 = 0 + 1) (add_assoc 1 1 1)
      (rfl : 1 + 0 = 1 + 0)
    erw [e, el, hl, h]
    rw [pow_zero, one_smul, ← castHom_diagram rfl rfl, ← castHom_diagram, diagram_id,
      stableOf_castHom, stableOf_castHom, stableOf_id]
  shift_shift_mul_cup g := by
    simp only [stableTangle_mul_def, AlgHom.ofLinearMap_apply]
    induction g using stable_induction with
    | of n m f =>
      rw [stableShift_stableShift, ← stableOf_id_zero_tensorHom f,
        stableMul_stableOf (k := n) (l := 0) (rfl : 1 + 1 + n = _) (add_zero _) rfl (add_zero _),
        padRight_zero, padRight_apply, castHom_rfl, tensorHom_comp, Category.comp_id,
        Category.id_comp,
        stableMul_stableOf (k := 0) (l := m) (add_zero _) (rfl : 0 + m = _) (add_zero _) rfl,
        padRight_zero, padRight_apply, castHom_rfl, tensorHom_comp, Category.id_comp,
        Category.comp_id]
    | zero => simp
    | add x y hx hy => simp [hx, hy]
  cap_mul_shift_shift g := by
    simp only [stableTangle_mul_def, AlgHom.ofLinearMap_apply]
    induction g using stable_induction with
    | of n m f =>
      rw [stableShift_stableShift, ← stableOf_id_zero_tensorHom f,
        stableMul_stableOf (k := 0) (l := m) (add_zero _) (rfl : 1 + 1 + m = _) (add_zero _) rfl,
        padRight_zero, padRight_apply, castHom_rfl, tensorHom_comp, Category.comp_id,
        Category.id_comp,
        stableMul_stableOf (k := n) (l := 0) (rfl : 0 + n = _) (add_zero _) rfl (add_zero _),
        padRight_zero, padRight_apply, castHom_rfl, tensorHom_comp, Category.id_comp,
        Category.comp_id]
    | zero => simp
    | add x y hx hy => simp [hx, hy]

variable {δ}

/-- Strands on the left of a stable tangle. -/
theorem sh_stableOf (i : ℕ) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    (stableStrands δ).sh i (stableOf f) = stableOf (tensorHom δ (𝟙 (TLCat.of δ i)) f) := by
  induction i generalizing n m with
  | zero => rw [stableOf_id_zero_tensorHom]; rfl
  | succ i ih =>
    rw [StrandShift.sh_succ,
      show (stableStrands δ).shift (stableOf f) = stableOf (padLeft f) by
        simp [stableStrands, stableShift],
      ih, padLeft_apply, ← tensorHom_id_id, tensorHom_assoc]
    exact (stableOf_castHom (add_assoc i 1 n).symm (add_assoc i 1 m).symm _).symm

/-! ### Closing the strands on the right -/

/-- The last strand closed round the right. -/
def closeLast (n m : ℕ) :
    (TLCat.of δ (n + 1) ⟶ TLCat.of δ (m + 1)) →ₗ[R] (TLCat.of δ n ⟶ TLCat.of δ m) where
  toFun f := eqToHom (of_congr (add_zero n).symm) ≫
    tensorHom δ (𝟙 (TLCat.of δ n)) (diagram δ (nestedCup 1)) ≫
      castHom (add_assoc n 1 1) (add_assoc m 1 1) (tensorHom δ f (𝟙 (TLCat.of δ 1))) ≫
        tensorHom δ (𝟙 (TLCat.of δ m)) (diagram δ (nestedCap 1)) ≫ eqToHom (of_congr (add_zero m))
  map_add' f g := by simp [add_tensorHom]
  map_smul' a f := by simp [smul_tensorHom]

theorem closeLast_tensorHom_one (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    closeLast n m (tensorHom δ f (𝟙 (TLCat.of δ 1))) = δ • f := by
  show eqToHom _ ≫ _ ≫ castHom _ _ _ ≫ _ ≫ eqToHom _ = _
  rw [tensorHom_assoc, tensorHom_id_id, show castHom (add_assoc n 1 1) (add_assoc m 1 1)
    (eqToHom (of_congr (add_assoc n 1 1)) ≫ tensorHom δ f (𝟙 (TLCat.of δ (1 + 1))) ≫
      eqToHom (of_congr (add_assoc m 1 1).symm)) = tensorHom δ f (𝟙 (TLCat.of δ (1 + 1))) by
      simp [castHom]]
  have h : diagram δ (nestedCup 1) ≫ diagram δ (nestedCap 1) = δ • 𝟙 (TLCat.of δ 0) := by
    rw [diagram_comp, show nestedCap 1 = (PlanarMatching.id 1).bend by
      rw [bend, tensor_id, PlanarMatching.id_comp], nestedCup_comp_bend, loopCount_nestedCup_bend,
      closureCount_id, pow_one, diagram_id]
  rw [← Category.assoc (tensorHom δ f _), tensorHom_comp, ← Category.assoc (tensorHom δ (𝟙 _) _),
    tensorHom_comp, Category.id_comp, Category.id_comp, Category.comp_id, h, tensorHom_smul,
    tensorHom_id_zero]
  simp

theorem closeLast_comp {p : ℕ} (f : TLCat.of δ (n + 1) ⟶ TLCat.of δ (m + 1))
    (h : TLCat.of δ m ⟶ TLCat.of δ p) :
    closeLast n p (f ≫ tensorHom δ h (𝟙 (TLCat.of δ 1))) = closeLast n m f ≫ h := by
  show eqToHom _ ≫ _ ≫ castHom _ _ _ ≫ _ ≫ eqToHom _ =
    (eqToHom _ ≫ _ ≫ castHom _ _ _ ≫ _ ≫ eqToHom _) ≫ h
  rw [← Category.id_comp (𝟙 (TLCat.of δ 1)), ← tensorHom_comp, Category.id_comp, tensorHom_assoc,
    tensorHom_id_id]
  simp only [castHom, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc]
  have key : tensorHom δ h (𝟙 (TLCat.of δ (1 + 1))) ≫
      tensorHom δ (𝟙 (TLCat.of δ p)) (diagram δ (nestedCap 1)) ≫
        eqToHom (of_congr (add_zero p)) =
      tensorHom δ (𝟙 (TLCat.of δ m)) (diagram δ (nestedCap 1)) ≫
        eqToHom (of_congr (add_zero m)) ≫ h := by
    rw [← Category.assoc, tensorHom_comp, Category.id_comp, Category.comp_id,
      show (eqToHom (of_congr (add_zero m)) ≫ h : TLCat.of δ (m + 0) ⟶ TLCat.of δ p) =
        tensorHom δ h (𝟙 (TLCat.of δ 0)) ≫ eqToHom (of_congr (add_zero p)) by
          rw [tensorHom_id_zero]; simp,
      ← Category.assoc (tensorHom δ (𝟙 _) _), tensorHom_comp, Category.id_comp, Category.comp_id]
  simp
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (by simpa using key))

end TL

end Canon
