import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.ClassifyingStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Evaluation

/-!
# The cohomology of the classifying stack of a torus

The cohomology of quotient stacks has inverse images for smooth maps, products with the classes of
characters, and Gysin sequences. These properties determine the cohomology of the classifying stack
of a torus: it vanishes in odd degrees, and a class of even degree is given by its values at the
cocharacters, which are those of a homogeneous polynomial.

## Main definitions

* `WebsterWilliamson.QuotientStack.GysinTheory`: groups with these properties.
* `WebsterWilliamson.QuotientStack.GysinTheory.value`: the value of a class at a cocharacter.

## Main results

* `WebsterWilliamson.QuotientStack.GysinTheory.isPolynomial`: the groups of even degree.
* `WebsterWilliamson.QuotientStack.GysinTheory.subsingleton_odd`: the groups of odd degree.
-/

open CategoryTheory StatementNotions.WebsterWilliamson

noncomputable section

universe w

namespace WebsterWilliamson.QuotientStack

variable (k : Type) [CommRing k] (R : Type) [CommRing R]

/-- Groups of quotient stacks, for a twist and a degree, with inverse images for smooth maps, the
products with the classes of characters, and the Gysin sequences for the line bundles without their
zero sections. -/
structure GysinTheory where
  /-- The group for a twist and a degree. -/
  E : QuotientStack k → ℤ → ℕ → Type w
  [addCommGroup (S : QuotientStack k) (b : ℤ) (a : ℕ) : AddCommGroup (E S b a)]
  [module (S : QuotientStack k) (b : ℤ) (a : ℕ) : Module R (E S b a)]
  /-- The unit. -/
  unit (S : QuotientStack k) (b : ℤ) : E S b 0
  /-- The inverse image for a smooth map. -/
  pull {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) (b : ℤ) (a : ℕ) :
    E T b a →ₗ[R] E S b a
  /-- The product with the class of a character. -/
  mul {S : QuotientStack k} (χ : Character S) {b b' : ℤ} (h : b + 1 = b') (a : ℕ) :
    E S b a →ₗ[R] E S b' (a + 2)
  /-- The Frobenius automorphism. -/
  frobenius (S : QuotientStack k) (b : ℤ) (a : ℕ) : E S b a →ₗ[R] E S b a
  /-- The eigenvalue of the Frobenius automorphism on the unit. -/
  eigenvalue : ℤ → R
  pull_unit {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) (b : ℤ) :
    pull hφ b 0 (unit T b) = unit S b
  frobenius_unit (S : QuotientStack k) (b : ℤ) :
    frobenius S b 0 (unit S b) = eigenvalue b • unit S b
  pull_frobenius {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {b : ℤ} {a : ℕ}
    (x : E T b a) : pull hφ b a (frobenius T b a x) = frobenius S b a (pull hφ b a x)
  mul_frobenius {S : QuotientStack k} (χ : Character S) {b b' : ℤ} (h : b + 1 = b') {a : ℕ}
    (x : E S b a) : mul χ h a (frobenius S b a x) = frobenius S b' (a + 2) (mul χ h a x)
  pull_pull {S T U : QuotientStack k} {φ : Map T U} {θ : Map S T} (hφ : φ.IsSmooth)
    (hθ : θ.IsSmooth) {b : ℤ} {a : ℕ} (x : E U b a) :
    pull hθ b a (pull hφ b a x) = pull (Map.IsSmooth.comp hφ hθ) b a x
  pull_mul {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {χ : Character S}
    {χ' : Character T} {m : ℤ} (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      χ'.value A (φ.onGroup A g) = χ.value A g ^ m) {b b' : ℤ} (h : b + 1 = b') {a : ℕ}
    (x : E T b a) : pull hφ b' (a + 2) (mul χ' h a x) = m • mul χ h a (pull hφ b a x)
  injective_pull {S : QuotientStack k} (χ : Character S) (b : ℤ) {a : ℕ} (ha : a < 2) :
    Function.Injective (pull χ.isSmooth_projection b a)
  exists_mul_eq {S : QuotientStack k} (χ : Character S) {b b' : ℤ} (h : b + 1 = b') {a : ℕ}
    {x : E S b' (a + 2)} (hx : pull χ.isSmooth_projection b' (a + 2) x = 0) :
    ∃ y, mul χ h a y = x
  injective_mul {S : QuotientStack k} (χ : Character S) {b b' : ℤ} (h : b + 1 = b') {a : ℕ}
    (h' : Function.Surjective (pull χ.isSmooth_projection b' (a + 1))) :
    Function.Injective (mul χ h a)
  bijective_smul_unit {S : QuotientStack k} (hS : S.IsPoint) (b : ℤ) :
    Function.Bijective fun c : R ↦ c • unit S b
  subsingleton {S : QuotientStack k} (hS : S.IsPoint) (b : ℤ) {a : ℕ} (ha : a ≠ 0) :
    Subsingleton (E S b a)

namespace GysinTheory

variable {k R} (G : GysinTheory.{w} k R) {S : QuotientStack k}

instance (b : ℤ) (a : ℕ) : AddCommGroup (G.E S b a) := G.addCommGroup S b a

instance (b : ℤ) (a : ℕ) : Module R (G.E S b a) := G.module S b a

section Point

variable (χ : Character S) (h : χ.puncture.IsPoint)

include h

/-- The product with the class of a character is bijective, if the line bundle without its zero
section is a point. -/
theorem bijective_mul {b b' : ℤ} (hb : b + 1 = b') (a : ℕ) :
    Function.Bijective (G.mul χ hb a) := by
  constructor
  · have := G.subsingleton h b' a.succ_ne_zero
    exact G.injective_mul χ hb fun y ↦ ⟨0, Subsingleton.elim _ _⟩
  · have := G.subsingleton h b' (Nat.succ_ne_zero (a + 1))
    exact fun x ↦ G.exists_mul_eq χ hb (Subsingleton.elim _ _)

theorem bijective_smul_unit_of_puncture (b : ℤ) :
    Function.Bijective fun c : R ↦ c • G.unit S b := by
  have key (c : R) : G.pull χ.isSmooth_projection b 0 (c • G.unit S b) = c • G.unit _ b := by
    rw [map_smul, pull_unit]
  refine ⟨fun c d hcd ↦ (G.bijective_smul_unit h b).1 ?_, fun x ↦ ?_⟩
  · dsimp only at hcd ⊢
    rw [← key, hcd, key]
  · obtain ⟨c, hc⟩ := (G.bijective_smul_unit h b).2 (G.pull χ.isSmooth_projection b 0 x)
    exact ⟨c, G.injective_pull χ b two_pos ((key c).trans hc)⟩

end Point

variable (S) in
/-- The group of degree `2 n`. -/
def Even (b : ℤ) (n : ℕ) : Type w := G.E S (b + n) (2 * n)

instance (b : ℤ) (n : ℕ) : AddCommGroup (G.Even S b n) :=
  inferInstanceAs (AddCommGroup (G.E S (b + n) (2 * n)))

instance (b : ℤ) (n : ℕ) : Module R (G.Even S b n) :=
  inferInstanceAs (Module R (G.E S (b + n) (2 * n)))

variable (S) in
/-- The unit. -/
def evenUnit (b : ℤ) : G.Even S b 0 := G.unit S (b + (0 : ℕ))

variable {b : ℤ} {n : ℕ}

/-- The product with the class of a character. -/
def evenMul (χ : Character S) (n : ℕ) : G.Even S b n →ₗ[R] G.Even S b (n + 1) :=
  G.mul χ (by push_cast; ring) (2 * n)

variable {T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)

/-- The inverse image. -/
def evenPull (n : ℕ) : G.Even T b n →ₗ[R] G.Even S b n := G.pull hφ (b + n) (2 * n)

theorem evenPull_evenUnit : G.evenPull hφ 0 (G.evenUnit T b) = G.evenUnit S b :=
  G.pull_unit hφ _

theorem evenPull_evenMul {χ : Character S} {χ' : Character T} {m : ℤ}
    (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      χ'.value A (φ.onGroup A g) = χ.value A g ^ m) (x : G.Even T b n) :
    G.evenPull hφ (n + 1) (G.evenMul χ' n x) = m • G.evenMul χ n (G.evenPull hφ n x) :=
  G.pull_mul hφ hχ _ x

/-- The Frobenius automorphism. -/
def evenFrobenius : G.Even S b n →ₗ[R] G.Even S b n := G.frobenius S (b + n) (2 * n)

/-- The coefficient of the power of the class of a character. -/
def coefficient (θ : Character S) (h : θ.puncture.IsPoint) : ∀ n : ℕ, G.Even S b n ≃ₗ[R] R
  | 0 => (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (G.evenUnit S b))
      (G.bijective_smul_unit_of_puncture θ h _)).symm
  | n + 1 => (LinearEquiv.ofBijective (G.evenMul θ n) (G.bijective_mul θ h _ _)).symm.trans
      (coefficient θ h n)

theorem coefficient_evenUnit (θ : Character S) (h : θ.puncture.IsPoint) :
    G.coefficient θ h 0 (G.evenUnit S b) = 1 :=
  (LinearEquiv.symm_apply_eq _).2 (one_smul R _).symm

theorem coefficient_evenMul (θ : Character S) (h : θ.puncture.IsPoint) (x : G.Even S b n) :
    G.coefficient θ h (n + 1) (G.evenMul θ n x) = G.coefficient θ h n x :=
  congrArg (G.coefficient θ h n) (LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective
    (G.evenMul θ n) (G.bijective_mul θ h _ _)) x)

theorem coefficient_evenFrobenius (θ : Character S) (h : θ.puncture.IsPoint) (x : G.Even S b n) :
    G.coefficient θ h n (G.evenFrobenius x) = G.eigenvalue b * G.coefficient θ h n x := by
  induction n with
  | zero =>
    obtain ⟨c, hc⟩ := (G.bijective_smul_unit_of_puncture θ h _).2 x
    obtain rfl : c • G.evenUnit S b = x := hc
    have e : G.evenFrobenius (G.evenUnit S b) = G.eigenvalue b • G.evenUnit S b :=
      (G.frobenius_unit S _).trans (congrArg (G.eigenvalue · • G.evenUnit S b) (by simp))
    rw [map_smul, e, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  | succ n hn =>
    obtain ⟨x, rfl⟩ : ∃ y, G.evenMul θ n y = x := (G.bijective_mul θ h _ _).2 x
    have e : G.evenMul θ n (G.evenFrobenius x) = G.evenFrobenius (G.evenMul θ n x) :=
      G.mul_frobenius θ _ _
    rw [← e, coefficient_evenMul, coefficient_evenMul, hn]

section Frame

variable {κ : Type} {χ : κ → Character S} {l : Finset κ} (h : IsFrame χ l) (x₀ : S.Points k)

open Classical in
/-- The value of a class at a cocharacter. -/
def value (n : ℕ) (ψ : κ → ℤ) : G.Even S b n →ₗ[R] R :=
  if hψ : ∀ s ∈ l, ψ s = 0 then
    (G.coefficient _ (multiplicativeStack.isPoint_puncture k) n).toLinearMap ∘ₗ
      G.evenPull (h.isSmooth_cocharacter (multiplicativeStack.formallySmooth k) x₀
        (multiplicativeStack.character k) hψ) n
  else 0

section

variable {ψ : κ → ℤ} (hψ : ∀ s ∈ l, ψ s = 0)

include hψ

theorem value_apply (y : G.Even S b n) : G.value h x₀ n ψ y =
    G.coefficient _ (multiplicativeStack.isPoint_puncture k) n
      (G.evenPull (h.isSmooth_cocharacter (multiplicativeStack.formallySmooth k) x₀
        (multiplicativeStack.character k) hψ) n y) := by
  rw [value, dif_pos hψ]
  rfl

theorem value_evenUnit : G.value h x₀ 0 ψ (G.evenUnit S b) = 1 := by
  rw [G.value_apply h x₀ hψ, evenPull_evenUnit, coefficient_evenUnit]

/-- The class of a character has a value at a cocharacter, and the product with it multiplies the
values by this integer. -/
theorem value_evenMul {ξ : Character S} {m : ℤ}
    (hm : ∀ (A : Type) [CommRing A] [Algebra k A] (g : (multiplicativeStack k).Group A),
      ξ.value A (h.onGroup (multiplicativeStack.character k) ψ A g) =
        (multiplicativeStack.character k).value A g ^ m) (y : G.Even S b n) :
    G.value h x₀ (n + 1) ψ (G.evenMul ξ n y) = m * G.value h x₀ n ψ y := by
  rw [G.value_apply h x₀ hψ, G.value_apply h x₀ hψ, G.evenPull_evenMul _ hm, map_zsmul,
    coefficient_evenMul, zsmul_eq_mul]

theorem value_evenMul_coordinate (t : κ) (y : G.Even S b n) :
    G.value h x₀ (n + 1) ψ (G.evenMul (χ t) n y) = ψ t * G.value h x₀ n ψ y :=
  G.value_evenMul h x₀ hψ (fun _ _ _ g ↦ h.value_onGroup _ ψ g t) y

end

theorem value_evenPull [DecidableEq κ] {s : κ} (hs : s ∉ l) {ψ : κ → ℤ}
    (hψ : ∀ t ∈ insert s l, ψ t = 0) (y : G.Even S b n) :
    G.value (h.puncture hs) ((χ s).point x₀ 1) n ψ
      (G.evenPull (χ s).isSmooth_projection n y) = G.value h x₀ n ψ y := by
  rw [G.value_apply (h.puncture hs) _ hψ,
    G.value_apply h x₀ fun t ht ↦ hψ t (Finset.mem_insert_of_mem ht)]
  exact congrArg (G.coefficient _ _ n) (G.pull_pull _ _ y)

variable [Fintype κ]

/-- The groups of even degree are given by the values at the cocharacters, which are those of
homogeneous polynomials. -/
theorem isPolynomial [IsDomain R] [CharZero R] :
    IsPolynomial {ψ | ∀ s ∈ l, ψ s = 0} fun n ψ ↦ G.value (b := b) h x₀ n ψ := by
  classical
  induction hm : lᶜ using Finset.induction_on generalizing S l with
  | empty =>
    have hl (s : κ) : s ∈ l := Finset.notMem_compl.1 (hm ▸ Finset.notMem_empty s)
    have h₀ (y : G.Even S b 0) : ∃ c : R, y = c • G.evenUnit S b ∧
        ∀ ψ ∈ {ψ : κ → ℤ | ∀ s ∈ l, ψ s = 0}, G.value h x₀ 0 ψ y = c := by
      obtain ⟨c, hc⟩ := (G.bijective_smul_unit (h.isPoint hl x₀) _).2 y
      refine ⟨c, hc.symm, fun ψ hψ ↦ ?_⟩
      rw [← show c • G.evenUnit S b = y from hc, map_smul, G.value_evenUnit h x₀ hψ, smul_eq_mul,
        mul_one]
    have h₁ (n : ℕ) : Subsingleton (G.Even S b (n + 1)) :=
      G.subsingleton (h.isPoint hl x₀) _ (by simp)
    refine ⟨fun {n} y hy ↦ ?_, fun {n} y ↦ ?_⟩
    · cases n with
      | zero =>
        obtain ⟨c, rfl, hc⟩ := h₀ y
        rw [← hc 0 fun _ _ ↦ rfl, hy 0 fun _ _ ↦ rfl, zero_smul]
      | succ n => exact Subsingleton.elim _ _
    · cases n with
      | zero =>
        obtain ⟨c, -, hc⟩ := h₀ y
        exact ⟨.C c, MvPolynomial.isHomogeneous_C _ _, fun ψ hψ ↦ by
          rw [hc ψ hψ, MvPolynomial.eval_C]⟩
      | succ n =>
        exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun ψ hψ ↦ by
          rw [Subsingleton.elim y 0, map_zero, map_zero]⟩
  | insert s m hs ih =>
    have hs' : s ∉ l := Finset.mem_compl.1 (hm ▸ Finset.mem_insert_self s m)
    refine (ih (h.puncture hs') ((χ s).point x₀ 1)
      (by rw [Finset.compl_insert, hm, Finset.erase_insert hs])).of_restriction
      (u := G.evenUnit S b) (m := fun t ↦ G.evenMul (χ t)) (s := s)
      (r := G.evenPull (χ s).isSmooth_projection) (fun ψ hψ ↦ G.value_evenUnit h x₀ hψ)
      (fun ψ hψ t n y ↦ G.value_evenMul_coordinate h x₀ hψ t y)
      (fun ψ hψ ↦ ⟨fun t ht ↦ hψ t (Finset.mem_insert_of_mem ht),
        hψ s (Finset.mem_insert_self _ _)⟩)
      (fun ψ hψ a t ht ↦ ?_) (fun ψ hψ n y ↦ G.value_evenPull h x₀ hs' hψ y) (fun y hy ↦ ?_)
      fun n y hy ↦ G.exists_mul_eq (χ s) _ hy
    · rw [Pi.add_apply, hψ t ht, Pi.single_eq_of_ne (ne_of_mem_of_not_mem ht hs'), add_zero]
    · exact G.injective_pull (χ s) _ two_pos (hy.trans (map_zero _).symm)

theorem hasValues [IsDomain R] [CharZero R] (h : IsFrame χ ∅) (n : ℕ) : HasValues
    (G.value (b := b) h x₀ n) 1 (MvPolynomial.homogeneousSubmodule κ R n) where
  eq_zero y hy := (G.isPolynomial h x₀).eq_zero y fun ψ _ ↦ hy ψ
  exists_eval y := by
    obtain ⟨p, hp, hp'⟩ := (G.isPolynomial h x₀).exists_eval y
    exact ⟨p, hp, fun ψ ↦ by rw [one_mul, hp' ψ fun _ h ↦ absurd h (Finset.notMem_empty _)]⟩
  exists_eq p hp := by
    obtain ⟨y, hy⟩ := exists_eq_eval (Ψ := Set.univ) (v := fun n ψ ↦ G.value (b := b) h x₀ n ψ)
      (u := G.evenUnit S b) (m := fun t ↦ G.evenMul (χ t))
      (fun ψ _ ↦ G.value_evenUnit h x₀ (by simp))
      (fun ψ _ t n y ↦ G.value_evenMul_coordinate h x₀ (by simp) t y) hp
    exact ⟨y, fun ψ ↦ by rw [one_mul, hy ψ trivial]⟩

/-- The value of the class of a character at a cocharacter is their pairing. -/
theorem value_evenMul_of_eq_prod (h : IsFrame χ ∅) {ξ : Character S} {e : κ → ℤ}
    (hξ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      ξ.value A g = ∏ s, (χ s).value A g ^ e s) (ψ : κ → ℤ) (y : G.Even S b n) :
    G.value h x₀ (n + 1) ψ (G.evenMul ξ n y) = (∑ s, e s * ψ s : ℤ) * G.value h x₀ n ψ y :=
  G.value_evenMul h x₀ (by simp) (fun A _ _ g ↦ by
    simp_rw [hξ, h.value_onGroup, ← zpow_mul, mul_comm]
    exact (map_prod (zpowersHom Aˣ ((multiplicativeStack.character k).value A g))
      (fun s ↦ Multiplicative.ofAdd (e s * ψ s)) Finset.univ).symm) y

include h x₀ in
/-- The Frobenius automorphism on the groups of even degree. -/
theorem evenFrobenius_eq_smul [IsDomain R] [CharZero R] (y : G.Even S b n) :
    G.evenFrobenius y = G.eigenvalue b • y := by
  refine sub_eq_zero.1 ((G.isPolynomial h x₀).eq_zero _ fun ψ hψ ↦ ?_)
  have e (φ : Map (multiplicativeStack k) S) (hφ : φ.IsSmooth) :
      G.evenPull hφ n (G.evenFrobenius y) = G.evenFrobenius (G.evenPull hφ n y) :=
    G.pull_frobenius hφ _
  rw [map_sub, map_smul, G.value_apply h x₀ hψ, G.value_apply h x₀ hψ, e,
    coefficient_evenFrobenius, smul_eq_mul, sub_self]

include h x₀ in
/-- The groups of odd degree vanish. -/
theorem subsingleton_odd (b : ℤ) (n : ℕ) : Subsingleton (G.E S b (2 * n + 1)) := by
  classical
  induction hm : lᶜ using Finset.induction_on generalizing S l b n with
  | empty =>
    exact G.subsingleton
      (h.isPoint (fun s ↦ Finset.notMem_compl.1 (hm ▸ Finset.notMem_empty s)) x₀) b (by simp)
  | insert s m hs ih =>
    have hs' : s ∉ l := Finset.mem_compl.1 (hm ▸ Finset.mem_insert_self s m)
    have ih (b : ℤ) (n : ℕ) := ih (h.puncture hs') ((χ s).point x₀ 1) b n
      (by rw [Finset.compl_insert, hm, Finset.erase_insert hs])
    induction n generalizing b with
    | zero =>
      have := ih b 0
      exact (G.injective_pull (χ s) b one_lt_two).subsingleton
    | succ n hn =>
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      obtain ⟨y, rfl⟩ := G.exists_mul_eq (χ s) (sub_add_cancel b 1) (a := 2 * n + 1) (x := x)
        ((ih b (n + 1)).elim _ _)
      rw [(hn _).elim y 0, map_zero]

end Frame

end GysinTheory

end WebsterWilliamson.QuotientStack
