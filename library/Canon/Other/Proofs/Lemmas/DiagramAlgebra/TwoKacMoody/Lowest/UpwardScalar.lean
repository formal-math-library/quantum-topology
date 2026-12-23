import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.Components
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.LayerFunctionals
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.UpwardEval
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.TensorWords
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Vacuum

/-!
# Upward strands on generators

In a tensor product of two lowest representations an element of `R(ν)` on upward strands sends the
generator of the pure block of one sequence to that of another, multiplied by the flipped entry of
the element in the cyclotomic quotient of the first factor.

## Main statements

* `Canon.KLR.Cyclotomic.actsUp`
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.KLR.Cyclotomic

universe u v

open SizeAlgebra SignedIndex TwoKacMoody TwoKacMoody.Action CategorifiedQuantumGroup

open scoped Classical

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {ν : I →₀ ℕ}

/-! ### Entries in the quotient -/

omit [Fintype I] in
lemma E_eq_sizeIncl (s : Seq ν) :
    E (n := size ν) P s.1 = sizeIncl P ν (KLR.e P s) := by
  funext μ
  by_cases h : (⟨ν, rfl⟩ : SizeWeight I (size ν)) = μ
  · subst h
    rw [sizeIncl_apply, Pi.single_eq_same]
    exact E_apply (P := P) (⟨ν, rfl⟩ : SizeWeight I (size ν)) s
  · rw [sizeIncl_apply, Pi.single_eq_of_ne (Ne.symm h), E_apply_of_ne μ fun e =>
      h (Subtype.ext (by simpa using congrArg Multiset.toFinsupp (s.2.symm.trans e)))]

omit [Fintype I] in
lemma sizeIncl_mul (x y : KLRAlgebra P ν) :
    sizeIncl P ν (x * y) = sizeIncl P ν x * sizeIncl P ν y := by
  rw [sizeIncl_apply, sizeIncl_apply, sizeIncl_apply, Pi.single_mul]

omit [Fintype I] in
lemma X_mul_sizeIncl (p : ℕ) (x : KLRAlgebra P ν) :
    X P p * sizeIncl P ν x = sizeIncl P ν (KLR.x P ν p * x) := by
  funext μ
  by_cases h : (⟨ν, rfl⟩ : SizeWeight I (size ν)) = μ
  · subst h
    simp [sizeIncl_apply, SizeAlgebra.X]
  · simp [sizeIncl_apply, Pi.single_eq_of_ne (Ne.symm h)]

omit [Fintype I] in
lemma T_mul_sizeIncl (p : ℕ) (x : KLRAlgebra P ν) :
    T P p * sizeIncl P ν x = sizeIncl P ν (KLR.tau P ν p * x) := by
  funext μ
  by_cases h : (⟨ν, rfl⟩ : SizeWeight I (size ν)) = μ
  · subst h
    simp [sizeIncl_apply, SizeAlgebra.T]
  · simp [sizeIncl_apply, Pi.single_eq_of_ne (Ne.symm h)]

omit [Fintype I] in
lemma e_mul_dot_mul_e (b : ℕ) (u : Seq ν) :
    KLR.e P u * (KLR.x P ν b * KLR.e P u) * KLR.e P u = KLR.x P ν b * KLR.e P u := by
  rw [x_mul_e, ← mul_assoc, e_mul_self, ← x_mul_e, mul_assoc, e_mul_self]

omit [Fintype I] in
lemma e_mul_dot_mul_e_of_ne (b : ℕ) {s t u : Seq ν} (h : ¬(s = u ∧ u = t)) :
    KLR.e P s * (KLR.x P ν b * KLR.e P u) * KLR.e P t = 0 := by
  rcases eq_or_ne s u with h' | h'
  · rw [mul_assoc, mul_assoc, e_mul_of_ne P fun e => h ⟨h', e⟩, mul_zero, mul_zero]
  · rw [x_mul_e, ← mul_assoc, e_mul_of_ne P h', zero_mul, zero_mul]

omit [Fintype I] in
lemma sizeIncl_flip_dot [P.IsCyclic] {b : ℕ} (hb : b < size ν) (u : Seq ν) :
    sizeIncl P ν (KLR.flip P ν (KLR.x P ν b * KLR.e P u)) =
      X P (size ν - 1 - b) * sizeIncl P ν (KLR.flip P ν (KLR.e P u)) := by
  rw [map_mul, flip_x P hb, X_mul_sizeIncl]

omit [Fintype I] in
lemma e_mul_cross_mul_e (b : ℕ) (u : Seq ν) :
    KLR.e P (u.swap b) * (KLR.tau P ν b * KLR.e P u) * KLR.e P u =
      KLR.tau P ν b * KLR.e P u := by
  rw [mul_assoc, mul_assoc, e_mul_self, tau_mul_e, ← mul_assoc, e_mul_self]

omit [Fintype I] in
lemma e_mul_cross_mul_e_of_ne (b : ℕ) {s t u : Seq ν} (h : ¬(s = u.swap b ∧ u = t)) :
    KLR.e P s * (KLR.tau P ν b * KLR.e P u) * KLR.e P t = 0 := by
  rcases eq_or_ne s (u.swap b) with h' | h'
  · rw [mul_assoc, mul_assoc, e_mul_of_ne P fun e => h ⟨h', e⟩, mul_zero, mul_zero]
  · rw [tau_mul_e, ← mul_assoc, e_mul_of_ne P h', zero_mul, zero_mul]

omit [Fintype I] in
lemma sizeIncl_flip_cross [P.IsCyclic] {u : Seq ν} {l r : List I} {i j : I}
    (hu : u.1 = l ++ j :: i :: r) :
    sizeIncl P ν (KLR.flip P ν (KLR.tau P ν l.length * KLR.e P u)) =
      (crossSign i j : k) •
        (T P r.length * sizeIncl P ν (KLR.flip P ν (KLR.e P u))) := by
  have hlen : l.length + (r.length + 2) = size ν := by simpa [hu] using u.length_eq
  rw [map_mul, flip_tau P (by omega), show size ν - 2 - l.length = r.length by omega, flip_e,
    flipTau_mul_e, map_smul, T_mul_sizeIncl,
    crossingSign_append (k := k) (l₁ := r.reverse) (l₂ := l.reverse) (i := i) (j := j)
      (by simp [Seq.rev, hu]) (by simp)]
  congr 1

variable {a : I → Polynomial k}

/-- A generator has the colours of its word, read from the right. -/
lemma E_smul_genWord : ∀ (l : List I) (N : Modules P a) (x : N 0),
    cyclotomicMk P l.length a (E P l.reverse) • genWord l N l.length x =
      genWord l N l.length x
  | [], N, x => by
    rw [List.reverse_nil, E_nil]
    exact (congrArg (· • x) (map_one (cyclotomicMk P 0 a))).trans (one_smul _ x)
  | i :: l, N, x => by
    rw [List.reverse_cons]
    show cyclotomicMk P (l.length + 1) a (E P (l.reverse ++ [i])) •
      gen₁ i _ (genWord l N l.length x) = gen₁ i _ (genWord l N l.length x)
    rw [← lastColour_mul_addStrandQuot_E (List.length_reverse) i, mul_smul, ← gen₁_smul,
      E_smul_genWord l N x, lastColour_smul_gen₁]

lemma sizeIncl_rev_smul_genWord (s : Seq ν) (N : Modules P a) (x : N 0) :
    cyclotomicMk P (size ν) a (sizeIncl P ν (KLR.flip P ν (KLR.e P s))) •
      genWord s.1 N (size ν) x = genWord s.1 N (size ν) x := by
  rw [flip_e, ← E_eq_sizeIncl]
  show cyclotomicMk P (size ν) a (E P s.1.reverse) • _ = _
  rw [← s.length_eq]
  exact E_smul_genWord s.1 N x

/-- A composite of maps of families on one element. -/
lemma comp_hom_apply {M M' M'' : Modules P a} (f : M ⟶ M') (g : M' ⟶ M'') (n : ℕ) (z : M n) :
    ((f ≫ g) n).hom z = (g n).hom ((f n).hom z) := rfl

/-- A sum of maps of families acts by the sum. -/
lemma sum_hom_apply {M M' : Modules P a} {α : Type*} (A : Finset α) (f : α → (M ⟶ M')) (n : ℕ)
    (z : M n) : ((∑ b ∈ A, f b) n).hom z = ∑ b ∈ A, (f b n).hom z :=
  map_sum (AddMonoidHom.mk' (fun g : M ⟶ M' => (g n).hom z) fun _ _ => rfl) f A

/-! ### The action on generators -/

variable {X₀ : Type*} [AddCommGroup X₀] [Module.Free ℤ X₀] [Module.Finite ℤ X₀]
  {R : RootDatum D X₀} [P.IsCyclic] {a₁ a₂ : I → Polynomial k}
  {Pr₁ : ObjectProperty (Modules P a₁)} {h₁ : ∀ s M, Pr₁ M → Pr₁ (((lowestAction P a₁).G s).obj M)}
  {Pr₂ : ObjectProperty (Modules P a₂)} {h₂ : ∀ s M, Pr₂ M → Pr₂ (((lowestAction P a₂).G s).obj M)}
  {S : TwoKacMoody.Action k (Presheaves Pr₁ Pr₂) I}
  {X : MixedCrossings (onValues h₁ Pr₂) (onArguments Pr₁ h₂)}
  {HW : Presheaves Pr₁ Pr₂ → X₀ → Prop}

section

variable (T : Blocks X S) (R : RootDatum D X₀) (mu : X₀) (N : Presheaves Pr₁ Pr₂)
  (Y : Pr₂.FullSubcategory) (x : (valueAt Y).obj N 0)

/-- The generator in the block of an upward sequence. -/
def blockGen (s : Seq ν) : ((valueAt Y).obj (S.pathObj (upwardSequence s) N) (size ν) :
    ModuleCat.{max u v} (CyclotomicAlgebra P (size ν) a₁)) :=
  ((upIncl T (s.1.map pos) N Y) (size ν)).hom (genWord s.1 ((valueAt Y).obj N) (size ν) x)

omit [P.IsCyclic] in
lemma flip_zero_smul (s : Seq ν) :
    cyclotomicMk P (size ν) a₁ (sizeIncl P ν (KLR.flip P ν 0)) • blockGen T N Y x s = 0 := by
  have h : cyclotomicMk P (size ν) a₁ (sizeIncl P ν (KLR.flip P ν 0)) = 0 := by simp
  rw [h, zero_smul]

/-- The element sends each generator to a flipped entry times a generator. -/
def ActsUp (r : KLRAlgebra P ν) : Prop :=
  ∀ s t : Seq ν, (((valueAt Y).map
      (pathEntry (toRouquier R P) S N (upwardKLR R P mu ν r) s t)) (size ν)).hom
      (blockGen T N Y x s) =
    cyclotomicMk P (size ν) a₁ (sizeIncl P ν (KLR.flip P ν (KLR.e P s * r * KLR.e P t))) •
      blockGen T N Y x t

variable {T R mu N Y x} (hS : S.IsRepresentation R.toGeneralized P.Q HW) (hN : HW N mu)

omit [P.IsCyclic] in
lemma flip_e_smul_blockGen (s : Seq ν) :
    cyclotomicMk P (size ν) a₁ (sizeIncl P ν (KLR.flip P ν (KLR.e P s))) • blockGen T N Y x s =
      blockGen T N Y x s :=
  ((((upIncl T (s.1.map pos) N Y) (size ν)).hom.map_smul _ _).symm).trans
    (congrArg ((upIncl T (s.1.map pos) N Y) (size ν)).hom
      (sizeIncl_rev_smul_genWord s ((valueAt Y).obj N) x))

omit [P.IsCyclic] in
lemma blockGen_dot {u : Seq ν} {l r : List I} {i : I} (hu : u.1 = l ++ i :: r)
    (e₁ : S.pathObj (upwardSequence u) N =
      S.pathObj (l.map pos) ((S.G (pos i)).obj (S.pathObj (r.map pos) N)))
    (e₂ : S.pathObj (l.map pos) ((S.G (pos i)).obj (S.pathObj (r.map pos) N)) =
      S.pathObj (upwardSequence u) N) :
    (((valueAt Y).map (eqToHom e₁ ≫
      S.pathMap (l.map pos) ((S.dot i).app (S.pathObj (r.map pos) N)) ≫ eqToHom e₂))
        (size ν)).hom (blockGen T N Y x u) =
      cyclotomicMk P (size ν) a₁ (SizeAlgebra.X P r.length) • blockGen T N Y x u := by
  have h := upIncl_dot T l r i N Y hu e₁ e₂ (size ν) x
  exact h

omit [P.IsCyclic] in
lemma blockGen_cross {u v : Seq ν} {l r : List I} {i j : I} (hu : u.1 = l ++ i :: j :: r)
    (hv : v.1 = l ++ j :: i :: r)
    (e₁ : S.pathObj (upwardSequence u) N = S.pathObj (l.map pos)
      ((S.G (pos i)).obj ((S.G (pos j)).obj (S.pathObj (r.map pos) N))))
    (e₂ : S.pathObj (l.map pos) ((S.G (pos j)).obj ((S.G (pos i)).obj (S.pathObj (r.map pos) N))) =
      S.pathObj (upwardSequence v) N) :
    (((valueAt Y).map (eqToHom e₁ ≫
      S.pathMap (l.map pos) (S.crossApp i j (S.pathObj (r.map pos) N)) ≫ eqToHom e₂))
        (size ν)).hom (blockGen T N Y x u) =
      ((crossSign i j : k) • cyclotomicMk P (size ν) a₁ (SizeAlgebra.T P r.length)) •
        blockGen T N Y x v :=
  upIncl_cross T l r i j N Y hu hv e₁ e₂ (size ν) x

include hS hN

/-- The entries of a single combination of diagrams between upward sequences. -/
lemma pathEntry_upwardHom (u v : Seq ν) (f : (quiver R).DiagramAlgebra k)
    (hf : f ∈ (quiver R).diagrams k (upwardSequence u) (upwardSequence v)) (s t : Seq ν) :
    pathEntry (toRouquier R P) S N (upwardHom (P := P) (lam := mu) u v f hf) s t =
      if u = s ∧ v = t then
        actionHom (toRouquier R P) S mu N (upwardSequence s) (upwardSequence t) f else 0 := by
  classical
  unfold upwardHom
  exact pathEntry_single (respects_toRouquier R P) hS hN hf s t

lemma ActsUp.add {p q : KLRAlgebra P ν} (hp : ActsUp T R mu N Y x p)
    (hq : ActsUp T R mu N Y x q) : ActsUp T R mu N Y x (p + q) := by
  intro s t
  rw [map_add, pathEntry_add (respects_toRouquier R P) hS hN, Functor.map_add, mul_add, add_mul,
    map_add, map_add, map_add, add_smul, ← hp s t, ← hq s t]
  rfl

lemma actsUp_zero : ActsUp T R mu N Y x (0 : KLRAlgebra P ν) := by
  intro s t
  rw [map_zero, pathEntry_zero (respects_toRouquier R P) hS hN, Functor.map_zero, mul_zero,
    zero_mul, map_zero, map_zero, map_zero, zero_smul]
  rfl

lemma ActsUp.smul {p : KLRAlgebra P ν} (c : k) (hp : ActsUp T R mu N Y x p) :
    ActsUp T R mu N Y x (c • p) := by
  intro s t
  rw [map_smul, pathEntry_smul (respects_toRouquier R P) hS hN, Functor.map_smul, mul_smul_comm,
    smul_mul_assoc, map_smul, map_smul, map_smul, smul_assoc, ← hp s t]
  rfl

lemma actsUp_sum {α : Type*} (A : Finset α) {f : α → KLRAlgebra P ν}
    (h : ∀ u ∈ A, ActsUp T R mu N Y x (f u)) : ActsUp T R mu N Y x (∑ u ∈ A, f u) :=
  Finset.sum_induction f _ (fun _ _ hp hq => hp.add hS hN hq) (actsUp_zero hS hN) h

lemma ActsUp.mul {p q : KLRAlgebra P ν} (hp : ActsUp T R mu N Y x p)
    (hq : ActsUp T R mu N Y x q) : ActsUp T R mu N Y x (p * q) := by
  intro s t
  rw [map_mul, pathEntry_mul (respects_toRouquier R P) hS hN, Functor.map_sum]
  have e : KLR.e P s * (p * q) * KLR.e P t =
      ∑ r, (KLR.e P s * p * KLR.e P r) * (KLR.e P r * q * KLR.e P t) := by
    calc _ = KLR.e P s * p * (∑ r, KLR.e P r) * (q * KLR.e P t) := by
          rw [sum_e, mul_one]; simp [mul_assoc]
      _ = _ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          conv_lhs => rw [← e_mul_self (P := P) r]
          simp [mul_assoc]
  simp only [e, map_sum, Finset.sum_smul]
  rw [sum_hom_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, sizeIncl_mul, map_mul, mul_smul, ← hq r t, Functor.map_comp]
  exact (congrArg (((valueAt Y).map (pathEntry (toRouquier R P) S N
    (upwardKLR R P mu ν q) r t)) (size ν)).hom (hp s r)).trans (LinearMap.map_smul _ _ _)

lemma actsUp_e (u : Seq ν) : ActsUp T R mu N Y x (KLR.e P u) := by
  intro s t
  rw [upwardKLR_e, pathEntry_upwardHom hS hN]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [e_mul_self, e_mul_self, flip_e_smul_blockGen, actionHom_apply, map_one, eval_one,
      CategoryTheory.Functor.map_id]
    rfl
  · rw [Functor.map_zero]
    rcases eq_or_ne s u with h' | h'
    · have ht : u ≠ t := fun e => h ⟨h'.symm, e⟩
      rw [mul_assoc, e_mul_of_ne P ht, mul_zero, flip_zero_smul]
      rfl
    · rw [e_mul_of_ne P h', zero_mul, flip_zero_smul]
      rfl

lemma actsUp_x_mul_e (b : ℕ) (u : Seq ν) : ActsUp T R mu N Y x (KLR.x P ν b * KLR.e P u) := by
  by_cases hb : b < u.1.length
  swap
  · rw [KLR.x_out P (by rw [← u.length_eq]; omega), zero_mul]
    exact actsUp_zero hS hN
  obtain ⟨l, i, r, hu, rfl⟩ := TwoPresentation.KLRStrands.exists_eq_append u.1 hb
  intro s t
  rw [upwardKLR_x_mul_e, pathEntry_upwardHom hS hN]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hlen : u.1.length = size ν := u.length_eq
    have hn : size ν - 1 - l.length = r.length := by
      simp [hu] at hlen
      omega
    rw [e_mul_dot_mul_e, sizeIncl_flip_dot (hlen ▸ hb), hn, map_mul, mul_smul,
      flip_e_smul_blockGen]
    have e₁ : S.pathObj (upwardSequence u) N =
        S.pathObj (l.map pos) ((S.G (pos i)).obj (S.pathObj (r.map pos) N)) := by
      simp [upwardSequence, hu, pathObj_append]
    have he : actionHom (toRouquier R P) S mu N (upwardSequence u) (upwardSequence u)
        (upwardDot k R u.1 l.length) = eqToHom e₁ ≫
          S.pathMap (l.map pos) ((S.dot i).app (S.pathObj (r.map pos) N)) ≫ eqToHom e₁.symm := by
      rw [hu]
      exact actionHom_upwardDot l r i (congrArg (List.map pos) hu) rfl _ _
    rw [he]
    exact blockGen_dot hu e₁ e₁.symm
  · rw [Functor.map_zero, e_mul_dot_mul_e_of_ne _ fun e => h ⟨e.1.symm, e.2⟩, flip_zero_smul]
    rfl

lemma actsUp_tau_mul_e (b : ℕ) (u : Seq ν) :
    ActsUp T R mu N Y x (KLR.tau P ν b * KLR.e P u) := by
  by_cases hb : b + 1 < u.1.length
  swap
  · rw [KLR.tau_out P (by rw [← u.length_eq]; omega), zero_mul]
    exact actsUp_zero hS hN
  obtain ⟨l, r, j, i, hu, rfl⟩ := exists_eq_append_of_lt (l := u.1) (a := b) hb
  intro s t
  have hE : pathEntry (toRouquier R P) S N
      (upwardKLR R P mu ν (KLR.tau P ν l.length * KLR.e P u)) s t =
      if u.swap l.length = s ∧ u = t then actionHom (toRouquier R P) S mu N (upwardSequence s)
        (upwardSequence t) (upwardCrossing k R (u.swap l.length).1 l.length) else 0 :=
    (congrArg (pathEntry (toRouquier R P) S N · s t)
      (upwardKLR_tau_mul_e R P mu l.length u)).trans (pathEntry_upwardHom hS hN _ _ _ _ s t)
  rw [hE]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hv : (u.swap l.length).1 = l ++ i :: j :: r := Seq.swap_val_append hu rfl
    rw [e_mul_cross_mul_e, sizeIncl_flip_cross hu, map_smul, map_mul, ← smul_mul_assoc, mul_smul,
      flip_e_smul_blockGen]
    have e₁ : S.pathObj (upwardSequence (u.swap l.length)) N = S.pathObj (l.map pos)
        ((S.G (pos i)).obj ((S.G (pos j)).obj (S.pathObj (r.map pos) N))) := by
      simp [upwardSequence, hv, pathObj_append]
    have e₂ : S.pathObj (l.map pos)
        ((S.G (pos j)).obj ((S.G (pos i)).obj (S.pathObj (r.map pos) N))) =
          S.pathObj (upwardSequence u) N := by
      simp [upwardSequence, hu, pathObj_append]
    have he : actionHom (toRouquier R P) S mu N (upwardSequence (u.swap l.length))
        (upwardSequence u) (upwardCrossing k R (u.swap l.length).1 l.length) = eqToHom e₁ ≫
          S.pathMap (l.map pos) (S.crossApp i j (S.pathObj (r.map pos) N)) ≫ eqToHom e₂ := by
      rw [hv]
      exact actionHom_upwardCrossing l r i j (congrArg (List.map pos) hv)
        (congrArg (List.map pos) hu) rfl _ _
    rw [he]
    exact blockGen_cross hv hu e₁ e₂
  · rw [Functor.map_zero, e_mul_cross_mul_e_of_ne _ fun e => h ⟨e.1.symm, e.2⟩, flip_zero_smul]
    rfl

/-- An element of `R(ν)` on upward strands acts on generators by its flipped entries. -/
theorem actsUp (r : KLRAlgebra P ν) : ActsUp T R mu N Y x r := by
  induction r using KLR.induction with
  | e u => exact actsUp_e hS hN u
  | add p q hp hq => exact hp.add hS hN hq
  | mul p q hp hq => exact hp.mul hS hN hq
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, ← sum_e]
    exact (actsUp_sum hS hN _ fun u _ => actsUp_e hS hN u).smul hS hN c
  | x b =>
    rw [← mul_one (KLR.x P ν b), ← sum_e, Finset.mul_sum]
    exact actsUp_sum hS hN _ fun u _ => actsUp_x_mul_e hS hN b u
  | tau b =>
    rw [← mul_one (KLR.tau P ν b), ← sum_e, Finset.mul_sum]
    exact actsUp_sum hS hN _ fun u _ => actsUp_tau_mul_e hS hN b u

end

end Canon.KLR.Cyclotomic

end
