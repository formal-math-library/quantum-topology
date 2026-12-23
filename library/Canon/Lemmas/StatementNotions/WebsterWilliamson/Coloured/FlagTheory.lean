import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SplitWeb
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedPolynomials
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AffineBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Translation

/-!
# The cohomology of a web and of its flags

The cohomology of the quotient stack of a web is a module with inverse images for smooth maps and
with the products with the classes of characters. If a line splits off a vector bundle of rank `n`,
then the powers of its class up to the exponent `n - 1` are a basis. So the cohomology of the web in
which all strands have the colour one has a basis over the cohomology of the web: the monomials with
bounded exponents. The same monomials are a basis of the polynomials over the symmetric ones.

## Main definitions

* `WebsterWilliamson.QuotientStack.FlagTheory`: modules with these properties.
* `WebsterWilliamson.QuotientStack.FlagTheory.eval`: the action of polynomials in the classes of
  characters.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.surjective_flagSum`,
  `WebsterWilliamson.QuotientStack.FlagTheory.eq_zero_of_flagSum`: the basis.
-/

open CategoryTheory MvPolynomial StatementNotions.WebsterWilliamson

noncomputable section

universe w

namespace WebsterWilliamson

namespace QuotientStack

/-- An equivalence is an affine bundle of dimension zero. -/
theorem Map.IsEquivalence.isAffineBundle {k : Type} [CommRing k] {S T : QuotientStack k}
    {φ : Map S T} (hφ : φ.IsEquivalence) : φ.IsAffineBundle Empty := by
  intro A _ _ y
  obtain ⟨x, h, rfl⟩ := (hφ A).2 y
  refine ⟨_, _, .of_family (x := fun f _ ↦ mapPoint f x) (h := fun f _ ↦ mapGroup f h)
    (fun g f _ ↦ (mapPoint_comp g f x).symm) (fun g f _ ↦ (mapGroup_comp g f h).symm)
    (fun f _ ↦ by rw [φ.onPoints_mapPoint, mapPoint_smul]) fun {C} _ _ f x' h' hx' ↦ ?_⟩
  obtain ⟨g, ⟨h₁, h₂⟩, h₃⟩ := (hφ C).1 x' (mapPoint f x) ((mapGroup f h)⁻¹ * h') (by
    rw [mul_smul, hx', mapPoint_smul, inv_smul_smul, φ.onPoints_mapPoint])
  refine ⟨(Empty.elim, g), ⟨h₁, by rw [h₂, mul_inv_cancel_left]⟩, ?_⟩
  rintro ⟨v, g'⟩ ⟨e₁, e₂⟩
  exact Prod.ext (funext fun i ↦ i.elim) (h₃ g' ⟨e₁, eq_inv_mul_of_mul_eq e₂⟩)

/-- Modules of quotient stacks with inverse images for smooth maps and the products with the classes
of characters. Affine bundles do not change them, and a line that splits off a vector bundle of rank
`n` on a web gives `n` summands. -/
structure FlagTheory (k : Type) [CommRing k] (R : Type) [CommRing R] where
  /-- The module of a quotient stack. -/
  H : QuotientStack k → Type w
  [addCommGroup (S : QuotientStack k) : AddCommGroup (H S)]
  [module (S : QuotientStack k) : Module R (H S)]
  /-- The inverse image for a smooth map. -/
  pull {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) : H T →ₗ[R] H S
  /-- The product with the class of a character. -/
  mul {S : QuotientStack k} (χ : Character S) : Module.End R (H S)
  commute {S : QuotientStack k} (χ χ' : Character S) : Commute (mul χ) (mul χ')
  pull_pull {S T U : QuotientStack k} {φ : Map T U} {θ : Map S T} (hφ : φ.IsSmooth)
    (hθ : θ.IsSmooth) (x : H U) : pull hθ (pull hφ x) = pull (Map.IsSmooth.comp hφ hθ) x
  pull_mul {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {χ : Character S}
    {χ' : Character T} (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      χ'.value A (φ.onGroup A g) = χ.value A g) (x : H T) :
    pull hφ (mul χ' x) = mul χ (pull hφ x)
  pull_eq {S T : QuotientStack k} {φ φ' : Map S T} (h : φ.Translation φ') (hφ : φ.IsSmooth)
    (hφ' : φ'.IsSmooth) : pull hφ = pull hφ'
  bijective_pull {S T : QuotientStack k} {φ : Map S T} {ι : Type} [Finite ι]
    (h : φ.IsAffineBundle ι) : Function.Bijective (pull h.isSmooth)
  bijective_split {N : ℕ} {W W' : Web N} [Finite W.Vertex] [Finite W.Edge] {f : W'.Hom W}
    {x : W.Edge} {p : Fin N} (h : f.IsSplit x p) : Function.Bijective
      fun y : Fin (Finset.univ.filter fun q ↦ W.edge x q = W.edge x p).card → H (W.stack k) ↦
        ∑ i : Fin _, (mul h.character ^ (i : ℕ)) (pull h.isSmooth (y i))

namespace FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] (T : FlagTheory.{w} k R) {S S' : QuotientStack k}

instance : AddCommGroup (T.H S) := T.addCommGroup S

instance : Module R (T.H S) := T.module S

/-- The action of the polynomials in the classes of characters. -/
def eval {κ : Type} (χ : κ → Character S) : MvPolynomial κ R →ₐ[R] Module.End R (T.H S) :=
  (exists_algHom_of_commute fun i j ↦ T.commute (χ i) (χ j)).choose

theorem eval_X {κ : Type} (χ : κ → Character S) (i : κ) : T.eval χ (X i) = T.mul (χ i) :=
  (exists_algHom_of_commute fun i j ↦ T.commute (χ i) (χ j)).choose_spec i

theorem pull_eval {φ : Map S S'} (hφ : φ.IsSmooth) {κ κ' : Type} {χ : κ → Character S}
    {χ' : κ' → Character S'} {σ : κ' → κ} (h : ∀ i (A : Type) [CommRing A] [Algebra k A]
      (g : S.Group A), (χ' i).value A (φ.onGroup A g) = (χ (σ i)).value A g)
    (p : MvPolynomial κ' R) (y : T.H S') :
    T.pull hφ (T.eval χ' p y) = T.eval χ (rename σ p) (T.pull hφ y) := by
  induction p using MvPolynomial.induction_on generalizing y with
  | C r => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Module.End.mul_apply, hp, eval_X, T.pull_mul hφ (h i), map_mul, map_mul, rename_X,
      eval_X, Module.End.mul_apply]

theorem pull_pull_of_eq {U : QuotientStack k} {φ : Map S' U} {θ : Map S S'} {ψ : Map S U}
    (hφ : φ.IsSmooth) (hθ : θ.IsSmooth) (hψ : ψ.IsSmooth) (h : φ.comp θ = ψ) (x : T.H U) :
    T.pull hθ (T.pull hφ x) = T.pull hψ x := by
  subst h
  exact T.pull_pull hφ hθ x

theorem pull_mul_pow {φ : Map S S'} (hφ : φ.IsSmooth) {χ : Character S} {χ' : Character S'}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      χ'.value A (φ.onGroup A g) = χ.value A g) (i : ℕ) (x : T.H S') :
    T.pull hφ ((T.mul χ' ^ i) x) = (T.mul χ ^ i) (T.pull hφ x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih,
      T.pull_mul hφ h]

section Flags

variable {N : ℕ}

section Split

variable {W W' : Web N} [Finite W.Vertex] [Finite W.Edge] {f : W'.Hom W} {x : W.Edge} {p : Fin N}
  (h : f.IsSplit x p) {n : ℕ} (hn : (Finset.univ.filter fun q ↦ W.edge x q = W.edge x p).card = n)

include hn

theorem exists_eq_sum_split (z : T.H (W'.stack k)) : ∃ y : ℕ → T.H (W.stack k),
    z = ∑ i ∈ Finset.range n, (T.mul h.character ^ i) (T.pull h.isSmooth (y i)) := by
  subst hn
  obtain ⟨y, rfl⟩ := (T.bijective_split h).2 z
  refine ⟨fun i ↦ if hi : _ then y ⟨i, hi⟩ else 0, ?_⟩
  refine .trans (Finset.sum_congr rfl fun i _ ↦ ?_) (Fin.sum_univ_eq_sum_range
    (fun i ↦ (T.mul h.character ^ i) (T.pull h.isSmooth (if hi : _ then y ⟨i, hi⟩ else 0))) _)
  rw [dif_pos i.2]

theorem eq_zero_of_sum_split {y : ℕ → T.H (W.stack k)}
    (hy : ∑ i ∈ Finset.range n, (T.mul h.character ^ i) (T.pull h.isSmooth (y i)) = 0) {i : ℕ}
    (hi : i < n) : y i = 0 := by
  subst hn
  rw [← Fin.sum_univ_eq_sum_range fun i ↦ (T.mul h.character ^ i) (T.pull h.isSmooth (y i))] at hy
  exact congrFun ((T.bijective_split h).1 (a₁ := fun i ↦ y i) (a₂ := 0) (hy.trans (by simp)))
    ⟨i, hi⟩

end Split

theorem prod_X_pow_update {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ → ℕ) {t : κ} (ht : e t = 0)
    (i : ℕ) : (∏ s, X s ^ Function.update e t i s : MvPolynomial κ R) =
      (∏ s, X s ^ e s) * X t ^ i := by
  rw [← Fintype.prod_ite_eq t fun s ↦ (X s ^ i : MvPolynomial κ R), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  obtain rfl | hs := eq_or_ne s t
  · rw [Function.update_self, ht, pow_zero, one_mul, if_pos rfl]
  · rw [Function.update_of_ne hs, if_neg hs.symm, mul_one]

variable {W W' : Web N} [Fintype W.Edge] {f : W'.Hom W} (hf : f.IsFlag)

/-- The combination of the monomials in the classes of the strands with given coefficients. -/
def flagSum (y : (W.Edge × Fin N → ℕ) → T.H (W.stack k)) : T.H (W'.stack k) :=
  ∑ e ∈ W.exponents, T.eval hf.coordinate (∏ s, X s ^ e s) (T.pull hf.isSmooth (y e))

theorem flagSum_sub (y z : (W.Edge × Fin N → ℕ) → T.H (W.stack k)) :
    T.flagSum hf (y - z) = T.flagSum hf y - T.flagSum hf z := by
  simp only [flagSum, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

theorem flagSum_single [DecidableEq (W.Edge × Fin N → ℕ)] (y : T.H (W.stack k)) :
    T.flagSum hf (Pi.single 0 y) = T.pull hf.isSmooth y := by
  rw [flagSum, Finset.sum_eq_single_of_mem 0 W.zero_mem_exponents fun e _ he ↦ by
    rw [Pi.single_eq_of_ne he, map_zero, map_zero], Pi.single_eq_same]
  simp

theorem flagSum_eq_eval {y : (W.Edge × Fin N → ℕ) → T.H (W.stack k)}
    {q : (W.Edge × Fin N → ℕ) → MvPolynomial (W.Edge × Fin N) R} {z : T.H (W'.stack k)}
    (h : ∀ e, T.pull hf.isSmooth (y e) = T.eval hf.coordinate (q e) z) :
    T.flagSum hf y = T.eval hf.coordinate (∑ e ∈ W.exponents, q e * ∏ s, X s ^ e s) z := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [h, mul_comm, map_mul, Module.End.mul_apply]

theorem flagSum_splitOff {x : W.Edge} {p : Fin N} (hp : ∀ i, W.edge x i = W.edge x p → i ≤ p)
    [DecidableEq W.Edge] (y : (W.Edge × Fin N → ℕ) → T.H (W.stack k)) :
    T.flagSum hf y = T.flagSum (hf.splitOff x p) fun e ↦
      ∑ i ∈ Finset.range (W.earlier (x, p) + 1),
        (T.mul (W.isSplit_fromSplitOff x p).character ^ i)
          (T.pull (W.isSplit_fromSplitOff x p).isSmooth (y (Function.update e (x, p) i))) := by
  refine (Web.sum_exponents hp _).trans (Finset.sum_congr rfl
    fun (e : W.Edge × Fin N → ℕ) he ↦ ?_)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine .trans ?_ (congrArg _ (T.pull_mul_pow (χ := hf.coordinate (x, p)) _
    (fun _ _ _ _ ↦ rfl) i _).symm)
  have h := (Web.Hom.map_comp (k := k) _ _).trans
    (congrArg _ (Web.Hom.fromSplitOff_comp_toSplitOff x p hf))
  refine .trans ?_ (congrArg _ (congrArg _ (T.pull_pull_of_eq _ _ hf.isSmooth h _).symm))
  rw [prod_X_pow_update e (Web.apply_eq_zero hp he), map_mul, map_pow, eval_X]
  rfl

theorem surjective_flagSum_and [Finite W.Vertex] : Function.Surjective (T.flagSum hf) ∧
    ∀ y, T.flagSum hf y = 0 → ∀ e ∈ W.exponents, y e = 0 := by
  classical
  induction hm : ∑ s, W.earlier s using Nat.strong_induction_on generalizing W with
  | h m ih =>
    by_cases hW : ∀ s, W.earlier s = 0
    · have hinj (x i j) (h : W.edge x i = W.edge x j) : i = j := by
        by_contra hij
        wlog hlt : i < j generalizing i j
        · exact this j i h.symm (Ne.symm hij) ((not_lt.1 hlt).lt_of_ne' hij)
        exact Finset.notMem_empty i (Finset.card_eq_zero.1 (hW (x, j)) ▸
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, h⟩)
      have hexp : W.exponents = {0} := by
        ext e
        rw [Web.mem_exponents, Finset.mem_singleton, show W.earlier = 0 from funext hW]
        exact nonpos_iff_eq_zero
      have hpull := T.bijective_pull (f.isEquivalence_map_of_bijective k hf.bijective_vertex
        hf.bijective_edge hf.vertex_eq fun x i j h ↦ congrArg _ (hinj x i j h)).isAffineBundle
      have hsum (y) : T.flagSum hf y = T.pull hf.isSmooth (y 0) := by
        simp [flagSum, hexp]
      refine ⟨fun z ↦ ?_, fun y hy e he ↦ ?_⟩
      · obtain ⟨y, rfl⟩ := hpull.2 z
        exact ⟨fun _ ↦ y, hsum _⟩
      · rw [hexp, Finset.mem_singleton] at he
        subst he
        exact hpull.1 (((hsum y).symm.trans hy).trans (map_zero _).symm)
    · push Not at hW
      obtain ⟨s, hs⟩ := hW
      obtain ⟨⟨x, p⟩, hxp, hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun s ↦ W.earlier s ≠ 0) Prod.snd ⟨s, by simpa using hs⟩
      have hp (i) (hi : W.edge x i = W.edge x p) : i ≤ p := by
        by_contra! h
        refine h.not_ge (hmax (x, i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))
        exact (Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hi.symm⟩⟩).ne'
      obtain ⟨h₁, h₂⟩ := ih (∑ s, (W.splitOff x p).earlier s) (by
        rw [← hm, Web.earlier_splitOff hp]
        refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨(x, p), Finset.mem_univ _, ?_⟩
        · exact update_le_self_iff.2 (Nat.zero_le _) s
        · exact (Function.update_self (x, p) 0 W.earlier).trans_lt
            (Nat.pos_of_ne_zero (Finset.mem_filter.1 hxp).2)) (hf.splitOff x p) rfl
      refine ⟨fun z ↦ ?_, fun y hy e he ↦ ?_⟩
      · obtain ⟨y, rfl⟩ := h₁ z
        choose u hu using fun e ↦
          T.exists_eq_sum_split (W.isSplit_fromSplitOff x p) (Web.card_strand hp) (y e)
        refine ⟨fun e ↦ u (Function.update e (x, p) 0) (e (x, p)),
          (T.flagSum_splitOff hf hp _).trans ?_⟩
        refine Finset.sum_congr rfl fun (e : W.Edge × Fin N → ℕ) he ↦ congrArg _ (congrArg _ ?_)
        rw [hu e]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (congrArg _ (congr (congrArg u ?_) ?_))
        · exact (Function.update_idem ..).trans
            (Function.update_eq_self_iff.2 (Web.apply_eq_zero hp he).symm)
        · exact Function.update_self ..
      · have h₃ := h₂ _ ((T.flagSum_splitOff hf hp y).symm.trans hy) _
          (Web.update_mem_exponents hp he)
        have h₄ := T.eq_zero_of_sum_split (W.isSplit_fromSplitOff x p) (Web.card_strand hp) h₃
          (i := e (x, p)) (Nat.lt_succ_of_le (W.mem_exponents.1 he _))
        simpa only [Function.update_idem, Function.update_eq_self] using h₄

/-- The monomials with bounded exponents generate the cohomology of the web in which all strands
have the colour one. -/
theorem surjective_flagSum [Finite W.Vertex] : Function.Surjective (T.flagSum hf) :=
  (T.surjective_flagSum_and hf).1

/-- The monomials with bounded exponents are independent. -/
theorem eq_zero_of_flagSum [Finite W.Vertex] {y : (W.Edge × Fin N → ℕ) → T.H (W.stack k)}
    (hy : T.flagSum hf y = 0) {e : W.Edge × Fin N → ℕ} (he : e ∈ W.exponents) : y e = 0 :=
  (T.surjective_flagSum_and hf).2 y hy e he

/-- The inverse image for the web in which all strands have the colour one is injective. -/
theorem injective_pull [Finite W.Vertex] : Function.Injective (T.pull (hf.isSmooth (k := k))) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  simpa using T.eq_zero_of_flagSum hf ((T.flagSum_single hf y).trans hy) W.zero_mem_exponents

end Flags

end FlagTheory

end QuotientStack

end WebsterWilliamson
