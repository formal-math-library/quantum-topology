/-
One step of the tower of a split manifold.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Twist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Coset.Defs

/-!
# One step of the tower

A split manifold gives two groups, of the two sides, that receive the group of the surface, with
the circles of the surface joined alternately by the strands of the two sides, and all of them
maps to one group `P` in which the circles die and the product of the strands has finite order.
A cocycle on the surface that vanishes on the circles is absorbed by cocycles on the two sides; so
it is if what dies of the surface in `P` is generated normally by the circles.
Homomorphisms of the two groups into a wreath product over `P` that agree on the surface and kill
the slope are lifted through a central extension of the base, as soon as each of them lifts alone,
cocycles take prescribed values on one circle of each strand, and values on a strand can absorb
the defect of the slope.

## Main definitions

* `Manifold3.CyclicSurgery.Tower.Frame`: the groups, circles and strands.
* `Manifold3.CyclicSurgery.Tower.Frame.relator`: what the filling kills.

## Main results

* `Manifold3.CyclicSurgery.Tower.exists_absorb_of_mem_normalClosure`
* `Manifold3.CyclicSurgery.Tower.Frame.exists_step`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

open Finset

universe u

/-- **Absorption.**  If what dies of the surface in `P` is generated normally by elements on which
a cocycle vanishes, the cocycle is a coboundary of the second side. -/
theorem exists_absorb_of_mem_normalClosure {D I P V : Type*} [Group D] [Group I] [Group P]
    [AddCommGroup V] {p : D →* P} (im : D →* I) (pm : I →* P) (hp : pm.comp im = p) {s : Set D}
    (hs : ∀ h ∈ s, p h = 1) (hker : ∀ d, p d = 1 → d ∈ Subgroup.normalClosure s)
    {ε : D → P → V} (hε : IsCocycle p ε) (h0 : ∀ h ∈ s, ∀ x, ε h x = 0) :
    ∃ dm : I → P → V, IsCocycle pm dm ∧ ∀ d x, ε d x = dm (im d) x := by
  let rep : P → P := fun x => (Quotient.mk (QuotientGroup.rightRel p.range) x).out
  have hrep : ∀ x, ∃ d, p d = x * (rep x)⁻¹ := fun x =>
    QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq _) :
      (QuotientGroup.rightRel p.range) (rep x) x)
  choose sec hsec using hrep
  let γ : P → V := fun x => ε (sec x) x
  refine ⟨_, IsCocycle.coboundary pm γ, fun d x => ?_⟩
  rw [show pm (im d) = p d from DFunLike.congr_fun hp d]
  set y := (p d)⁻¹ * x
  have hr : rep y = rep x := congrArg Quotient.out (Quotient.sound
    (s := QuotientGroup.rightRel p.range) (QuotientGroup.rightRel_apply.2 ⟨d, by simp [y]⟩))
  have h1 : p ((sec x)⁻¹ * (d * sec y)) = 1 := by
    rw [map_mul, map_inv, map_mul, hsec, hsec, hr]; simp [y, mul_assoc]
  have h2 := hε (sec x) ((sec x)⁻¹ * (d * sec y)) x
  rw [mul_inv_cancel_left, (hε.eq_zero_of_mem_normalClosure hs h0 (hker _ h1)).2, add_zero,
    hε] at h2
  show ε d x = γ x - γ y
  rw [show γ x = _ from h2.symm]
  show _ = _ - ε (sec y) y
  abel

/-- The circles of the surface, numbered along the torus, joined by the strands of the two sides
over a group `P`. -/
structure Frame (D Ip Im : Type*) (P : Type u) [Group D] [Group Ip] [Group Im] [Group P] where
  /-- The surface in the first side. -/
  ip : D →* Ip
  /-- The surface in the second side. -/
  im : D →* Im
  /-- The first side over `P`. -/
  pp : Ip →* P
  /-- The second side over `P`. -/
  pm : Im →* P
  comm : ∀ d, pp (ip d) = pm (im d)
  /-- Half the number of circles. -/
  num : ℕ
  num_pos : 0 < num
  /-- The circles. -/
  e : ℕ → D
  e_num : e (2 * num) = e 0
  /-- The strands of the first side. -/
  a : ℕ → Ip
  /-- The strands of the second side. -/
  b : ℕ → Im
  conj_plus : ∀ j < num, a j * ip (e (2 * j)) * (a j)⁻¹ = ip (e (2 * j + 1))
  conj_minus : ∀ j < num, b j * im (e (2 * j + 1)) * (b j)⁻¹ = im (e (2 * j + 2))
  /-- The distance of the slope. -/
  dist : ℕ
  dist_pos : 0 < dist
  word_pow : strandWord (fun j => pp (a j)) (fun j => pm (b j)) num ^ dist = 1
  map_e : ∀ l ≤ 2 * num, pp (ip (e l)) = 1
  /-- A cocycle on the surface that vanishes on the circles comes from cocycles on the two sides,
  the first of which vanishes on the circles. -/
  absorb : ∀ (V : Type u) [AddCommGroup V] (ε : D → P → V), IsCocycle (pp.comp ip) ε →
    (∀ l ≤ 2 * num, ∀ x, ε (e l) x = 0) → ∃ (dp : Ip → P → V) (dm : Im → P → V),
      IsCocycle pp dp ∧ IsCocycle pm dm ∧ (∀ l ≤ 2 * num, ∀ x, dp (ip (e l)) x = 0) ∧
      ∀ d x, dp (ip d) x + ε d x = dm (im d) x

variable {D Ip Im N N₀ : Type*} {P V : Type u} [Group D] [Group Ip] [Group Im] [Group P] [Group N] [Group N₀]

namespace Frame

variable (F : Frame D Ip Im P)

/-- The product of the strands before the circle `2 * j`. -/
def prod (j : ℕ) : P := strandWord (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) j

/-- The product of all strands. -/
def word : P := F.prod F.num

/-- The value of two homomorphisms on the slope. -/
def relator {W : Type*} [Group W] (φp : Ip →* W) (φm : Im →* W) (k : ℤ) : W :=
  strandWord (fun j => φp (F.a j)) (fun j => φm (F.b j)) F.num ^ F.dist *
    φp (F.ip (F.e 0)) ^ k

theorem relator_comp {W W' : Type*} [Group W] [Group W'] (f : W →* W') (φp : Ip →* W)
    (φm : Im →* W) (k : ℤ) : F.relator (f.comp φp) (f.comp φm) k = f (F.relator φp φm k) := by
  have h : ∀ n, strandWord (fun j => f (φp (F.a j))) (fun j => f (φm (F.b j))) n =
      f (strandWord (fun j => φp (F.a j)) (fun j => φm (F.b j)) n) := fun n => by
    induction n with
    | zero => simp [strandWord]
    | succ n ih => simp [strandWord, ih]
  simp [relator, h]

theorem map_e_minus {l : ℕ} (hl : l ≤ 2 * F.num) : F.pm (F.im (F.e l)) = 1 := by
  rw [← F.comm]; exact F.map_e l hl

theorem prod_succ (j : ℕ) :
    F.prod (j + 1) = F.pm (F.b j) * F.pp (F.a j) * F.prod j := rfl

variable [AddCommGroup V]

/-- The sum over the orbit of the product of the strands. -/
def orbitSum (f : P → V) (x : P) : V := ∑ i ∈ range F.dist, f ((F.word ^ i)⁻¹ * x)

/-- **Values along the strands.** Cocycles differ by given values on all circles but the first,
when their values on one circle of each strand may be prescribed. -/
theorem exists_cocycles
    (hLp : ∀ f : ℕ → P → V, ∃ d : Ip → P → V, IsCocycle F.pp d ∧
      ∀ j < F.num, d (F.ip (F.e (2 * j))) = f j)
    (hLm : ∀ f : ℕ → P → V, ∃ d : Im → P → V, IsCocycle F.pm d ∧
      ∀ j < F.num, d (F.im (F.e (2 * j + 1))) = f j)
    (ε : ℕ → P → V) (X₀ : P → V) :
    ∃ (dp : Ip → P → V) (dm : Im → P → V), IsCocycle F.pp dp ∧ IsCocycle F.pm dm ∧
      dp (F.ip (F.e 0)) = X₀ ∧
      (∀ l, 1 ≤ l → l < 2 * F.num →
        ∀ x, dp (F.ip (F.e l)) x + ε l x = dm (F.im (F.e l)) x) ∧
      ((∀ l, 1 ≤ l → l < 2 * F.num → ε l = 0) →
        ∀ x, dm (F.im (F.e (2 * F.num))) x = X₀ (F.word⁻¹ * x)) := by
  let X : ℕ → P → V := fun j => Nat.rec X₀ (fun j f x =>
    f ((F.pp (F.a j))⁻¹ * ((F.pm (F.b j))⁻¹ * x)) + ε (2 * j + 1) ((F.pm (F.b j))⁻¹ * x)
      - ε (2 * j + 2) x) j
  let Y : ℕ → P → V := fun j x => X j ((F.pp (F.a j))⁻¹ * x) + ε (2 * j + 1) x
  obtain ⟨dp, hdp, hX⟩ := hLp X
  obtain ⟨dm, hdm, hY⟩ := hLm Y
  have hodd : ∀ j < F.num, ∀ x,
      dp (F.ip (F.e (2 * j + 1))) x = X j ((F.pp (F.a j))⁻¹ * x) := fun j hj x => by
    rw [← F.conj_plus j hj, hdp.map_conj _ _ (F.map_e _ (by omega)), hX j hj]
  have heven : ∀ j < F.num, ∀ x,
      dm (F.im (F.e (2 * j + 2))) x = Y j ((F.pm (F.b j))⁻¹ * x) := fun j hj x => by
    rw [← F.conj_minus j hj, hdm.map_conj _ _ (F.map_e_minus (by omega)), hY j hj]
  refine ⟨dp, dm, hdp, hdm, hX 0 F.num_pos, fun l hl hl' x => ?_, fun hε x => ?_⟩
  · obtain ⟨j, rfl | rfl⟩ : ∃ j, l = 2 * j + 1 ∨ l = 2 * j + 2 := ⟨(l - 1) / 2, by omega⟩
    · rw [hodd j (by omega), hY j (by omega)]
    · have h := congrFun (hX (j + 1) (by omega)) x
      rw [show 2 * (j + 1) = 2 * j + 2 from rfl] at h
      rw [h, heven j (by omega)]
      show _ - ε (2 * j + 2) x + ε (2 * j + 2) x = _
      exact sub_add_cancel _ _
  · have key : ∀ j < F.num, ∀ x, X j x = X₀ ((F.prod j)⁻¹ * x) := fun j => by
      induction j with
      | zero => intro _ x; simp [X, prod, strandWord]
      | succ j ih =>
        intro hj x
        show X j _ + ε (2 * j + 1) _ - ε (2 * j + 2) x = _
        rw [hε _ (by omega) (by omega), hε _ (by omega) (by omega), ih (by omega), prod_succ]
        simp [mul_assoc]
    obtain ⟨j, hj⟩ : ∃ j, F.num = j + 1 := ⟨F.num - 1, by have := F.num_pos; omega⟩
    rw [hj, show 2 * (j + 1) = 2 * j + 2 from rfl, heven j (by omega)]
    show X j _ + ε (2 * j + 1) _ = _
    rw [hε _ (by omega) (by omega), key j (by omega), word, hj, prod_succ]
    simp [mul_assoc]

/-- A function with vanishing sums over the orbits is a difference. -/
theorem exists_sub_eq [Module ℚ V] (η : P → V) (h : ∀ x, F.orbitSum η x = 0) :
    ∃ X : P → V, (∀ x, X x - X (F.word⁻¹ * x) = η x) ∧ (η = 0 → X = 0) := by
  refine ⟨fun x => (F.dist : ℚ)⁻¹ • ∑ i ∈ range F.dist,
    ((F.dist : ℚ) - i) • η ((F.word ^ i)⁻¹ * x), fun x => ?_, fun h0 => by ext x; simp [h0]⟩
  have hw : ∀ i, (F.word ^ i)⁻¹ * (F.word⁻¹ * x) = (F.word ^ (i + 1))⁻¹ * x := fun i => by
    rw [pow_succ', mul_inv_rev, mul_assoc]
  simp only [hw]
  set g : ℕ → V := fun i => η ((F.word ^ i)⁻¹ * x)
  have h0 : g F.dist = g 0 := by
    show η ((F.word ^ F.dist)⁻¹ * x) = η ((F.word ^ 0)⁻¹ * x)
    rw [pow_zero, show F.word ^ F.dist = 1 from F.word_pow]
  have hs : ∑ i ∈ range F.dist, g i = 0 := h x
  have hshift : ∑ i ∈ range F.dist, ((F.dist : ℚ) - i) • g (i + 1) =
      ∑ i ∈ range F.dist, ((F.dist : ℚ) - i + 1) • g i + g 0 - ((F.dist : ℚ) + 1) • g 0 := by
    have h1 := sum_range_succ' (fun i => ((F.dist : ℚ) - i + 1) • g i) F.dist
    have h2 := sum_range_succ (fun i => ((F.dist : ℚ) - i + 1) • g i) F.dist
    rw [h2, h0] at h1
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, sub_self, zero_add,
      one_smul] at h1
    simp only [show ∀ i : ℕ, (F.dist : ℚ) - ((i : ℚ) + 1) + 1 = (F.dist : ℚ) - i from
      fun i => by ring] at h1
    rw [h1, add_sub_cancel_right]
  have hd : (F.dist : ℚ) ≠ 0 := Nat.cast_ne_zero.2 F.dist_pos.ne'
  calc (F.dist : ℚ)⁻¹ • ∑ i ∈ range F.dist, ((F.dist : ℚ) - i) • g i -
        (F.dist : ℚ)⁻¹ • ∑ i ∈ range F.dist, ((F.dist : ℚ) - i) • g (i + 1)
      = (F.dist : ℚ)⁻¹ • ((F.dist : ℚ) • g 0) := by
        rw [← smul_sub, hshift]
        simp only [add_smul, one_smul, sum_add_distrib, hs]
        congr 1
        abel
    _ = η x := by simp [smul_smul, inv_mul_cancel₀ hd, g]

variable {κ : Multiplicative V →* N} (hκ : ∀ v n, Commute (κ v) n) {q : N →* N₀}
  (hker : ∀ n, q n = 1 ↔ n ∈ κ.range)

include hker in
theorem mapBase_fibre (f : P → V) : mapBase q (fibre κ f) = 1 := by
  ext x
  · exact (hker _).2 ⟨_, rfl⟩
  · rfl

include hker in
/-- Elements with one image differ by a central function. -/
theorem exists_fibre_mul {x y : N ≀ᵣ P} (h : mapBase q x = mapBase q y) :
    ∃ f : P → V, x = fibre κ f * y := by
  have hr : x.right = y.right := congrArg (·.right) h
  have hl : ∀ t, ∃ v, κ (.ofAdd v) = x.left t * (y.left t)⁻¹ := fun t => by
    obtain ⟨v, hv⟩ := (hker (x.left t * (y.left t)⁻¹)).1 (by
      have := congrFun (congrArg RegularWreathProduct.left h) t
      simp only [mapBase_left] at this
      rw [map_mul, map_inv, this, mul_inv_cancel])
    exact ⟨v.toAdd, hv⟩
  choose f hf using hl
  refine ⟨f, ?_⟩
  ext t
  · simp [hf]
  · simp [hr]

include hκ hker in
/-- Twisting does not change the image. -/
theorem mapBase_twist {I : Type*} [Group I] {p : I →* P} (φ : I →* N ≀ᵣ P)
    (hφ : ∀ g, (φ g).right = p g) {d : I → P → V} (hd : IsCocycle p d) :
    (mapBase q).comp (twist hκ φ hφ hd) = (mapBase q).comp φ := by
  ext g : 1
  simp [mapBase_fibre hker]

omit [AddCommGroup V] in
/-- Running a circle along the strands. -/
theorem conj_strandWord {W : Type*} [Group W] (φp : Ip →* W) (φm : Im →* W)
    (h : ∀ l, 1 ≤ l → l < 2 * F.num → φp (F.ip (F.e l)) = φm (F.im (F.e l))) :
    strandWord (fun j => φp (F.a j)) (fun j => φm (F.b j)) F.num * φp (F.ip (F.e 0)) *
        (strandWord (fun j => φp (F.a j)) (fun j => φm (F.b j)) F.num)⁻¹ =
      φm (F.im (F.e 0)) := by
  set L := strandWord (fun j => φp (F.a j)) (fun j => φm (F.b j))
  have key : ∀ j < F.num,
      L (j + 1) * φp (F.ip (F.e 0)) * (L (j + 1))⁻¹ = φm (F.im (F.e (2 * j + 2))) := fun j => by
    induction j with
    | zero =>
      intro hj
      have h1 : L 1 = φm (F.b 0) * φp (F.a 0) := mul_one _
      rw [h1, ← F.conj_minus 0 hj, map_mul, map_mul, map_inv, ← h _ (by omega) (by omega),
        ← F.conj_plus 0 hj, map_mul, map_mul, map_inv]
      simp [mul_assoc]
    | succ j ih =>
      intro hj
      have h1 : L (j + 2) = φm (F.b (j + 1)) * φp (F.a (j + 1)) * L (j + 1) := rfl
      calc L (j + 1 + 1) * φp (F.ip (F.e 0)) * (L (j + 1 + 1))⁻¹
          = φm (F.b (j + 1)) * (φp (F.a (j + 1)) * (L (j + 1) * φp (F.ip (F.e 0)) *
              (L (j + 1))⁻¹) * (φp (F.a (j + 1)))⁻¹) * (φm (F.b (j + 1)))⁻¹ := by
            rw [h1]; group
        _ = φm (F.im (F.e (2 * (j + 1) + 2))) := by
            rw [ih (by omega), ← h _ (by omega) (by omega),
              show 2 * j + 2 = 2 * (j + 1) from rfl, ← map_inv φp, ← map_mul, ← map_mul,
              F.conj_plus _ hj, h _ (by omega) (by omega), ← map_inv, ← map_mul, ← map_mul,
              F.conj_minus _ hj]
  obtain ⟨j, hj⟩ : ∃ j, F.num = j + 1 := ⟨F.num - 1, by have := F.num_pos; omega⟩
  rw [hj, key j (by omega), show 2 * j + 2 = 2 * F.num by omega, F.e_num]

/-- The slope stands over `1`. -/
theorem right_relator {φp : Ip →* N ≀ᵣ P} {φm : Im →* N ≀ᵣ P}
    (hp : ∀ g, (φp g).right = F.pp g) (hm : ∀ g, (φm g).right = F.pm g) (k : ℤ) :
    (strandWord (fun j => φp (F.a j)) (fun j => φm (F.b j)) F.num).right = F.word ∧
      (F.relator φp φm k).right = 1 := by
  have h : (strandWord (fun j => φp (F.a j)) (fun j => φm (F.b j)) F.num).right = F.word := by
    simp [strandWord_right, hp, hm, word, prod]
  refine ⟨h, ?_⟩
  rw [relator, ← RegularWreathProduct.rightHom_eq_right, map_mul, map_pow, map_zpow]
  simp only [RegularWreathProduct.rightHom_eq_right, h, hp, F.map_e 0 (Nat.zero_le _), one_zpow,
    mul_one]
  exact F.word_pow

include hκ in
/-- Powers of an element changed by a central function. -/
theorem fibre_mul_pow {L : N ≀ᵣ P} (f : P → V) :
    ∀ n, (fibre κ f * L) ^ n =
      fibre κ (fun x => ∑ i ∈ range n, f ((L.right ^ i)⁻¹ * x)) * L ^ n
  | 0 => by simp [fibre_zero]
  | n + 1 => by
    rw [pow_succ', fibre_mul_pow f n, mul_assoc, ← mul_assoc L, mul_fibre hκ, ← mul_assoc,
      ← mul_assoc, ← fibre_add, mul_assoc, ← pow_succ']
    congr 2
    funext x
    rw [sum_range_succ']
    simp [pow_succ', mul_assoc, add_comm]

include hκ hker in
/-- **Agreement on the circles.** -/
theorem exists_agree_circles [Module ℚ V] (hκinj : Function.Injective κ)
    (hLp : ∀ f : ℕ → P → V, ∃ d : Ip → P → V, IsCocycle F.pp d ∧
      ∀ j < F.num, d (F.ip (F.e (2 * j))) = f j)
    (hLm : ∀ f : ℕ → P → V, ∃ d : Im → P → V, IsCocycle F.pm d ∧
      ∀ j < F.num, d (F.im (F.e (2 * j + 1))) = f j)
    {φp : Ip →* N ≀ᵣ P} {φm : Im →* N ≀ᵣ P} (hp : ∀ g, (φp g).right = F.pp g)
    (hm : ∀ g, (φm g).right = F.pm g)
    (hmod : ∀ d, mapBase q (φp (F.ip d)) = mapBase q (φm (F.im d))) {k : ℤ}
    (hrel : mapBase q (F.relator φp φm k) = 1) {v : P → V}
    (hv : ∀ x, v (F.word⁻¹ * x) = v x) :
    ∃ (ψp : Ip →* N ≀ᵣ P) (ψm : Im →* N ≀ᵣ P), (∀ g, (ψp g).right = F.pp g) ∧
      (∀ g, (ψm g).right = F.pm g) ∧ (mapBase q).comp ψp = (mapBase q).comp φp ∧
      (mapBase q).comp ψm = (mapBase q).comp φm ∧
      (∀ l ≤ 2 * F.num, ψp (F.ip (F.e l)) = ψm (F.im (F.e l))) ∧
      ((∀ l ≤ 2 * F.num, φp (F.ip (F.e l)) = φm (F.im (F.e l))) →
        ψp (F.ip (F.e 0)) = fibre κ v * φp (F.ip (F.e 0))) := by
  choose ε hε using fun d => exists_fibre_mul hker (hmod d)
  obtain ⟨dp, dm, hdp, hdm, hdp0, hd, hd0⟩ := F.exists_cocycles hLp hLm (fun l => ε (F.e l)) 0
  set φp₁ := twist hκ φp hp hdp
  set φm₁ := twist hκ φm hm hdm
  have hp₁ : ∀ g, (φp₁ g).right = F.pp g := twist_right hκ φp hp hdp
  have hm₁ : ∀ g, (φm₁ g).right = F.pm g := twist_right hκ φm hm hdm
  have hag : ∀ l, 1 ≤ l → l < 2 * F.num → φp₁ (F.ip (F.e l)) = φm₁ (F.im (F.e l)) := by
    intro l h1 h2
    simp only [φp₁, φm₁, twist_apply]
    rw [hε, ← mul_assoc, ← fibre_add]
    exact congrArg (· * _) (congrArg (fibre κ) (funext (hd l h1 h2)))
  have hmod₁ : ∀ d, mapBase q (φp₁ (F.ip d)) = mapBase q (φm₁ (F.im d)) := fun d => by
    simp [φp₁, φm₁, mapBase_fibre hker, hmod]
  obtain ⟨η, hη⟩ := exists_fibre_mul hker (hmod₁ (F.e 0))
  set L := strandWord (fun j => φp₁ (F.a j)) (fun j => φm₁ (F.b j)) F.num
  set E := φp₁ (F.ip (F.e 0))
  have hE : E.right = 1 := (hp₁ _).trans (F.map_e 0 (Nat.zero_le _))
  have hLw : L.right = F.word := (F.right_relator hp₁ hm₁ k).1
  have hLE : L * E * L⁻¹ = fibre κ (fun x => -η x) * E := by
    rw [F.conj_strandWord φp₁ φm₁ hag, show E = fibre κ η * φm₁ (F.im (F.e 0)) from hη,
      ← mul_assoc, ← fibre_add]
    simp [fibre_zero]
  have hiter : ∀ i, L ^ i * E * (L ^ i)⁻¹ =
      fibre κ (fun x => ∑ l ∈ range i, -η ((F.word ^ l)⁻¹ * x)) * E := fun i => by
    induction i with
    | zero => simp [fibre_zero]
    | succ i ih =>
      calc L ^ (i + 1) * E * (L ^ (i + 1))⁻¹ = L * (L ^ i * E * (L ^ i)⁻¹) * L⁻¹ := by
            rw [pow_succ']; group
        _ = _ := by
            rw [ih, ← mul_assoc, mul_fibre hκ, mul_assoc, mul_assoc, ← mul_assoc L, hLE,
              ← mul_assoc, ← fibre_add, hLw]
            congr 2
            funext x
            rw [sum_range_succ']
            simp [pow_succ', mul_assoc]
  have hcomm : Commute (L ^ F.dist) E := by
    obtain ⟨σ, hσ⟩ : ∃ σ, F.relator φp₁ φm₁ k = fibre κ σ * 1 := by
      refine exists_fibre_mul hker ?_
      rw [← F.relator_comp, mapBase_twist hκ hker, mapBase_twist hκ hker, F.relator_comp, hrel,
        map_one]
    rw [mul_one] at hσ
    have h : L ^ F.dist = fibre κ σ * (E ^ k)⁻¹ := by
      rw [← hσ]; simp [relator, L, E]
    rw [h]
    exact (commute_fibre hκ hE σ).mul_left ((Commute.refl E).zpow_left k).inv_left
  have hsum : ∀ x, F.orbitSum (fun x => -η x) x = 0 := fun x => by
    have h := hiter F.dist
    rw [hcomm.eq, mul_inv_cancel_right, right_eq_mul] at h
    exact congrFun (fibre_injective κ hκinj (h.trans (fibre_zero κ).symm)) x
  obtain ⟨X, hX, hX0⟩ := F.exists_sub_eq _ hsum
  obtain ⟨dp', dm', hdp', hdm', hdp0', hd', hd0'⟩ :=
    F.exists_cocycles hLp hLm (fun _ _ => 0) (fun x => X x + v x)
  refine ⟨twist hκ φp₁ hp₁ hdp', twist hκ φm₁ hm₁ hdm', twist_right hκ φp₁ hp₁ hdp',
    twist_right hκ φm₁ hm₁ hdm', by rw [mapBase_twist hκ hker, mapBase_twist hκ hker],
    by rw [mapBase_twist hκ hker, mapBase_twist hκ hker], fun l hl => ?_, fun hall => ?_⟩
  · have hzero : twist hκ φp₁ hp₁ hdp' (F.ip (F.e 0)) = twist hκ φm₁ hm₁ hdm' (F.im (F.e 0)) := by
      simp only [twist_apply, hdp0', show φp₁ (F.ip (F.e 0)) = _ from hη, ← mul_assoc, ← fibre_add]
      congr 2
      funext x
      have h := hd0' (fun _ _ _ => rfl) x
      rw [F.e_num] at h
      rw [h, hv, sub_eq_iff_eq_add.1 (hX x)]
      abel
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact hzero
    rcases eq_or_lt_of_le hl with rfl | hl'
    · rw [F.e_num]; exact hzero
    · simp only [twist_apply, hag l hl0 hl']
      congr 2
      funext x
      simpa using hd' l hl0 hl' x
  · have hε0 : ∀ l ≤ 2 * F.num, ε (F.e l) = 0 := fun l hl => by
      refine fibre_injective κ hκinj ?_
      have h := (hall l hl).symm.trans (hε (F.e l))
      rw [right_eq_mul] at h
      rw [h]; exact (fibre_zero κ).symm
    have hη0 : η = 0 := by
      refine fibre_injective κ hκinj ?_
      have h := hd0 (fun l _ hl => hε0 l hl.le)
      rw [F.e_num] at h
      have h1 : φp₁ (F.ip (F.e 0)) = φm₁ (F.im (F.e 0)) := by
        simp only [φp₁, φm₁, twist_apply, hdp0, hall 0 (Nat.zero_le _)]
        congr 2
        funext x
        exact (h x).symm
      rw [show φp₁ (F.ip (F.e 0)) = _ from hη, mul_eq_right] at h1
      exact h1.trans (fibre_zero κ).symm
    have hX' : X = 0 := hX0 (by ext x; simp [hη0])
    simp [twist_apply, φp₁, hdp0', hX', hdp0, fibre_zero, show (0 : P → V) = fun _ => 0 from rfl]

include hκ hker in
/-- **Agreement on the surface.** -/
theorem exists_agree (hκinj : Function.Injective κ)
    {φp : Ip →* N ≀ᵣ P} {φm : Im →* N ≀ᵣ P} (hp : ∀ g, (φp g).right = F.pp g)
    (hm : ∀ g, (φm g).right = F.pm g)
    (hmod : ∀ d, mapBase q (φp (F.ip d)) = mapBase q (φm (F.im d)))
    (hcirc : ∀ l ≤ 2 * F.num, φp (F.ip (F.e l)) = φm (F.im (F.e l))) :
    ∃ (ψp : Ip →* N ≀ᵣ P) (ψm : Im →* N ≀ᵣ P), (∀ g, (ψp g).right = F.pp g) ∧
      (∀ g, (ψm g).right = F.pm g) ∧ (mapBase q).comp ψp = (mapBase q).comp φp ∧
      (mapBase q).comp ψm = (mapBase q).comp φm ∧ (∀ d, ψp (F.ip d) = ψm (F.im d)) ∧
      ∀ l ≤ 2 * F.num, ψp (F.ip (F.e l)) = φp (F.ip (F.e l)) := by
  choose ε hε using fun d => exists_fibre_mul hker (hmod d)
  set pD := F.pp.comp F.ip
  have hcoc : IsCocycle pD ε := fun g h => congrFun (fibre_injective κ hκinj (by
    refine mul_right_cancel (b := φm (F.im (g * h))) ?_
    rw [← hε, fibre_add]
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc (fibre κ fun x => ε h _), show (fibre κ fun x => ε h ((pD g)⁻¹ * x)) *
      φm (F.im g) = φm (F.im g) * fibre κ (ε h) from ?_, mul_assoc, ← hε, ← mul_assoc, ← hε]
    rw [mul_fibre hκ, hm, ← F.comm]
    rfl))
  have hzero : ∀ l ≤ 2 * F.num, ∀ x, ε (F.e l) x = 0 := fun l hl => congrFun (by
    refine fibre_injective κ hκinj ?_
    have h := (hcirc l hl).symm.trans (hε (F.e l))
    rw [right_eq_mul] at h
    rw [h]; exact (fibre_zero κ).symm)
  obtain ⟨dp, dm, hdp, hdm, hdp0, hd⟩ := F.absorb V ε hcoc hzero
  refine ⟨twist hκ φp hp hdp, twist hκ φm hm hdm, twist_right hκ _ _ _, twist_right hκ _ _ _,
    mapBase_twist hκ hker _ _ _, mapBase_twist hκ hker _ _ _, fun d => ?_, fun l hl => ?_⟩
  · rw [twist_apply, twist_apply, hε d, ← mul_assoc, ← fibre_add]
    congr 2
    exact funext (hd d)
  · rw [twist_apply, show dp (F.ip (F.e l)) = fun _ => 0 from funext (hdp0 l hl), fibre_zero,
      one_mul]

include hκ hker in
/-- **One step of the tower.** -/
theorem exists_step [Module ℚ V] (hκinj : Function.Injective κ)
    (hLp : ∀ f : ℕ → P → V, ∃ d : Ip → P → V, IsCocycle F.pp d ∧
      ∀ j < F.num, d (F.ip (F.e (2 * j))) = f j)
    (hLm : ∀ f : ℕ → P → V, ∃ d : Im → P → V, IsCocycle F.pm d ∧
      ∀ j < F.num, d (F.im (F.e (2 * j + 1))) = f j)
    (hgauge : ∀ σ : P → V, (∀ x, σ (F.word⁻¹ * x) = σ x) →
      ∃ δ : Ip → P → V, IsCocycle F.pp δ ∧ (∀ d x, δ (F.ip d) x = 0) ∧ ∀ x, F.orbitSum
        (strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => δ (F.a j))
          (fun _ _ => 0) F.num) x = σ x)
    {φp : Ip →* N ≀ᵣ P} {φm : Im →* N ≀ᵣ P} (hp : ∀ g, (φp g).right = F.pp g)
    (hm : ∀ g, (φm g).right = F.pm g)
    (hmod : ∀ d, mapBase q (φp (F.ip d)) = mapBase q (φm (F.im d))) {k : ℤ}
    (hrel : mapBase q (F.relator φp φm k) = 1) {v : P → V}
    (hv : ∀ x, v (F.word⁻¹ * x) = v x) :
    ∃ (ψp : Ip →* N ≀ᵣ P) (ψm : Im →* N ≀ᵣ P), (∀ g, (ψp g).right = F.pp g) ∧
      (∀ g, (ψm g).right = F.pm g) ∧ (mapBase q).comp ψp = (mapBase q).comp φp ∧
      (mapBase q).comp ψm = (mapBase q).comp φm ∧
      (∀ d, ψp (F.ip d) = ψm (F.im d)) ∧ F.relator ψp ψm k = 1 ∧
      ((∀ l ≤ 2 * F.num, φp (F.ip (F.e l)) = φm (F.im (F.e l))) →
        ψp (F.ip (F.e 0)) = fibre κ v * φp (F.ip (F.e 0))) := by
  obtain ⟨φp₀, φm₁, hp₀, hm₁, hep₀, hem₁, hc₁, hv₀⟩ :=
    F.exists_agree_circles hκ hker hκinj hLp hLm hp hm hmod hrel hv
  obtain ⟨φp₁, φm₂, hp₁, hm₂, hep, hem₂, hag, he₁⟩ :=
    F.exists_agree hκ hker hκinj hp₀ hm₁ (fun d => by
      rw [← MonoidHom.comp_apply, hep₀, ← MonoidHom.comp_apply (mapBase q) φm₁, hem₁]
      exact hmod d) hc₁
  have hep₁ := hep.trans hep₀
  have hv₁ := fun hall => (he₁ 0 (Nat.zero_le _)).trans (hv₀ hall)
  set L := strandWord (fun j => φp₁ (F.a j)) (fun j => φm₂ (F.b j)) F.num
  obtain ⟨σ, hσ⟩ : ∃ σ, F.relator φp₁ φm₂ k = fibre κ σ := by
    obtain ⟨σ, hσ⟩ := exists_fibre_mul hker (x := F.relator φp₁ φm₂ k) (y := 1) (by
      rw [← F.relator_comp, hep₁, hem₂, hem₁, F.relator_comp, hrel, map_one])
    exact ⟨σ, by rwa [mul_one] at hσ⟩
  have hLw : L.right = F.word := (F.right_relator hp₁ hm₂ k).1
  have hcomm : Commute L (φp₁ (F.ip (F.e 0))) := by
    have h := F.conj_strandWord φp₁ φm₂ (fun l _ _ => hag _)
    rw [← hag, mul_inv_eq_iff_eq_mul] at h
    exact h
  have hinv : ∀ x, σ (F.word⁻¹ * x) = σ x := fun x => by
    have h : Commute L (fibre κ σ) := by
      rw [← hσ]; exact ((Commute.refl L).pow_right _).mul_right (hcomm.zpow_right k)
    have h' := (mul_fibre hκ L σ).symm.trans h.eq
    rw [mul_right_cancel_iff, hLw] at h'
    exact congrFun (fibre_injective κ hκinj h') x
  obtain ⟨δ, hδ, hδ0, hδσ⟩ := hgauge (fun x => -σ x) fun x => by simp [hinv]
  refine ⟨twist hκ φp₁ hp₁ hδ, φm₂, twist_right hκ _ _ _, hm₂,
    (mapBase_twist hκ hker _ _ _).trans hep₁, hem₂.trans hem₁, fun d => ?_, ?_, fun hall => ?_⟩
  · rw [twist_apply, show δ (F.ip d) = fun _ => 0 from funext (hδ0 d), fibre_zero, one_mul]
    exact hag d
  · have hword := strandWord_fibre_mul hκ (fun j => φp₁ (F.a j)) (fun j => φm₂ (F.b j))
      (fun j => δ (F.a j)) (fun _ _ => 0) F.num
    simp only [fibre_zero, one_mul, hp₁, hm₂] at hword
    rw [relator, twist_apply, show δ (F.ip (F.e 0)) = fun _ => 0 from funext (hδ0 _), fibre_zero,
      one_mul]
    simp only [twist_apply]
    rw [hword, fibre_mul_pow hκ, mul_assoc]
    show _ * F.relator φp₁ φm₂ k = 1
    rw [hσ, ← fibre_add, ← fibre_zero κ]
    congr 1
    funext x
    have h := hδσ x
    rw [orbitSum] at h
    rw [show L.right = F.word from hLw, h, neg_add_cancel]
  · rw [twist_apply, show δ (F.ip (F.e 0)) = fun _ => 0 from funext (hδ0 _), fibre_zero, one_mul]
    exact hv₁ hall

end Frame

end Manifold3.CyclicSurgery.Tower
