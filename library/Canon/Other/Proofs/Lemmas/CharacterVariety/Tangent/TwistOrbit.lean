import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Twist
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.Spanning

/-!
# Traces of the orbit of the arcs under twists

On the doubled disc with holes the twists along the circles about consecutive holes of one sheet,
along those about the last holes of the other, and along the loops through an arc across one hole
act on the loops `x` about the holes and the arcs `s`. A set of loops that contains the arcs and is
kept by these twists and by conjugation contains every increasing product of the loops `x k` and
their images `z k` under the twists through the arcs, so its traces generate the coordinate ring.

## Main results

* `arcValue_mem`, `prefixProd_mem`, `piece_mem`: the loops in the set;
* `adjoin_traces_of_isTwistInvariant`: the traces of the set generate.
-/

namespace Canon.CharacterVariety.HandlebodyDensity

variable {G : Type*} [Group G]

namespace Tuple

variable (P : Tuple G)

/-- The product of the loops on the upper sheet about the holes from `i` to before `j`. -/
def rangeProd (i j : ℕ) : G :=
  (prefixProd P.x i)⁻¹ * prefixProd P.x j

/-- The twist about the holes from `i` to before `j` on the upper sheet, by the element `m`. -/
def rangeTwist (i j : ℕ) (m : G) : Tuple G :=
  ⟨fun l => if i ≤ l ∧ l < j then m * P.x l * m⁻¹ else P.x l,
    fun l => if i ≤ l ∧ l < j then P.s l * m⁻¹ else P.s l⟩

/-- The image of the loop about the `k`th hole under the twist through its arc. -/
def arcValue (k : ℕ) : G :=
  (P.s k)⁻¹ * ((prefixProd P.y k)⁻¹ * prefixProd P.x k) * P.x k

/-- The twist through the arc across the `k`th hole. -/
def arcTwist (k : ℕ) : Tuple G :=
  ⟨Function.update P.x k (P.arcValue k), P.s⟩

/-- The inverse twist through the arc across the `k`th hole. -/
def arcTwistInv (k : ℕ) : Tuple G :=
  ⟨Function.update P.x k ((prefixProd P.x k)⁻¹ * prefixProd P.y k * P.s k * P.x k), P.s⟩

/-- An endomorphism keeping `Γ` takes the first `g` loops of `P` to those of `Q`. -/
def IsMove (g : ℕ) (Γ : Set G) (Q : Tuple G) : Prop :=
  ∃ φ : G →* G, (∀ l < g, φ (P.x l) = Q.x l) ∧ (∀ l < g, φ (P.s l) = Q.s l) ∧ ∀ w ∈ Γ, φ w ∈ Γ

/-- The set `Γ` contains the arcs and is kept by conjugation and by the twists. -/
structure IsTwistInvariant (g : ℕ) (Γ : Set G) : Prop where
  seed : ∀ k < g, (P.s k)⁻¹ ∈ Γ
  conj : ∀ c, ∀ w ∈ Γ, c * w * c⁻¹ ∈ Γ
  arc : ∀ k < g, P.IsMove g Γ (P.arcTwist k)
  arcInv : ∀ k < g, P.IsMove g Γ (P.arcTwistInv k)
  range : ∀ i j, i < j → j ≤ g → P.IsMove g Γ (P.rangeTwist i j (P.rangeProd i j))
  rangeInv : ∀ i j, i < j → j ≤ g → P.IsMove g Γ (P.rangeTwist i j (P.rangeProd i j)⁻¹)
  outerZero : P.IsMove g Γ ((Twist.outer 0).act (suffixProd g P.y 0) P)
  outerInv : ∀ k < g, P.IsMove g Γ ((Twist.outer k).act (suffixProd g P.y k)⁻¹ P)

variable {P} {g : ℕ}

theorem map_prefixProd_x {φ : G →* G} {Q : Tuple G} (hx : ∀ l < g, φ (P.x l) = Q.x l) {k : ℕ}
    (hk : k ≤ g) : φ (prefixProd P.x k) = prefixProd Q.x k := by
  rw [map_prefixProd]
  exact prefixProd_congr fun i hi => hx i (by omega)

theorem map_prefixProd_y {φ : G →* G} {Q : Tuple G} (hx : ∀ l < g, φ (P.x l) = Q.x l)
    (hs : ∀ l < g, φ (P.s l) = Q.s l) {k : ℕ} (hk : k ≤ g) :
    φ (prefixProd P.y k) = prefixProd Q.y k := by
  rw [map_prefixProd]
  exact prefixProd_congr fun i hi => by simp [y, hx i (by omega), hs i (by omega)]

theorem prefixProd_rangeTwist {i j : ℕ} {m : G} (hij : i ≤ j)
    (hm : Commute m (P.rangeProd i j)) :
    prefixProd (P.rangeTwist i j m).x j = prefixProd P.x j := by
  have key : ∀ l, i ≤ l → l ≤ j → prefixProd (P.rangeTwist i j m).x l =
      prefixProd P.x i * m * P.rangeProd i l * m⁻¹ := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base =>
      intro _
      rw [prefixProd_congr (y := P.x) fun k hk => by simp [rangeTwist, Nat.not_le.2 hk]]
      simp [rangeProd]
    | succ l hl ih =>
      intro hlj
      rw [prefixProd_succ, ih (by omega), rangeProd, rangeProd, prefixProd_succ]
      simp [rangeTwist, hl, show l < j by omega, mul_assoc]
  rw [key j hij le_rfl, mul_assoc (prefixProd P.x i), hm.eq, ← mul_assoc (prefixProd P.x i)]
  simp [rangeProd]

theorem y_rangeTwist (i j : ℕ) (m : G) (l : ℕ) : (P.rangeTwist i j m).y l = P.y l := by
  simp only [y, rangeTwist]
  split_ifs <;> group

variable (hP : P.Relation g) {Γ : Set G} (hΓ : P.IsTwistInvariant g Γ)
include hP hΓ

/-- The twist through an arc takes the loop about its hole into the set. -/
theorem arcValue_mem {k : ℕ} (hk : k < g) : P.arcValue k ∈ Γ := by
  have hP' : prefixProd P.y g = prefixProd P.x g := hP
  obtain ⟨φ, hx, hs, hφ⟩ := hΓ.outerZero
  have h1 : (prefixProd P.x g * P.s k)⁻¹ ∈ Γ := by
    have := hφ _ (hΓ.seed k hk)
    rw [map_inv, hs k hk] at this
    rw [← hP', ← suffixProd_zero]
    simpa [Twist.act] using this
  obtain ⟨φ, hx, hs, hφ⟩ := hΓ.outerInv k hk
  have h2 : (prefixProd P.y k * P.s k)⁻¹ ∈ Γ := by
    have := hφ _ h1
    rw [map_inv, map_mul, map_prefixProd_x hx le_rfl, hs k hk] at this
    simpa [Twist.act, suffixProd, ← hP', mul_assoc] using this
  obtain ⟨φ, hx, hs, hφ⟩ := hΓ.range 0 (k + 1) k.succ_pos hk
  have h3 := hφ _ h2
  rw [map_inv, map_mul, map_prefixProd_y hx hs hk.le, hs k hk,
    prefixProd_congr (y := P.y) fun l _ => P.y_rangeTwist 0 (k + 1) _ l] at h3
  convert hΓ.conj ((P.rangeProd 0 (k + 1))⁻¹) _ h3 using 1
  simp [arcValue, rangeTwist, rangeProd, prefixProd_succ, mul_assoc]

/-- Loops about holes before an arc may be put in front of its loop. -/
theorem prefixProd_mul_arcValue_mem (J : ℕ → Bool) {k : ℕ} (hk : k < g) :
    ∀ i ≤ k, prefixProd (fun l => cond (J l) (P.x l) 1) i * P.arcValue k ∈ Γ := by
  intro i
  induction i with
  | zero => exact fun _ => by simpa using arcValue_mem hP hΓ hk
  | succ i ih =>
    intro hi
    have h0 := ih (by omega)
    rw [prefixProd_succ]
    cases hJ : J i
    · simpa [hJ] using h0
    -- the two twists about the holes from `i` and from `i + 1`
    set e := prefixProd (fun l => cond (J l) (P.x l) 1) i
    obtain ⟨φ, hx, hs, hφ⟩ := hΓ.range i (k + 1) (by omega) hk
    obtain ⟨ψ, hx', hs', hψ⟩ := hΓ.rangeInv (i + 1) (k + 1) (by omega) hk
    have hfix : ∀ {f : G →* G} {a : ℕ} {m : G},
        (∀ l < g, f (P.x l) = (P.rangeTwist a (k + 1) m).x l) → ∀ l < a, l < g →
        f (P.x l) = P.x l := fun hf l hl hlg => by
      rw [hf l hlg]; simp [rangeTwist, Nat.not_le.2 hl]
    have he : ∀ {f : G →* G}, (∀ l < i, l < g → f (P.x l) = P.x l) → f e = e := fun hf => by
      rw [map_prefixProd]
      refine prefixProd_congr fun l hl => ?_
      cases hJl : J l <;> simp [hJl, hf l hl (by omega)]
    set m := P.rangeProd i (k + 1)
    set m' := P.rangeProd (i + 1) (k + 1)
    set Y := (prefixProd P.y k)⁻¹
    set W := prefixProd P.x (k + 1)
    have hz : ∀ Q : Tuple G, (Q.s k)⁻¹ * ((prefixProd Q.y k)⁻¹ * prefixProd Q.x (k + 1)) =
        Q.arcValue k := fun Q => by simp [arcValue, prefixProd_succ, mul_assoc]
    have h1 := hφ _ h0
    rw [map_mul, he fun l hl => hfix hx l hl, ← hz, map_mul, map_mul, map_inv, map_inv, hs k hk,
      map_prefixProd_y hx hs hk.le, map_prefixProd_x hx hk,
      prefixProd_congr (y := P.y) fun l _ => P.y_rangeTwist i (k + 1) _ l,
      prefixProd_rangeTwist (by omega) (Commute.refl m)] at h1
    have hm : m = P.x i * m' := by simp [m, m', rangeProd, prefixProd_succ, mul_assoc]
    have hψm : ψ m = P.x i * m' := by
      rw [hm, map_mul, hfix hx' i i.lt_succ_self (by omega)]
      congr 1
      show ψ ((prefixProd P.x (i + 1))⁻¹ * prefixProd P.x (k + 1)) = _
      rw [map_mul, map_inv, map_prefixProd_x hx' hk,
        prefixProd_rangeTwist (by omega) (Commute.refl m').inv_left,
        map_prefixProd_x hx' (by omega)]
      rw [prefixProd_congr (y := P.x) fun l hl => by
        simp only [rangeTwist, show ¬(i + 1 ≤ l ∧ l < k + 1) by omega, if_false]]
      rfl
    have h2 := hψ _ h1
    rw [map_mul, he fun l hl => hfix hx' l (hl.trans i.lt_succ_self), map_mul, map_inv, map_mul,
      map_inv, map_prefixProd_y hx' hs' hk.le, map_prefixProd_x hx' hk,
      prefixProd_congr (y := P.y) fun l _ => P.y_rangeTwist (i + 1) (k + 1) _ l,
      prefixProd_rangeTwist (by omega) (Commute.refl m').inv_left] at h2
    convert h2 using 1
    simp only [rangeTwist, show i ≤ k by omega, k.lt_succ_self, and_self, if_true, cond_true,
      map_mul,
      map_inv, hs' k hk, show i + 1 ≤ k by omega, hψm, ← hz]
    group

/-- The increasing products of loops about the holes lie in the set. -/
theorem prefixProd_mem (J : ℕ → Bool) (hJ : ∃ k < g, J k = true) :
    prefixProd (fun l => cond (J l) (P.x l) 1) g ∈ Γ := by
  classical
  obtain ⟨k, hk, hJk, hmax⟩ : ∃ k < g, J k = true ∧ ∀ l < g, k < l → J l = false := by
    obtain ⟨k₀, hk₀, hJk₀⟩ := hJ
    have hne : ((Finset.range g).filter fun l => J l = true).Nonempty := ⟨k₀, by simp [hk₀, hJk₀]⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ id hne
    simp only [Finset.mem_filter, Finset.mem_range, id] at hk hmax
    exact ⟨k, hk.1, hk.2, fun l hl hkl => by
      by_contra h; exact (hmax l ⟨hl, by simpa using h⟩).not_gt hkl⟩
  have h0 := prefixProd_mul_arcValue_mem hP hΓ J hk k le_rfl
  obtain ⟨φ, hx, hs, hφ⟩ := hΓ.arcInv k hk
  have h1 := hφ _ h0
  have htail : ∀ n, k + 1 ≤ n → n ≤ g → prefixProd (fun l => cond (J l) (P.x l) 1) n =
      prefixProd (fun l => cond (J l) (P.x l) 1) (k + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      intro hng
      rw [prefixProd_succ, ih (by omega), hmax n (by omega) (by omega)]
      simp
  rw [htail g hk le_rfl, prefixProd_succ, hJk]
  convert h1 using 1
  simp only [arcValue, map_mul, map_inv, map_prefixProd_x hx hk.le, map_prefixProd_y hx hs hk.le,
    hx k hk, hs k hk, cond_true, map_prefixProd φ]
  have e1 : ∀ l, l ≤ k → prefixProd (P.arcTwistInv k).x l = prefixProd P.x l := fun l hl =>
    prefixProd_congr fun i hi => Function.update_of_ne (by omega) ..
  have e2 : prefixProd (P.arcTwistInv k).y k = prefixProd P.y k := prefixProd_congr fun i hi => by
    simp [y, arcTwistInv, Function.update_of_ne (show i ≠ k by omega)]
  rw [e1 k le_rfl, e2, prefixProd_congr (x := φ ∘ _) (y := fun l => cond (J l) (P.x l) 1)
    fun i hi => ?_]
  · simp [arcTwistInv, mul_assoc]
  · cases hi' : J i <;>
      simp [hi', hx i (by omega), arcTwistInv, Function.update_of_ne (show i ≠ k by omega)]

/-- The increasing products of loops about the holes and their images under the twists through
the arcs lie in the set. -/
theorem piece_mem (q : ℕ → Bool × Bool) (hq : ∃ k < g, q k ≠ (false, false)) :
    ∀ i ≤ g, prefixProd (fun l => if l < i then
      cond (q l).1 (P.x l) 1 * cond (q l).2 (P.arcValue l) 1
      else cond ((q l).1 || (q l).2) (P.x l) 1) g ∈ Γ := by
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨k, hk, hk'⟩ := hq
    simpa using prefixProd_mem hP hΓ (fun l => (q l).1 || (q l).2) ⟨k, hk, by
      revert hk'; rcases q k with ⟨x, z⟩; cases x <;> cases z <;> simp⟩
  | succ i ih =>
    intro hi
    have h0 := ih (by omega)
    rcases hqi : q i with ⟨x, z⟩
    cases z
    · convert h0 using 2
      funext l
      rcases lt_trichotomy l i with hl | rfl | hl
      · simp [hl, hl.trans i.lt_succ_self]
      · simp [hqi]
      · simp [Nat.not_lt.2 hl.le, show ¬l < i + 1 by omega]
    obtain ⟨φ, hx, hs, hφ⟩ := hΓ.arc i hi
    have h1 := hφ _ h0
    have hx' : ∀ l < g, l ≠ i → φ (P.x l) = P.x l := fun l hl hli => by
      rw [hx l hl]; exact Function.update_of_ne hli ..
    have harc : ∀ {f : G →* G} {l : ℕ}, l < g → (∀ r ≤ l, f (P.x r) = P.x r) →
        (∀ r ≤ l, f (P.s r) = P.s r) → f (P.arcValue l) = P.arcValue l := fun {f l} hl hfx hfs => by
      have e1 : f (prefixProd P.x l) = prefixProd P.x l := by
        rw [map_prefixProd]; exact prefixProd_congr fun r hr => hfx r hr.le
      have e2 : f (prefixProd P.y l) = prefixProd P.y l := by
        rw [map_prefixProd]
        exact prefixProd_congr fun r hr => by simp [y, hfx r hr.le, hfs r hr.le]
      simp [arcValue, e1, e2, hfx l le_rfl, hfs l le_rfl]
    rw [map_prefixProd] at h1
    cases x
    · convert h1 using 1
      refine prefixProd_congr fun l hl => ?_
      rcases lt_trichotomy l i with hli | rfl | hli
      · have := harc hl (fun r hr => hx' r (by omega) (by omega)) fun r hr => hs r (by omega)
        cases hl1 : (q l).1 <;> cases hl2 : (q l).2 <;>
          simp [hl1, hl2, hli, hli.trans i.lt_succ_self, hx' l hl hli.ne, this]
      · simp [hqi, hx l hl, arcTwist]
      · cases hl3 : ((q l).1 || (q l).2) <;>
          simp [Nat.not_lt.2 hli.le, show ¬l < i + 1 by omega, hl3, hx' l hl hli.ne']
    obtain ⟨ψ, hψx, hψs, hψ⟩ := hΓ.range i (i + 1) i.lt_succ_self hi
    have hm : P.rangeProd i (i + 1) = P.x i := by simp [rangeProd, prefixProd_succ]
    have h2 := hψ _ h1
    rw [map_prefixProd] at h2
    convert h2 using 1
    have hψx' : ∀ l < g, ψ (P.x l) = P.x l := fun l hl => by
      rw [hψx l hl, rangeTwist, hm]
      simp only
      split_ifs with h
      · rw [show l = i by omega]; group
      · rfl
    have hψs' : ∀ l < g, l ≠ i → ψ (P.s l) = P.s l := fun l hl hli => by
      rw [hψs l hl]; simp only [rangeTwist, show ¬(i ≤ l ∧ l < i + 1) by omega, if_false]
    refine prefixProd_congr fun l hl => ?_
    rcases lt_trichotomy l i with hli | rfl | hli
    · have e1 := harc hl (fun r hr => hx' r (by omega) (by omega)) fun r hr => hs r (by omega)
      have e2 := harc hl (fun r hr => hψx' r (by omega)) fun r hr => hψs' r (by omega) (by omega)
      cases hl1 : (q l).1 <;> cases hl2 : (q l).2 <;>
        simp [hl1, hl2, hli, hli.trans i.lt_succ_self, hx' l hl hli.ne, e1, e2, hψx' l hl]
    · simp only [hqi, Function.comp_apply, lt_irrefl, if_false, l.lt_succ_self, if_true, cond_true,
        Bool.true_or, hx l hl, arcTwist, Function.update_self, arcValue, map_mul, map_inv,
        map_prefixProd_x hψx hl.le, map_prefixProd_y hψx hψs hl.le, hψx l hl, hψs l hl]
      rw [prefixProd_congr (x := (P.rangeTwist l (l + 1) _).x) (y := P.x) fun r hr => by
          simp [rangeTwist, Nat.not_le.2 hr],
        prefixProd_congr (x := (P.rangeTwist l (l + 1) _).y) (y := P.y) fun r _ =>
          P.y_rangeTwist l (l + 1) _ r]
      simp [rangeTwist, hm, mul_assoc]
    · cases hl3 : ((q l).1 || (q l).2) <;>
        simp [Nat.not_lt.2 hli.le, show ¬l < i + 1 by omega, hl3, hx' l hl hli.ne', hψx' l hl]

omit hP hΓ in
theorem s_mem_closure {k : ℕ} (hk : k < g) :
    P.s k ∈ Subgroup.closure ((P.x '' Set.Iio g) ∪ (P.arcValue '' Set.Iio g)) := by
  set H := Subgroup.closure ((P.x '' Set.Iio g) ∪ (P.arcValue '' Set.Iio g))
  have hx : ∀ l < g, P.x l ∈ H := fun l hl => Subgroup.subset_closure (.inl ⟨l, hl, rfl⟩)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hprod : ∀ (f : ℕ → G) n, (∀ l < n, f l ∈ H) → prefixProd f n ∈ H := fun f n => by
      induction n with
      | zero => exact fun _ => one_mem H
      | succ n ihn =>
        exact fun hf => mul_mem (ihn fun l hl => hf l (by omega)) (hf n n.lt_succ_self)
    have e : P.s k = (prefixProd P.y k)⁻¹ * prefixProd P.x k * P.x k * (P.arcValue k)⁻¹ := by
      simp [arcValue, mul_assoc]
    rw [e]
    refine mul_mem (mul_mem
      (mul_mem (inv_mem (hprod _ _ fun l hl => ?_)) (hprod _ _ fun l hl => ?_))
      (hx k hk)) (inv_mem (Subgroup.subset_closure (.inr ⟨k, hk, rfl⟩)))
    · have hs := ih l hl (hl.trans hk)
      exact mul_mem (mul_mem hs (hx l (by omega))) (inv_mem hs)
    · exact hx l (by omega)

end Tuple

end Canon.CharacterVariety.HandlebodyDensity

namespace Canon.CharacterVariety.Tangent

open HandlebodyDensity

universe u

variable {π : Type u} [Group π] {g : ℕ}

/-- The loop of the empty pattern is one. -/
theorem prefixLoop_of_empty {a b : Fin g → π} {p : Fin g → Bool × Bool}
    (h : ∀ i, p i = (false, false)) {k : ℕ} : prefixLoop a b p k = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hx)
    simp [letterA, letterB, h i]

/-- The traces of a set of loops kept by the twists generate the coordinate ring. -/
theorem adjoin_traces_of_isTwistInvariant {P : Tuple π} (hP : P.Relation g)
    (hgen : Subgroup.closure ((P.x '' Set.Iio g) ∪ (P.s '' Set.Iio g)) = ⊤) {Γ : Set π}
    (hΓ : P.IsTwistInvariant g Γ) :
    Algebra.adjoin ℂ (regularTraceFunction π '' Γ) = ⊤ := by
  classical
  set a : Fin g → π := fun i => P.x i
  set b : Fin g → π := fun i => (P.arcValue i)⁻¹
  have hw : Subgroup.closure (Set.range fun k : Fin (g * 2) =>
      cond ((finProdFinEquiv.symm k).2 == 0) (a (finProdFinEquiv.symm k).1)
        (b (finProdFinEquiv.symm k).1)⁻¹) = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    have hsub : ((P.x '' Set.Iio g) ∪ (P.arcValue '' Set.Iio g)) ⊆ Set.range fun k : Fin (g * 2) =>
        cond ((finProdFinEquiv.symm k).2 == 0) (a (finProdFinEquiv.symm k).1)
          (b (finProdFinEquiv.symm k).1)⁻¹ := by
      rintro _ (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
      · exact ⟨finProdFinEquiv (⟨l, hl⟩, 0), by simp [a]⟩
      · exact ⟨finProdFinEquiv (⟨l, hl⟩, 1), by simp [b]⟩
    rintro _ (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact Subgroup.subset_closure (hsub (.inl ⟨l, hl, rfl⟩))
    · exact Subgroup.closure_mono hsub (Tuple.s_mem_closure hl)
  rw [eq_top_iff, ← adjoin_traces_sortedProd hw, Algebra.adjoin_le_iff]
  rintro _ ⟨s, rfl⟩
  obtain ⟨p, hp⟩ := exists_handleLoop_eq_sortedProd a b s
  show regularTraceFunction π _ ∈ Algebra.adjoin ℂ _
  rw [← hp]
  set q : ℕ → Bool × Bool := fun l => if h : l < g then p ⟨l, h⟩ else (false, false)
  have hloop : handleLoop a b p = prefixProd (fun l => if l < g then
      cond (q l).1 (P.x l) 1 * cond (q l).2 (P.arcValue l) 1
      else cond ((q l).1 || (q l).2) (P.x l) 1) g := by
    suffices ∀ n ≤ g, prefixLoop a b p n = prefixProd (fun l => if l < g then
      cond (q l).1 (P.x l) 1 * cond (q l).2 (P.arcValue l) 1
      else cond ((q l).1 || (q l).2) (P.x l) 1) n from this g le_rfl
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have e := prefixLoop_succ a b p ⟨n, hn⟩
      simp only at e
      rw [e, ih (by omega), prefixProd_succ]
      simp [letterA, letterB, a, b, q, show n < g by omega]
  by_cases hp0 : ∀ i, p i = (false, false)
  · rw [handleLoop, prefixLoop_of_empty hp0,
      show regularTraceFunction π 1 = algebraMap ℂ (coordinateRing π) 2 from
        coordinateRing_ext fun σ => by simp [evalPoint, regularTraceFunction_point]]
    exact Subalgebra.algebraMap_mem _ _
  · obtain ⟨k, hk⟩ := not_forall.1 hp0
    refine Algebra.subset_adjoin ⟨_, ?_, rfl⟩
    rw [hloop]
    exact Tuple.piece_mem hP hΓ q ⟨k, k.2, by simp [q, hk]⟩ g le_rfl

end Canon.CharacterVariety.Tangent
