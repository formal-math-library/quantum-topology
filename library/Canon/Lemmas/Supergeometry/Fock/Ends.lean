import Canon.Lemmas.Supergeometry.Fock.Chain
import Canon.Lemmas.Supergeometry.Fock.Contraction
import Mathlib.Tactic.LinearCombination

/-!
# Pieces with ends
-/

open Module Function

noncomputable section

namespace Fock

variable {X X' E E' P : Type*} [InvolutiveNeg X] [InvolutiveNeg X'] [InvolutiveNeg E]
  [InvolutiveNeg E'] [InvolutiveNeg P]

/-- The pieces `x e` at the ends `e` and the signs `τ e` of the ends are those of compact oriented
intervals, doubled by a choice of sign: a piece with an end has exactly two ends, and these have
opposite signs. -/
structure IsEnds (x : E → X) (τ : E → ℝ) : Prop where
  map_neg : ∀ e, x (-e) = -x e
  sign_neg : ∀ e, τ (-e) = τ e
  sign_mul_self : ∀ e, τ e * τ e = 1
  eq_or : ∀ e e', x e = x e' → e = e' ∨ τ e' = -τ e
  exists_other : ∀ e, ∃ e', x e' = x e ∧ τ e' = -τ e

namespace IsEnds

variable {x : E → X} {τ : E → ℝ} (h : IsEnds x τ)

include h

theorem ne_zero (e : E) : τ e ≠ 0 := fun h₀ => by
  have := h.sign_mul_self e
  rw [h₀, mul_zero] at this
  exact zero_ne_one this

theorem ne_neg {e : E} (he : e ≠ -e) : x e ≠ -x e := fun hx => by
  rcases h.eq_or e (-e) (hx.trans (h.map_neg e).symm) with h' | h'
  · exact he h'
  · exact h.ne_zero e (self_eq_neg.1 ((h.sign_neg e).symm.trans h'))

/-- The vector and the functional that belong to an end. -/
def pair : Chain E →ₗ[ℝ] Chain X × Dual ℝ (Chain X) :=
  Chain.lift (fun e => (Chain.of (x e), τ e • Chain.coeff (x e))) fun e => by
    rw [h.map_neg, h.sign_neg, Chain.of_neg, Chain.coeff_neg, smul_neg, Prod.neg_mk]

theorem pair_of (e : E) : h.pair (.of e) = (.of (x e), τ e • Chain.coeff (x e)) :=
  Chain.lift_of _ _ e

theorem fst_pair (w : Chain E) : (h.pair w).1 = Chain.map x h.map_neg w :=
  LinearMap.congr_fun (Chain.hom_ext fun e => by
    rw [LinearMap.comp_apply, h.pair_of, Chain.map_of]
    rfl : .fst ℝ _ (Dual ℝ (Chain X)) ∘ₗ h.pair = Chain.map x h.map_neg) w

theorem sign_add_mul_coeff (e e' : E) : (τ e' + τ e) * Chain.coeff (x e) (.of (x e')) =
    2 * τ e * Chain.coeff e (.of e') := by
  have key : (τ e + τ e) * Chain.coeff (x e) (.of (x e)) = 2 * τ e * Chain.coeff e (.of e) := by
    classical
    by_cases he : e = -e
    · have hx : x e = -x e := (h.map_neg e) ▸ congrArg x he
      simp [Chain.coeff_of, ← he, ← hx]
    · rw [Chain.coeff_of_self he, Chain.coeff_of_self (h.ne_neg he), two_mul]
  by_cases h₁ : e = e'
  · exact h₁ ▸ key
  by_cases h₂ : e = -e'
  · rw [← neg_eq_iff_eq_neg.2 h₂, h.sign_neg, h.map_neg, Chain.of_neg, Chain.of_neg, _root_.map_neg,
      _root_.map_neg, mul_neg, mul_neg, key]
  rw [Chain.coeff_of_ne h₁ h₂, mul_zero]
  by_cases h₃ : x e = x e'
  · rw [(h.eq_or e e' h₃).resolve_left h₁, neg_add_cancel, zero_mul]
  by_cases h₄ : x e = -x e'
  · rw [← h.sign_neg, (h.eq_or e (-e') (h₄.trans (h.map_neg e').symm)).resolve_left h₂,
      neg_add_cancel, zero_mul]
  rw [Chain.coeff_of_ne h₃ h₄, mul_zero]

/-- Green's formula. -/
theorem green (w : Chain E) (e : E) :
    (h.pair w).2 (.of (x e)) + τ e * Chain.coeff (x e) (h.pair w).1 =
      2 * τ e * Chain.coeff e w := by
  let f : Chain E →ₗ[ℝ] ℝ := (LinearMap.applyₗ (.of (x e)) ∘ₗ .snd ℝ (Chain X) _) ∘ₗ h.pair +
    τ e • (Chain.coeff (x e) ∘ₗ .fst ℝ _ (Dual ℝ (Chain X))) ∘ₗ h.pair
  refine LinearMap.congr_fun (Chain.hom_ext fun e' => ?_ : f = (2 * τ e) • Chain.coeff e) w
  simp only [f, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, h.pair_of,
    LinearMap.snd_apply, LinearMap.fst_apply, LinearMap.applyₗ_apply_apply, smul_eq_mul]
  rw [Chain.coeff_comm, ← add_mul, h.sign_add_mul_coeff]

/-- The pieces of some ends cancel if and only if the coefficients of the ends are, up to signs, the
values of a functional. -/
theorem fst_pair_eq_zero_iff [Finite X] {u : Chain E} : (h.pair u).1 = 0 ↔
    ∃ f : Dual ℝ (Chain X), ∀ e, f (.of (x e)) = 2 * τ e * Chain.coeff e u := by
  have := Fintype.ofFinite X
  refine ⟨fun hu => ⟨(h.pair u).2, fun e => ?_⟩, fun ⟨f, hf⟩ => Chain.ext_coeff fun y => ?_⟩
  · rw [← h.green, hu, map_zero, mul_zero, add_zero]
  rw [map_zero]
  by_cases hy : ∃ e, x e = y
  · obtain ⟨e, rfl⟩ := hy
    obtain ⟨e', he', hs⟩ := h.exists_other e
    have h₁ := (h.green u e).trans (hf e).symm
    have h₂ := (h.green u e').trans (hf e').symm
    rw [he', hs] at h₂
    refine (mul_eq_zero.1 ?_).resolve_left (h.ne_zero e)
    linear_combination (h₁ - h₂) / 2
  · rw [h.fst_pair]
    exact Chain.coeff_map_of_notMem _ (not_exists.1 hy) _

end IsEnds

/-- If a linear map `l` to the functionals is skew with respect to `d`, then there is a skew form
that turns `l c` into the values of `l` on the kernel of `d`. -/
theorem exists_form_of_skew {C V : Type*} [AddCommGroup C] [Module ℝ C] [AddCommGroup V]
    [Module ℝ V] (d : C →ₗ[ℝ] V) (l : C →ₗ[ℝ] Dual ℝ V) (h : ∀ c c', l c (d c') + l c' (d c) = 0) :
    ∃ B : LinearMap.BilinForm ℝ V, (∀ v w, B v w = -B w v) ∧
      ∀ c, ∃ c₀, d c₀ = 0 ∧ ∀ v, l c v + B (d c) v = l c₀ v := by
  obtain ⟨g, hg⟩ : ∃ g : V →ₗ[ℝ] C, ∀ c, d (g (d c)) = d c := by
    obtain ⟨g, hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
    obtain ⟨g', hg'⟩ := g.exists_extend
    refine ⟨g', fun c => ?_⟩
    have h₁ := LinearMap.congr_fun hg' (d.rangeRestrict c)
    have h₂ := congrArg Subtype.val (LinearMap.congr_fun hg (d.rangeRestrict c))
    exact (congrArg d h₁).trans h₂
  let B : LinearMap.BilinForm ℝ V := (l ∘ₗ g).flip + (l ∘ₗ g).compl₂ (d ∘ₗ g) - l ∘ₗ g
  have hB (u v) : B u v = l (g v) u + l (g u) (d (g v)) - l (g u) v := rfl
  refine ⟨B, fun v w => ?_, fun c => ⟨c - g (d c), ?_, fun v => ?_⟩⟩
  · rw [hB, hB]
    linear_combination h (g v) (g w)
  · rw [map_sub, hg, sub_self]
  · have h₁ := h (g v) c
    have h₂ := h (c - g (d c)) (g v)
    rw [map_sub d, hg, sub_self, map_zero, add_zero, map_sub, LinearMap.sub_apply] at h₂
    rw [hB, map_sub, LinearMap.sub_apply]
    linear_combination h₁ - h₂

/-- The functionals that vanish at all ends. -/
def vanishing (x : E → X) : Submodule ℝ (Dual ℝ (Chain X)) where
  carrier := {u | ∀ e, u (.of (x e)) = 0}
  add_mem' hu hv e := by rw [LinearMap.add_apply, hu, hv, add_zero]
  zero_mem' _ := rfl
  smul_mem' c u hu e := by rw [LinearMap.smul_apply, hu, smul_zero]

/-- The pieces at the ends `a p` and `b p` are glued for all `p`, so that the ends `o e` remain; the
map `π` sends the old pieces to the new ones, which have the ends `y`. -/
structure IsCut (x : E' → X') (τ : E' → ℝ) (a b : P → E') (o : E → E') (π : X' → X) (y : E → X) :
    Prop where
  isEnds : IsEnds x τ
  fst_neg : ∀ p, a (-p) = -a p
  snd_neg : ∀ p, b (-p) = -b p
  outer_neg : ∀ e, o (-e) = -o e
  proj_neg : ∀ y, π (-y) = -π y
  bijective : Bijective (Sum.elim o (Sum.elim a b))
  sign_snd : ∀ p, τ (b p) = -τ (a p)
  surjective : Surjective π
  proj_outer : ∀ e, π (x (o e)) = y e
  proj_eq : ∀ p, π (x (a p)) = π (x (b p))
  exists_eq : ∀ g : X' → ℝ, (∀ p, g (x (a p)) = g (x (b p))) → ∃ u : X → ℝ, ∀ y, g y = u (π y)

namespace IsCut

variable {x : E' → X'} {τ : E' → ℝ} {a b : P → E'} {o : E → E'} {π : X' → X} {y : E → X}
  (h : IsCut x τ a b o π y)

include h

theorem injective_fst : Injective a := fun p q e =>
  Sum.inl_injective (Sum.inr_injective
    (h.bijective.1 (a₁ := .inr (.inl p)) (a₂ := .inr (.inl q)) e))

theorem injective_snd : Injective b := fun p q e =>
  Sum.inr_injective (Sum.inr_injective
    (h.bijective.1 (a₁ := .inr (.inr p)) (a₂ := .inr (.inr q)) e))

theorem fst_ne_snd (p q : P) : a p ≠ b q := fun e => by
  simpa using h.bijective.1 (a₁ := .inr (.inl p)) (a₂ := .inr (.inr q)) e

theorem fst_ne_outer (p : P) (e : E) : a p ≠ o e := fun h' => by
  simpa using h.bijective.1 (a₁ := .inr (.inl p)) (a₂ := .inl e) h'

theorem snd_ne_outer (p : P) (e : E) : b p ≠ o e := fun h' => by
  simpa using h.bijective.1 (a₁ := .inr (.inr p)) (a₂ := .inl e) h'

/-- The ends that are glued, with opposite signs. -/
def ends : Chain P →ₗ[ℝ] Chain E' :=
  Chain.map a h.fst_neg - Chain.map b h.snd_neg

theorem ends_of (p : P) : h.ends (.of p) = .of (a p) - .of (b p) := by
  rw [ends, LinearMap.sub_apply, Chain.map_of, Chain.map_of]

theorem coeff_fst_ends (p : P) (c : Chain P) : Chain.coeff (a p) (h.ends c) = Chain.coeff p c := by
  rw [ends, LinearMap.sub_apply, map_sub, Chain.coeff_map _ h.injective_fst,
    Chain.coeff_map_of_notMem _ fun q => (h.fst_ne_snd p q).symm, sub_zero]

theorem coeff_snd_ends (p : P) (c : Chain P) : Chain.coeff (b p) (h.ends c) = -Chain.coeff p c := by
  rw [ends, LinearMap.sub_apply, map_sub, Chain.coeff_map _ h.injective_snd,
    Chain.coeff_map_of_notMem _ fun q => h.fst_ne_snd q p, zero_sub]

theorem coeff_outer_ends (e : E) (c : Chain P) : Chain.coeff (o e) (h.ends c) = 0 := by
  rw [ends, LinearMap.sub_apply, map_sub, Chain.coeff_map_of_notMem _ fun q => h.fst_ne_outer q e,
    Chain.coeff_map_of_notMem _ fun q => h.snd_ne_outer q e, sub_zero]

/-- The relations of the cut: the ends that are glued act in the same way, and the functionals on
pieces without ends act by zero. -/
def cut : Submodule ℝ (Chain X' × Dual ℝ (Chain X')) :=
  LinearMap.range (h.isEnds.pair ∘ₗ h.ends) ⊔ functionals (vanishing x)

theorem pair_ends_mem_cut (c : Chain P) : h.isEnds.pair (h.ends c) ∈ h.cut :=
  Submodule.mem_sup_left ⟨c, rfl⟩

/-- The linear map of chains. -/
abbrev proj : Chain X' →ₗ[ℝ] Chain X := Chain.map π h.proj_neg

/-- A functional that has the same value on both sides of the cut comes from the glued pieces. -/
theorem exists_dual_eq {f : Dual ℝ (Chain X')} (hf : ∀ p, f (.of (x (a p))) = f (.of (x (b p)))) :
    ∃ u, f = u ∘ₗ h.proj := by
  obtain ⟨u, hu⟩ := h.exists_eq (fun y => f (.of y)) hf
  refine ⟨Chain.lift u fun y => ?_, Chain.hom_ext fun y => ?_⟩
  · obtain ⟨y, rfl⟩ := h.surjective y
    rw [← h.proj_neg, ← hu, ← hu, Chain.of_neg, map_neg]
  · rw [LinearMap.comp_apply, Chain.map_of, Chain.lift_of, ← hu]

theorem pair_ends_of (p : P) : h.isEnds.pair (h.ends (.of p)) =
    (.of (x (a p)) - .of (x (b p)),
      τ (a p) • (Chain.coeff (x (a p)) + Chain.coeff (x (b p)))) := by
  rw [h.ends_of, map_sub, h.isEnds.pair_of, h.isEnds.pair_of, h.sign_snd]
  refine Prod.ext rfl (LinearMap.ext fun y => ?_)
  simp only [Prod.snd_sub, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    smul_eq_mul]
  ring

/-- The relations of the cut are isotropic. -/
theorem skew (c c' : Chain P) : (h.isEnds.pair (h.ends c)).2 (h.isEnds.pair (h.ends c')).1 +
    (h.isEnds.pair (h.ends c')).2 (h.isEnds.pair (h.ends c)).1 = 0 := by
  let r := h.isEnds.pair ∘ₗ h.ends
  let f : Chain P →ₗ[ℝ] ℝ := (r c).2 ∘ₗ .fst ℝ _ (Dual ℝ (Chain X')) ∘ₗ r +
    LinearMap.applyₗ (r c).1 ∘ₗ .snd ℝ (Chain X') _ ∘ₗ r
  refine LinearMap.congr_fun (Chain.hom_ext fun p => ?_ : f = 0) c'
  have h₁ := h.isEnds.green (h.ends c) (a p)
  have h₂ := h.isEnds.green (h.ends c) (b p)
  rw [h.coeff_fst_ends] at h₁
  rw [h.coeff_snd_ends, h.sign_snd] at h₂
  simp only [f, r, LinearMap.add_apply, LinearMap.comp_apply, h.pair_ends_of, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.applyₗ_apply_apply, map_sub, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply]
  linear_combination h₁ - h₂

theorem exists_of_pair_eq_zero {c : Chain P} (hc : (h.isEnds.pair (h.ends c)).1 = 0) :
    ∃ u ∈ vanishing y, (h.isEnds.pair (h.ends c)).2 = u ∘ₗ h.proj := by
  have key (e : E') := h.isEnds.green (h.ends c) e
  simp only [hc, map_zero, mul_zero, add_zero] at key
  obtain ⟨u, hu⟩ := h.exists_dual_eq (f := (h.isEnds.pair (h.ends c)).2) fun p => by
    rw [key, key, h.coeff_fst_ends, h.coeff_snd_ends, h.sign_snd]
    ring
  refine ⟨u, fun e => ?_, hu⟩
  have := LinearMap.congr_fun hu (.of (x (o e)))
  rw [key, h.coeff_outer_ends, mul_zero, LinearMap.comp_apply, Chain.map_of, h.proj_outer] at this
  exact this.symm

/-- There is a skew form that turns the relations of the cut into functionals on the glued
pieces. -/
theorem exists_skew_form : ∃ B : LinearMap.BilinForm ℝ (Chain X'), (∀ v w, B v w = -B w v) ∧
    ∀ p, ∃ u ∈ vanishing y, ∀ v, τ (a p) *
      (Chain.coeff (x (a p)) v + Chain.coeff (x (b p)) v) + (B (.of (x (a p))) v -
        B (.of (x (b p))) v) = u (h.proj v) := by
  obtain ⟨B, hB, hB'⟩ := exists_form_of_skew (.fst ℝ _ _ ∘ₗ h.isEnds.pair ∘ₗ h.ends)
    (.snd ℝ _ _ ∘ₗ h.isEnds.pair ∘ₗ h.ends) h.skew
  refine ⟨B, hB, fun p => ?_⟩
  obtain ⟨c, hc, e⟩ := hB' (.of p)
  obtain ⟨u, hu, e'⟩ := h.exists_of_pair_eq_zero hc
  refine ⟨u, hu, fun v => ?_⟩
  have h₁ := (e v).trans (LinearMap.congr_fun e' v)
  simp only [LinearMap.comp_apply, h.pair_ends_of, LinearMap.fst_apply, LinearMap.snd_apply,
    map_sub, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul] at h₁
  exact h₁

open Classical in
/-- The part of a bilinear form that belongs to pairs of pieces that are glued together. -/
def localPart (B : LinearMap.BilinForm ℝ (Chain X')) : LinearMap.BilinForm ℝ (Chain X') :=
  Chain.lift (fun y => Chain.lift
    (fun y' => if π y = π y' ∨ π y = -π y' then B (.of y) (.of y') else 0) fun y' => by
      simp only [h.proj_neg, neg_neg, Chain.of_neg, map_neg, or_comm (a := π y = -π y')]
      split_ifs <;> simp) fun y => Chain.hom_ext fun y' => by
        simp only [h.proj_neg, neg_eq_iff_eq_neg, neg_neg, Chain.of_neg, map_neg, Chain.lift_of,
          or_comm (a := π y = -π y'), LinearMap.neg_apply]
        split_ifs <;> simp

open Classical in
theorem localPart_of (B : LinearMap.BilinForm ℝ (Chain X')) (y y' : X') :
    h.localPart B (.of y) (.of y') =
      if π y = π y' ∨ π y = -π y' then B (.of y) (.of y') else 0 := by
  rw [localPart, Chain.lift_of, Chain.lift_of]

theorem exists_local_form : ∃ B : LinearMap.BilinForm ℝ (Chain X'), (∀ v, B v v = 0) ∧
    (∀ y y', π y ≠ π y' → π y ≠ -π y' → B (.of y) (.of y') = 0) ∧
      ∀ p, ∃ u ∈ vanishing y, ∀ v, τ (a p) *
        (Chain.coeff (x (a p)) v + Chain.coeff (x (b p)) v) + (B (.of (x (a p))) v -
          B (.of (x (b p))) v) = u (h.proj v) := by
  classical
  obtain ⟨B, hB, hu⟩ := h.exists_skew_form
  have hB' : h.localPart B = -(h.localPart B).flip := Chain.hom_ext fun y =>
    Chain.hom_ext fun y' => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.flip_apply, h.localPart_of,
        h.localPart_of, hB (.of y'), eq_comm (a := π y'), eq_comm (a := π y'), neg_eq_iff_eq_neg]
      split_ifs <;> simp
  refine ⟨h.localPart B, fun v => ?_, fun y y' h₁ h₂ => ?_, fun p => ?_⟩
  · exact self_eq_neg.1 (LinearMap.congr_fun (LinearMap.congr_fun hB' v) v)
  · rw [h.localPart_of, if_neg (not_or.2 ⟨h₁, h₂⟩)]
  obtain ⟨u, hu, e⟩ := hu p
  let ξ := π (x (a p))
  obtain ⟨u', hu'⟩ : ∃ u' : Dual ℝ (Chain X), ∀ η,
      u' (.of η) = if ξ = η ∨ ξ = -η then u (.of η) else 0 := by
    refine ⟨Chain.lift (fun η => if ξ = η ∨ ξ = -η then u (.of η) else 0) fun η => ?_,
      Chain.lift_of _ _⟩
    simp only [neg_neg, or_comm (a := ξ = -η), Chain.of_neg, map_neg]
    split_ifs <;> simp
  refine ⟨u', fun e => ?_, fun v => ?_⟩
  · rw [hu']
    split_ifs
    exacts [hu e, rfl]
  · refine LinearMap.congr_fun (Chain.hom_ext fun y => ?_ : τ (a p) • (Chain.coeff (x (a p)) +
      Chain.coeff (x (b p))) + (h.localPart B (.of (x (a p))) - h.localPart B (.of (x (b p)))) =
        u' ∘ₗ h.proj) v
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, Chain.map_of, hu', h.localPart_of, h.localPart_of, ← h.proj_eq,
      smul_eq_mul]
    split_ifs with hy
    · rw [e, Chain.map_of]
    · have key {z : X'} (hz : π z = ξ) : Chain.coeff z (.of y) = 0 :=
        Chain.coeff_of_ne (fun e => hy (.inl (hz.symm.trans (congrArg π e)))) fun e =>
          hy (.inr (hz.symm.trans ((congrArg π e).trans (h.proj_neg y))))
      rw [key rfl, key (h.proj_eq p).symm, add_zero, mul_zero, sub_zero, add_zero]

/-- There is an alternating form, which pairs only pieces that are glued together, that turns the
relations of the cut into functionals on the glued pieces. -/
theorem exists_form : ∃ B : LinearMap.BilinForm ℝ (Chain X'), (∀ v, B v v = 0) ∧
    (∀ y y', π y ≠ π y' → π y ≠ -π y' → B (.of y) (.of y') = 0) ∧ ∀ q ∈ h.cut, h.proj q.1 = 0 ∧
      ∃ u ∈ vanishing y, q.2 + B q.1 = u ∘ₗ h.proj := by
  obtain ⟨B, hB, hB', hu⟩ := h.exists_local_form
  let N : Submodule ℝ (Chain X' × Dual ℝ (Chain X')) :=
    LinearMap.ker (h.proj ∘ₗ .fst ℝ _ (Dual ℝ (Chain X'))) ⊓
      ((vanishing y).map (LinearMap.lcomp ℝ ℝ h.proj)).comap
        (.snd ℝ (Chain X') _ + B ∘ₗ .fst ℝ _ (Dual ℝ (Chain X')))
  refine ⟨B, hB, hB', ?_⟩
  suffices h.cut ≤ N from fun q hq => ⟨(this hq).1, let ⟨u, hu, e⟩ := (this hq).2; ⟨u, hu, e.symm⟩⟩
  refine sup_le ?_ ?_
  · rintro _ ⟨c, rfl⟩
    refine Chain.apply_mem (h.isEnds.pair ∘ₗ h.ends) (N := N) (fun p => ?_) c
    obtain ⟨u, hu, e⟩ := hu p
    rw [LinearMap.comp_apply, h.pair_ends_of]
    refine ⟨?_, u, hu, LinearMap.ext fun v => ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply, map_sub,
        Chain.map_of, Chain.map_of, h.proj_eq, sub_self]
    · simp only [LinearMap.lcomp_apply, ← e, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, map_sub, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul]
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, rfl⟩ := h.exists_dual_eq (f := f) fun p => by rw [hf, hf]
    refine ⟨map_zero h.proj, u, fun e => ?_, ?_⟩
    · have := hf (o e)
      rwa [LinearMap.comp_apply, Chain.map_of, h.proj_outer] at this
    · exact (add_zero _).symm.trans (congrArg _ (map_zero B).symm)

theorem mem_cut_of_mem_vanishing [Finite X'] [Finite P] {u : Dual ℝ (Chain X)}
    (hu : u ∈ vanishing y) : (0, u ∘ₗ h.proj) ∈ h.cut := by
  have := Fintype.ofFinite P
  obtain ⟨c, hc⟩ := Chain.exists_coeff_eq (fun p => τ (a p) / 2 * u (.of (π (x (a p))))) fun p => by
    rw [h.fst_neg, h.isEnds.sign_neg, h.isEnds.map_neg, h.proj_neg, Chain.of_neg, map_neg, mul_neg]
  have hw (e) : 2 * τ e * Chain.coeff e (h.ends c) = u (.of (π (x e))) := by
    obtain ⟨e | p | p, rfl⟩ := h.bijective.2 e
    · rw [Sum.elim_inl, h.coeff_outer_ends, mul_zero, h.proj_outer, hu]
    · rw [Sum.elim_inr, Sum.elim_inl, h.coeff_fst_ends, hc]
      linear_combination u (.of (π (x (a p)))) * h.isEnds.sign_mul_self (a p)
    · rw [Sum.elim_inr, Sum.elim_inr, h.coeff_snd_ends, hc, h.sign_snd, ← h.proj_eq]
      linear_combination u (.of (π (x (a p)))) * h.isEnds.sign_mul_self (a p)
  have h₁ : (h.isEnds.pair (h.ends c)).1 = 0 := h.isEnds.fst_pair_eq_zero_iff.2
    ⟨u ∘ₗ h.proj, fun e => (congrArg u (Chain.map_of _ _ _)).trans (hw e).symm⟩
  refine (congrArg (· ∈ h.cut) (?_ : h.isEnds.pair (h.ends c) +
    (0, u ∘ₗ h.proj - (h.isEnds.pair (h.ends c)).2) = _)).mp
      (add_mem (h.pair_ends_mem_cut c) (Submodule.mem_sup_right (mem_functionals
        fun e => ?_)))
  · exact Prod.ext ((add_zero _).trans h₁) (add_sub_cancel _ _)
  · have := (h.isEnds.green (h.ends c) e).trans (hw e)
    rw [h₁, map_zero, mul_zero, add_zero] at this
    rw [LinearMap.sub_apply, LinearMap.comp_apply, Chain.map_of, this, sub_self]

theorem exists_mem_cut {v : Chain X'} (hv : h.proj v = 0) : ∃ f, (v, f) ∈ h.cut := by
  let d : Chain P →ₗ[ℝ] Chain X' := .fst ℝ _ (Dual ℝ (Chain X')) ∘ₗ h.isEnds.pair ∘ₗ h.ends
  by_contra hn
  obtain ⟨f, hf, hd⟩ := (LinearMap.range d).exists_le_ker_of_notMem (v := v) fun ⟨c, hc⟩ =>
    hn ⟨_, Submodule.mem_sup_left ⟨c, Prod.ext hc rfl⟩⟩
  obtain ⟨u, rfl⟩ := h.exists_dual_eq (f := f) fun p => sub_eq_zero.1 (by
    have := hd ⟨.of p, rfl⟩
    rwa [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, h.pair_ends_of,
      LinearMap.fst_apply, map_sub] at this)
  exact hf ((congrArg u hv).trans (map_zero u))

end IsCut

end Fock

end
