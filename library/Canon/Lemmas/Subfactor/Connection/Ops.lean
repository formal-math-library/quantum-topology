import Canon.Lemmas.Subfactor.Connection.Basic

/-!
# Operations on biunitary connections

The connection of an automorphism of a graph (in particular the identity connection), the product
of two connections, whose vertical edges are the composable pairs and whose cells are the
products of the cells of the factors, and the conjugate connection, whose cells are those of the
given connection turned by half a turn. Each satisfies the axioms of `Subfactor.Connection`; for
the product, unitarity is the unitarity of the two factors applied one after the other.

## Main definitions

* `Subfactor.Connection.ofAut θ`: the connection of a graph automorphism.
* `Subfactor.Connection.one K`: the identity connection.
* `Subfactor.Connection.comp γ δ`: the product.
* `Subfactor.Connection.dual γ`: the conjugate.
-/

open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L M : StringGraph}

/-- The connection of an automorphism `θ` of the graph: one vertical edge `a → θ a` for every
vertex, all cells `1`. -/
@[reducible] def ofAut (θ : K.V ≃ K.V) (hadj : ∀ a b, K.adj (θ a) (θ b) ↔ K.adj a b)
    (hstart : ∀ a, K.start (θ a) ↔ K.start a) (hμ : ∀ a, K.μ (θ a) = K.μ a) :
    Connection K K where
  E := K.V
  s := id
  t := θ
  start_iff a := (hstart a).symm
  W a b := if K.adj a b then 1 else 0
  W_eq_zero a b h := if_neg fun hab => h ⟨hab, (hadj a b).mpr hab⟩
  unitary_left e₁ e₂ d h h₁ _ := by
    obtain rfl : e₁ = e₂ := h
    have hd : K.adj e₁ (θ.symm d) := (hadj _ _).mp (by rwa [θ.apply_symm_apply])
    rw [if_pos rfl, Finset.sum_eq_single (θ.symm d)
      (fun e' _ he' => if_neg fun h => he' (by rw [← h, θ.symm_apply_apply]))
      (fun h => absurd (Finset.mem_univ _) h), if_pos (θ.apply_symm_apply d), if_pos hd, map_one,
      mul_one]
  unitary_right e₁ e₂ a h h₁ _ := by
    obtain rfl : e₁ = e₂ := θ.injective h
    replace h₁ : K.adj a e₁ := h₁
    change (∑ e, if e = a then conj (if K.adj e e₁ then (1 : ℂ) else 0) *
      (if K.adj e e₁ then 1 else 0) else 0) = if e₁ = e₁ then 1 else 0
    rw [if_pos rfl, Finset.sum_eq_single a (fun e _ he => if_neg he)
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, if_pos h₁, map_one, mul_one]
  flip a b := by
    have h1 : K.μ a * K.μ (θ b) / (K.μ b * K.μ (θ a)) = 1 := by
      rw [hμ, hμ, mul_comm (K.μ b)]
      exact div_self (mul_pos (K.μ_pos a) (K.μ_pos b)).ne'
    change (if K.adj b a then (1 : ℂ) else 0) =
      (Real.sqrt (K.μ a * K.μ (θ b) / (K.μ b * K.μ (θ a))) : ℂ) *
        conj (if K.adj a b then (1 : ℂ) else 0)
    rw [h1, Real.sqrt_one, Complex.ofReal_one, one_mul]
    by_cases h : K.adj a b
    · rw [if_pos h, if_pos (K.adj_symm h), map_one]
    · rw [if_neg h, if_neg fun h' => h (K.adj_symm h'), map_zero]
  dim := 1
  dim_pos := one_pos
  sum_μ_t a := by
    change ∑ e, (if e = a then K.μ (θ e) else 0) = 1 * K.μ a
    rw [Finset.sum_eq_single a (fun e _ he => if_neg he) (fun h => absurd (Finset.mem_univ _) h),
      if_pos rfl, hμ, one_mul]
  sum_μ_s b := by
    change ∑ e, (if θ e = b then K.μ e else 0) = 1 * K.μ b
    rw [Finset.sum_eq_single (θ.symm b)
      (fun e _ he => if_neg fun h => he (by rw [← h, θ.symm_apply_apply]))
      (fun h => absurd (Finset.mem_univ _) h), if_pos (θ.apply_symm_apply b), one_mul]
    conv_rhs => rw [← θ.apply_symm_apply b, hμ]
  β_eq := rfl

/-- The identity connection. -/
@[reducible] def one (K : StringGraph) : Connection K K :=
  ofAut (Equiv.refl K.V) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => rfl)

/-- The conjugate connection (the renormalisation `α̃` of the source): the cells turned by half a
turn. -/
@[reducible] def dual (γ : Connection K L) : Connection L K where
  E := γ.E
  s := γ.t
  t := γ.s
  start_iff e := (γ.start_iff e).symm
  W e e' := γ.W e' e
  W_eq_zero e e' h := γ.W_eq_zero e' e fun h' => h ⟨L.adj_symm h'.2, K.adj_symm h'.1⟩
  unitary_left e₁ e₂ d h h₁ h₂ := by
    refine (Finset.sum_congr rfl fun e _ => ?_).trans
      ((γ.unitary_right e₂ e₁ d h.symm (K.adj_symm h₂) (K.adj_symm h₁)).trans
        (if_congr eq_comm rfl rfl))
    rw [mul_comm]
  unitary_right e₁ e₂ a h h₁ h₂ := by
    refine (Finset.sum_congr rfl fun e _ => ?_).trans
      ((γ.unitary_left e₂ e₁ a h.symm (L.adj_symm h₂) (L.adj_symm h₁)).trans
        (if_congr eq_comm rfl rfl))
    rw [mul_comm]
  flip e e' := by
    rw [mul_comm (L.μ (γ.t e)), mul_comm (L.μ (γ.t e'))]
    exact γ.flip e' e
  dim := γ.dim
  dim_pos := γ.dim_pos
  sum_μ_t := γ.sum_μ_s
  sum_μ_s := γ.sum_μ_t
  β_eq := γ.β_eq.symm

/-- A sum over the composable pairs of vertical edges of two connections. -/
theorem sum_composable {A : Type*} [AddCommMonoid A] (γ : Connection K L) (δ : Connection L M)
    (F : γ.E → δ.E → A) :
    ∑ p : {p : γ.E × δ.E // γ.t p.1 = δ.s p.2}, F p.1.1 p.1.2 =
      ∑ e, ∑ f, if γ.t e = δ.s f then F e f else 0 :=
  calc ∑ p : {p : γ.E × δ.E // γ.t p.1 = δ.s p.2}, F p.1.1 p.1.2
      = ∑ p ∈ Finset.univ.filter (fun p : γ.E × δ.E => γ.t p.1 = δ.s p.2), F p.1 p.2 :=
        (Finset.sum_subtype (p := fun p : γ.E × δ.E => γ.t p.1 = δ.s p.2) _ (fun x => by simp)
          (fun p => F p.1 p.2)).symm
    _ = ∑ p : γ.E × δ.E, if γ.t p.1 = δ.s p.2 then F p.1 p.2 else 0 := Finset.sum_filter _ _
    _ = _ := Fintype.sum_prod_type _

/-- Row unitarity of the cells of a product of two connections. -/
theorem sum_W_mul_conj_W_comp (γ : Connection K L) (δ : Connection L M) {e₁ e₂ : γ.E}
    {f₁ f₂ : δ.E} (h₁ : γ.t e₁ = δ.s f₁) (h₂ : γ.t e₂ = δ.s f₂) (d : M.V)
    (hs : γ.s e₁ = γ.s e₂) (hd₁ : M.adj (δ.t f₁) d) (hd₂ : M.adj (δ.t f₂) d) :
    (∑ e', ∑ f', if γ.t e' = δ.s f' then
        (if δ.t f' = d then γ.W e₁ e' * δ.W f₁ f' * conj (γ.W e₂ e' * δ.W f₂ f') else 0)
      else 0) = if e₁ = e₂ ∧ f₁ = f₂ then 1 else 0 := by
  rw [Finset.sum_comm]
  have key : ∀ f', (∑ e', if γ.t e' = δ.s f' then
        (if δ.t f' = d then γ.W e₁ e' * δ.W f₁ f' * conj (γ.W e₂ e' * δ.W f₂ f') else 0)
      else 0) =
      if δ.t f' = d then (δ.W f₁ f' * conj (δ.W f₂ f')) * (if e₁ = e₂ then 1 else 0) else 0 := by
    intro f'
    by_cases hf : δ.t f' = d
    · simp only [if_pos hf]
      by_cases hadj : L.adj (γ.t e₁) (δ.s f') ∧ L.adj (γ.t e₂) (δ.s f')
      · rw [← γ.unitary_left e₁ e₂ (δ.s f') hs hadj.1 hadj.2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e' _ => ?_
        split_ifs
        · rw [map_mul]
          ring
        · rw [mul_zero]
      · have h0 : δ.W f₁ f' * conj (δ.W f₂ f') = 0 := by
          by_cases h : L.adj (γ.t e₁) (δ.s f')
          · rw [δ.W_eq_zero f₂ f' fun h' => hadj ⟨h, h₂ ▸ h'.1⟩, map_zero, mul_zero]
          · rw [δ.W_eq_zero f₁ f' fun h' => h (h₁ ▸ h'.1), zero_mul]
        rw [h0, zero_mul]
        refine Finset.sum_eq_zero fun e' _ => ?_
        split_ifs
        · rw [map_mul]
          linear_combination (γ.W e₁ e' * conj (γ.W e₂ e')) * h0
        · rfl
    · simp only [if_neg hf, ite_self, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun f' _ => key f']
  by_cases he : e₁ = e₂
  · subst he
    simp only [if_true, mul_one, true_and]
    exact δ.unitary_left f₁ f₂ d (h₁.symm.trans h₂) hd₁ hd₂
  · simp only [if_neg he, mul_zero, ite_self, Finset.sum_const_zero]
    rw [if_neg fun h => he h.1]

/-- Column unitarity of the cells of a product of two connections. -/
theorem sum_conj_W_mul_W_comp (γ : Connection K L) (δ : Connection L M) {e₁ e₂ : γ.E}
    {f₁ f₂ : δ.E} (h₁ : γ.t e₁ = δ.s f₁) (h₂ : γ.t e₂ = δ.s f₂) (a : K.V)
    (ht : δ.t f₁ = δ.t f₂) (ha₁ : K.adj a (γ.s e₁)) (ha₂ : K.adj a (γ.s e₂)) :
    (∑ e, ∑ f, if γ.t e = δ.s f then
        (if γ.s e = a then conj (γ.W e e₁ * δ.W f f₁) * (γ.W e e₂ * δ.W f f₂) else 0)
      else 0) = if e₁ = e₂ ∧ f₁ = f₂ then 1 else 0 := by
  have key : ∀ e, (∑ f, if γ.t e = δ.s f then
        (if γ.s e = a then conj (γ.W e e₁ * δ.W f f₁) * (γ.W e e₂ * δ.W f f₂) else 0)
      else 0) =
      if γ.s e = a then (conj (γ.W e e₁) * γ.W e e₂) * (if f₁ = f₂ then 1 else 0) else 0 := by
    intro e
    by_cases he : γ.s e = a
    · simp only [if_pos he]
      by_cases hadj : L.adj (γ.t e) (δ.s f₁) ∧ L.adj (γ.t e) (δ.s f₂)
      · rw [← δ.unitary_right f₁ f₂ (γ.t e) ht hadj.1 hadj.2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : γ.t e = δ.s f
        · rw [if_pos hf, if_pos hf.symm, map_mul]
          ring
        · rw [if_neg hf, if_neg fun h => hf h.symm, mul_zero]
      · have h0 : conj (γ.W e e₁) * γ.W e e₂ = 0 := by
          by_cases h : L.adj (γ.t e) (δ.s f₁)
          · rw [γ.W_eq_zero e e₂ fun h' => hadj ⟨h, h₂ ▸ h'.2⟩, mul_zero]
          · rw [γ.W_eq_zero e e₁ fun h' => h (h₁ ▸ h'.2), map_zero, zero_mul]
        rw [h0, zero_mul]
        refine Finset.sum_eq_zero fun f _ => ?_
        split_ifs
        · rw [map_mul]
          linear_combination (conj (δ.W f f₁) * δ.W f f₂) * h0
        · rfl
    · simp only [if_neg he, ite_self, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun e _ => key e]
  by_cases hf : f₁ = f₂
  · subst hf
    simp only [if_true, mul_one, and_true]
    exact γ.unitary_right e₁ e₂ a (h₁.trans h₂.symm) ha₁ ha₂
  · simp only [if_neg hf, mul_zero, ite_self, Finset.sum_const_zero]
    rw [if_neg fun h => hf h.2]

/-- The product of two connections: the vertical edges are the composable pairs, a cell is the
product of the two cells (the middle horizontal edge is determined, the graphs being simple). -/
@[reducible] def comp (γ : Connection K L) (δ : Connection L M) : Connection K M where
  E := {p : γ.E × δ.E // γ.t p.1 = δ.s p.2}
  s p := γ.s p.1.1
  t p := δ.t p.1.2
  start_iff p := (γ.start_iff p.1.1).trans (p.2 ▸ δ.start_iff p.1.2)
  W p q := γ.W p.1.1 q.1.1 * δ.W p.1.2 q.1.2
  W_eq_zero p q h := by
    by_cases h1 : K.adj (γ.s p.1.1) (γ.s q.1.1)
    · rw [δ.W_eq_zero p.1.2 q.1.2 fun h' => h ⟨h1, h'.2⟩, mul_zero]
    · rw [γ.W_eq_zero p.1.1 q.1.1 fun h' => h1 h'.1, zero_mul]
  unitary_left p₁ p₂ d h h₁ h₂ :=
    (sum_composable γ δ fun e' f' => if δ.t f' = d then
      γ.W p₁.1.1 e' * δ.W p₁.1.2 f' * conj (γ.W p₂.1.1 e' * δ.W p₂.1.2 f') else 0).trans
      ((sum_W_mul_conj_W_comp γ δ p₁.2 p₂.2 d h h₁ h₂).trans
        (if_congr (by rw [Subtype.ext_iff, Prod.ext_iff]) rfl rfl))
  unitary_right p₁ p₂ a h h₁ h₂ :=
    (sum_composable γ δ fun e f => if γ.s e = a then
      conj (γ.W e p₁.1.1 * δ.W f p₁.1.2) * (γ.W e p₂.1.1 * δ.W f p₂.1.2) else 0).trans
      ((sum_conj_W_mul_W_comp γ δ p₁.2 p₂.2 a h h₁ h₂).trans
        (if_congr (by rw [Subtype.ext_iff, Prod.ext_iff]) rfl rfl))
  flip p q := by
    have ha := (K.μ_pos (γ.s p.1.1)).ne'
    have ha' := (K.μ_pos (γ.s q.1.1)).ne'
    have hb := (L.μ_pos (γ.t p.1.1)).ne'
    have hb' := (L.μ_pos (γ.t q.1.1)).ne'
    have hc := (M.μ_pos (δ.t p.1.2)).ne'
    have hc' := (M.μ_pos (δ.t q.1.2)).ne'
    have hA : 0 ≤ K.μ (γ.s p.1.1) * L.μ (γ.t q.1.1) / (K.μ (γ.s q.1.1) * L.μ (γ.t p.1.1)) :=
      div_nonneg (mul_nonneg (K.μ_pos _).le (L.μ_pos _).le)
        (mul_nonneg (K.μ_pos _).le (L.μ_pos _).le)
    have hsq : Real.sqrt (K.μ (γ.s p.1.1) * M.μ (δ.t q.1.2) /
          (K.μ (γ.s q.1.1) * M.μ (δ.t p.1.2))) =
        Real.sqrt (K.μ (γ.s p.1.1) * L.μ (γ.t q.1.1) / (K.μ (γ.s q.1.1) * L.μ (γ.t p.1.1))) *
          Real.sqrt (L.μ (δ.s p.1.2) * M.μ (δ.t q.1.2) / (L.μ (δ.s q.1.2) * M.μ (δ.t p.1.2))) := by
      rw [← Real.sqrt_mul hA, ← p.2, ← q.2]
      congr 1
      field_simp
    rw [γ.flip p.1.1 q.1.1, δ.flip p.1.2 q.1.2, hsq, map_mul, Complex.ofReal_mul]
    ring
  dim := γ.dim * δ.dim
  dim_pos := mul_pos γ.dim_pos δ.dim_pos
  sum_μ_t a := by
    refine (sum_composable γ δ fun e f => if γ.s e = a then M.μ (δ.t f) else 0).trans ?_
    have key : ∀ e, (∑ f, if γ.t e = δ.s f then (if γ.s e = a then M.μ (δ.t f) else 0) else 0) =
        if γ.s e = a then δ.dim * L.μ (γ.t e) else 0 := by
      intro e
      by_cases he : γ.s e = a
      · simp only [if_pos he]
        rw [← δ.sum_μ_t (γ.t e)]
        exact Finset.sum_congr rfl fun f _ => if_congr eq_comm rfl rfl
      · simp only [if_neg he, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun e _ => key e, mul_comm γ.dim, mul_assoc, ← γ.sum_μ_t a,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [mul_ite, mul_zero]
  sum_μ_s c := by
    refine (sum_composable γ δ fun e f => if δ.t f = c then K.μ (γ.s e) else 0).trans ?_
    rw [Finset.sum_comm]
    have key : ∀ f, (∑ e, if γ.t e = δ.s f then (if δ.t f = c then K.μ (γ.s e) else 0) else 0) =
        if δ.t f = c then γ.dim * L.μ (δ.s f) else 0 := by
      intro f
      by_cases hf : δ.t f = c
      · simp only [if_pos hf]
        exact γ.sum_μ_s (δ.s f)
      · simp only [if_neg hf, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun f _ => key f, mul_assoc, ← δ.sum_μ_s c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [mul_ite, mul_zero]
  β_eq := γ.β_eq.trans δ.β_eq

end Connection

end Subfactor
