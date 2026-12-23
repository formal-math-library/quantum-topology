/-
Equivariant homotopy inverses of quasi-isomorphisms of complexes with monomial actions.
-/
import Canon.ChainFactorization.DGModule
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RepresentationTheory.Basic

/-!
# Equivariant homotopy inverses

A group `G` acts on complexes of vector spaces over a field of characteristic zero by permuting
bases up to scalars, with finite stabilisers. An equivariant quasi-isomorphism of such complexes has
an equivariant homotopy inverse: averages over stabilisers make all choices equivariant.

## Main definitions

* `StatementNotions.OpenModuli.IsMonomialComplex`: a complex with a basis permuted up to scalars.
* `StatementNotions.OpenModuli.IsCoinvariants`: sums of twisted coinvariants.

## Main results

* `StatementNotions.OpenModuli.exists_equivariant_lift`: equivariant choices of preimages.
* `StatementNotions.OpenModuli.IsMonomialComplex.exists_contraction`: acyclic complexes are
  equivariantly contractible.
* `StatementNotions.OpenModuli.IsMonomialComplex.exists_inverse`: equivariant quasi-isomorphisms
  have equivariant homotopy inverses.
* `StatementNotions.OpenModuli.IsCoinvariants.isHomologyIso`: they induce quasi-isomorphisms of
  coinvariants.
-/

universe v

namespace StatementNotions.OpenModuli

open ChainFactorization Submodule Module

variable {K : Type*} [Field K] {G : Type*} [Group G] {B M : Type*} [MulAction G B]
  [AddCommGroup M] [Module K M] {β : Basis B K M} {ρ : Representation K G M}

/-- A representation with a basis that is permuted up to scalars with finite stabilisers is
relatively projective: equivariant maps lift to equivariant maps when they lift on the basis. -/
theorem exists_equivariant_lift [CharZero K] {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (hfin : ∀ b : B, Finite (MulAction.stabilizer G b))
    (hβ : ∀ (g : G) b, ∃ ε : K, ρ g (β b) = ε • β (g • b)) (σ : Representation K G V)
    (τ : Representation K G W) {D : V →ₗ[K] W} (hD : ∀ g x, D (σ g x) = τ g (D x)) {v : M →ₗ[K] W}
    (hv : ∀ g x, v (ρ g x) = τ g (v x)) (hr : ∀ b, ∃ y, D y = v (β b)) :
    ∃ c : M →ₗ[K] V, (∀ g x, c (ρ g x) = σ g (c x)) ∧ D ∘ₗ c = v := by
  classical
  choose y hy using hr
  let y' : M →ₗ[K] V := β.constr K y
  have hy' : ∀ x, D (y' x) = v x := LinearMap.congr_fun (f := D ∘ₗ y') (β.ext fun b => by
    rw [LinearMap.comp_apply, β.constr_basis K, hy])
  let r : B → B := fun b => (Quotient.mk (MulAction.orbitRel G B) b).out
  have hr (b : B) : ∃ g : G, g • r b = b := by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G B) b)))
    have hg' : g • b = r b := hg
    exact ⟨g⁻¹, by rw [← hg', inv_smul_smul]⟩
  have hrg (g : G) (b : B) : r (g • b) = r b :=
    congrArg Quotient.out (Quotient.sound (s := MulAction.orbitRel G B) ⟨g, rfl⟩)
  choose t ht using hr
  let : ∀ b : B, Fintype (MulAction.stabilizer G b) := fun b => Fintype.ofFinite _
  let a (b : B) : M →ₗ[K] V := (Fintype.card (MulAction.stabilizer G b) : K)⁻¹ •
    ∑ h : MulAction.stabilizer G b, σ h ∘ₗ y' ∘ₗ ρ (h⁻¹ : G)
  have ha (b : B) (h : MulAction.stabilizer G b) (x : M) : a b (ρ h x) = σ h (a b x) := by
    simp only [a, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
      map_sum]
    congr 1
    refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k => ?_).symm
    simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul, Module.End.mul_apply, mul_inv_rev]
    simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, mul_one]
  have hDa (b : B) (x : M) : D (a b x) = v x := by
    have hs : ∀ h : MulAction.stabilizer G b, D (σ h (y' (ρ (h⁻¹ : G) x))) = v x := fun h => by
      rw [hD, hy', ← hv, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply]
    simp only [a, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
      map_sum, hs, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀, one_smul]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c : M →ₗ[K] V := β.constr K fun b => σ (t b) (a (r b) (ρ (t b)⁻¹ (β b)))
  have hc (b : B) : c (β b) = σ (t b) (a (r b) (ρ (t b)⁻¹ (β b))) := β.constr_basis K _ b
  refine ⟨c, fun g x => ?_, β.ext fun b => ?_⟩
  · refine LinearMap.congr_fun (f := c ∘ₗ ρ g) (g := σ g ∘ₗ c) (β.ext fun b => ?_) x
    have hs : (t (g • b))⁻¹ * (g * t b) ∈ MulAction.stabilizer G (r b) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ht, inv_smul_eq_iff, ← hrg g b, ht]
    obtain ⟨ε, hε⟩ := hβ g b
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hε, map_smul, hc, hc, hrg, ← map_smul,
      ← map_smul, ← map_smul, ← hε]
    have h := ha (r b) ⟨_, hs⟩ (ρ (t b)⁻¹ (β b))
    simp only [← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one] at h ⊢
    rw [h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  · rw [LinearMap.comp_apply, hc, hD, hDa, ← hv, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply]

/-- The group `G` acts on a complex by permuting a basis up to scalars, with finite stabilisers; the
differential lowers the degree of a basis element. -/
structure IsMonomialComplex (β : Basis B K M) (ρ : Representation K G M) (deg : B → ℕ)
    (D : M →ₗ[K] M) : Prop where
  finite_stabilizer : ∀ b : B, Finite (MulAction.stabilizer G b)
  apply_basis : ∀ (g : G) b, ∃ ε : K, ρ g (β b) = ε • β (g • b)
  deg_smul : ∀ (g : G) b, deg (g • b) = deg b
  map_apply : ∀ g x, D (ρ g x) = ρ g (D x)
  map_basis_mem : ∀ b, D (β b) ∈ span K (β '' {c | deg c < deg b})
  map_map : ∀ x, D (D x) = 0

namespace IsMonomialComplex

variable {deg : B → ℕ} {D : M →ₗ[K] M} (h : IsMonomialComplex β ρ deg D)

include h

/-- The projection to the basis elements of one degree is equivariant. -/
theorem exists_part (n : ℕ) : ∃ P : M →ₗ[K] M, (∀ g x, P (ρ g x) = ρ g (P x)) ∧
    ∀ b, P (β b) = if deg b = n then β b else 0 := by
  classical
  refine ⟨β.constr K fun b => if deg b = n then β b else 0, fun g x => ?_,
    fun b => β.constr_basis K _ b⟩
  refine LinearMap.congr_fun (f := β.constr K (fun b => if deg b = n then β b else 0) ∘ₗ ρ g)
    (g := ρ g ∘ₗ β.constr K _) (β.ext fun b => ?_) x
  obtain ⟨ε, hε⟩ := h.apply_basis g b
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hε, map_smul, β.constr_basis, β.constr_basis,
    h.deg_smul]
  split_ifs
  · exact hε.symm
  · rw [smul_zero, map_zero]

/-- An equivariant contraction below degree `n` extends by one degree. -/
theorem exists_extend_contraction [CharZero K] (hex : ∀ x, D x = 0 → ∃ y, D y = x) (n : ℕ)
    {S : M →ₗ[K] M} (hS : ∀ g x, S (ρ g x) = ρ g (S x))
    (hS' : ∀ x ∈ span K (β '' {c | deg c < n}), D (S x) + S (D x) = x) :
    ∃ T : M →ₗ[K] M, (∀ g x, T (ρ g x) = ρ g (T x)) ∧
      (∀ x ∈ span K (β '' {c | deg c < n + 1}), D (T x) + T (D x) = x) ∧
      ∀ x ∈ span K (β '' {c | deg c < n}), T x = S x := by
  obtain ⟨P, hP, hPβ⟩ := h.exists_part n
  have hP0 : ∀ x ∈ span K (β '' {c | deg c < n}), P x = 0 := fun x hx => by
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      rw [hPβ, if_neg (ne_of_lt hb)]
    | zero => exact map_zero P
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  obtain ⟨c, hc, hDc⟩ := exists_equivariant_lift h.finite_stabilizer h.apply_basis ρ ρ h.map_apply
    (v := P - S ∘ₗ D ∘ₗ P)
    (fun g x => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, hP, h.map_apply, hS, map_sub])
    fun b => by
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hPβ]
      split_ifs with hb
      · refine hex _ ?_
        have := hS' (D (β b)) (hb ▸ h.map_basis_mem b)
        rw [h.map_map, map_zero, add_zero] at this
        rw [map_sub, this, sub_self]
      · exact ⟨0, by rw [map_zero, map_zero, sub_zero]⟩
  have hcD (x : M) : D (c x) = P x - S (D (P x)) := LinearMap.congr_fun hDc x
  let T : M →ₗ[K] M := c ∘ₗ P + S ∘ₗ (LinearMap.id - P)
  have hT (x : M) (hx : P x = 0) : T x = S x := by simp [T, hx]
  refine ⟨T, fun g x => by simp [T, hP, hc, hS], fun x hx => ?_, fun x hx => hT x (hP0 x hx)⟩
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    rcases (Nat.lt_succ_iff.1 hb).eq_or_lt with hb | hb
    · have hPb := (hPβ b).trans (if_pos hb)
      rw [hT (D (β b)) (hP0 _ (hb ▸ h.map_basis_mem b))]
      simp [T, hPb, hcD]
    · have hb' : β b ∈ span K (β '' {c | deg c < n}) := subset_span ⟨b, hb, rfl⟩
      rw [hT _ (hP0 _ hb'), hT _ (hP0 _ (span_mono
        (Set.image_mono fun c hc => hc.trans hb) (h.map_basis_mem b))), hS' _ hb']
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, hx]

/-- An acyclic complex with a monomial action has an equivariant contraction. -/
theorem exists_contraction [CharZero K] (hex : ∀ x, D x = 0 → ∃ y, D y = x) :
    ∃ S : M →ₗ[K] M, (∀ g x, S (ρ g x) = ρ g (S x)) ∧ ∀ x, D (S x) + S (D x) = x := by
  classical
  let P (n : ℕ) (S : M →ₗ[K] M) : Prop := (∀ g x, S (ρ g x) = ρ g (S x)) ∧
    ∀ x ∈ span K (β '' {c | deg c < n}), D (S x) + S (D x) = x
  have step (n : ℕ) (S : {S // P n S}) : ∃ T : {T // P (n + 1) T},
      ∀ x ∈ span K (β '' {c | deg c < n}), T.1 x = S.1 x := by
    obtain ⟨T, h₁, h₂, h₃⟩ := h.exists_extend_contraction hex n S.2.1 S.2.2
    exact ⟨⟨T, h₁, h₂⟩, h₃⟩
  choose next hnext using step
  let s : ∀ n, {S // P n S} := fun n => Nat.rec ⟨0, fun g x => by simp, fun x hx => by
    simp only [Nat.not_lt_zero, Set.ofPred_false, Set.image_empty, span_empty, mem_bot] at hx
    simp [hx]⟩ next n
  have mono {m n : ℕ} (h : m ≤ n) : span K (β '' {c | deg c < m}) ≤ span K (β '' {c | deg c < n}) :=
    span_mono (Set.image_mono fun c hc => lt_of_lt_of_le hc h)
  have agree {m n : ℕ} (h : m ≤ n) : ∀ x ∈ span K (β '' {c | deg c < m}),
      (s n).1 x = (s m).1 x := fun x hx => by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => rw [← ih]; exact hnext n (s n) x (mono h hx)
  let S : M →ₗ[K] M := β.constr K fun b => (s (deg b + 1)).1 (β b)
  have hS (b : B) : S (β b) = (s (deg b + 1)).1 (β b) := β.constr_basis K _ b
  have hSs (n : ℕ) : ∀ x ∈ span K (β '' {c | deg c < n}), S x = (s n).1 x := fun x hx => by
    induction hx using span_induction with
    | mem x h =>
      obtain ⟨b, hb, rfl⟩ := h
      rw [hS]
      exact (agree hb _ (subset_span ⟨b, Nat.lt_succ_self _, rfl⟩)).symm
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul r x _ hx => rw [map_smul, map_smul, hx]
  refine ⟨S, fun g x => ?_, fun x => ?_⟩
  · refine LinearMap.congr_fun (f := S ∘ₗ ρ g) (g := ρ g ∘ₗ S) (β.ext fun b => ?_) x
    obtain ⟨ε, hε⟩ := h.apply_basis g b
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hε, map_smul, hS, hS, h.deg_smul, ← map_smul,
      ← hε]
    exact (s (deg b + 1)).2.1 g (β b)
  · refine LinearMap.congr_fun (f := D ∘ₗ S + S ∘ₗ D) (g := LinearMap.id) (β.ext fun b => ?_) x
    have hb : β b ∈ span K (β '' {c | deg c < deg b + 1}) :=
      subset_span ⟨b, Nat.lt_succ_self _, rfl⟩
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
      hSs _ _ hb, hSs _ _ (mono (Nat.le_succ _) (h.map_basis_mem b))]
    exact (s _).2.2 _ hb

variable {B' M' : Type*} [MulAction G B'] [AddCommGroup M'] [Module K M'] {β' : Basis B' K M'}
  {ρ' : Representation K G M'} {deg' : B' → ℕ} {D' : M' →ₗ[K] M'}
  (h' : IsMonomialComplex β' ρ' deg' D') {f : M →ₗ[K] M'}
  (hρ : ∀ g x, f (ρ g x) = ρ' g (f x)) (hdeg : ∀ b, f (β b) ∈ span K (β' '' {c | deg' c ≤ deg b}))

include h' hρ hdeg

/-- The cone of an equivariant chain map. -/
theorem cone (hf : f ∘ₗ D = D' ∘ₗ f) : IsMonomialComplex (β'.prod β) (ρ'.prod ρ)
    (Sum.elim deg' fun b => deg b + 1)
    ((D'.coprod f).prod (-(D ∘ₗ LinearMap.snd K M' M))) where
  finite_stabilizer := by
    rintro (b | b)
    · exact (h'.finite_stabilizer b).of_injective (fun g => ⟨g.1, Sum.inl_injective g.2⟩)
        fun g g' e => Subtype.ext (congrArg Subtype.val e :)
    · exact (h.finite_stabilizer b).of_injective (fun g => ⟨g.1, Sum.inr_injective g.2⟩)
        fun g g' e => Subtype.ext (congrArg Subtype.val e :)
  apply_basis := by
    rintro g (b | b)
    · obtain ⟨ε, hε⟩ := h'.apply_basis g b
      exact ⟨ε, Prod.ext (by simpa using hε) (by simp)⟩
    · obtain ⟨ε, hε⟩ := h.apply_basis g b
      exact ⟨ε, Prod.ext (by simp) (by simpa using hε)⟩
  deg_smul := by
    rintro g (b | b)
    · exact h'.deg_smul g b
    · exact congrArg (· + 1) (h.deg_smul g b)
  map_apply g x := Prod.ext (by simp [h'.map_apply, hρ]) (by simp [h.map_apply])
  map_basis_mem := by
    have inl {n : ℕ} {y : M'} (hy : y ∈ span K (β' '' {c | deg' c < n})) :
        ((y, 0) : M' × M) ∈
          span K (β'.prod β '' {c | Sum.elim deg' (fun b => deg b + 1) c < n}) := by
      refine (span_le (p := (span K (β'.prod β '' _)).comap (LinearMap.inl K M' M))).2 ?_ hy
      rintro _ ⟨c, hc, rfl⟩
      exact subset_span ⟨.inl c, hc, Prod.ext (by simp) (by simp)⟩
    have inr {n : ℕ} {y : M} (hy : y ∈ span K (β '' {c | deg c < n})) :
        ((0, y) : M' × M) ∈
          span K (β'.prod β '' {c | Sum.elim deg' (fun b => deg b + 1) c < n + 1}) := by
      refine (span_le (p := (span K (β'.prod β '' _)).comap (LinearMap.inr K M' M))).2 ?_ hy
      rintro _ ⟨c, hc, rfl⟩
      exact subset_span ⟨.inr c, Nat.succ_lt_succ hc, Prod.ext (by simp) (by simp)⟩
    have hf' (b : B) : f (β b) ∈ span K (β' '' {c | deg' c < deg b + 1}) := by
      simpa only [Nat.lt_succ_iff] using hdeg b
    rintro (b | b)
    · simpa using inl (h'.map_basis_mem b)
    · simpa using sub_mem (inl (hf' b)) (inr (h.map_basis_mem b))
  map_map x := by
    have hx : f (D x.2) = D' (f x.2) := LinearMap.congr_fun hf x.2
    exact Prod.ext (by simp [h'.map_map, hx]) (by simp [h.map_map])

/-- An equivariant quasi-isomorphism of complexes with monomial actions has an equivariant homotopy
inverse. -/
theorem exists_inverse [CharZero K] (hf : IsHomologyIso D D' f) :
    ∃ (g : M' →ₗ[K] M) (u : M' →ₗ[K] M') (w : M →ₗ[K] M), (∀ a y, g (ρ' a y) = ρ a (g y)) ∧
      (∀ a y, u (ρ' a y) = ρ' a (u y)) ∧ (∀ a x, w (ρ a x) = ρ a (w x)) ∧
      (∀ y, g (D' y) = D (g y)) ∧ (∀ y, f (g y) + (D' (u y) + u (D' y)) = y) ∧
      ∀ x, g (f x) = x + (D (w x) + w (D x)) := by
  obtain ⟨S, hS, hS'⟩ := (h.cone h' hρ hdeg hf.1).exists_contraction fun ⟨y, x⟩ hyx => by
    have hy : D' y + f x = 0 := by simpa using congrArg Prod.fst hyx
    have hx : D x = 0 := by simpa using congrArg Prod.snd hyx
    obtain ⟨z, rfl⟩ := hf.2.1 x hx ⟨-y, by rw [map_neg, neg_eq_of_add_eq_zero_right hy]⟩
    have hfz : f (D z) = D' (f z) := LinearMap.congr_fun hf.1 z
    obtain ⟨a, ha, b, hb⟩ := hf.2.2 (y + f z) (by rw [map_add, ← hfz, hy])
    refine ⟨(b, a - z), Prod.ext ?_ ?_⟩
    · simp [hb]
    · simp [ha]
  refine ⟨LinearMap.snd K M' M ∘ₗ S ∘ₗ LinearMap.inl K M' M,
    LinearMap.fst K M' M ∘ₗ S ∘ₗ LinearMap.inl K M' M,
    LinearMap.snd K M' M ∘ₗ S ∘ₗ LinearMap.inr K M' M, fun a y => ?_, fun a y => ?_,
    fun a x => ?_, fun y => ?_, fun y => ?_, fun x => ?_⟩
  · simpa using congrArg Prod.snd (hS a (y, 0))
  · simpa using congrArg Prod.fst (hS a (y, 0))
  · simpa using congrArg Prod.snd (hS a (0, x))
  · have := congrArg Prod.snd (hS' (y, 0))
    exact (neg_add_eq_zero.1 (by simpa using this)).symm
  · have := congrArg Prod.fst (hS' (y, 0))
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    rw [← add_assoc, add_comm (f _)]
    simpa using this
  · have hs : S (f x, -D x) = S (f x, 0) - S (0, D x) := by
      rw [← map_sub, Prod.mk_sub_mk, sub_zero, zero_sub]
    have hx : -D (S (0, x)).2 + (S (f x, -D x)).2 = x := by
      simpa using congrArg Prod.snd (hS' (0, x))
    rw [hs, Prod.snd_sub] at hx
    refine Eq.trans ?_ (congrArg (· + (D (S (0, x)).2 + (S (0, D x)).2)) hx)
    change (S (f x, 0)).2 = _
    abel

end IsMonomialComplex

section Coinvariants

variable {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {M M' : I → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, AddCommGroup (M' i)] [∀ i, Module K (M' i)]
  {Q Q' : Type v} [AddCommGroup Q] [Module K Q] [AddCommGroup Q'] [Module K Q']

/-- The module `Q` is the sum of the coinvariants of the representations `M i`, twisted by `χ i`:
linear maps out of `Q` are families of linear maps out of the `M i` that an element `g` of `G i`
multiplies by `χ i g`. -/
structure IsCoinvariants (χ : ∀ i, G i → K) (ρ : ∀ i, Representation K (G i) (M i))
    (p : ∀ i, M i →ₗ[K] Q) : Prop where
  apply_act : ∀ i g x, p i (ρ i g x) = χ i g • p i x
  hom_ext : ∀ {N : Type v} [AddCommGroup N] [Module K N] {F F' : Q →ₗ[K] N},
    (∀ i x, F (p i x) = F' (p i x)) → F = F'
  exists_desc : ∀ {N : Type v} [AddCommGroup N] [Module K N] (F : ∀ i, M i →ₗ[K] N),
    (∀ i g x, F i (ρ i g x) = χ i g • F i x) → ∃ F' : Q →ₗ[K] N, ∀ i x, F' (p i x) = F i x

/-- Equivariant quasi-isomorphisms of complexes with monomial actions induce a quasi-isomorphism of
the coinvariants. -/
theorem IsCoinvariants.isHomologyIso [CharZero K] {B B' : I → Type*} [∀ i, MulAction (G i) (B i)]
    [∀ i, MulAction (G i) (B' i)] {β : ∀ i, Basis (B i) K (M i)} {β' : ∀ i, Basis (B' i) K (M' i)}
    {χ : ∀ i, G i → K} {ρ : ∀ i, Representation K (G i) (M i)}
    {ρ' : ∀ i, Representation K (G i) (M' i)} {p : ∀ i, M i →ₗ[K] Q} {p' : ∀ i, M' i →ₗ[K] Q'}
    (hp : IsCoinvariants χ ρ p) (hp' : IsCoinvariants χ ρ' p') {deg : ∀ i, B i → ℕ}
    {deg' : ∀ i, B' i → ℕ} {D : ∀ i, M i →ₗ[K] M i} {D' : ∀ i, M' i →ₗ[K] M' i}
    (h : ∀ i, IsMonomialComplex (β i) (ρ i) (deg i) (D i))
    (h' : ∀ i, IsMonomialComplex (β' i) (ρ' i) (deg' i) (D' i)) {DQ : Q →ₗ[K] Q} {DQ' : Q' →ₗ[K] Q'}
    (hD : ∀ i x, DQ (p i x) = p i (D i x)) (hD' : ∀ i x, DQ' (p' i x) = p' i (D' i x))
    {f : ∀ i, M i →ₗ[K] M' i} (hρ : ∀ i g x, f i (ρ i g x) = ρ' i g (f i x))
    (hdeg : ∀ i b, f i (β i b) ∈ span K (β' i '' {c | deg' i c ≤ deg i b}))
    (hf : ∀ i, IsHomologyIso (D i) (D' i) (f i)) {φ : Q →ₗ[K] Q'}
    (hφ : ∀ i x, φ (p i x) = p' i (f i x)) : IsHomologyIso DQ DQ' φ := by
  choose g u w hg hu hw hgD hu' hw' using fun i =>
    (h i).exists_inverse (h' i) (hρ i) (hdeg i) (hf i)
  obtain ⟨g', hg'⟩ := hp'.exists_desc (fun i => p i ∘ₗ g i) fun i a x => by
    rw [LinearMap.comp_apply, hg, hp.apply_act, LinearMap.comp_apply]
  obtain ⟨u', hu''⟩ := hp'.exists_desc (fun i => p' i ∘ₗ u i) fun i a x => by
    rw [LinearMap.comp_apply, hu, hp'.apply_act, LinearMap.comp_apply]
  obtain ⟨w', hw''⟩ := hp.exists_desc (fun i => p i ∘ₗ w i) fun i a x => by
    rw [LinearMap.comp_apply, hw, hp.apply_act, LinearMap.comp_apply]
  have e₀ : φ ∘ₗ DQ = DQ' ∘ₗ φ := hp.hom_ext fun i x => by
    simp only [LinearMap.comp_apply, hD, hφ, hD']
    exact congrArg (p' i) (LinearMap.congr_fun (hf i).1 x)
  have e₁ : g' ∘ₗ DQ' = DQ ∘ₗ g' := hp'.hom_ext fun i x => by
    simp only [LinearMap.comp_apply, hD, hD', hg', hgD]
  have e₂ : φ ∘ₗ g' + (DQ' ∘ₗ u' + u' ∘ₗ DQ') = LinearMap.id := hp'.hom_ext fun i x => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hD', hg', hu'', hφ]
    rw [← map_add, ← map_add, hu']
  have e₃ : g' ∘ₗ φ = LinearMap.id + (DQ ∘ₗ w' + w' ∘ₗ DQ) := hp.hom_ext fun i x => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hD, hg', hw'', hφ]
    rw [← map_add, ← map_add, hw']
  refine ⟨e₀, fun x hx ⟨y, hy⟩ => ⟨g' y - w' x, ?_⟩, fun z hz => ⟨g' z, ?_, u' z, ?_⟩⟩
  · have h₁ := LinearMap.congr_fun e₁ y
    have h₃ := LinearMap.congr_fun e₃ x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hx, map_zero,
      add_zero, ← hy] at h₁ h₃
    rw [map_sub, ← h₁, h₃, add_sub_cancel_right]
  · rw [← LinearMap.comp_apply, ← e₁, LinearMap.comp_apply, hz, map_zero]
  · have h₂ := LinearMap.congr_fun e₂ z
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hz, map_zero,
      add_zero] at h₂
    exact eq_sub_of_add_eq' h₂

end Coinvariants

end StatementNotions.OpenModuli
