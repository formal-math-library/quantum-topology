/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Ops
import Canon.Lemmas.Subfactor.Connection.Sector

/-!
# The sectors of a product of connections and of the identity connection

The transfer matrix of `n` cells of a product of two connections is the product of the transfer
matrices of the factors, summed over the paths of the middle graph. Hence the transport through a
product is the composite of the transports, and the sector of a product is the composite of the
sectors: entry by entry, `(γ.comp δ).sector x p q = δ.sector (γ.sector x p.1.1 q.1.1) p.1.2 q.1.2`.
Outside the composable pairs of vertical edges the composite of the sectors vanishes. The sector
of the identity connection cuts an element of the string algebra down by the vertex projections.

## Main results

* `Subfactor.Connection.amp_comp`, `Subfactor.Connection.transport_comp`,
  `Subfactor.Connection.sector_comp`: the product of two connections.
* `Subfactor.Connection.sector_sector_eq_zero`, `Subfactor.Connection.sector_sector_one`: the
  composite of the sectors outside the composable pairs, and at `1`.
* `Subfactor.Connection.amp_one`, `Subfactor.Connection.sector_one_apply`: the identity
  connection.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L M : StringGraph}

/-- The block of the transfer matrix of `n` cells between the vertical edges `e` (on the left)
and `ê` (on the right): a matrix from the paths of `K` to the paths of `L`. -/
def ampBlock (γ : Connection K L) (n : ℕ) (e ê : γ.E) : Matrix (L.Path n) (K.Path n) ℂ :=
  Matrix.of fun η ξ => γ.amp ξ η e ê

/-- The entries of the block `γ.ampBlock n e ê` are the amplitudes `γ.amp ξ η e ê`. -/
@[simp] theorem ampBlock_apply (γ : Connection K L) (n : ℕ) (e ê : γ.E) (η : L.Path n)
    (ξ : K.Path n) : γ.ampBlock n e ê η ξ = γ.amp ξ η e ê :=
  rfl

/-- The transport of a matrix through a connection, by the blocks of the transfer matrix. -/
theorem transport_eq_sum (γ : Connection K L) (n : ℕ) (x : Matrix (K.Path n) (K.Path n) ℂ)
    (e e' : γ.E) :
    γ.transport n x e e' = ∑ ê, γ.ampBlock n e ê * x * (γ.ampBlock n e' ê)ᴴ := by
  ext η η'
  rw [Matrix.sum_apply, transport_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, ampBlock_apply, Complex.star_def,
    Finset.sum_mul]
  calc ∑ ξ, ∑ ξ', ∑ ê, γ.amp ξ η e ê * x ξ ξ' * conj (γ.amp ξ' η' e' ê)
      = ∑ ξ, ∑ ê, ∑ ξ', γ.amp ξ η e ê * x ξ ξ' * conj (γ.amp ξ' η' e' ê) :=
        Finset.sum_congr rfl fun ξ _ => Finset.sum_comm
    _ = ∑ ê, ∑ ξ, ∑ ξ', γ.amp ξ η e ê * x ξ ξ' * conj (γ.amp ξ' η' e' ê) := Finset.sum_comm
    _ = ∑ ê, ∑ ξ', ∑ ξ, γ.amp ξ η e ê * x ξ ξ' * conj (γ.amp ξ' η' e' ê) :=
        Finset.sum_congr rfl fun ê _ => Finset.sum_comm

/-- A sum over the vertical edges of a product of two connections, of a function of the two
edges that vanishes on the pairs that are not composable, is the double sum. -/
theorem sum_comp_eq_sum_sum (γ : Connection K L) (δ : Connection L M) {R : Type*}
    [AddCommMonoid R] (F : γ.E → δ.E → R) (hF : ∀ e f, γ.t e ≠ δ.s f → F e f = 0) :
    ∑ p : (γ.comp δ).E, F p.1.1 p.1.2 = ∑ e, ∑ f, F e f := by
  rw [← Fintype.sum_prod_type']
  refine ((Finset.sum_subtype (Finset.univ.filter fun p : γ.E × δ.E => γ.t p.1 = δ.s p.2)
    (by simp) (fun p => F p.1 p.2)).symm).trans ?_
  exact Finset.sum_filter_of_ne fun p _ hp => by
    by_contra h
    exact hp (hF _ _ h)

/-- The amplitude of a product of two connections: the sum over the paths of the middle graph of
the products of the amplitudes. -/
theorem amp_comp (γ : Connection K L) (δ : Connection L M) {n : ℕ} (ξ : K.Path n)
    (ζ : M.Path n) (p r : (γ.comp δ).E) :
    (γ.comp δ).amp ξ ζ p r =
      ∑ η : L.Path n, γ.amp ξ η p.1.1 r.1.1 * δ.amp η ζ p.1.2 r.1.2 := by
  induction n generalizing r with
  | zero =>
    simp only [amp_zero]
    by_cases hc : p = r ∧ γ.s p.1.1 = ξ.last ∧ δ.t p.1.2 = ζ.last
    · obtain ⟨rfl, hs, ht⟩ := hc
      have hstart : L.start (γ.t p.1.1) :=
        (γ.start_iff _).1 (hs ▸ (StringGraph.Path.start_last_iff ξ).2 Even.zero)
      rw [if_pos ⟨rfl, hs, ht⟩,
        Finset.sum_eq_single (StringGraph.Path.ofVertex (γ.t p.1.1) hstart)]
      · rw [if_pos ⟨rfl, hs, rfl⟩, if_pos ⟨rfl, p.2.symm, ht⟩, mul_one]
      · intro η _ hη
        rw [if_neg, zero_mul]
        rintro ⟨-, -, h⟩
        exact hη (StringGraph.Path.eq_of_last_eq h.symm)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hc]
      symm
      refine Finset.sum_eq_zero fun η _ => ?_
      by_cases h1 : p.1.1 = r.1.1 ∧ γ.s p.1.1 = ξ.last ∧ γ.t p.1.1 = η.last
      · by_cases h2 : p.1.2 = r.1.2 ∧ δ.s p.1.2 = η.last ∧ δ.t p.1.2 = ζ.last
        · exact absurd ⟨Subtype.ext (Prod.ext h1.1 h2.1), h1.2.1, h2.2.2⟩ hc
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  | succ n ih =>
    have hsum := StringGraph.Path.sum_init_last (K := L) (n := n)
      (fun (η₀ : L.Path n) (w : L.V) =>
        (if γ.s r.1.1 = ξ.last ∧ γ.t r.1.1 = w then
          ∑ g, γ.amp ξ.init η₀ p.1.1 g * γ.W g r.1.1 else 0) *
        (if δ.s r.1.2 = w ∧ δ.t r.1.2 = ζ.last then
          ∑ h, δ.amp η₀ ζ.init p.1.2 h * δ.W h r.1.2 else 0))
    beta_reduce at hsum
    have hL : ∑ η : L.Path (n + 1), γ.amp ξ η p.1.1 r.1.1 * δ.amp η ζ p.1.2 r.1.2 =
        ∑ η : L.Path (n + 1),
          (if γ.s r.1.1 = ξ.last ∧ γ.t r.1.1 = η.last then
            ∑ g, γ.amp ξ.init η.init p.1.1 g * γ.W g r.1.1 else 0) *
          (if δ.s r.1.2 = η.last ∧ δ.t r.1.2 = ζ.last then
            ∑ h, δ.amp η.init ζ.init p.1.2 h * δ.W h r.1.2 else 0) :=
      Finset.sum_congr rfl fun η _ => by rw [amp_succ, amp_succ]
    rw [hL, hsum, amp_succ]
    by_cases hc : γ.s r.1.1 = ξ.last ∧ δ.t r.1.2 = ζ.last
    · rw [if_pos hc]
      have hw : ∀ η₀ : L.Path n,
          (∑ w, if L.adj η₀.last w then
            (if γ.s r.1.1 = ξ.last ∧ γ.t r.1.1 = w then
              ∑ g, γ.amp ξ.init η₀ p.1.1 g * γ.W g r.1.1 else 0) *
            (if δ.s r.1.2 = w ∧ δ.t r.1.2 = ζ.last then
              ∑ h, δ.amp η₀ ζ.init p.1.2 h * δ.W h r.1.2 else 0) else 0) =
          (∑ g, γ.amp ξ.init η₀ p.1.1 g * γ.W g r.1.1) *
            ∑ h, δ.amp η₀ ζ.init p.1.2 h * δ.W h r.1.2 := by
        intro η₀
        rw [Finset.sum_eq_single (γ.t r.1.1)]
        · by_cases hadj : L.adj η₀.last (γ.t r.1.1)
          · rw [if_pos hadj, if_pos ⟨hc.1, rfl⟩, if_pos ⟨r.2.symm, hc.2⟩]
          · rw [if_neg hadj]
            have h0 : ∑ g, γ.amp ξ.init η₀ p.1.1 g * γ.W g r.1.1 = 0 := by
              refine Finset.sum_eq_zero fun g _ => ?_
              by_cases hg : γ.t g = η₀.last
              · rw [γ.W_eq_zero g r.1.1 fun hh => hadj (hg ▸ hh.2), mul_zero]
              · rw [γ.amp_eq_zero_of_t_ne hg, zero_mul]
            rw [h0, zero_mul]
        · intro w _ hw
          rw [if_neg fun hh : γ.s r.1.1 = ξ.last ∧ γ.t r.1.1 = w => hw hh.2.symm, zero_mul,
            ite_self]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun η₀ _ => hw η₀]
      calc ∑ u : (γ.comp δ).E, (γ.comp δ).amp ξ.init ζ.init p u * (γ.comp δ).W u r
          = ∑ u : (γ.comp δ).E, ∑ η₀ : L.Path n,
              (γ.amp ξ.init η₀ p.1.1 u.1.1 * γ.W u.1.1 r.1.1) *
                (δ.amp η₀ ζ.init p.1.2 u.1.2 * δ.W u.1.2 r.1.2) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [ih, Finset.sum_mul]
            refine Finset.sum_congr rfl fun η₀ _ => ?_
            show _ * (γ.W u.1.1 r.1.1 * δ.W u.1.2 r.1.2) = _
            ring
        _ = ∑ η₀ : L.Path n, ∑ u : (γ.comp δ).E,
              (γ.amp ξ.init η₀ p.1.1 u.1.1 * γ.W u.1.1 r.1.1) *
                (δ.amp η₀ ζ.init p.1.2 u.1.2 * δ.W u.1.2 r.1.2) := Finset.sum_comm
        _ = ∑ η₀ : L.Path n, (∑ g, γ.amp ξ.init η₀ p.1.1 g * γ.W g r.1.1) *
              ∑ h, δ.amp η₀ ζ.init p.1.2 h * δ.W h r.1.2 := by
            refine Finset.sum_congr rfl fun η₀ _ => ?_
            rw [sum_comp_eq_sum_sum γ δ (fun g h =>
              (γ.amp ξ.init η₀ p.1.1 g * γ.W g r.1.1) *
                (δ.amp η₀ ζ.init p.1.2 h * δ.W h r.1.2)), Finset.sum_mul_sum]
            intro g h hgh
            by_cases hg : γ.t g = η₀.last
            · rw [δ.amp_eq_zero_of_s_ne (fun hh => hgh (hg.trans hh.symm)), zero_mul, mul_zero]
            · rw [γ.amp_eq_zero_of_t_ne hg, zero_mul, zero_mul]
    · rw [if_neg hc]
      symm
      refine Finset.sum_eq_zero fun η₀ _ => Finset.sum_eq_zero fun w _ => ?_
      by_cases h1 : γ.s r.1.1 = ξ.last ∧ γ.t r.1.1 = w
      · by_cases h2 : δ.s r.1.2 = w ∧ δ.t r.1.2 = ζ.last
        · exact absurd ⟨h1.1, h2.2⟩ hc
        · rw [if_neg h2, mul_zero, ite_self]
      · rw [if_neg h1, zero_mul, ite_self]

/-- The blocks of the transfer matrix of a product of two connections are the products of the
blocks. -/
theorem ampBlock_comp (γ : Connection K L) (δ : Connection L M) (n : ℕ)
    (p r : (γ.comp δ).E) :
    (γ.comp δ).ampBlock n p r = δ.ampBlock n p.1.2 r.1.2 * γ.ampBlock n p.1.1 r.1.1 := by
  ext ζ ξ
  rw [Matrix.mul_apply, ampBlock_apply, amp_comp]
  exact Finset.sum_congr rfl fun η _ => mul_comm _ _

/-- The product of two blocks of the transfer matrices at vertical edges that are not composable
is zero. -/
theorem ampBlock_mul_ampBlock_eq_zero (γ : Connection K L) (δ : Connection L M) (n : ℕ)
    (e : γ.E) {ê : γ.E} (f : δ.E) {f' : δ.E} (h : γ.t ê ≠ δ.s f') :
    δ.ampBlock n f f' * γ.ampBlock n e ê = 0 := by
  ext ζ ξ
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun η _ => ?_
  rw [ampBlock_apply, ampBlock_apply]
  by_cases hg : γ.t ê = η.last
  · rw [δ.amp_eq_zero_of_s_ne (fun hh => h (hg.trans hh.symm)), zero_mul]
  · rw [γ.amp_eq_zero_of_t_ne hg, mul_zero]

/-- The transport through a product of two connections is the composite of the transports. -/
theorem transport_comp (γ : Connection K L) (δ : Connection L M) (n : ℕ)
    (x : Matrix (K.Path n) (K.Path n) ℂ) (p q : (γ.comp δ).E) :
    (γ.comp δ).transport n x p q =
      δ.transport n (γ.transport n x p.1.1 q.1.1) p.1.2 q.1.2 := by
  rw [transport_eq_sum, transport_eq_sum, transport_eq_sum]
  simp only [ampBlock_comp, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul]
  rw [sum_comp_eq_sum_sum γ δ (fun ê f' =>
    δ.ampBlock n p.1.2 f' * γ.ampBlock n p.1.1 ê * x *
      ((γ.ampBlock n q.1.1 ê)ᴴ * (δ.ampBlock n q.1.2 f')ᴴ)), Finset.sum_comm]
  · refine Finset.sum_congr rfl fun f' _ => Finset.sum_congr rfl fun ê _ => ?_
    simp only [Matrix.mul_assoc]
  · intro ê f' h
    rw [ampBlock_mul_ampBlock_eq_zero γ δ n p.1.1 p.1.2 h, Matrix.zero_mul, Matrix.zero_mul]

/-- The sector of a product is the composite of the sectors. -/
theorem sector_comp (γ : Connection K L) (δ : Connection L M) (x : K.Alg) (p q : (γ.comp δ).E) :
    (γ.comp δ).sector x p q = δ.sector (γ.sector x p.1.1 q.1.1) p.1.2 q.1.2 := by
  obtain ⟨n, y, rfl⟩ := K.exists_ofLevel x
  rw [sector_ofLevel, sector_ofLevel, sector_ofLevel]
  congr 1
  exact Subtype.ext (transport_comp γ δ n y.1 p q)

/-! ### Cutting down by the vertex projections -/

/-- The entries of the sector of a connection are cut down by the vertex projections of the
lower ends of the two vertical edges. -/
theorem vertexProj_mul_sector_mul (γ : Connection K L) (x : K.Alg) (e e' : γ.E) :
    L.vertexProj (γ.t e) * γ.sector x e e' * L.vertexProj (γ.t e') = γ.sector x e e' := by
  have h : γ.sector x = γ.sector 1 * γ.sector x * γ.sector 1 := by
    rw [← map_mul, ← map_mul, one_mul, mul_one]
  conv_rhs => rw [h]
  rw [sector_one, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- An entry of a sector is fixed by left multiplication with the vertex projection at the target of
its row edge. -/
theorem vertexProj_mul_sector (γ : Connection K L) (x : K.Alg) (e e' : γ.E) :
    L.vertexProj (γ.t e) * γ.sector x e e' = γ.sector x e e' := by
  conv_lhs => rw [← vertexProj_mul_sector_mul γ x e e']
  rw [← mul_assoc, ← mul_assoc, L.vertexProj_mul_vertexProj, if_pos rfl]
  exact vertexProj_mul_sector_mul γ x e e'

/-- An entry of a sector is fixed by right multiplication with the vertex projection at the target
of its column edge. -/
theorem sector_mul_vertexProj (γ : Connection K L) (x : K.Alg) (e e' : γ.E) :
    γ.sector x e e' * L.vertexProj (γ.t e') = γ.sector x e e' := by
  conv_lhs => rw [← vertexProj_mul_sector_mul γ x e e']
  rw [mul_assoc, L.vertexProj_mul_vertexProj, if_pos rfl]
  exact vertexProj_mul_sector_mul γ x e e'

/-- Outside the composable pairs the composite of the sectors vanishes. -/
theorem sector_sector_eq_zero (γ : Connection K L) (δ : Connection L M) (x : K.Alg) (e e' : γ.E)
    (f f' : δ.E) (h : ¬ (γ.t e = δ.s f ∧ γ.t e' = δ.s f')) :
    δ.sector (γ.sector x e e') f f' = 0 := by
  rw [← vertexProj_mul_sector_mul γ x e e', map_mul, map_mul, sector_vertexProj,
    sector_vertexProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h1 : δ.s f = γ.t e
  · have h2 : ¬ δ.s f' = γ.t e' := fun h2 => h ⟨h1.symm, h2.symm⟩
    rw [if_neg h2, mul_zero]
  · rw [if_neg h1, zero_mul, zero_mul]

/-- The composite of the sectors of two connections at `1`. -/
theorem sector_sector_one (γ : Connection K L) (δ : Connection L M) (e e' : γ.E) (f f' : δ.E) :
    δ.sector (γ.sector 1 e e') f f' =
      if e = e' ∧ f = f' ∧ γ.t e = δ.s f then M.vertexProj (δ.t f) else 0 := by
  rw [sector_one, Matrix.diagonal_apply]
  by_cases he : e = e'
  · rw [if_pos he, sector_vertexProj, Matrix.diagonal_apply]
    by_cases hf : f = f'
    · rw [if_pos hf]
      by_cases hs : δ.s f = γ.t e
      · rw [if_pos hs, if_pos ⟨he, hf, hs.symm⟩]
      · rw [if_neg hs, if_neg fun hh => hs hh.2.2.symm]
    · rw [if_neg hf, if_neg fun hh => hf hh.2.1]
  · rw [if_neg he, map_zero, if_neg fun hh => he hh.1]
    rfl

/-! ### The identity connection -/

/-- The amplitudes of the identity connection. -/
theorem amp_one {n : ℕ} (ξ η : K.Path n) (a b : K.V) :
    (one K).amp ξ η a b = if ξ = η ∧ ξ.1 0 = a ∧ ξ.last = b then 1 else 0 := by
  induction n generalizing b with
  | zero =>
    rw [amp_zero]
    refine if_congr ?_ rfl rfl
    change a = b ∧ a = ξ.last ∧ a = η.last ↔ _
    constructor
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨StringGraph.Path.eq_of_last_eq (h1.symm.trans h2), h1.symm, h1.symm⟩
    · rintro ⟨rfl, h1, h2⟩
      have h3 : ξ.last = a := h1
      exact ⟨h3.symm.trans h2, h3.symm, h3.symm⟩
  | succ n ih =>
    rw [amp_succ]
    change (if b = ξ.last ∧ b = η.last then
      ∑ f, (one K).amp ξ.init η.init a f * (if K.adj f b then 1 else 0) else 0) = _
    simp only [ih]
    by_cases hc : ξ = η ∧ ξ.1 0 = a ∧ ξ.last = b
    · obtain ⟨rfl, h0, hl⟩ := hc
      have e1 : (if ξ = ξ ∧ ξ.1 0 = a ∧ ξ.last = b then (1 : ℂ) else 0) = 1 :=
        if_pos ⟨rfl, h0, hl⟩
      have e2 : b = ξ.last ∧ b = ξ.last := ⟨hl.symm, hl.symm⟩
      rw [e1, if_pos e2, Finset.sum_eq_single ξ.init.last]
      · have e3 : ξ.init = ξ.init ∧ ξ.init.1 0 = a ∧ ξ.init.last = ξ.init.last := ⟨rfl, h0, rfl⟩
        rw [if_pos e3, one_mul]
        exact if_pos (hl ▸ ξ.adj_init_last)
      · intro f _ hf
        rw [if_neg fun hh => hf hh.2.2.symm, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hc]
      by_cases hb : b = ξ.last ∧ b = η.last
      · rw [if_pos hb]
        refine Finset.sum_eq_zero fun f _ => ?_
        by_cases hf : ξ.init = η.init ∧ ξ.init.1 0 = a ∧ ξ.init.last = f
        · exact absurd ⟨StringGraph.Path.eq_iff_init_last.2 ⟨hf.1, hb.1.symm.trans hb.2⟩,
            hf.2.1, hb.1.symm⟩ hc
        · rw [if_neg hf, zero_mul]
      · rw [if_neg hb]

/-- The transport through the identity connection cuts a matrix of a level down to the paths
from the two vertices. -/
theorem transport_one_apply (n : ℕ) (x : K.Level n) (a b : K.V) :
    (one K).transport n x.1 a b = (K.startProj n a * x * K.startProj n b).1 := by
  ext η η'
  rw [K.mul_startProj_apply, K.startProj_mul_apply, transport_apply]
  simp only [amp_one]
  rw [Finset.sum_eq_single η, Finset.sum_eq_single η', Finset.sum_eq_single η.last]
  · have e1 : (if η = η ∧ η.1 0 = a ∧ η.last = η.last then (1 : ℂ) else 0) =
        if η.1 0 = a then 1 else 0 :=
      if_congr ⟨fun h => h.2.1, fun h => ⟨rfl, h, rfl⟩⟩ rfl rfl
    have e2 : (if η' = η' ∧ η'.1 0 = b ∧ η'.last = η.last then (1 : ℂ) else 0) =
        if η'.1 0 = b ∧ η'.last = η.last then 1 else 0 :=
      if_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ rfl rfl
    rw [e1, e2]
    by_cases ha : η.1 0 = a
    · by_cases hb : η'.1 0 = b
      · by_cases hl : η'.last = η.last
        · simp only [if_pos ha, if_pos hb, if_pos (And.intro hb hl), map_one, one_mul, mul_one]
        · have hx : x.1 η η' = 0 := x.2 η η' (Ne.symm hl)
          simp only [if_pos ha, if_pos hb, hx, mul_zero, zero_mul]
      · have hb' : ¬ (η'.1 0 = b ∧ η'.last = η.last) := fun hh => hb hh.1
        simp only [if_neg hb, if_neg hb', map_zero, mul_zero]
    · simp only [if_neg ha, zero_mul, ite_self]
  · intro c _ hc
    have h1 : ¬ (η = η ∧ η.1 0 = a ∧ η.last = c) := fun hh => hc hh.2.2.symm
    rw [if_neg h1, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro ξ' _ hξ'
    refine Finset.sum_eq_zero fun c _ => ?_
    have h1 : ¬ (ξ' = η' ∧ ξ'.1 0 = b ∧ ξ'.last = c) := fun hh => hξ' hh.1
    rw [if_neg h1, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro ξ _ hξ
    refine Finset.sum_eq_zero fun ξ' _ => Finset.sum_eq_zero fun c _ => ?_
    have h1 : ¬ (ξ = η ∧ ξ.1 0 = a ∧ ξ.last = c) := fun hh => hξ hh.1
    rw [if_neg h1, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The sector of the identity connection. -/
theorem sector_one_apply (x : K.Alg) (a b : K.V) :
    (one K).sector x a b = K.vertexProj a * x * K.vertexProj b := by
  obtain ⟨n, y, rfl⟩ := K.exists_ofLevel x
  rw [sector_ofLevel, ← K.ofLevel_startProj n a, ← K.ofLevel_startProj n b, ← map_mul,
    ← map_mul]
  congr 1
  exact Subtype.ext (transport_one_apply n y a b)

end Connection

end Subfactor
