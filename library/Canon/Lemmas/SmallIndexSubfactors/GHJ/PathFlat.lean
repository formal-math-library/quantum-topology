import Canon.Lemmas.Subfactor.Connection.CellBlock
import Canon.Lemmas.Subfactor.Connection.Count

/-!
# Flat fields between connections out of a path

A connected string graph whose vertices carry an injective rank, `0` at a vertex `o`, with
adjacent ranks differing by one, is a path with end `o`. Every field on the pairs of parallel
vertical edges out of `o` extends to a flat field: the conjugation by the cells out of a vertex
carries it one step further, and biunitarity
makes the step agree with the values already defined. So the dimension of the flat fields between
two connections out of a path is the number of pairs of parallel edges at its end.

## Main results

* `SmallIndexSubfactors.exists_mem_flat_eq_of_path`
* `SmallIndexSubfactors.finrank_flat_eq_sum_count_of_path`
-/

open Subfactor Matrix
open scoped ComplexConjugate

namespace SmallIndexSubfactors

variable {K L : StringGraph} {γ γ' : Connection K L}

/-- The cell equations of a field on the rows over one vertex. -/
def CommutesAt (γ γ' : Connection K L) (c : Matrix γ'.E γ.E ℂ) (a : K.V) : Prop :=
  ∀ f, γ'.s f = a → ∀ e', ∑ e, c f e * γ.W e e' = ∑ f', γ'.W f f' * c f' e'

/-- The cell equation at a neighbour `b`, read from the right, is the adjoint equation on the
cells with left edges out of `a`. -/
theorem sum_mul_conj_W_of_commutesAt {c : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) {b : K.V}
    (h : CommutesAt γ γ' c b) {f : γ'.E} (hf : γ'.s f = b) (g : γ.E) :
    ∑ e, c f e * conj (γ.W g e) = ∑ g', conj (γ'.W g' f) * c g' g := by
  have h0 := h f hf g
  set r : ℂ := ((Real.sqrt (K.μ (γ.s g) * L.μ (γ'.t f) / (K.μ (γ'.s f) * L.μ (γ.t g))) : ℝ) : ℂ)
  have hr : r ≠ 0 := by
    simp only [r, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 (div_pos (mul_pos (K.μ_pos _) (L.μ_pos _))
      (mul_pos (K.μ_pos _) (L.μ_pos _)))).ne'
  have hL : ∀ e, c f e * γ.W e g = r * (c f e * conj (γ.W g e)) := by
    intro e
    by_cases hp : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
    · rw [γ.flip g e, ← hp.1, ← hp.2]
      ring
    · rw [hc f e hp]
      ring
  have hR : ∀ g', γ'.W f g' * c g' g = r * (conj (γ'.W g' f) * c g' g) := by
    intro g'
    by_cases hp : γ'.s g' = γ.s g ∧ γ'.t g' = γ.t g
    · rw [γ'.flip g' f, hp.1, hp.2]
      ring
    · rw [hc g' g hp]
      ring
  rw [Finset.sum_congr rfl fun e _ => hL e, Finset.sum_congr rfl fun g' _ => hR g',
    ← Finset.mul_sum, ← Finset.mul_sum] at h0
  exact mul_left_cancel₀ hr h0

/-- The conjugation by the cells out of `a` agrees with the field on the rows over a neighbour
at which the field commutes with the cells. -/
theorem cellConj_eq_of_commutesAt {c : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) {a b : K.V} (hab : K.adj a b)
    (h : CommutesAt γ γ' c b) {f : γ'.E} (hf : γ'.s f = b) {e : γ.E} (he : K.adj a (γ.s e)) :
    Connection.cellConj γ γ' a a c f e = c f e := by
  rw [Connection.cellConj_apply]
  by_cases ht : γ'.t f = γ.t e
  swap
  · rw [if_neg ht, hc f e fun hh => ht hh.2]
  rw [if_pos ht, Finset.sum_comm]
  have key : ∀ g, (∑ g', if γ'.s g' = a ∧ γ.s g = a then conj (γ'.W g' f) * c g' g * γ.W g e
      else 0) = if γ.s g = a then (∑ e', c f e' * conj (γ.W g e')) * γ.W g e else 0 := by
    intro g
    by_cases hg : γ.s g = a
    · rw [if_pos hg, sum_mul_conj_W_of_commutesAt hc h hf g, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g' _ => ?_
      by_cases hg' : γ'.s g' = a
      · rw [if_pos ⟨hg', hg⟩]
      · rw [if_neg fun hh => hg' hh.1, hc g' g fun hh => hg' (hh.1.trans hg)]
        ring
    · rw [if_neg hg]
      exact Finset.sum_eq_zero fun g' _ => if_neg fun hh => hg hh.2
  rw [Finset.sum_congr rfl fun g _ => key g]
  calc ∑ g, (if γ.s g = a then (∑ e', c f e' * conj (γ.W g e')) * γ.W g e else 0)
      = ∑ e', c f e' * ∑ g, (if γ.s g = a then conj (γ.W g e') * γ.W g e else 0) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hg : γ.s g = a <;> simp [hg, mul_comm]
    _ = ∑ e', c f e' * (if e' = e then 1 else 0) := by
        refine Finset.sum_congr rfl fun e' _ => ?_
        by_cases hp : γ'.s f = γ.s e' ∧ γ'.t f = γ.t e'
        · rw [γ.unitary_right e' e a (hp.2.symm.trans ht) (by rw [← hp.1, hf]; exact hab) he]
        · rw [hc f e' hp, zero_mul, zero_mul]
    _ = c f e := by simp

/-- The conjugation by the cells commutes with the adjoint. -/
theorem cellConj_conjTranspose (a : K.V) (c : Matrix γ'.E γ.E ℂ) :
    Connection.cellConj γ' γ a a cᴴ = (Connection.cellConj γ γ' a a c)ᴴ := by
  simp only [Connection.cellConj, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The adjoint of a field on the parallel pairs is one. -/
theorem conjTranspose_eq_zero_of_not_parallel {c : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) (e : γ.E) (f : γ'.E)
    (h : ¬ (γ.s e = γ'.s f ∧ γ.t e = γ'.t f)) : cᴴ e f = 0 := by
  rw [conjTranspose_apply, hc f e fun hh => h ⟨hh.1.symm, hh.2.symm⟩, star_zero]

variable (r : K.V → ℕ)

/-- The next field of the recursion: the values out of the vertices of rank at most `m` are
kept, those out of the vertices of rank `m + 1` come by conjugation from a neighbour of rank
`m`. -/
theorem exists_next_field (hinj : Function.Injective r)
    (hstep : ∀ a b, K.adj a b → r a + 1 = r b ∨ r b + 1 = r a) {m : ℕ} {c : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0)
    (h1 : ∀ a, r a < m → CommutesAt γ γ' c a) (h2 : ∀ a, r a < m → CommutesAt γ' γ cᴴ a) :
    ∃ c' : Matrix γ'.E γ.E ℂ, (∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c' f e = 0) ∧
      (∀ f e, r (γ.s e) ≤ m → c' f e = c f e) ∧
      (∀ a, r a ≤ m → CommutesAt γ γ' c' a) ∧ ∀ a, r a ≤ m → CommutesAt γ' γ c'ᴴ a := by
  classical
  let c' : Matrix γ'.E γ.E ℂ := Matrix.of fun f e =>
    if r (γ.s e) = m + 1 ∧ γ'.s f = γ.s e ∧ γ'.t f = γ.t e then
      ∑ a, if r a = m then Connection.cellConj γ γ' a a c f e else 0
    else if r (γ.s e) ≤ m then c f e else 0
  have hc' : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c' f e = 0 := fun f e hp => by
    simp only [c', of_apply]
    rw [if_neg fun hh => hp hh.2, hc f e hp, ite_self]
  have hkeep : ∀ f e, r (γ.s e) ≤ m → c' f e = c f e := fun f e he => by
    simp only [c', of_apply]
    rw [if_neg fun hh => by omega, if_pos he]
  -- the equations below `m` read the field only out of vertices of rank at most `m`
  have hold : ∀ a, r a < m → CommutesAt γ γ' c' a := by
    intro a ha f hf e'
    have hL : ∀ e, c' f e * γ.W e e' = c f e * γ.W e e' := fun e => by
      by_cases hp : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
      · rw [hkeep f e (by rw [← hp.1, hf]; omega)]
      · rw [hc' f e hp, hc f e hp]
    have hR : ∀ f', γ'.W f f' * c' f' e' = γ'.W f f' * c f' e' := fun f' => by
      by_cases hp : γ'.s f' = γ.s e' ∧ γ'.t f' = γ.t e'
      · by_cases hW : γ'.W f f' = 0
        · rw [hW, zero_mul, zero_mul]
        · have := hstep _ _ (γ'.adj_s_of_W_ne_zero hW)
          rw [hkeep f' e' (by rw [← hp.1]; rw [hf] at this; omega)]
      · rw [hc' f' e' hp, hc f' e' hp]
    rw [Finset.sum_congr rfl fun e _ => hL e, Finset.sum_congr rfl fun f' _ => hR f']
    exact h1 a ha f hf e'
  have hold' : ∀ a, r a < m → CommutesAt γ' γ c'ᴴ a := by
    intro a ha e he f'
    have hkeep' : ∀ x y, (r (γ.s x) ≤ m ∨ r (γ'.s y) ≤ m) → c'ᴴ x y = cᴴ x y := fun x y hxy => by
      rw [conjTranspose_apply, conjTranspose_apply]
      by_cases hp : γ'.s y = γ.s x ∧ γ'.t y = γ.t x
      · rw [hkeep y x (by rw [hp.1] at hxy; exact hxy.elim id id)]
      · rw [hc' y x hp, hc y x hp]
    have hL : ∀ f, c'ᴴ e f * γ'.W f f' = cᴴ e f * γ'.W f f' := fun f => by
      rw [hkeep' e f (Or.inl (by rw [he]; omega))]
    have hR : ∀ x, γ.W e x * c'ᴴ x f' = γ.W e x * cᴴ x f' := fun x => by
      by_cases hW : γ.W e x = 0
      · rw [hW, zero_mul, zero_mul]
      · have := hstep _ _ (γ.adj_s_of_W_ne_zero hW)
        rw [hkeep' x f' (Or.inl (by rw [he] at this; omega))]
    rw [Finset.sum_congr rfl fun f _ => hL f, Finset.sum_congr rfl fun x _ => hR x]
    exact h2 a ha e he f'
  -- the conjugation by the cells out of the vertex of rank `m`
  have hconj : ∀ a, r a = m → ∀ f e, K.adj a (γ'.s f) → K.adj a (γ.s e) →
      Connection.cellConj γ γ' a a c' f e = if γ'.s f = γ.s e then c' f e else 0 := by
    intro a ha f e hf he
    have hcc : Connection.cellConj γ γ' a a c' = Connection.cellConj γ γ' a a c :=
      Connection.cellConj_congr fun f₂ e₂ _ he₂ => hkeep f₂ e₂ (by rw [he₂, ha])
    have hzero : γ'.s f ≠ γ.s e → c f e = 0 := fun hne => hc f e fun hh => hne hh.1
    rw [hcc]
    rcases hstep a _ hf with hf' | hf' <;> rcases hstep a _ he with he' | he'
    · -- both one step up
      have hs : γ'.s f = γ.s e := hinj (by omega)
      rw [if_pos hs]
      by_cases ht : γ'.t f = γ.t e
      · simp only [c', of_apply]
        rw [if_pos ⟨by omega, hs, ht⟩, Finset.sum_eq_single a
          (fun b _ hb => if_neg fun hh => hb (hinj (by omega)))
          (fun hh => absurd (Finset.mem_univ a) hh), if_pos ha]
      · rw [Connection.cellConj_apply, if_neg ht, hc' f e fun hh => ht hh.2]
    · -- from below on the columns
      have h := cellConj_eq_of_commutesAt (conjTranspose_eq_zero_of_not_parallel hc) he
        (h2 _ (by omega)) (f := e) rfl (e := f) hf
      rw [cellConj_conjTranspose, conjTranspose_apply, conjTranspose_apply, star_inj] at h
      have hne : γ'.s f ≠ γ.s e := fun hh => by rw [hh] at hf'; omega
      rw [h, if_neg hne, hzero hne]
    · have hne : γ'.s f ≠ γ.s e := fun hh => by rw [hh] at hf'; omega
      rw [cellConj_eq_of_commutesAt hc hf (h1 _ (by omega)) rfl he, if_neg hne, hzero hne]
    · have hs : γ'.s f = γ.s e := hinj (by omega)
      rw [cellConj_eq_of_commutesAt hc hf (h1 _ (by omega)) rfl he, if_pos hs,
        hkeep f e (by omega)]
  refine ⟨c', hc', hkeep, fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_eq_of_le ha with ha' | ha'
    · exact hold a ha'
    · intro f hf e'
      exact Connection.sum_mul_W_eq_of_cellConj hc' hc' a (hconj a ha') f hf e'
  · rcases lt_or_eq_of_le ha with ha' | ha'
    · exact hold' a ha'
    · intro e he f'
      refine Connection.sum_mul_W_eq_of_cellConj (conjTranspose_eq_zero_of_not_parallel hc')
        (conjTranspose_eq_zero_of_not_parallel hc') a (fun x y hx hy => ?_) e he f'
      rw [cellConj_conjTranspose, conjTranspose_apply, hconj a ha' y x hy hx]
      by_cases hs : γ'.s y = γ.s x
      · rw [if_pos hs, if_pos hs.symm, conjTranspose_apply]
      · rw [if_neg hs, if_neg (Ne.symm hs), star_zero]

/-- **Extension from the end of a path.** Every field on the parallel pairs out of the end of a
path is the restriction of a flat field. -/
theorem exists_mem_flat_eq_of_path (hinj : Function.Injective r)
    (hstep : ∀ a b, K.adj a b → r a + 1 = r b ∨ r b + 1 = r a) {o : K.V} (ho : r o = 0)
    (c₀ : Matrix γ'.E γ.E ℂ)
    (hc₀ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₀ f e = 0) :
    ∃ c ∈ Connection.Flat γ γ', ∀ f e, γ.s e = o → c f e = c₀ f e := by
  classical
  have main : ∀ m, ∃ c : Matrix γ'.E γ.E ℂ,
      (∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) ∧
      (∀ f e, γ.s e = o → c f e = c₀ f e) ∧
      (∀ a, r a < m → CommutesAt γ γ' c a) ∧ ∀ a, r a < m → CommutesAt γ' γ cᴴ a := by
    intro m
    induction m with
    | zero => exact ⟨c₀, hc₀, fun _ _ _ => rfl, fun a h => absurd h (Nat.not_lt_zero _),
        fun a h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨c, hc, he, h1, h2⟩ := ih
      obtain ⟨c', hc', hkeep, h1', h2'⟩ := exists_next_field r hinj hstep  hc h1 h2
      refine ⟨c', hc', fun f e heo => ?_, fun a ha => h1' a (by omega),
        fun a ha => h2' a (by omega)⟩
      rw [hkeep f e (by rw [heo, ho]; exact Nat.zero_le _), he f e heo]
  obtain ⟨c, hc, he, h1, -⟩ := main (Finset.univ.sup r + 1)
  refine ⟨c, ⟨hc, ?_⟩, he⟩
  ext f e'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact h1 _ (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ _))) f rfl e'

/-- **The flat fields out of a path.** Between two connections out of a path, the flat fields have
as dimension the number of pairs of parallel vertical edges at its end. -/
theorem finrank_flat_eq_sum_count_of_path (hK : K.IsConnected) (hinj : Function.Injective r)
    (hstep : ∀ a b, K.adj a b → r a + 1 = r b ∨ r b + 1 = r a) {o : K.V} (ho : r o = 0) :
    Module.finrank ℂ (Connection.Flat γ γ') = ∑ b, γ'.count o b * γ.count o b := by
  classical
  refine le_antisymm (Connection.finrank_flat_le_sum_count hK γ γ' o) ?_
  let P := Σ b : L.V, {f : γ'.E // γ'.s f = o ∧ γ'.t f = b} × {e : γ.E // γ.s e = o ∧ γ.t e = b}
  have hcard : Fintype.card P = ∑ b, γ'.count o b * γ.count o b := by
    simp only [P, Fintype.card_sigma, Fintype.card_prod, Connection.count]
  let φ : Connection.Flat γ γ' →ₗ[ℂ] (P → ℂ) :=
    { toFun := fun c p => c.1 p.2.1.1 p.2.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := by
    intro v
    let c₀ : Matrix γ'.E γ.E ℂ := Matrix.of fun f e =>
      if h : (γ'.s f = o ∧ γ'.t f = γ.t e) ∧ γ.s e = o then
        v ⟨γ.t e, ⟨f, h.1⟩, ⟨e, h.2, rfl⟩⟩ else 0
    have hc₀ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₀ f e = 0 := fun f e hp => by
      simp only [c₀, of_apply]
      rw [dif_neg fun h => hp ⟨h.1.1.trans h.2.symm, h.1.2⟩]
    obtain ⟨c, hc, he⟩ := exists_mem_flat_eq_of_path r hinj hstep  ho c₀ hc₀
    refine ⟨⟨c, hc⟩, funext ?_⟩
    rintro ⟨b, ⟨f, hf, hf'⟩, ⟨e, hes, rfl⟩⟩
    change c f e = _
    rw [he f e hes]
    simp only [c₀, of_apply]
    rw [dif_pos ⟨⟨hf, hf'⟩, hes⟩]
  calc ∑ b, γ'.count o b * γ.count o b = Fintype.card P := hcard.symm
    _ = Module.finrank ℂ (P → ℂ) := (Module.finrank_fintype_fun_eq_card ℂ).symm
    _ ≤ Module.finrank ℂ (Connection.Flat γ γ') := LinearMap.finrank_le_finrank_of_surjective hφ

end SmallIndexSubfactors
