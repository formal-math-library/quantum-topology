import Canon.Lemmas.Links5.Connection.PathMatrix
import Canon.Lemmas.Links5.Proofs.Connection.Dictionary

/-!
# Flat fields of the proofs and published flat fields

## Main definitions

* `Links5.blocks`: the blocks of a matrix between the vertical edges of two connections.

## Main results

* `Links5.mem_flat_iff`: a matrix is a flat field of the proofs if and only if its blocks form a
  published flat field.
-/

open scoped Matrix ComplexConjugate

noncomputable section

namespace Links5

open Published5 Subfactor

variable {K : StringGraph} {hK : K.IsConnected} {b : K.V} {hb : K.start b}
  {γ γ' : Subfactor.Connection K K}

/-- The blocks of a matrix between the vertical edges of two connections, one for every pair of
vertices. -/
def blocks (hK : K.IsConnected) {b : K.V} (hb : K.start b) (c : Matrix γ'.E γ.E ℂ) (x z : K.V) :
    Matrix ((connection hK hb γ').Edge x z) ((connection hK hb γ).Edge x z) ℂ :=
  Matrix.of fun f e => c f.1 e.1

theorem sum_fibre {A B E : Type} (s : E → A) (t : E → B) [Fintype E] [DecidableEq A] [DecidableEq B]
    (x : A) (z : B) (f : E → ℂ) (hf : ∀ e, ¬ (s e = x ∧ t e = z) → f e = 0) :
    ∑ e : Fibre s t x z, f e = ∑ e, f e := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun e => s e = x ∧ t e = z) (fun e => by simp) f,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => by
    split_ifs with h
    · rfl
    · exact (hf e h).symm

theorem W_eq (γ : Subfactor.Connection K K) {x y z w : K.V} (e : Fibre γ.s γ.t x z)
    (e' : Fibre γ.s γ.t y w) :
    γ.W e' e = √(K.μ x * K.μ w / (K.μ y * K.μ z)) * conj (γ.W e e') := by
  obtain ⟨e, rfl, rfl⟩ := e
  obtain ⟨e', rfl, rfl⟩ := e'
  exact γ.flip e e'

theorem mem_flat_iff {c : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) :
    c ∈ Subfactor.Connection.Flat γ γ' ↔ ∀ x w,
      whisker ((pointedGraph hK hb).Edge x) (blocks hK hb c) w * (connection hK hb γ).matrix x w =
        (connection hK hb γ').matrix x w *
          amplify (pointedGraph hK hb).Edge (blocks hK hb c x) w := by
  have h1 : ∀ {x y z w : K.V} (k : (pointedGraph hK hb).Edge x y)
      (f : (connection hK hb γ').Edge y w) (e : (connection hK hb γ).Edge x z)
      (l : (pointedGraph hK hb).Edge z w),
      √(K.μ x * K.μ w / (K.μ y * K.μ z)) *
        (whisker ((pointedGraph hK hb).Edge x) (blocks hK hb c) w * (connection hK hb γ).matrix x w)
          ⟨y, k, f⟩ ⟨z, e, l⟩ = ∑ e', c f.1 e' * γ.W e' e.1 := fun {x y z w} k f e l => by
    rw [← sum_fibre γ.s γ.t y w, whisker_mul_apply, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun e' _ => ?_
      rw [W_eq γ e e']
      exact mul_left_comm _ _ _
    · intro e' h
      rw [hc f.1 e' fun h' => h ⟨h'.1.symm.trans f.2.1, h'.2.symm.trans f.2.2⟩, zero_mul]
  have h2 : ∀ {x y z w : K.V} (k : (pointedGraph hK hb).Edge x y)
      (f : (connection hK hb γ').Edge y w) (e : (connection hK hb γ).Edge x z)
      (l : (pointedGraph hK hb).Edge z w),
      √(K.μ x * K.μ w / (K.μ y * K.μ z)) *
        ((connection hK hb γ').matrix x w * amplify (pointedGraph hK hb).Edge (blocks hK hb c x) w)
          ⟨y, k, f⟩ ⟨z, e, l⟩ = ∑ f', γ'.W f.1 f' * c f' e.1 := fun {x y z w} k f e l => by
    rw [← sum_fibre γ'.s γ'.t x z, mul_amplify_apply, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun f' _ => ?_
      rw [W_eq γ' f' f]
      exact (mul_assoc _ _ _).symm
    · intro f' h
      rw [hc f' e.1 fun h' => h ⟨h'.1.trans e.2.1, h'.2.trans e.2.2⟩, mul_zero]
  constructor
  · intro h x w
    ext ⟨y, k, f⟩ ⟨z, e, l⟩
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (div_pos
      (mul_pos (K.μ_pos x) (K.μ_pos w)) (mul_pos (K.μ_pos y) (K.μ_pos z)))).ne')
      ((h1 k f e l).trans (Eq.trans ?_ (h2 k f e l).symm))
    exact Subfactor.Connection.Flat.sum_mul_W h f.1 e.1
  · refine fun h => ⟨hc, ?_⟩
    ext f e
    rw [Matrix.mul_apply, Matrix.mul_apply]
    by_cases hk : K.adj (γ.s e) (γ'.s f) ∧ K.adj (γ.t e) (γ'.t f)
    · refine (h1 ⟨hk.1⟩ ⟨f, rfl, rfl⟩ ⟨e, rfl, rfl⟩ ⟨hk.2⟩).symm.trans
        (Eq.trans ?_ (h2 ⟨hk.1⟩ ⟨f, rfl, rfl⟩ ⟨e, rfl, rfl⟩ ⟨hk.2⟩))
      rw [h]
    · refine (Finset.sum_eq_zero fun e' _ => ?_).trans (Finset.sum_eq_zero fun f' _ => ?_).symm
      · by_cases h3 : γ'.s f = γ.s e' ∧ γ'.t f = γ.t e'
        · exact mul_eq_zero_of_right _ (γ.W_eq_zero e' e fun h4 =>
            hk ⟨h3.1 ▸ K.adj_symm h4.1, h3.2 ▸ K.adj_symm h4.2⟩)
        · rw [hc f e' h3, zero_mul]
      · by_cases h3 : γ'.s f' = γ.s e ∧ γ'.t f' = γ.t e
        · exact mul_eq_zero_of_left (γ'.W_eq_zero f f' fun h4 =>
            hk ⟨h3.1 ▸ K.adj_symm h4.1, h3.2 ▸ K.adj_symm h4.2⟩) _
        · rw [hc f' e h3, mul_zero]

end Links5
