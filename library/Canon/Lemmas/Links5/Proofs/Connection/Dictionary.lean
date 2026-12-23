import Canon.Lemmas.Subfactor.Connection.Flat
import Canon.Published5.Connection

/-!
# The connections of the proofs as published connections

The proofs use simple graphs whose paths start at all vertices of one side, and connections whose
vertical edges form one family with two maps to the vertices. The published graphs have a base
vertex, and the published vertical edges are a set for every pair of vertices. The cells of the two
versions are complex conjugates of each other.

## Main definitions

* `Links5.pointedGraph`: a connected graph of the proofs, with one of the initial vertices.
* `Links5.connection`: a connection of the proofs from such a graph to itself.
-/

open scoped Matrix ComplexConjugate

noncomputable section

namespace Links5

open Published5 Subfactor

variable {K : StringGraph} (hK : K.IsConnected) {b : K.V} (hb : K.start b)

include hK hb in
/-- A connected graph with a class of initial vertices, pointed by one of them. -/
abbrev pointedGraph : PointedGraph where
  Vertex := K.V
  Edge u v := PLift (K.adj u v)
  rev e := ⟨K.adj_symm e.down⟩
  rev_rev _ := rfl
  base := b
  odd v := !decide (K.start v)
  odd_base := by rw [decide_eq_true hb, Bool.not_true]
  odd_of_edge {u v} e := by
    rw [decide_eq_decide.2 (K.start_iff_not e.down), decide_not, Bool.not_not]
  connected v := Relation.ReflTransGen.mono (fun _ _ h => ⟨⟨h⟩⟩) b v (hK b v)
  weight v := K.μ v / K.μ b
  weight_pos v := div_pos (K.μ_pos v) (K.μ_pos b)
  weight_base := div_self (K.μ_pos b).ne'
  norm := K.β
  norm_pos := K.β_pos
  sum_weight u := by
    rw [mul_div, ← K.sum_μ, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rw [Fintype.card_eq_one_iff.2 ⟨⟨h⟩, fun _ => rfl⟩, Nat.cast_one, one_mul]
    · rw [Fintype.card_eq_zero_iff.2 ⟨fun e => h e.down⟩, Nat.cast_zero, zero_mul, zero_div]

section Fibre

variable {A B E : Type} (s : E → A) (t : E → B)

/-- The edges that start in a given vertex, or end in one, as members of a family. -/
abbrev Fibre (x : A) (z : B) : Type := {e : E // s e = x ∧ t e = z}

/-- An edge of a relation followed by a member of the family. -/
def relFibre (r : A → A → Prop) (x : A) (w : B) :
    Prolong (fun y => PLift (r x y)) (Fibre s t) w ≃ {e : E // t e = w ∧ r x (s e)} where
  toFun p := ⟨p.2.2.1, p.2.2.2.2, (congrArg (r x) p.2.2.2.1).mpr p.2.1.down⟩
  invFun e := ⟨s e, ⟨e.2.2⟩, e, rfl, e.2.1⟩
  left_inv := fun ⟨_, _, _, rfl, _⟩ => rfl
  right_inv _ := rfl

/-- A member of the family followed by an edge of a relation. -/
def fibreRel (r : B → B → Prop) (x : A) (w : B) :
    Prolong (Fibre s t x) (fun z w => PLift (r z w)) w ≃ {e : E // s e = x ∧ r (t e) w} where
  toFun p := ⟨p.2.1.1, p.2.1.2.1, (congrArg (r · w) p.2.1.2.2).mpr p.2.2.down⟩
  invFun e := ⟨t e, ⟨e, e.2.1, rfl⟩, ⟨e.2.2⟩⟩
  left_inv := fun ⟨_, ⟨_, _, rfl⟩, _⟩ => rfl
  right_inv _ := rfl

variable [Fintype E] [DecidableEq A] [DecidableEq B]

theorem sum_relFibre [Fintype A] (r : A → A → Prop) [DecidableRel r] (x : A) (w : B) (f : E → ℂ)
    (hf : ∀ e, ¬ r x (s e) → f e = 0) :
    ∑ p : Prolong (fun y => PLift (r x y)) (Fibre s t) w, f p.2.2.1 =
      ∑ e, if t e = w then f e else 0 := by
  refine (Fintype.sum_equiv (relFibre s t r x w) _ (fun e => f e) fun _ => rfl).trans ?_
  refine (Finset.sum_subtype (Finset.univ.filter fun e => t e = w ∧ r x (s e)) (fun e => by simp)
    f).symm.trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : r x (s e)
  · exact if_congr (and_iff_left h) rfl rfl
  · rw [hf e h, ite_self, ite_self]

theorem sum_fibreRel [Fintype B] (r : B → B → Prop) [DecidableRel r] (x : A) (w : B) (f : E → ℂ)
    (hf : ∀ e, ¬ r (t e) w → f e = 0) :
    ∑ p : Prolong (Fibre s t x) (fun z w => PLift (r z w)) w, f p.2.1.1 =
      ∑ e, if s e = x then f e else 0 := by
  refine (Fintype.sum_equiv (fibreRel s t r x w) _ (fun e => f e) fun _ => rfl).trans ?_
  refine (Finset.sum_subtype (Finset.univ.filter fun e => s e = x ∧ r (t e) w) (fun e => by simp)
    f).symm.trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : r (t e) w
  · exact if_congr (and_iff_left h) rfl rfl
  · rw [hf e h, ite_self, ite_self]

end Fibre

/-- A connection of a graph to itself, with the complex conjugate cells. -/
def connection (γ : Subfactor.Connection K K) :
    Published5.Connection (pointedGraph hK hb) (pointedGraph hK hb) where
  Edge := Fibre γ.s γ.t
  fintypeEdge x z := inferInstance
  decidableEqEdge x z := inferInstance
  odd_of_edge {x z} e := by
    obtain ⟨e, rfl, rfl⟩ := e
    exact congrArg Bool.not (decide_eq_decide.2 (γ.start_iff e).symm)
  val _ m m' _ := conj (γ.W m.1 m'.1)
  conjTranspose_mul_matrix x w := by
    ext ⟨z₁, m₁, ⟨l₁⟩⟩ ⟨z₂, m₂, ⟨l₂⟩⟩
    refine Eq.trans ?_ ((sum_relFibre γ.s γ.t K.adj x w
      (fun e => γ.W m₁.1 e * conj (γ.W m₂.1 e)) fun e h => ?_).trans ?_)
    · exact Finset.sum_congr rfl fun p _ => congrArg (· * _) (Complex.conj_conj _)
    · rw [γ.W_eq_zero m₁.1 e fun h' => h (m₁.2.1 ▸ h'.1), zero_mul]
    · obtain ⟨m₁, hs₁, rfl⟩ := m₁
      obtain ⟨m₂, hs₂, rfl⟩ := m₂
      refine (γ.unitary_left m₁ m₂ w (hs₁.trans hs₂.symm) l₁ l₂).trans
        ((if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl).trans (Matrix.one_apply).symm)
      · subst h
        rfl
      · exact congrArg (fun q : Prolong (Fibre γ.s γ.t x) (fun z w => PLift (K.adj z w)) w =>
          q.2.1.1) h
  matrix_mul_conjTranspose x w := by
    ext ⟨y₁, ⟨k₁⟩, m₁⟩ ⟨y₂, ⟨k₂⟩, m₂⟩
    refine Eq.trans ?_ ((sum_fibreRel γ.s γ.t K.adj x w
      (fun e => conj (γ.W e m₁.1) * γ.W e m₂.1) fun e h => ?_).trans ?_)
    · exact Finset.sum_congr rfl fun p _ => congrArg (_ * ·) (Complex.conj_conj _)
    · rw [γ.W_eq_zero e m₂.1 fun h' => h (m₂.2.2 ▸ h'.2), mul_zero]
    · obtain ⟨m₁, rfl, ht₁⟩ := m₁
      obtain ⟨m₂, rfl, ht₂⟩ := m₂
      refine (γ.unitary_right m₁ m₂ x (ht₁.trans ht₂.symm) k₁ k₂).trans
        ((if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl).trans (Matrix.one_apply).symm)
      · subst h
        rfl
      · exact congrArg (fun q : Prolong (fun y => PLift (K.adj x y)) (Fibre γ.s γ.t) w =>
          q.2.2.1) h
  val_rev {x y z w} k m m' l := by
    obtain ⟨m, rfl, rfl⟩ := m
    obtain ⟨m', rfl, rfl⟩ := m'
    have h := congrArg conj (γ.flip m m')
    have h2 : K.μ (γ.s m) * K.μ (γ.t m') / (K.μ (γ.s m') * K.μ (γ.t m)) =
        K.μ (γ.s m) / K.μ b * (K.μ (γ.t m') / K.μ b) /
          (K.μ (γ.s m') / K.μ b * (K.μ (γ.t m) / K.μ b)) := by
      rw [div_mul_div_comm, div_mul_div_comm,
        div_div_div_cancel_right₀ (mul_self_ne_zero.2 (K.μ_pos b).ne')]
    rw [map_mul, Complex.conj_ofReal, h2] at h
    exact h

end Links5
