import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.CrossingHom
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SquareCorrespondence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebRingMaps

/-!
# The differential of a negative letter

The bimodule `M_i` of a crossing maps to the ring of a web that has a letter at the level `i`. On
open webs, the map of a negative letter is the map `M_i → M_(i+1)` of the complex of the crossing.

## Main definitions

* `WebsterWilliamson.Web.Move.lowerRing`: the map of a negative letter, between rings.

## Main results

* `WebsterWilliamson.Web.IsCrossing.agreeExcept`: the homomorphisms for neighbouring levels, if an
  index is split off.
* `WebsterWilliamson.Web.Move.lowerRing_eq_squareUp`: the map of a negative letter.
-/

open CategoryTheory Polynomial Soergel.Singular

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

namespace QuotientStack.FlagTheory

/-- The coefficients of the powers of a class, if there are products. -/
theorem exists_coefficient_eq {k R : Type} [CommRing k] [CommRing R] {T : FlagTheory.{w} k R}
    {S S' : QuotientStack k} {φ : Map S S'} {hφ : φ.IsSmooth} {χ : Character S} {n : ℕ}
    (h : Function.Bijective (T.powerSum hφ χ n)) (r : Fin n) {A B : Type*} [CommRing A] [CommRing B]
    (eA : A ≃+ T.H S') (eB : B ≃+ T.H S) (g : A →+* B) {z : B}
    (hz : ∀ (j : ℕ) (s : A), eB (z ^ j * g s) = (T.mul χ ^ j) (T.pull hφ (eA s))) :
    ∃ c : B →+ A, (∀ s y, c (g s * y) = s * c y) ∧
      (∀ j < n, c (z ^ j) = if j = r then 1 else 0) ∧ ∀ y, eA (c y) = coefficient h r (eB y) := by
  let P (s : Fin n → A) : B := ∑ j : Fin n, z ^ (j : ℕ) * g (s j)
  have hP (s : Fin n → A) : eB (P s) = T.powerSum hφ χ n fun j ↦ eA (s j) := by
    rw [powerSum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hz j (s j)
  let c : B →+ A :=
    eA.symm.toAddMonoidHom.comp ((coefficient h r).toAddMonoidHom.comp eB.toAddMonoidHom)
  have hc (s : Fin n → A) : c (P s) = s r := by
    refine (congrArg (fun y ↦ eA.symm (coefficient h r y)) (hP s)).trans ?_
    rw [coefficient_powerSum, AddEquiv.symm_apply_apply]
  refine ⟨c, fun s y ↦ ?_, fun j hj ↦ ?_, fun y ↦ eA.apply_symm_apply _⟩
  · obtain ⟨t, ht⟩ := h.2 (eB y)
    obtain rfl : P (fun j ↦ eA.symm (t j)) = y := eB.injective (by
      rw [hP, ← ht]
      simp)
    refine .trans (congrArg c ?_) ((hc fun j ↦ s * eA.symm (t j)).trans
      (congrArg (s * ·) (hc fun j ↦ eA.symm (t j)).symm))
    simp only [P, Finset.mul_sum, map_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  · refine .trans (congrArg c ?_) ((hc (Pi.single ⟨j, hj⟩ 1)).trans ?_)
    · refine ((Finset.sum_eq_single_of_mem ⟨j, hj⟩ (Finset.mem_univ _) fun j' _ hj' ↦ ?_).trans
        ?_).symm
      · rw [Pi.single_eq_of_ne hj', map_zero, mul_zero]
      · rw [Pi.single_eq_same, map_one, mul_one]
    · rw [Pi.single_apply]
      exact if_congr (Fin.ext_iff.trans eq_comm) rfl rfl

end QuotientStack.FlagTheory

namespace Web

namespace IsCrossing

variable {W V : Web N} {R : Type} [CommRing R] {B B' : Type*} [CommRing B] [Algebra R B]
  [CommRing B'] [Algebra R B'] {a b i o : ℕ} {v : W.Vertex}

theorem comp {φ : W.ring R →ₐ[R] B} {θ : SquareRing R a b i →ₐ[R] B} (h : W.IsCrossing v o φ θ)
    (g : B →ₐ[R] B') : W.IsCrossing v o (g.comp φ) (g.comp θ) := by
  have key {x : W.Edge} {S : Finset (Fin N)} {F : (SquareRing R a b i)[X]}
      (h : SendsRoots (φ.comp (W.edgeClass R x)) S (F.map θ.toRingHom)) :
      SendsRoots ((g.comp φ).comp (W.edgeClass R x)) S (F.map (g.comp θ).toRingHom) := by
    have := h.comp g
    rwa [Polynomial.map_map] at this
  exact ⟨key h.common, key h.leftFirst, key h.leftSecond, key h.rightFirst, key h.rightSecond⟩

/-- A homomorphism to the ring of a web gives one for the source of a map of webs. -/
theorem ringMap [IsDomain R] [Fintype W.Edge] {θ : SquareRing R a b i →ₐ[R] W.ring R}
    (h : W.IsCrossing v o (.id R _) θ) (f : V.Hom W) :
    V.IsCrossing (f.vertex v) o (.id R _) ((f.ringMap R).comp θ) :=
  .of_ringMap f (h.comp (f.ringMap R))

/-- The homomorphisms for two neighbouring levels agree, except for the variable of an index of
colour one. -/
theorem agreeExcept {θ : SquareRing R a b i →ₐ[R] W.ring R} (h : W.IsCrossing v o (.id R _) θ)
    {θ' : SquareRing R a b (i + 1) →ₐ[R] W.ring R} (h' : W.IsCrossing v o (.id R _) θ') (ha : i < a)
    (hb : i < b) {q : Fin N} (hq : (q : ℕ) = o + i)
    (hv : ∀ j, W.vertex v j = W.vertex v q → j = q)
    (hl : ∀ j, W.edge (W.left v) j = W.edge (W.left v) q → j = q)
    (hr : ∀ j, W.edge (W.right v) j = W.edge (W.right v) q → j = q) :
    AgreeExcept θ θ' (strandVariable R hl) := by
  refine ⟨?_, ?_, h.leftSecond.unique h'.leftSecond, ?_, h.rightSecond.unique h'.rightSecond⟩
  · refine eq_mul_of_sendsRoots _ h.common h'.common (fun j ↦ ?_) ?_ <;>
      simp [indexRange, Fin.ext_iff, hq]
    omega
  · refine eq_mul_of_sendsRoots _ h'.leftFirst h.leftFirst (fun j ↦ ?_) ?_ <;>
      simp [indexRange, Fin.ext_iff, hq]
    omega
  · rw [strandVariable_left_eq_right hv hl hr]
    refine eq_mul_of_sendsRoots _ h'.rightFirst h.rightFirst (fun j ↦ ?_) ?_ <;>
      simp [indexRange, Fin.ext_iff, hq]
    omega

end IsCrossing

namespace Move

variable {k R : Type} [Field k] [CommRing R] [IsDomain R] {T : FlagTheory.{w} k R}
  (u : T.UnitClass) {W W' : Web N} [Finite W.Vertex] [Fintype W.Edge] [Finite W'.Vertex]
  [Fintype W'.Edge] (hW : W.IsOpen) (hW' : W'.IsOpen) (m : W.Move W')

/-- The map of a negative letter, between the rings of open webs. -/
def lowerRing : W.ring R →ₗ[R] W'.ring R :=
  (u.ringEquiv hW').symm.toLinearMap ∘ₗ m.lower T ∘ₗ (u.ringEquiv hW).toLinearMap

/-- The map of a negative letter is a highest coefficient. -/
theorem exists_lowerRing_eq : ∃ c : m.pivot.web.ring R →+ W'.ring R,
    (∀ s y, c (m.target.ringMap R s * y) = s * c y) ∧
    (∀ j < m.rank, c (strandVariable R (W := m.pivot.web) m.pivot.eq_of_left ^ j) =
      if j = m.rank - 1 then 1 else 0) ∧
    ∀ x, m.lowerRing u hW hW' x = c (m.toOld.ringMap R x) := by
  have hV : m.pivot.web.IsOpen := ⟨hW.injective_right, hW.exists_lt⟩
  have hi (j) (hj : m.pivot.web.edge (m.target.edge (W'.left m.center)) j =
      m.pivot.web.edge (m.target.edge (W'.left m.center)) m.index) : j = m.index :=
    ((m.isMerge_target.edge_eq_iff (.inl rfl) j _).1 hj).resolve_right fun h ↦ h.2.1 rfl
  have hz := strandVariable_congr (W := m.pivot.web) (R := R) (m.left_vertex m.center)
    m.pivot.eq_of_left hi
  obtain ⟨c, hc, hc', h⟩ := FlagTheory.exists_coefficient_eq (A := W'.ring R)
    (B := m.pivot.web.ring R) (T.bijective_powerSum_of_isMerge (k := k) m.isMerge_target)
      ⟨m.rank - 1, Nat.sub_lt m.rank_pos one_pos⟩ (u.ringEquiv hW').toAddEquiv
        (u.ringEquiv hV).toAddEquiv (m.target.ringMap R).toRingHom (z := strandVariable R hi)
          fun j s ↦ (u.pow_mul_ringEquiv hV _ j _).symm.trans
            (congrArg _ (u.pull_map_ringEquiv hW' hV m.isMerge_target.isSmooth s).symm)
  exact ⟨c, hc, fun j hj ↦ (congrArg (fun z ↦ c (z ^ j)) hz).trans (hc' j hj), fun x ↦
    (u.ringEquiv hW').symm_apply_eq.2
    ((m.lower_ringEquiv u hW hV x).trans (h _).symm)⟩

/-- The map of a negative letter is linear for the classes that come from both webs. -/
theorem lowerRing_mul {p : W.ring R} {q : W'.ring R}
    (h : m.toOld.ringMap R p = m.target.ringMap R q) (x : W.ring R) :
    m.lowerRing u hW hW' (p * x) = q * m.lowerRing u hW hW' x := by
  obtain ⟨c, hc, -, h'⟩ := m.exists_lowerRing_eq u hW hW'
  rw [h', h', map_mul, h, hc]

/-- **The map of a negative letter** on open webs is the map `M_i → M_(i+1)` of the complex of the
crossing. -/
theorem lowerRing_eq_squareUp {o a b i : ℕ} (ha : i < a) (hb : i < b) (hm : (m.index : ℕ) = o + i)
    (hr : m.rank = i + 1) {θ : SquareRing R a b i →ₐ[R] W.ring R}
    (hθ : W.IsCrossing (m.vertex m.center) o (.id R _) θ)
    {θ' : SquareRing R a b (i + 1) →ₐ[R] W'.ring R} (hθ' : W'.IsCrossing m.center o (.id R _) θ')
    (x : SquareRing R a b i) : m.lowerRing u hW hW' (θ x) = θ' (squareUp R ha hb x) := by
  obtain ⟨c, hc, hc', h⟩ := m.exists_lowerRing_eq u hW hW'
  refine (h _).trans (apply_eq_squareUp ha hb θ' (m.target.ringMap R) (v := (m.toOld.ringMap R).comp
    θ) hc (fun j hj ↦ (hc' j (hr ▸ hj)).trans (by rw [hr, Nat.add_sub_cancel])) ?_ x)
  exact (hθ.ringMap m.toOld).agreeExcept (hθ'.ringMap m.target) ha hb hm
    (fun _ hj ↦ (m.pivot.blocks_vertex_eq_iff.1 hj).resolve_right fun h ↦ h.2.1 rfl)
      m.pivot.eq_of_left m.pivot.eq_of_right

end Move

end Web

end WebsterWilliamson
