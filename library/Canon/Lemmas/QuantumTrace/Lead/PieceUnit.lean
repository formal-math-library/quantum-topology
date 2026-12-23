/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.ArcExchange
import Canon.Lemmas.QuantumTrace.Lead.PieceEx
import Canon.Lemmas.QuantumTrace.Lead.PieceGen
import Canon.Lemmas.QuantumTrace.Lead.PieceIso
import Canon.Lemmas.QuantumTrace.Lead.PieceStack
import Canon.Lemmas.QuantumTrace.Lead.PieceVal
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.QuantumTrace.CornerArcExists
import Canon.Lemmas.QuantumTrace.TriangleStateDegree
import Canon.Lemmas.QuantumTrace.Unique.ArcOrders
import Canon.Lemmas.Skein.TangleEndOrder

/-!
# The triangle trace of a family of corner arcs with all states `+`

A family of vertical arcs of the model triangle with all states `+`, each of which joins two
different sides and leaves the boundary transversally, has a triangle trace which is an
invertible multiple of the monomial of its state sums (Bonahon–Wong, Lemma 25 and its proof).

Two such families over the same arcs differ by a unit in the stated skein algebra: the orders of
the heights of the ends on the sides are changed by exchanges of two ends which are consecutive
in height, and such an exchange multiplies the class by a power of the parameter.  For heights
which put the arcs in disjoint slabs the class is a product of corner generators with the states
`+`, `+`, whose triangle trace is a unit multiple of a monomial; and the triangle trace of any
stated tangle is a multiple of the monomial of its state sums.

## Main statements

* `Skein.IsPlusArcFamily.exists_unit_mk_eq_of_swap`: the exchange of two consecutive ends.
* `Skein.IsPlusArcFamily.exists_unit_mk_eq`: two families over the same arcs differ by a unit.
* `Skein.IsPlusArcFamily.exists_wordProd_eq_mk`: a family in disjoint slabs is a word in the
  corner generators.
* `Skein.IsPlusArcFamily.exists_unit_smul_monomial`: the triangle trace.
-/

open scoped Manifold ContDiff
open Set Surface MulOpposite

universe u

noncomputable section

namespace Skein.IsPlusArcFamily

variable {m : ℕ} {T T' : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}}
  {α : Fin m → ℝ → ModelTriangle.{u}} {η η' : Fin m → ℝ → ℝ} {r r' : ℝ}

/-- **The exchange of two consecutive ends.**  In a family of vertical arcs of the model
triangle with all states `+` whose arcs leave the boundary transversally, let the ends `a` and
`b` lie on one side, `a` below `b`, with no end of that side between them.  Then there is a
family over the same arcs whose end heights are those of the given one with `a` and `b`
exchanged, and its class in the stated skein algebra is a unit multiple of the class of the
given family. -/
theorem exists_unit_mk_eq_of_swap (R : Type*) [CommRing R] (r₀ : Rˣ)
    (hT : IsPlusArcFamily T α η r)
    (htr : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), IsTransverseEnd (α j) t) {a b : Fin m × Bool}
    (hab : connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α a.1 (endParam a.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α b.1 (endParam b.2)))
    (hlt : arcEndHeight η a < arcEndHeight η b)
    (hcons : ∀ c : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α c.1 (endParam c.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α a.1 (endParam a.2)) →
      ¬(arcEndHeight η a < arcEndHeight η c ∧ arcEndHeight η c < arcEndHeight η b)) :
    ∃ (T' : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}) (η' : Fin m → ℝ → ℝ) (r' : ℝ),
      IsPlusArcFamily T' α η' r' ∧
      (∀ p, arcEndHeight η' p = arcEndHeight η (Equiv.swap a b p)) ∧
      ∃ c : Rˣ, StatedSkein.mk ModelTriangle.orientation.{u} R r₀ T' =
        (c : R) • StatedSkein.mk ModelTriangle.orientation.{u} R r₀ T := by
  classical
  have := ModelTriangle.triangulation.{u}.t2Space
  have hne : a ≠ b := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  have hsw : ∀ p : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u})
          (α (Equiv.swap a b p).1 (endParam (Equiv.swap a b p).2)) =
        connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α p.1 (endParam p.2)) := by
    intro p
    by_cases hpa : p = a
    · rw [hpa, Equiv.swap_apply_left, hab]
    · by_cases hpb : p = b
      · rw [hpb, Equiv.swap_apply_right, hab]
      · rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]
  obtain ⟨T', r', -, hT'⟩ := hT.exists_affine (fun p => arcEndHeight η (Equiv.swap a b p))
    fun p q hpq hc => hT.arcEndHeight_ne (fun e => hpq ((Equiv.swap a b).injective e))
      ((hsw p).trans (hc.trans (hsw q).symm))
  have hend : ∀ p : Fin m × Bool,
      arcEndHeight (fun j τ => (1 - τ) * arcEndHeight η (Equiv.swap a b (j, false)) +
        τ * arcEndHeight η (Equiv.swap a b (j, true))) p =
      arcEndHeight η (Equiv.swap a b p) := by
    rintro ⟨j, e⟩
    cases e <;> simp [arcEndHeight, endParam]
  refine ⟨T', _, r', hT', hend, ?_⟩
  obtain ⟨hr, hα, hα', hη, hinj, h, rfl⟩ := hT
  obtain ⟨hr', -, -, hη', -, h', rfl⟩ := hT'
  have key := StatedSkein.mk_verticalBand_exchange ModelTriangle.isSmooth_triangulation.{u} ()
    (IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u}) R r₀ hr hr' hα hα'
    hη hη' hinj h h' (fun _ _ => (1 : ℤˣ)) hne hab (htr a.1 _ (endParam_mem a.2))
    (htr b.1 _ (endParam_mem b.2)) hlt hcons
    (fun p q _ => by
      have e1 := hend (Equiv.swap a b p)
      have e2 := hend (Equiv.swap a b q)
      rw [Equiv.swap_apply_self] at e1 e2
      exact ⟨fun hpq => (e1.trans_lt hpq).trans_eq e2.symm,
        fun hpq => (e1.symm.trans_lt hpq).trans_eq e2⟩) rfl
  rcases key with key | key
  · exact ⟨(r₀ ^ 2)⁻¹, by
      rw [key, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]⟩
  · exact ⟨r₀ ^ 2, by
      rw [key, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]⟩

/-- **Two families over the same arcs differ by a unit.**  The classes in the stated skein
algebra of two families of vertical arcs of the model triangle with all states `+` over the same
arcs, which leave the boundary transversally, differ by an invertible scalar: the orders of the
end heights on the sides are changed by exchanges of consecutive ends. -/
theorem exists_unit_mk_eq (R : Type*) [CommRing R] (r₀ : Rˣ) (hT : IsPlusArcFamily T α η r)
    (hT' : IsPlusArcFamily T' α η' r')
    (htr : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), IsTransverseEnd (α j) t) :
    ∃ c : Rˣ, StatedSkein.mk ModelTriangle.orientation.{u} R r₀ T' =
      (c : R) • StatedSkein.mk ModelTriangle.orientation.{u} R r₀ T := by
  classical
  exact forall_of_exchange_consecutive (P := Fin m × Bool)
    (H := {x : (Fin m → ℝ → ℝ) × ℝ × StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u} //
      IsPlusArcFamily x.2.2 α x.1 x.2.1})
    (fun p => connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α p.1 (endParam p.2)))
    (fun ζ p => arcEndHeight ζ.1.1 p) (fun ζ p q hpq hne => ζ.2.arcEndHeight_ne hne hpq)
    (fun ζ => ∃ c : Rˣ, StatedSkein.mk ModelTriangle.orientation.{u} R r₀ ζ.1.2.2 =
      (c : R) • StatedSkein.mk ModelTriangle.orientation.{u} R r₀ T)
    (fun ζ ζ' hord ⟨c, hc⟩ => ⟨c, by
      rw [← hc]
      exact (StatedSkein.mk_eq_of_isotopic (ζ.2.isotopicB ζ'.2 hord)).symm⟩)
    (fun ζ a b hab hlt hcons ⟨c, hc⟩ => by
      obtain ⟨T'', η'', r'', hT'', hht, c', hc'⟩ :=
        ζ.2.exists_unit_mk_eq_of_swap R r₀ htr hab hlt hcons
      exact ⟨⟨(η'', r'', T''), hT''⟩, ⟨c' * c, by rw [hc', hc, smul_smul, Units.val_mul]⟩, hht⟩)
    ⟨(η, r, T), hT⟩ ⟨(η', r', T'), hT'⟩ ⟨1, by rw [Units.val_one, one_smul]⟩

/-- **A family in disjoint slabs is a word in the corner generators.**  Let the bands of a
family of vertical arcs of the model triangle with all states `+`, each arc joining two
different sides, lie one above the other in the order of their indices.  Then the class of the
family in the stated skein algebra is the image, under the presentation by the corner arcs, of a
word in the generators none of which has the states `(-, +)`. -/
theorem exists_wordProd_eq_mk (R : Type*) [CommRing R] (r₀ : Rˣ)
    {ψ : TriangleAlgebra R r₀ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R r₀}
    (hψ : IsCornerArcPresentation r₀ ψ) (hT : IsPlusArcFamily T α η r)
    (hsides : ∀ j, ∃ a b : Fin 3, a ≠ b ∧ α j 0 ∈ ModelTriangle.triangulation.{u}.edgeSet a ∧
      α j 1 ∈ ModelTriangle.triangulation.{u}.edgeSet b)
    (hslab : ∀ j j' : Fin m, j < j' → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j τ + r < η j' τ' - r) :
    ∃ u : List TriangleGen, (∀ g ∈ u, ¬(g.2.1 = -1 ∧ g.2.2 = 1)) ∧
      StatedSkein.mk ModelTriangle.orientation.{u} R r₀ T =
        ψ (TriangleAlgebra.wordProd R r₀ u) := by
  induction m generalizing T with
  | zero =>
    obtain ⟨-, -, -, -, -, h, rfl⟩ := hT
    refine ⟨[], fun g hg => absurd hg List.not_mem_nil, ?_⟩
    rw [TriangleAlgebra.wordProd_nil, map_one, StatedSkein.one_def]
    congr 1
    refine StatedTangle.eq_empty_of_fst_eq_empty ?_
    change bandSystemSet _ _ = ∅
    rw [bandSystemSet_elim0]
    exact eq_empty_of_forall_notMem fun p hp => (mem_iUnion.1 hp).elim fun j _ => j.elim0
  | succ m ih =>
    obtain ⟨T₁, T₂, hT₁, hT₂, hmul⟩ := hT.mk_eq_mul ModelTriangle.orientation.{u} R r₀
      fun j τ hτ τ' hτ' => hslab j.castSucc (Fin.last m) (Fin.castSucc_lt_last j) τ hτ τ' hτ'
    obtain ⟨a, b, hab, h0, h1⟩ := hsides (Fin.last m)
    obtain ⟨k, hk⟩ := hT₁.mk_eq_gen R r₀ hψ hab h0 h1
    obtain ⟨u', hu', hu'mk⟩ := ih hT₂ (fun j => hsides j.castSucc)
      fun j j' hjj' => hslab j.castSucc j'.castSucc (Fin.castSucc_lt_castSucc_iff.2 hjj')
    refine ⟨(k, 1, 1) :: u', ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact fun e => absurd e.1 (show ¬((1 : ℤˣ) = -1) by decide)
      · exact hu' g hg
    · rw [TriangleAlgebra.wordProd_cons, map_mul, ← hk, ← hu'mk, hmul]

/-- **The triangle trace of a family of corner arcs with all states `+`** (Bonahon–Wong,
Lemma 25 and its proof).  The triangle trace of a family of vertical arcs of the model triangle
with all states `+`, each of which joins two different sides and leaves the boundary
transversally, is an invertible multiple of the Weyl ordered monomial whose exponent on every
side is the state sum of the family on that side. -/
theorem exists_unit_smul_monomial {R : Type*} [CommRing R] (w : Rˣ)
    {ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hψ : IsCornerArcPresentation w⁻¹ ψ) (hT : IsPlusArcFamily T α η r)
    (hsides : ∀ j, ∃ a b : Fin 3, a ≠ b ∧ α j 0 ∈ ModelTriangle.triangulation.{u}.edgeSet a ∧
      α j 1 ∈ ModelTriangle.triangulation.{u}.edgeSet b)
    (htr : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), IsTransverseEnd (α j) t) :
    ∃ c : Rˣ, triangleTrace w ψ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T) =
      (c : R) • ChekhovFock.monomial w ModelTriangle.triangulation.{u}.side fun e =>
        T.stateSum (ModelTriangle.triangulation.{u}.edgeSet e) := by
  classical
  have := ModelTriangle.triangulation.{u}.t2Space
  set τ := ModelTriangle.triangulation.{u} with hτdef
  have hs : Function.Injective (τ.side ()) := IdealTriangulation.side_unit_injective τ
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (ChekhovFock R w τ.side) := Module.subsingleton R _
    exact ⟨1, Subsingleton.elim _ _⟩
  -- the two ends of an arc lie on different sides
  have hcomp : ∀ j, connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α j 0) ≠
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α j 1) := fun j => by
    obtain ⟨a, b, hab, h0, h1⟩ := hsides j
    exact τ.connectedComponentIn_boundary_ne () hs hab h0 h1
  -- a family over the same arcs in disjoint slabs
  obtain ⟨T₀, r₁, hr₁, hT₀⟩ := hT.exists_affine (fun p => 3 * (p.1 : ℝ)) (by
    rintro ⟨j, e⟩ ⟨j', e'⟩ hpq hc he
    have hjj' : j = j' := by
      have : ((j : ℕ) : ℝ) = ((j' : ℕ) : ℝ) := mul_left_cancel₀ (by norm_num) he
      exact Fin.ext (by exact_mod_cast this)
    subst hjj'
    cases e <;> cases e'
    · exact hpq rfl
    · exact hcomp j (by simpa [endParam] using hc)
    · exact hcomp j (by simpa [endParam] using hc.symm)
    · exact hpq rfl)
  obtain ⟨c₁, hc₁⟩ := hT₀.exists_unit_mk_eq R w⁻¹ hT htr
  obtain ⟨u, hu, hword⟩ := hT₀.exists_wordProd_eq_mk R w⁻¹ hψ hsides (by
    intro j j' hjj' t ht t' ht'
    have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast hjj'
    have h2 : (1 - t) * (3 * ((j : ℕ) : ℝ)) + t * (3 * ((j : ℕ) : ℝ)) = 3 * ((j : ℕ) : ℝ) := by
      ring
    have h3 : (1 - t') * (3 * ((j' : ℕ) : ℝ)) + t' * (3 * ((j' : ℕ) : ℝ)) =
        3 * ((j' : ℕ) : ℝ) := by ring
    change (1 - t) * (3 * ((j : ℕ) : ℝ)) + t * (3 * ((j : ℕ) : ℝ)) + r₁ <
      (1 - t') * (3 * ((j' : ℕ) : ℝ)) + t' * (3 * ((j' : ℕ) : ℝ)) - r₁
    rw [h2, h3]
    linarith)
  obtain ⟨c₂, hc₂⟩ := TriangleAlgebra.exists_unit_cornerHom_op_wordProd (R := R) w τ.side () hs hu
  obtain ⟨c', hc'⟩ := StatedSkein.exists_cornerHom_op_symm_mk_of_isVerticalArc w hs ψ hψ
    (fun k ε ε' => exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation k ε ε') T
  have hval : triangleTrace w ψ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T) =
      ((c₁ * c₂ : Rˣ) : R) • ChekhovFock.monomial w τ.side
        (IsQuantumTrace.faceWeight τ.side () (TriangleAlgebra.wordWeight u)) := by
    have e : triangleTrace w ψ (ψ (TriangleAlgebra.wordProd R w⁻¹ u)) =
        (TriangleAlgebra.cornerHom w τ.side () hs (op (TriangleAlgebra.wordProd R w⁻¹ u)) :
          ChekhovFock R w τ.side) := by
      simp [triangleTrace]
      rfl
    rw [hc₁, map_smul, hword, e, hc₂, smul_smul, Units.val_mul]
  have hval' : triangleTrace w ψ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T) =
      c' • ChekhovFock.monomial w τ.side fun e => T.stateSum (τ.edgeSet e) := hc'
  by_cases hv : IsQuantumTrace.faceWeight τ.side () (TriangleAlgebra.wordWeight u) =
      fun e => T.stateSum (τ.edgeSet e)
  · exact ⟨c₁ * c₂, by rw [hval, hv]⟩
  · exfalso
    have hsum : ∑ i ∈ ({IsQuantumTrace.faceWeight τ.side () (TriangleAlgebra.wordWeight u),
        fun e => T.stateSum (τ.edgeSet e)} : Finset (Fin 3 → ℤ)),
        (if i = IsQuantumTrace.faceWeight τ.side () (TriangleAlgebra.wordWeight u) then
          ((c₁ * c₂ : Rˣ) : R) else -c') • ChekhovFock.monomial (R := R) w τ.side i = 0 := by
      rw [Finset.sum_pair hv, if_pos rfl, if_neg (Ne.symm hv), ← hval, hval', neg_smul,
        add_neg_cancel]
    have h0 := linearIndependent_iff'.1 (ChekhovFock.linearIndependent_monomial (R := R) w τ.side)
      _ _ hsum _ (Finset.mem_insert_self _ _)
    rw [if_pos rfl] at h0
    exact (c₁ * c₂).ne_zero h0

end Skein.IsPlusArcFamily
