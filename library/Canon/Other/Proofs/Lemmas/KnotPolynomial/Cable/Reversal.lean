import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.UnorientedRepresents
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Invariance

/-!
# The coloured brackets of unoriented framed links

Reversing components of a framed link reverses some of its parallels. The bracket of a cable is
that of the code alone, and its writhe less twice its linking number, a weighted sum of the
self-writhes, is unchanged. So diagrams of framed links that differ by isotopy and reversals have
the same coloured brackets.
-/

noncomputable section

open Set Filter LaurentPolynomial
open scoped Topology

namespace Canon

/-- Parallels of a framed link with some components reversed are its parallels, some reversed. -/
lemma SpatialFramedLink.IsParallelLink.reverseComponents {F : SpatialFramedLink}
    {j : Fin F.numComponents → ℕ} {ε : ℝ} {M : Link} (h : F.IsParallelLink j ε M)
    (r : Fin F.numComponents → Bool) :
    ∃ r', (F.reverseComponents r).IsParallelLink j ε (M.reverseComponents r') := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun a => r (e.symm a).1, e, fun (p : Σ i : Fin F.numComponents, Fin (j i)) =>
    funext fun t => ?_⟩
  show (if r (e.symm (e p)).1 then M.curve (e p) (-t) else M.curve (e p) t) =
    (if r p.1 then F.curve p.1 (-t) else F.curve p.1 t) +
      (-((p.2 : ℕ) : ℝ) * ε) • (if r p.1 then F.framing p.1 (-t) else F.framing p.1 t)
  rw [e.symm_apply_apply, he]
  cases r p.1 <;> rfl

namespace LinkDiagram

variable {D E : LinkDiagram}

/-- Two strands of a cable lie on one component exactly when they are the same parallel of one
component. -/
theorem Drawing.componentSetoid_cable_iff {L : Link} (W : D.Drawing L) (j : D.Component → ℕ)
    (g : D.CableCrossing j) :
    (D.cable j).componentSetoid (D.cableNumbering j g, 0) (D.cableNumbering j g, 1) ↔
      D.componentAt (g.1, false) = D.componentAt (g.1, true) ∧ (g.2.1 : ℕ) = g.2.2 := by
  obtain ⟨ε, ⟨M, eM', hM⟩, hvis⟩ := (((L.blackboard W.generic.immersed
    ).eventually_exists_isParallelLink (j ∘ W.componentEquiv.symm)).and
    (W.eventually_exists_visits j)).exists
  let eM : W.Parallels j ≃ Fin M.numComponents := eM'
  obtain ⟨V, hV⟩ := hvis M eM hM
  refine (IsProjectionOf.componentSetoid_crossing_iff V.injective V.mem_range V.next
    (D.cableNumbering j g)).trans ?_
  rw [hV, hV, eM.apply_eq_iff_eq]
  obtain ⟨c, a, b⟩ := g
  have hpar : ∀ β, W.parallelOf (D.cableVisitAt j (D.cableNumbering j ⟨c, a, b⟩, β)) =
      W.parallelOf (D.cableVisitEquiv j (⟨c, a, b⟩, β)) := fun β => by simp [cableVisitAt]
  rw [hpar, hpar, W.componentAt_eq, W.componentAt_eq, W.componentEquiv.symm.apply_eq_iff_eq]
  refine ⟨fun h => ⟨congrArg Sigma.fst h, congrArg (fun p : W.Parallels j => (p.2 : ℕ)) h⟩,
    fun h => parallels_ext h.1 h.2⟩

/-- The writhe of a cable exceeds the signed count of its mixed crossings by the self-writhes,
each as often as there are copies of the component. -/
theorem Drawing.writhe_cable_sub_sum_mixedSign {L : Link} (W : D.Drawing L)
    (j : D.Component → ℕ) :
    (D.cable j).writhe - ∑ z, (D.cable j).mixedSign z = ∑ x, D.selfWrithe x * j x := by
  classical
  rw [writhe, ← Finset.sum_sub_distrib, D.sum_cable j (g := fun c x =>
    if D.componentAt (c, false) = D.componentAt (c, true) ∧ (x.1 : ℕ) = x.2 then D.sign c else 0)
    fun c x => by
      simp only [mixedSign, W.componentSetoid_cable_iff j ⟨c, x⟩, sign_cable]
      split_ifs <;> simp_all]
  simp only [selfWrithe, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : D.componentAt (c, false) = D.componentAt (c, true)
  · have hrow : ∀ a : Fin (j (D.componentAt (c, false))),
        (∑ b : Fin (j (D.componentAt (c, true))),
          if D.componentAt (c, false) = D.componentAt (c, true) ∧ (a : ℕ) = b then D.sign c
          else 0) = D.sign c := fun a => by
      rw [Finset.sum_eq_single (Fin.cast (congrArg j hc) a) (fun b _ hb => if_neg fun h =>
        hb (Fin.ext h.2.symm)) (by simp)]
      simp [hc]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (D.componentAt (c, true))]
    · rw [Finset.sum_congr rfl fun a _ => hrow a]
      simp [hc, mul_comm]
    · exact fun x _ hx => if_neg fun h => hx (h.2.symm)
    · simp
  · rw [Finset.sum_eq_zero fun x _ => if_neg fun h => hc h.1,
      Finset.sum_eq_zero fun x _ => if_neg fun h => hc (h.1.trans h.2.symm)]

/-- Reversing components keeps the writhe less twice the total linking number. -/
theorem IsProjectionOf.writhe_sub_reverseComponents {M : Link} (hD : D.IsProjectionOf M)
    {r : Fin M.numComponents → Bool} (hE : E.IsProjectionOf (M.reverseComponents r)) :
    E.writhe - 2 * (M.reverseComponents r).totalLinkingNumber =
      D.writhe - 2 * M.totalLinkingNumber := by
  have h₁ : D.RepresentsFramed (M.blackboard hD.1.immersed) :=
    ⟨M, hD, SpatialFramedLink.isIsotopic_refl _⟩
  have h₂ : E.RepresentsFramed ((M.reverseComponents r).blackboard hE.1.immersed) :=
    ⟨_, hE, SpatialFramedLink.isIsotopic_refl _⟩
  obtain ⟨e, he⟩ := (M.blackboard_reverseComponents_isIsotopic r hD.1.immersed
    hE.1.immersed).exists_framingNumber_eq
  have hsum : ∑ i, ((M.reverseComponents r).blackboard hE.1.immersed).framingNumber i =
      ∑ i, (M.blackboard hD.1.immersed).framingNumber i :=
    Fintype.sum_equiv e _ _ fun i =>
      (he i).symm.trans ((M.blackboard hD.1.immersed).framingNumber_reverseComponents r (e i))
  rw [h₁.writhe_eq, h₂.writhe_eq, hsum]
  show _ + 2 * (M.reverseComponents r).totalLinkingNumber -
    2 * (M.reverseComponents r).totalLinkingNumber = _ + 2 * M.totalLinkingNumber -
    2 * M.totalLinkingNumber
  ring

/-- Diagrams of framed links that differ by isotopy and reversals have a matching of components
that carries the self-writhes and the brackets of all cables. -/
theorem RepresentsFramed.exists_kauffmanBracket_cable_eq {A B : SpatialFramedLink}
    (hD : D.RepresentsFramed A) (hE : E.RepresentsFramed B) (h : A.IsIsotopicUnoriented B) :
    ∃ e : D.Component ≃ E.Component, (∀ x, D.selfWrithe x = E.selfWrithe (e x)) ∧
      ∀ j : E.Component → ℕ, (D.cable (j ∘ e)).kauffmanBracket = (E.cable j).kauffmanBracket := by
  classical
  obtain ⟨r, e₀, he⟩ := h
  let e₁ : Fin A.numComponents ≃ Fin B.numComponents := e₀
  obtain ⟨κ, hlk, hκ⟩ := hD.exists_cable_represents
  obtain ⟨κ', hlk', hκ'⟩ := hE.exists_cable_represents
  let e : D.Component ≃ E.Component := (κ.trans e₁).trans κ'.symm
  have hself : ∀ x, D.selfWrithe x = E.selfWrithe (e x) := fun x =>
    mul_left_cancel₀ (two_ne_zero (α := ℤ)) <| by
      rw [← doubledLinkingMatrix_self, ← doubledLinkingMatrix_self, hlk, hlk']
      simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
      have := he.linkingMatrix_eq (κ x) (κ x)
      rw [A.linkingMatrix_reverseComponents, Int.units_mul_self, Units.val_one, one_mul] at this
      exact congrArg (2 * ·) this.symm
  refine ⟨e, hself, fun j => ?_⟩
  obtain ⟨L, hL, -⟩ := hD
  obtain ⟨L', hL', -⟩ := hE
  obtain ⟨W⟩ := hL.nonempty_drawing
  obtain ⟨W'⟩ := hL'.nonempty_drawing
  let J : Fin B.numComponents → ℕ := j ∘ κ'.symm
  obtain ⟨ε, hNA, hNB, hA, hB, hpar⟩ :=
    ((A.eventually_exists_isParallelLink (J ∘ e₁)).and
      ((B.eventually_exists_isParallelLink J).and
        ((hκ (J ∘ e₁)).and ((hκ' J).and (he.eventually_parallel J))))).exists
  obtain ⟨N, hN⟩ := hNA
  obtain ⟨N', hN'⟩ := hNB
  obtain ⟨r', hr'⟩ := hN.reverseComponents r
  have hiso : N.IsIsotopicUnoriented N' := ⟨r', hpar _ _ hr' hN'⟩
  obtain ⟨M, hM, hp⟩ := hA N hN
  have hB' : (E.cable j).Represents N' := by
    have := hB N' hN'
    rwa [show J ∘ κ' = j by funext i; simp [J]] at this
  obtain ⟨s, hs⟩ := hM.symm.isIsotopicUnoriented.trans hiso
  obtain ⟨E₁, hE₁, hp₁⟩ := hp.exists_reverseComponents s
  have hre : E₁.ReidemeisterEquiv (E.cable j) := hp₁.represents.reidemeisterEquiv hB' hs
  have hw : E₁.writhe = (E.cable j).writhe := by
    have h₁ := hp.writhe_sub_reverseComponents hp₁
    have h₂ : (D.cable ((J ∘ e₁) ∘ κ)).writhe - ∑ z, (D.cable ((J ∘ e₁) ∘ κ)).mixedSign z =
        ∑ x, D.selfWrithe x * (j ∘ e) x := W.writhe_cable_sub_sum_mixedSign (j ∘ e)
    have h₃ := W'.writhe_cable_sub_sum_mixedSign j
    have h₄ : ∑ x, D.selfWrithe x * (j ∘ e) x = ∑ x, E.selfWrithe x * j x :=
      Fintype.sum_equiv e _ _ fun x => by simp [hself]
    obtain ⟨M', hM', hp'⟩ := hB'
    have h₅ : (M.reverseComponents s).totalLinkingNumber = M'.totalLinkingNumber :=
      (hs.trans hM').totalLinkingNumber_eq
    have h₆ := hp.two_mul_totalLinkingNumber
    have h₇ := hp'.two_mul_totalLinkingNumber
    linarith
  have := hre.writheFactor_mul_kauffmanBracket_eq
  rw [hw] at this
  exact (UnorientedDiagram.IsIso.kauffmanBracket_eq hE₁).symm.trans
    ((((Units.isUnit _).map C).mul (isUnit_T _)).mul_left_cancel this)

/-- Diagrams of framed links that differ by isotopy and reversals have the same coloured
brackets. -/
theorem RepresentsFramed.exists_coloredBracket_eq {A B : SpatialFramedLink}
    (hD : D.RepresentsFramed A) (hE : E.RepresentsFramed B) (h : A.IsIsotopicUnoriented B) :
    ∃ e : D.Component ≃ E.Component, (∀ x, D.selfWrithe x = E.selfWrithe (e x)) ∧
      ∀ c : E.Component → ℤ, D.coloredBracket (c ∘ e) = E.coloredBracket c := by
  obtain ⟨e, hs, hb⟩ := hD.exists_kauffmanBracket_cable_eq hE h
  exact ⟨e, hs, fun c => decoratedBracket_comp_eq hb fun i => Polynomial.Chebyshev.S ℤ (c i)⟩

end LinkDiagram

end Canon
