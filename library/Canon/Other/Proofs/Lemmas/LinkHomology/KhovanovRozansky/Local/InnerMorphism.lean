import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Linearity
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerExtension
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.Homogeneous
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.InnerDifferential
import Mathlib.Data.Finsupp.Weight

/-!
# Chain maps and null maps through their components on the inside

A map linear over the outside is a chain map of degree `q` exactly when its component at each
monomial in the marks outside, of degree `d`, is one of degree `q - 2 d` on the inside, and it is
null-homotopic exactly when these are. Every such family of chain maps of the inside occurs: as
degrees are bounded below it is finite at each chain.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {D D' : LinkDiagram} {b : ℕ} {T T' : VirtualTangleDiagram b}

namespace Marking

variable {ν : Marking T} {ν' : Marking T'} {n : ℕ} {p : ZMod 2} {k q : ℤ}

/-- The quantum degrees of the monomials on the chains are bounded below. -/
lemma exists_le_stateDegree (ν : Marking T) (n : ℕ) :
    ∃ M : ℤ, ∀ s S a, M ≤ ν.stateDegree n s S a := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun x : Finset (Fin T.numCrossings) × Finset
      (Fin ν.numRows) =>
    ν.stateDegree n x.1 x.2 0).bddBelow
  refine ⟨M, fun s S a => (hM ⟨(s, S), rfl⟩).trans ?_⟩
  simp only [stateDegree, map_zero, Nat.cast_zero, mul_zero, zero_add]
  linarith [show (0 : ℤ) ≤ (a.degree : ℤ) from Nat.cast_nonneg _]

/-- Maps of degrees `q - 2 d` indexed by monomials of degree `d` are finite at each chain. -/
lemma finite_support_of_isStateMap {σ : Type} [Finite σ]
    {g : (σ →₀ ℕ) → ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain}
    (hg : ∀ a, ν.IsStateMap ν' n p k (q - 2 * (a.degree : ℤ)) (g a)) (w : ν.StateChain) :
    (Function.support fun a => g a w).Finite := by
  classical
  obtain ⟨M, hM⟩ := exists_le_stateDegree ν' n
  have hb : ∀ x, (Function.support fun a => g a (ν.stateBasis x)).Finite := by
    rintro ⟨s, S, c⟩
    refine (Finsupp.finite_of_degree_le
      (ν.stateDegree n s S c + q - M).toNat).subset fun a ha => ?_
    obtain ⟨t, U, d, e, hne⟩ : ∃ t U d e,
        ((g a (ν.stateBasis ⟨s, S, c⟩) t U).coeff d).coeff e ≠ 0 := by
      by_contra! hz
      exact ha (funext fun t => funext fun U => MvPolynomial.ext _ _ fun d =>
        MvPolynomial.ext _ _ fun e => by simpa using hz t U d e)
    have hdeg := (hg a _ _ _ _ (ν.isStateHomogeneous_stateBasis n s S c) t U d e hne).2.2
    have := hM t U d
    show a.degree ≤ _
    omega
  refine ((ν.stateBasis.repr w).support.finite_toSet.biUnion fun x _ => hb x).subset fun a ha => ?_
  simp only [Set.mem_iUnion]
  by_contra! hz
  refine ha ?_
  show g a w = 0
  rw [← ν.stateBasis.linearCombination_repr w, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun x hx => by
    rw [map_smul, show g a (ν.stateBasis x) = 0 from Function.notMem_support.1 (hz x hx),
      smul_zero]

end Marking

namespace InnerTangle

variable {L : DiagramMatching D D'} {ν : Marking T} {ν' : Marking T'} (I : InnerTangle L ν ν')
  {n : ℕ} {p h : ZMod 2} {k q : ℤ} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- A map linear over the outside whose components are homogeneous is homogeneous. -/
theorem isHomogeneous_of_component (hf : L.IsOutsideLinear p h f)
    (hc : ∀ a, ν.IsStateMap ν' n p k (q - 2 * (a.degree : ℤ)) (I.component hf a)) :
    L.IsHomogeneous n p k q f := by
  refine hf.isHomogeneous_of_outerFree fun p₀ i j v hv hv₀ => ?_
  refine I.source.induction_part n (P := fun v => f v ∈ L.marking'.part n (p₀ + p) (i + k) (j + q))
    (by rw [map_zero]; exact L.marking'.zero_mem_part n)
    (fun u u' hu hu' => by rw [map_add]; exact L.marking'.add_mem_part n hu hu')
    (fun c w hw => ?_) ((I.mem_outerFree_iff_isSupported v).1 hv₀) hv
  have hfin := Marking.finite_support_of_isStateMap hc w
  rw [I.apply_outerMonomial_smul hf,
    show f (I.source.extend w) =
        ∑ᶠ a, I.target.outerMonomial a • I.target.extend (I.component hf a w) from
      I.target.eq_of_coefficient (I.isSupported_apply hf (I.source.isSupported_extend w))
        (I.target.isSupported_finsum _) fun a =>
          ((I.component_apply hf a w).symm.trans (I.target.coefficient_finsum hfin a).symm),
    smul_finsum' _ (I.target.finite_support_term hfin)]
  refine finsum_induction _ (L.marking'.zero_mem_part n)
    (fun _ _ => L.marking'.add_mem_part n) fun a => ?_
  rw [← mul_smul, ← I.target.outerMonomial_add]
  have hm := I.target.outerMonomial_smul_extend_mem_part n (c.mapDomain I.markImage + a)
    (hc a _ _ _ _ hw)
  rw [map_add, Finsupp.degree_mapDomain, I.outerShift_eq, Nat.cast_add] at hm
  rwa [show j - 2 * (c.degree : ℤ) - I.source.outerShift n + (q - 2 * (a.degree : ℤ)) +
    2 * ((c.degree : ℤ) + a.degree) + I.source.outerShift n = j + q by ring] at hm

/-- A map linear over the outside commutes up to sign with the factorizations if its components
do. -/
lemma totalDifferential_comp_of_component (hf : L.IsOutsideLinear p h f)
    (hd : ∀ a, ν'.stateTotal n ∘ₗ I.component hf a =
      (-1 : ℤ) ^ p.val • I.component hf a ∘ₗ ν.stateTotal n) :
    L.marking'.totalDifferential n ∘ₗ f =
      (-1 : ℚ) ^ p.val • f ∘ₗ L.marking.totalDifferential n := by
  have hl := (hf.inner_comm n).1
  rw [← hf.totalDifferential_comm] at hl
  refine sub_eq_zero.1 (I.eq_of_component hl (DiagramMatching.isOutsideLinear_zero _ _ _)
    fun a => LinearMap.ext fun w => ?_)
  have e := LinearMap.congr_fun (hd a) w
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e
  simp only [component_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, map_zero, map_sub, coefficient_sign_smul,
    I.totalDifferential_component n hf a w, I.component_stateTotal n hf a w]
  exact sub_eq_zero.2 e

/-- The equation of a chain map with its homotopy holds if it holds between the components. -/
lemma edgeDifferential_comp_of_component {K : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsOutsideLinear p 0 f) (hK : L.IsOutsideLinear (p + 1) 1 K)
    (he : ∀ a, ν'.stateEdgeSum n ∘ₗ I.component hf a - I.component hf a ∘ₗ ν.stateEdgeSum n =
      ν'.stateTotal n ∘ₗ I.component hK a +
        (-1 : ℤ) ^ p.val • I.component hK a ∘ₗ ν.stateTotal n) :
    L.marking'.edgeDifferential n ∘ₗ f - f ∘ₗ L.marking.edgeDifferential n =
      L.marking'.totalDifferential n ∘ₗ K +
        (-1 : ℚ) ^ p.val • K ∘ₗ L.marking.totalDifferential n := by
  have l₁ := (hf.inner_comm n).2
  rw [← hf.edgeDifferential_comm, zero_add] at l₁
  have l₂ := (hK.inner_comm n).1
  rw [← hK.totalDifferential_comm, add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide,
    add_zero] at l₂
  have hl := l₁.add (l₂.smul (-1))
  refine LinearMap.ext fun v => ?_
  have key := LinearMap.congr_fun (I.eq_of_component hl
    (DiagramMatching.isOutsideLinear_zero _ _ _) fun a => LinearMap.ext fun w => ?_) v
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, ZMod.val_zero, pow_zero, one_smul,
      DiagramMatching.neg_one_pow_val_succ, neg_smul, sub_neg_eq_add] at key
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply]
    exact sub_eq_zero.1 ((sub_eq_add_neg _ _).trans key)
  · have e := LinearMap.congr_fun (he a) w
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply] at e
    simp only [component_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, ZMod.val_zero, pow_zero, one_smul,
      DiagramMatching.neg_one_pow_val_succ, neg_smul, sub_neg_eq_add, map_zero, map_add, map_neg,
      map_sub, coefficient_sign_smul, I.edgeDifferential_component n hf a w,
      I.component_stateEdge n hf a w, I.totalDifferential_component n hK a w,
      I.component_stateTotal n hK a w]
    exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.2 e)

/-- Every family of chain maps of the inside of degrees `q - 2 d` is the family of components of a
chain map of degree `q`. -/
theorem exists_isChainMap_component_eq
    (g : (I.target.OuterMark →₀ ℕ) → ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain)
    (hg : ∀ a, ν.IsStateMorphism ν' n p (q - 2 * (a.degree : ℤ)) (g a)) :
    ∃ f, ∃ hf : L.IsChainMap n p q f, ∀ a, I.component hf.1 a = g a := by
  choose h₁ h₂ K hK hKe using hg
  have hK' : ∀ a, ν.IsStateMap ν' n (p + 1) 1 (q - (n + 1) - 2 * (a.degree : ℤ)) (K a) :=
    fun a => by rw [sub_right_comm]; exact hK a
  obtain ⟨f, hf, hfc⟩ := I.exists_component_eq p 0 g (Marking.finite_support_of_isStateMap h₁)
  obtain ⟨K₀, hK₀, hKc⟩ :=
    I.exists_component_eq (p + 1) 1 K (Marking.finite_support_of_isStateMap hK')
  exact ⟨f, ⟨hf, I.isHomogeneous_of_component hf fun a => hfc a ▸ h₁ a,
    I.totalDifferential_comp_of_component hf fun a => by rw [hfc]; exact h₂ a,
    K₀, hK₀, I.isHomogeneous_of_component hK₀ fun a => hKc a ▸ hK' a,
    I.edgeDifferential_comp_of_component hf hK₀ fun a => by rw [hfc, hKc]; exact hKe a⟩, hfc⟩

/-- A map linear over the outside with null components is null. -/
theorem isNullHomotopic_of_component (hf : L.IsOutsideLinear p 0 f)
    (hc : ∀ a, ν.IsStateNull ν' n p (q - 2 * (a.degree : ℤ)) (I.component hf a)) :
    L.IsNullHomotopic n p q f := by
  choose H K hH hHd hK hKe using hc
  have hK' : ∀ a, ν.IsStateMap ν' n (p + 1) 0 (q - (n + 1) - 2 * (a.degree : ℤ)) (K a) :=
    fun a => by rw [sub_right_comm]; exact hK a
  obtain ⟨H₀, hH₀, hHc⟩ :=
    I.exists_component_eq p 1 H (Marking.finite_support_of_isStateMap hH)
  obtain ⟨K₀, hK₀, hKc⟩ :=
    I.exists_component_eq (p + 1) 0 K (Marking.finite_support_of_isStateMap hK')
  refine ⟨H₀, K₀, hH₀, I.isHomogeneous_of_component hH₀ fun a => hHc a ▸ hH a,
    I.totalDifferential_comp_of_component hH₀ fun a => by rw [hHc]; exact hHd a,
    hK₀, I.isHomogeneous_of_component hK₀ fun a => hKc a ▸ hK' a, ?_⟩
  have l₁ := (hH₀.inner_comm n).2
  rw [← hH₀.edgeDifferential_comm, show (1 : ZMod 2) + 1 = 0 from by decide] at l₁
  have l₂ := (hK₀.inner_comm n).1
  rw [← hK₀.totalDifferential_comm, add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide,
    add_zero] at l₂
  refine LinearMap.ext fun v => ?_
  have key := LinearMap.congr_fun (I.eq_of_component hf (l₁.add l₂)
    fun a => LinearMap.ext fun w => ?_) v
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, ZMod.val_one, pow_one, neg_smul, one_smul, sub_neg_eq_add,
      DiagramMatching.neg_one_pow_val_succ] at key
    exact key
  · refine (LinearMap.congr_fun (hKe a) w).trans ?_
    rw [← hHc, ← hKc]
    simp only [component_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, ZMod.val_one, pow_one, neg_smul, one_smul,
      DiagramMatching.neg_one_pow_val_succ, sub_neg_eq_add, map_add, coefficient_sign_smul,
      I.edgeDifferential_component n hH₀ a w, I.component_stateEdge n hH₀ a w,
      I.totalDifferential_component n hK₀ a w, I.component_stateTotal n hK₀ a w]

/-- A map linear over the outside is null exactly when its components are. -/
theorem isNullHomotopic_iff (hf : L.IsOutsideLinear p 0 f) :
    L.IsNullHomotopic n p q f ↔
      ∀ a, ν.IsStateNull ν' n p (q - 2 * (a.degree : ℤ)) (I.component hf a) :=
  ⟨fun hn a => I.isStateNull_component hn hf a, I.isNullHomotopic_of_component hf⟩

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
