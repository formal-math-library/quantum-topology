/-
Amplitudes at the fixed points summed over the winding numbers of the curves.
-/
import Canon.Lemmas.SymmetricFunction.SmallDiagrams
import Canon.Lemmas.TopologicalVertex.ConifoldGluing
import Canon.Lemmas.TopologicalVertex.Continuation.Amplitude
import Canon.Lemmas.TopologicalVertex.Gluing.CharacterGluing
import Canon.Lemmas.TopologicalVertex.Gluing.Effective
import Canon.Lemmas.TopologicalVertex.Gluing.Geometry

/-!
# From amplitudes to glued vertices

Put a partition `μ e` of winding numbers on each chosen side and the amplitude of the framed
vertex, with the framings of the weights, at each fixed point.  The sum over the `μ e` in a class
with the weights `(-1) ^ (n e |μ e|) (-1) ^ ℓ(μ e) / z` is the coefficient of the glued vertices
at `q = e ^ x`: by twisted orthogonality the two diagrams of a side are transposed, and there the
two framings leave the power `q ^ (n κ / 2)`.

## Main results

* `GromovWitten.ToricTriangulation.sum_amplitude_eq_couplingExpansion`: the sum over cycle types.
-/

noncomputable section

open Finset SymmetricFunction TopologicalVertex TopologicalVertex.Continuation Homfly.TorusKnot

namespace TopologicalVertex

/-- The parts of a cycle type. -/
def cycleParts (μ : ℕ →₀ ℕ) : Multiset ℕ :=
  (Finsupp.toMultiset μ).map (· + 1)

/-- The product of power sums of a cycle type is a monomial. -/
theorem powerProduct_cycleParts {L : Type*} [CommRing L] (μ : ℕ →₀ ℕ) :
    powerProduct (cycleParts μ) = MvPolynomial.monomial μ (1 : L) := by
  rw [powerProduct, cycleParts, Multiset.map_map, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
      fun _ _ _ => pow_add _ _ _]
  exact Finsupp.prod_congr fun m _ => by simp

/-- The empty diagram has the character `1` at the empty cycle type. -/
theorem symmetricCharacter_bot_zero : symmetricCharacter (⊥ : YoungDiagram) 0 = 1 := by
  rw [symmetricCharacter, powerSumExpansion, SmallDiagrams.schur_bot, map_one]
  simp [cycleTypeCentralizer]

/-- The value of `q ↦ 1 / q` at the variable. -/
theorem invertVariable_X : invertVariable RatFunc.X = RatFunc.X⁻¹ := by
  conv_lhs => rw [← RatFunc.algebraMap_X]
  exact (RatFunc.liftRingHom_algebraMap _ _ _).trans (Polynomial.eval₂_X _ _)

/-- The involution `q ↦ 1 / q`. -/
theorem invertVariable_invertVariable (x : RatFunc ℚ) :
    invertVariable (invertVariable x) = x := by
  have key : (invertVariable.comp invertVariable).comp (algebraMap (Polynomial ℚ) (RatFunc ℚ)) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · exact RingHom.congr_fun (RingHom.ext_rat
        (((invertVariable.comp invertVariable).comp (algebraMap _ _)).comp Polynomial.C)
        ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp Polynomial.C)) c
    · simp [RatFunc.algebraMap_X, invertVariable_X]
  rw [← RatFunc.num_div_denom x, map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (RingHom.congr_fun key _) (RingHom.congr_fun key _)

end TopologicalVertex

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} (S : X.SourceChoice)

/-- A value on each end of the chosen sides, a default on the other sides of triangles. -/
def flagValue {α : Type*} (u : S.sides × Bool → α) (z : α) :
    Fin X.numTriangles × Fin 3 → α :=
  Function.extend (fun x : S.sides × Bool => sideEnd (x.1 : X.InteriorSide) x.2) u fun _ => z

/-- The value at an end of a chosen side. -/
@[simp]
theorem flagValue_sideEnd {α : Type*} (u : S.sides × Bool → α) (z : α) (x : S.sides × Bool) :
    flagValue S u z (sideEnd (x.1 : X.InteriorSide) x.2) = u x :=
  (sideEnd_injective S).extend_apply _ _ _

/-- The value on a side of one triangle only. -/
theorem flagValue_of_forall {α : Type*} (u : S.sides × Bool → α) (z : α)
    {a : Fin X.numTriangles × Fin 3}
    (ha : ∀ x : S.sides × Bool, sideEnd (x.1 : X.InteriorSide) x.2 ≠ a) :
    flagValue S u z a = z :=
  Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => ha x hx

/-- A product over all sides of triangles in which only the chosen sides count. -/
theorem prod_flags {M : Type*} [CommMonoid M] [Fintype S.sides] (v : Fin X.numTriangles × Fin 3 → M)
    (h : ∀ a, (∀ x : S.sides × Bool, sideEnd (x.1 : X.InteriorSide) x.2 ≠ a) → v a = 1) :
    ∏ σ, ∏ i, v (σ, i) =
      ∏ e : S.sides, v (e : X.InteriorSide).source * v (e : X.InteriorSide).target := by
  classical
  rw [← Fintype.prod_prod_type v]
  refine ((Finset.prod_of_injOn (fun x : S.sides × Bool => sideEnd (x.1 : X.InteriorSide) x.2)
    (sideEnd_injective S).injOn (fun _ _ => Finset.mem_coe.2 (mem_univ _))
    (fun a _ ha => h a fun x hx => ha ⟨x, mem_univ _, hx⟩) (fun _ _ => rfl)).symm.trans ?_)
  rw [← univ_product_univ, prod_product]
  exact prod_congr rfl fun e _ => by rw [Fintype.prod_bool, mul_comm]; rfl

/-- The diagrams of a given size. -/
def diagramsOfCard (n : ℕ) : Finset YoungDiagram :=
  (YoungDiagram.finite_setOf_card n).toFinset

/-- Membership. -/
@[simp]
theorem mem_diagramsOfCard {n : ℕ} {V : YoungDiagram} : V ∈ diagramsOfCard n ↔ V.card = n := by
  simp [diagramsOfCard]

/-- The framed vertex of three diagrams at a fixed point. -/
def framedTerm (σ : Fin X.numTriangles) (lam : Fin 3 → YoungDiagram) :
    LaurentSeries EquivariantField :=
  halfPow (∑ i, ((lam i).kappa : EquivariantField) * X.legFraming σ i) *
    couplingExpansion (TopologicalVertex.vertex (lam 0) (lam 1) (lam 2))

/-- **An amplitude as a sum over diagrams**, with characters as coefficients. -/
theorem amplitude_eq_sum_framedTerm (σ : Fin X.numTriangles) (μ : Fin 3 → ℕ →₀ ℕ) :
    amplitude (X.legFraming σ) (cycleParts (μ 0)) (cycleParts (μ 1)) (cycleParts (μ 2)) =
      ∑ lam ∈ Fintype.piFinset fun i => diagramsOfCard (Finsupp.weight partWeight (μ i)),
        algebraMap ℚ _ (∏ i, symmetricCharacter (lam i) (μ i)) * framedTerm σ lam := by
  classical
  have hsub : ∀ (ν : ℕ →₀ ℕ),
      (schurPowerBasis.repr (MvPolynomial.monomial ν (1 : LaurentSeries EquivariantField))).support ⊆
        diagramsOfCard (Finsupp.weight partWeight ν) := fun ν V hV => by
    rw [mem_diagramsOfCard]
    refine (weight_eq_card_of_coeff_ne_zero (A := V) (μ := ν) fun h0 => ?_).symm
    rw [Finsupp.mem_support_iff, repr_monomial_one, symmetricCharacter, h0, mul_zero, map_zero] at hV
    exact hV rfl
  simp only [amplitude_eq_sum, powerProduct_cycleParts]
  rw [Finsupp.sum_of_support_subset _ (hsub _) _ fun V _ => by simp,
    Finset.sum_congr rfl fun V _ => by
      rw [Finsupp.sum_of_support_subset _ (hsub _) _ fun W _ => by simp,
        Finset.sum_congr rfl fun W _ => by
          rw [Finsupp.sum_of_support_subset _ (hsub _) _ fun U _ => by simp]]]
  rw [← sum_product', ← sum_product']
  refine sum_nbij' (fun p => ![p.1.1, p.1.2, p.2]) (fun lam => ((lam 0, lam 1), lam 2))
    (fun p hp => ?_) (fun lam hlam => ?_) (fun p _ => rfl) (fun lam _ => ?_) fun p _ => ?_
  · simp only [mem_product] at hp
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
    fin_cases i <;> simp [hp.1.1, hp.1.2, hp.2]
  · have h := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hlam)
    exact Finset.mem_coe.2 (mem_product.2 ⟨mem_product.2 ⟨h 0, h 1⟩, h 2⟩)
  · funext i; fin_cases i <;> rfl
  · simp only [repr_monomial_one, framedTerm, Fin.sum_univ_three, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, halfPow_add, map_mul]

/-- The weight `(-1) ^ (n |μ|) (-1) ^ ℓ(μ) / z_μ` of the winding numbers of a side. -/
def sideWeight (e : X.InteriorSide) (μ : ℕ →₀ ℕ) : ℚ :=
  (-1) ^ (e.framing * Finsupp.weight partWeight μ) *
    ((-1) ^ partCount μ / cycleTypeCentralizer μ)

/-- The class of winding numbers on the chosen sides. -/
def classSum [Fintype S.sides] (n : S.sides → ℕ) : ℤ × ℤ →₀ ℤ :=
  ∑ e : S.sides, n e • curveClass (e : X.InteriorSide)

/-- The numbers on the chosen sides with a given class. -/
def classTypes [Fintype S.sides] (β : ℤ × ℤ →₀ ℤ) : Finset (S.sides → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ => range ((X.curveDegree β).toNat + 1)).filter
    fun n => classSum S n = β

/-- Membership. -/
@[simp]
theorem mem_classTypes [Fintype S.sides] {β : ℤ × ℤ →₀ ℤ} {n : S.sides → ℕ} :
    n ∈ classTypes S β ↔ classSum S n = β := by
  classical
  rw [classTypes, mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset]
  rintro rfl e
  have h : (n e : ℤ) ≤ X.curveDegree (classSum S n) := by
    rw [classSum, map_sum]
    refine le_trans ?_ (single_le_sum (fun f _ => ?_) (mem_univ e))
    · rw [map_nsmul, nsmul_eq_mul]
      exact le_mul_of_one_le_right (by positivity) (X.curveDegree_pos _)
    · rw [map_nsmul]
      exact nsmul_nonneg (X.curveDegree_pos _).le _
  rw [mem_range]
  omega

/-- The framed vertices of a labelling of the ends of the chosen sides. -/
def gluedTerm (a b : S.sides → YoungDiagram) : LaurentSeries EquivariantField :=
  ∏ σ, framedTerm σ fun i => flagValue S (fun x => cond x.2 (b x.1) (a x.1)) ⊥ (σ, i)

/-- **The amplitudes of given winding numbers as a sum over the diagrams at both ends.** -/
theorem prod_amplitude_eq_sum [Fintype S.sides] [DecidableEq S.sides] (n : S.sides → ℕ)
    (μ : S.sides → ℕ →₀ ℕ) (hμ : ∀ e, μ e ∈ cycleTypes (n e)) :
    ∏ σ, amplitude (X.legFraming σ)
        (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 0)))
        (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 1)))
        (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 2))) =
      ∑ a ∈ Fintype.piFinset fun e => (YoungDiagram.finite_setOf_card (n e)).toFinset,
        ∑ b ∈ Fintype.piFinset fun e => (YoungDiagram.finite_setOf_card (n e)).toFinset,
          algebraMap ℚ _ (∏ e, symmetricCharacter (a e) (μ e) * symmetricCharacter (b e) (μ e)) *
            gluedTerm S a b := by
  classical
  set M := flagValue S (fun x => μ x.1) 0 with hM
  refine Eq.trans (prod_congr rfl fun σ _ => amplitude_eq_sum_framedTerm σ fun i => M (σ, i)) ?_
  rw [prod_univ_sum, ← sum_product']
  set val : (S.sides → YoungDiagram) × (S.sides → YoungDiagram) →
      Fin X.numTriangles → Fin 3 → YoungDiagram :=
    fun p σ i => flagValue S (fun x => cond x.2 (p.2 x.1) (p.1 x.1)) ⊥ (σ, i) with hval
  have hw : ∀ x : S.sides × Bool,
      Finsupp.weight partWeight (M (sideEnd (x.1 : X.InteriorSide) x.2)) = n x.1 := fun x => by
    rw [hM, flagValue_sideEnd, mem_cycleTypes.1 (hμ x.1)]
  refine sum_nbij' (fun Λ => (fun e => Λ (e : X.InteriorSide).source.1 (e : X.InteriorSide).source.2,
      fun e => Λ (e : X.InteriorSide).target.1 (e : X.InteriorSide).target.2)) val
    (fun Λ hΛ => ?_) (fun p hp => ?_) (fun Λ hΛ => ?_) (fun p _ => ?_) fun Λ hΛ => ?_
  · have h := fun a : Fin X.numTriangles × Fin 3 =>
      Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (Finset.mem_coe.1 hΛ) a.1) a.2
    refine Finset.mem_coe.2 (mem_product.2 ⟨Fintype.mem_piFinset.2 fun e => ?_,
      Fintype.mem_piFinset.2 fun e => ?_⟩)
    · have := h (sideEnd (e : X.InteriorSide) false)
      rw [mem_diagramsOfCard, hw (e, false)] at this
      exact (Set.Finite.mem_toFinset _).2 this
    · have := h (sideEnd (e : X.InteriorSide) true)
      rw [mem_diagramsOfCard, hw (e, true)] at this
      exact (Set.Finite.mem_toFinset _).2 this
  · obtain ⟨ha, hb⟩ := mem_product.1 (Finset.mem_coe.1 hp)
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun σ => Fintype.mem_piFinset.2 fun i => ?_)
    rw [mem_diagramsOfCard, hval]
    dsimp only
    by_cases hx : ∃ x : S.sides × Bool, sideEnd (x.1 : X.InteriorSide) x.2 = (σ, i)
    · obtain ⟨⟨e, t⟩, hx⟩ := hx
      rw [← hx, flagValue_sideEnd, hw]
      cases t
      · have := Fintype.mem_piFinset.1 ha e
        simpa using this
      · have := Fintype.mem_piFinset.1 hb e
        simpa using this
    · push Not at hx
      rw [flagValue_of_forall S _ _ hx, hM, flagValue_of_forall S _ _ hx, map_zero]
      rfl
  · funext σ i
    have h := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (Finset.mem_coe.1 hΛ) σ) i
    rw [hval]
    dsimp only
    by_cases hx : ∃ x : S.sides × Bool, sideEnd (x.1 : X.InteriorSide) x.2 = (σ, i)
    · obtain ⟨⟨e, t⟩, hx⟩ := hx
      rw [← hx, flagValue_sideEnd]
      cases t <;> simp [sideEnd] at hx ⊢ <;> rw [hx]
    · push Not at hx
      rw [mem_diagramsOfCard, hM, flagValue_of_forall S _ _ hx, map_zero] at h
      rw [flagValue_of_forall S _ _ hx]
      exact (YoungDiagram.ext (Finset.card_eq_zero.1 h)).symm
  · refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
    · exact flagValue_sideEnd S (fun x => cond x.2 (p.2 x.1) (p.1 x.1)) ⊥ (e, false)
    · exact flagValue_sideEnd S (fun x => cond x.2 (p.2 x.1) (p.1 x.1)) ⊥ (e, true)
  · rw [prod_mul_distrib, ← map_prod, gluedTerm]
    congr 1
    · refine congrArg _ ?_
      rw [prod_flags S (fun a => symmetricCharacter (Λ a.1 a.2) (M a)) fun a ha => ?_]
      · refine prod_congr rfl fun e _ => ?_
        rw [hM, show flagValue S (fun x => μ x.1) 0 (e : X.InteriorSide).source = μ e from
            flagValue_sideEnd S _ 0 (e, false),
          show flagValue S (fun x => μ x.1) 0 (e : X.InteriorSide).target = μ e from
            flagValue_sideEnd S _ 0 (e, true)]
      · have h := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hΛ a.1) a.2
        rw [mem_diagramsOfCard, hM, flagValue_of_forall S _ _ ha, map_zero] at h
        rw [hM, flagValue_of_forall S _ _ ha,
          show Λ a.1 a.2 = ⊥ from YoungDiagram.ext (Finset.card_eq_zero.1 h),
          symmetricCharacter_bot_zero]
    · refine prod_congr rfl fun σ _ => congrArg (framedTerm σ) (funext fun i => ?_)
      have h := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hΛ σ) i
      by_cases hx : ∃ x : S.sides × Bool, sideEnd (x.1 : X.InteriorSide) x.2 = (σ, i)
      · obtain ⟨⟨e, t⟩, hx⟩ := hx
        rw [← hx, flagValue_sideEnd]
        cases t <;> simp [sideEnd] at hx ⊢ <;> rw [hx]
      · push Not at hx
        rw [mem_diagramsOfCard, hM, flagValue_of_forall S _ _ hx, map_zero] at h
        rw [flagValue_of_forall S _ _ hx]
        exact YoungDiagram.ext (Finset.card_eq_zero.1 h)

/-- A side labelling and its transpose give a glued term of the vertices with the powers of `q`. -/
theorem gluedTerm_transpose [Fintype S.sides] (a : S.sides → YoungDiagram) :
    gluedTerm S a (fun e => (a e).transpose) = couplingExpansion
      ((∏ e : S.sides, RatFunc.X ^ ((e : X.InteriorSide).framing * (a e).kappa)) *
        ∏ σ, TopologicalVertex.vertex (flagValue S (fun x => cond x.2 (a x.1).transpose (a x.1)) ⊥ (σ, 0))
          (flagValue S (fun x => cond x.2 (a x.1).transpose (a x.1)) ⊥ (σ, 1))
          (flagValue S (fun x => cond x.2 (a x.1).transpose (a x.1)) ⊥ (σ, 2))) := by
  classical
  set v := flagValue S (fun x => cond x.2 (a x.1).transpose (a x.1)) ⊥ with hv
  have hprod : ∀ {ι : Type} (s : Finset ι) (g : ι → EquivariantField),
      ∏ i ∈ s, halfPow (g i) = halfPow (∑ i ∈ s, g i) := fun s g => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, halfPow_add, ih]
  simp only [gluedTerm, framedTerm, prod_mul_distrib, map_mul, map_prod]
  congr 1
  simp only [← hprod]
  refine (prod_flags S (fun c => halfPow (((v c).kappa : EquivariantField) *
    X.legFraming c.1 c.2)) fun c hc => ?_).trans (prod_congr rfl fun e _ => ?_)
  · rw [hv, flagValue_of_forall S _ _ hc, show (⊥ : YoungDiagram).kappa = 0 from kappa_empty]
    simp
  · rw [← halfPow_add, hv,
      show flagValue S (fun x => cond x.2 (a x.1).transpose (a x.1)) ⊥ (e : X.InteriorSide).source =
        a e from flagValue_sideEnd S _ ⊥ (e, false),
      show flagValue S (fun x => cond x.2 (a x.1).transpose (a x.1)) ⊥ (e : X.InteriorSide).target =
        (a e).transpose from flagValue_sideEnd S _ ⊥ (e, true),
      couplingExpansion_X_zpow, kappa_transpose]
    congr 1
    push_cast
    linear_combination ((a e).kappa : EquivariantField) * legFraming_sub_legFraming (e : X.InteriorSide)

/-- The labelling given by diagrams at the sources. -/
theorem isGluingLabelling_flagValue (a : S.sides → YoungDiagram) :
    X.IsGluingLabelling (flagValue S (fun x => cond x.2 (a x.1).transpose (a x.1)) ⊥) := by
  refine ⟨fun c hc => flagValue_of_forall S _ _ fun ⟨e, t⟩ hx => ?_, fun c d hcd => ?_⟩
  · subst hx
    cases t
    · exact hc _ (e : X.InteriorSide).2
    · exact hc _ (e : X.InteriorSide).swap.2
  · obtain ⟨⟨e, t⟩, rfl⟩ := exists_sideEnd S hcd
    have hd : d = sideEnd (e : X.InteriorSide) (!t) := X.adjacent_unique hcd (by
      cases t
      · exact (e : X.InteriorSide).2
      · exact (e : X.InteriorSide).swap.2)
    rw [hd, flagValue_sideEnd S _ ⊥ (e, !t), flagValue_sideEnd S _ ⊥ (e, t)]
    cases t <;> simp

/-- **The amplitudes summed over the cycle types of a class are the glued vertices** at
`q = e ^ x`, the glued vertices being turned back into the variable of the vertex. -/
theorem sum_amplitude_eq_couplingExpansion [Fintype S.sides] [DecidableEq S.sides]
    (β : ℤ × ℤ →₀ ℤ) :
    ∑ n ∈ classTypes S β, ∑ μ ∈ Fintype.piFinset fun e => cycleTypes (n e),
        algebraMap ℚ _ (∏ e : S.sides, sideWeight (e : X.InteriorSide) (μ e)) *
          ∏ σ, amplitude (X.legFraming σ)
            (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 0)))
            (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 1)))
            (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 2))) =
      couplingExpansion (invertVariable (X.gluingCoeff S β)) := by
  classical
  set G : (S.sides → YoungDiagram) → RatFunc ℚ := fun a =>
    (∏ e : S.sides, (-1) ^ (((e : X.InteriorSide).framing + 1) * ((a e).card : ℤ)) *
        RatFunc.X ^ ((e : X.InteriorSide).framing * (a e).kappa)) *
      ∏ σ, TopologicalVertex.vertex (flagValue S (fun x => cond x.2 (a x.1).transpose (a x.1)) ⊥ (σ, 0))
        (flagValue S (fun x => cond x.2 (a x.1).transpose (a x.1)) ⊥ (σ, 1))
        (flagValue S (fun x => cond x.2 (a x.1).transpose (a x.1)) ⊥ (σ, 2)) with hG
  have inner : ∀ n ∈ classTypes S β, ∑ μ ∈ Fintype.piFinset fun e => cycleTypes (n e),
      algebraMap ℚ _ (∏ e : S.sides, sideWeight (e : X.InteriorSide) (μ e)) *
        ∏ σ, amplitude (X.legFraming σ)
          (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 0)))
          (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 1)))
          (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 2))) =
      ∑ a ∈ Fintype.piFinset fun e => (YoungDiagram.finite_setOf_card (n e)).toFinset,
        couplingExpansion (G a) := fun n _ => by
    let : Module ℚ (LaurentSeries EquivariantField) := Algebra.toModule
    have hF := sum_edges_eq_sum_diagrams n (gluedTerm S)
    simp only [Algebra.smul_def] at hF
    set c : ℚ := ∏ e : S.sides, (-1 : ℚ) ^ ((e : X.InteriorSide).framing * (n e : ℤ)) with hc
    refine (sum_congr rfl fun μ hμ => ?_).trans
      ((mul_sum _ _ (algebraMap ℚ _ c)).symm.trans ((congrArg (algebraMap ℚ _ c * ·) hF).trans ?_))
    · have hμ' := Fintype.mem_piFinset.1 hμ
      rw [prod_amplitude_eq_sum S n μ hμ', hc, ← mul_assoc, ← map_mul, ← prod_mul_distrib]
      refine congrArg (algebraMap ℚ _ · * _) (prod_congr rfl fun e _ => ?_)
      rw [sideWeight, mem_cycleTypes.1 (hμ' e)]
    · rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      have hn : ∀ e, (a e).card = n e := fun e => by simpa using Fintype.mem_piFinset.1 ha e
      have e1 : algebraMap ℚ (LaurentSeries EquivariantField)
            (∏ e : S.sides, (-1) ^ ((e : X.InteriorSide).framing * (n e : ℤ)) * (-1) ^ n e) =
          couplingExpansion (∏ e : S.sides,
            (-1) ^ (((e : X.InteriorSide).framing + 1) * ((a e).card : ℤ))) := by
        rw [map_prod, map_prod]
        refine prod_congr rfl fun e _ => ?_
        rw [← zpow_natCast (-1 : ℚ) (n e), ← zpow_add₀ (by norm_num), map_zpow₀, map_zpow₀,
          map_neg, map_neg, map_one, map_one, hn, add_mul, one_mul]
      rw [gluedTerm_transpose, ← mul_assoc, ← map_mul, hc, ← prod_mul_distrib, e1, ← map_mul, hG]
      dsimp only
      rw [← mul_assoc, ← prod_mul_distrib]
  rw [sum_congr rfl inner, sum_sigma', gluingCoeff,
    finsum_mem_eq_finite_toFinset_sum _ (X.finite_setOf_labelling S β), map_sum, map_sum]
  have hclass : ∀ L, labellingClass S L =
      classSum S fun e => (L (e : X.InteriorSide).source).card := fun L => by
    rw [labellingClass, classSum, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
      Finset.sum_subtype _ (fun x => Set.Finite.mem_toFinset _)]
  refine sum_bij' (fun x _ => flagValue S (fun y => cond y.2 (x.2 y.1).transpose (x.2 y.1)) ⊥)
    (fun L _ => ⟨fun e => (L (e : X.InteriorSide).source).card,
      fun e => L (e : X.InteriorSide).source⟩)
    (fun x hx => ?_) (fun L hL => ?_) (fun x hx => ?_) (fun L hL => ?_) fun x hx => ?_
  · obtain ⟨hn, ha⟩ := mem_sigma.1 hx
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hclass]
    refine ⟨isGluingLabelling_flagValue S x.2, Eq.trans ?_ ((mem_classTypes S).1 hn)⟩
    refine congrArg (classSum S) (funext fun e => ?_)
    rw [show flagValue S (fun y => cond y.2 (x.2 y.1).transpose (x.2 y.1)) ⊥
        (e : X.InteriorSide).source = x.2 e from flagValue_sideEnd S _ ⊥ (e, false)]
    simpa using Fintype.mem_piFinset.1 ha e
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hclass] at hL
    exact mem_sigma.2 ⟨(mem_classTypes S).2 hL.2,
      Fintype.mem_piFinset.2 fun e => (Set.Finite.mem_toFinset _).2 rfl⟩
  · obtain ⟨-, ha⟩ := mem_sigma.1 hx
    obtain ⟨n, a⟩ := x
    have hs : (fun e : S.sides => flagValue S (fun y => cond y.2 (a y.1).transpose (a y.1)) ⊥
        (e : X.InteriorSide).source) = a :=
      funext fun e => flagValue_sideEnd S _ ⊥ (e, false)
    have hn : (fun e : S.sides => (a e).card) = n :=
      funext fun e => by simpa using Fintype.mem_piFinset.1 ha e
    refine Sigma.ext ?_ (heq_of_eq hs)
    change (fun e : S.sides => (flagValue S (fun y => cond y.2 (a y.1).transpose (a y.1)) ⊥
        (e : X.InteriorSide).source).card) = n
    rw [← hn]
    exact funext fun e => congrArg YoungDiagram.card (congrFun hs e)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
    funext c
    by_cases hx : ∃ x : S.sides × Bool, sideEnd (x.1 : X.InteriorSide) x.2 = c
    · obtain ⟨⟨e, t⟩, rfl⟩ := hx
      rw [flagValue_sideEnd]
      cases t
      · rfl
      · exact (hL.1.2 _ _ (e : X.InteriorSide).2).symm
    · push Not at hx
      rw [flagValue_of_forall S _ _ hx, hL.1.1 c fun d hd =>
        (exists_sideEnd S hd).elim fun x h => hx x h]
  · rw [hG, map_mul invertVariable, finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _),
      Finset.prod_subtype _ (fun x => Set.Finite.mem_toFinset _)]
    simp only [map_prod, map_mul]
    congr 1
    · refine prod_congr rfl fun e _ => ?_
      rw [sideFactor, show flagValue S (fun y => cond y.2 (x.2 y.1).transpose (x.2 y.1)) ⊥
          (e : X.InteriorSide).source = x.2 e from flagValue_sideEnd S _ ⊥ (e, false),
        map_mul, map_mul, map_zpow₀ invertVariable, map_zpow₀ invertVariable, map_neg invertVariable,
        map_one invertVariable, invertVariable_X, inv_zpow', neg_mul, neg_neg]
    · exact prod_congr rfl fun σ _ => by
        rw [triangleFactor, crystalVertex, invertVariable_invertVariable]

end GromovWitten.ToricTriangulation
