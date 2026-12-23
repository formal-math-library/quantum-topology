import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesLink
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Residue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CharacteristicCable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMelvinFour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMelvinThree

/-!
# The value `τ₄` of a framed link as a sum over its characteristic sublinks

At a primitive sixteenth root the cables in the value `τ₄` of Kirby and Melvin vanish but for those
that double exactly the components outside a characteristic sublink, and each leaves a factor that
depends on the sublink alone.

## Main results

* `Canon.SpatialFramedLink.isKirbyMelvinValue_four_iff_sum`
* `Canon.SpatialFramedLink.IsExtension.sublinkValue_map`
-/

noncomputable section

open Finset Matrix Filter
open scoped Topology

namespace Canon

/-- The bracket variable of the value `τ₄` of Kirby and Melvin. -/
def kirbyMelvinFourRoot : ℂˣ :=
  -Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * (4 : ℕ)))) (Complex.exp_ne_zero _)

theorem isPrimitiveRoot_kirbyMelvinFourRoot :
    IsPrimitiveRoot (kirbyMelvinFourRoot : ℂ) 16 := by
  have h := (Complex.isPrimitiveRoot_exp 16 (by norm_num)).pow_of_coprime 9 (by norm_num)
  rw [← Complex.exp_nat_mul, show ((9 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (16 : ℕ)) =
    Real.pi * Complex.I + Real.pi * Complex.I / (2 * (4 : ℕ)) by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul] at h
  exact h

namespace LinkDiagram

variable {D E E' : LinkDiagram} {F : SpatialFramedLink}

/-- Diagrams of a link with the same writhe have the same bracket. -/
theorem kauffmanBracket_eq_of_represents {N : Link} (h : E.Represents N) (h' : E'.Represents N)
    (hw : E.writhe = E'.writhe) : E.kauffmanBracket = E'.kauffmanBracket := by
  have hV := congrArg jonesToBracketVariable (jonesPolynomial_eq_of_represents h h')
  rw [jonesToBracketVariable_jonesPolynomial, jonesToBracketVariable_jonesPolynomial,
    jonesPolynomialA, jonesPolynomialA, hw] at hV
  have hunit : LaurentPolynomial.C (((-3 * E'.writhe).negOnePow : ℤˣ) : ℤ) *
      LaurentPolynomial.T (-3 * E'.writhe) ≠ (0 : LaurentPolynomial ℤ) := by
    refine IsUnit.ne_zero (IsUnit.mul ?_ (LaurentPolynomial.isUnit_T _))
    exact (((-3 * E'.writhe).negOnePow).isUnit).map LaurentPolynomial.C
  have hred := mul_left_cancel₀ hunit hV
  have hn : E.numComponents = E'.numComponents :=
    h.numComponents_eq.trans h'.numComponents_eq.symm
  by_cases hne : E.numCrossings ≠ 0 ∨ E.numFreeCircles ≠ 0
  · have hne' : E'.numCrossings ≠ 0 ∨ E'.numFreeCircles ≠ 0 :=
      E'.toUnorientedDiagram.numComponents_ne_zero_iff.1
        (hn ▸ E.toUnorientedDiagram.numComponents_ne_zero_iff.2 hne)
    rw [← UnorientedDiagram.circleValue_mul_reducedKauffmanBracket hne,
      ← UnorientedDiagram.circleValue_mul_reducedKauffmanBracket hne', hred]
  · have hne' : ¬(E'.numCrossings ≠ 0 ∨ E'.numFreeCircles ≠ 0) := fun h' =>
      hne (E.toUnorientedDiagram.numComponents_ne_zero_iff.1
        (hn ▸ E'.toUnorientedDiagram.numComponents_ne_zero_iff.2 h'))
    rw [not_or, not_not, not_not] at hne hne'
    rw [kauffmanBracket_of_numCrossings_eq_zero E hne.1,
      kauffmanBracket_of_numCrossings_eq_zero E' hne'.1, hne.2, hne'.2]

/-- The components of a diagram are matched with those of a framed link so that the linking numbers
agree and every cable represents the parallels. -/
def IsFramedMatching (D : LinkDiagram) (F : SpatialFramedLink)
    (κ : D.Component ≃ Fin F.numComponents) : Prop :=
  (∀ x y, D.doubledLinkingMatrix x y = 2 * F.linkingMatrix (κ x) (κ y)) ∧
    ∀ j : Fin F.numComponents → ℕ,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ N, F.IsParallelLink j ε N → (D.cable (j ∘ κ)).Represents N

/-- The factor that the sublink `S` leaves in the value `τ₄` of a diagram. -/
def sublinkFactor (D : LinkDiagram) (S : Finset D.Component) : ℂ :=
  (bracketEval kirbyMelvinFourRoot circleValue / 2) ^ S.card *
    bracketEval kirbyMelvinFourRoot (D.cable (sublinkCopies S)).kauffmanBracket

/-- The passages of one component under another count their linking number. -/
theorem IsFramedMatching.underMatrix_eq {κ : D.Component ≃ Fin F.numComponents}
    (hκ : D.IsFramedMatching F κ) (hD : D.IsPlanar) (x y : D.Component) :
    D.underMatrix x y = F.linkingMatrix (κ x) (κ y) := by
  have h := D.underMatrix_add_transpose x y
  rw [(underMatrix_isSymm hD).apply x y, hκ.1] at h
  omega

/-- A characteristic set of the framed link is one of the passages of the diagram. -/
theorem IsFramedMatching.isCharacteristicSet_iff {κ : D.Component ≃ Fin F.numComponents}
    (hκ : D.IsFramedMatching F κ) (hD : D.IsPlanar) (S : Finset D.Component) :
    IsCharacteristicSet F.linkingMatrix (S.map κ.toEmbedding) ↔
      IsCharacteristicSet D.underMatrix S := by
  simp only [IsCharacteristicSet]
  refine κ.surjective.forall.trans (forall_congr' fun x => ?_)
  simp [hκ.underMatrix_eq hD, Finset.sum_map]

/-- The writhe of the sublink of a diagram is the sum of its linking numbers and framings. -/
theorem IsFramedMatching.writhe_sublink {κ : D.Component ≃ Fin F.numComponents}
    (hκ : D.IsFramedMatching F κ) (C : Finset (Fin F.numComponents)) :
    (D.cable (sublinkCopies (C.map κ.symm.toEmbedding))).writhe =
      ∑ i ∈ C, ∑ k ∈ C, F.linkingMatrix i k := by
  classical
  have h := sum_sign_mul_eq_dotProduct hκ.1 fun i => if i ∈ C then 1 else 0
  rw [writhe_cable_eq_sum]
  refine Eq.trans (sum_congr rfl fun c _ => ?_) (h.trans ?_)
  · simp [sublinkCopies]
  · simp [dotProduct, mulVec, Finset.sum_ite_mem]

end LinkDiagram

namespace SpatialFramedLink

open LinkDiagram

variable {F G : SpatialFramedLink}

theorem exists_isFramedMatching (F : SpatialFramedLink) :
    ∃ (D : LinkDiagram) (κ : D.Component ≃ Fin F.numComponents),
      D.RepresentsFramed F ∧ D.IsFramedMatching F κ := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  obtain ⟨κ, hκ⟩ := hD.exists_cable_represents
  exact ⟨D, κ, hD, hκ⟩

/-- The factor of the sublink `C` in the value `τ₄`, from a chosen diagram of the link. -/
def sublinkValue (F : SpatialFramedLink) (C : Finset (Fin F.numComponents)) : ℂ :=
  F.exists_isFramedMatching.choose.sublinkFactor
    (C.map F.exists_isFramedMatching.choose_spec.choose.symm.toEmbedding)

/-- Parallels of components of a sublink are those in any extension. -/
theorem IsExtension.isParallelLink_of_map {e : Fin F.numComponents ↪ Fin G.numComponents}
    (h : F.IsExtension G e) (C : Finset (Fin F.numComponents)) {ε : ℝ} {N : Link}
    (hN : G.IsParallelLink (fun i => if i ∈ C.map e then 1 else 0) ε N) :
    F.IsParallelLink (fun i => if i ∈ C then 1 else 0) ε N := by
  classical
  obtain ⟨r, hr⟩ := hN
  let f : (Σ i, Fin (if i ∈ C then 1 else 0)) → Σ i, Fin (if i ∈ C.map e then 1 else 0) :=
    fun p => ⟨e p.1, Fin.cast (by simp) p.2⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, k⟩ ⟨i', k'⟩ hp
      obtain rfl : i = i' := e.injective (congrArg Sigma.fst hp)
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun q => (q.2 : ℕ)) hp))
    · rintro ⟨i, k⟩
      obtain ⟨i', hi', rfl⟩ : ∃ i', i' ∈ C ∧ e i' = i := by
        by_contra hne
        obtain ⟨n, hk⟩ := k
        rw [if_neg fun hm => hne (Finset.mem_map.1 hm)] at hk
        exact absurd hk n.not_lt_zero
      exact ⟨⟨i', Fin.cast (by simp) k⟩, rfl⟩
  refine ⟨(Equiv.ofBijective f hf).trans r, fun p => ?_⟩
  rw [Equiv.trans_apply, hr]
  funext t
  simp only [parallelCurve, Equiv.ofBijective_apply, f, (h p.1).1, (h p.1).2]
  rfl

/-- The factor of a sublink is the same in every diagram of every extension. -/
theorem IsExtension.sublinkFactor_eq {e : Fin F.numComponents ↪ Fin G.numComponents}
    (h : F.IsExtension G e) {D D' : LinkDiagram} {κ : D.Component ≃ Fin F.numComponents}
    {κ' : D'.Component ≃ Fin G.numComponents} (hκ : D.IsFramedMatching F κ)
    (hκ' : D'.IsFramedMatching G κ') (C : Finset (Fin F.numComponents)) :
    D'.sublinkFactor ((C.map e).map κ'.symm.toEmbedding) =
      D.sublinkFactor (C.map κ.symm.toEmbedding) := by
  classical
  have hcopies : sublinkCopies ((C.map e).map κ'.symm.toEmbedding) =
      (fun i => if i ∈ C.map e then 1 else 0) ∘ κ' := funext fun x => by
    simp only [Function.comp_apply, sublinkCopies, Finset.mem_map_equiv, Equiv.symm_symm]
  have hcopies' : sublinkCopies (C.map κ.symm.toEmbedding) =
      (fun i => if i ∈ C then 1 else 0) ∘ κ := funext fun x => by
    simp only [Function.comp_apply, sublinkCopies, Finset.mem_map_equiv, Equiv.symm_symm]
  obtain ⟨ε, hG, hF, N, hN⟩ := ((hκ'.2 fun i => if i ∈ C.map e then 1 else 0).and
    ((hκ.2 fun i => if i ∈ C then 1 else 0).and
      (G.eventually_exists_isParallelLink _))).exists
  have h1 := hG N hN
  have h2 := hF N (h.isParallelLink_of_map C hN)
  rw [← hcopies] at h1
  rw [← hcopies'] at h2
  rw [sublinkFactor, sublinkFactor, Finset.card_map, Finset.card_map, Finset.card_map,
    kauffmanBracket_eq_of_represents h1 h2 ?_]
  rw [hκ'.writhe_sublink, hκ.writhe_sublink, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ => h.linkingMatrix_eq i k

theorem isExtension_refl (F : SpatialFramedLink) :
    F.IsExtension F (Function.Embedding.refl _) :=
  fun _ => ⟨rfl, rfl⟩

/-- The factor of a sublink may be read in any diagram with matched components. -/
theorem sublinkValue_eq {D : LinkDiagram} {κ : D.Component ≃ Fin F.numComponents}
    (hκ : D.IsFramedMatching F κ) (C : Finset (Fin F.numComponents)) :
    F.sublinkValue C = D.sublinkFactor (C.map κ.symm.toEmbedding) := by
  have h := (isExtension_refl F).sublinkFactor_eq hκ
    F.exists_isFramedMatching.choose_spec.choose_spec.2 C
  rwa [Finset.map_refl] at h

/-- The factor of a sublink does not change in an extension. -/
theorem IsExtension.sublinkValue_map {e : Fin F.numComponents ↪ Fin G.numComponents}
    (h : F.IsExtension G e) (C : Finset (Fin F.numComponents)) :
    G.sublinkValue (C.map e) = F.sublinkValue C :=
  h.sublinkFactor_eq F.exists_isFramedMatching.choose_spec.choose_spec.2
    G.exists_isFramedMatching.choose_spec.choose_spec.2 C

/-- The empty sublink has factor one. -/
theorem sublinkValue_empty (F : SpatialFramedLink) : F.sublinkValue ∅ = 1 := by
  rw [sublinkValue, Finset.map_empty, sublinkFactor, Finset.card_empty, pow_zero, one_mul]
  set D := F.exists_isFramedMatching.choose
  obtain ⟨hn, hc⟩ : (D.cable (sublinkCopies ∅)).numCrossings = 0 ∧
      (D.cable (sublinkCopies ∅)).numFreeCircles = 0 := by
    have h : (D.cable (sublinkCopies ∅)).numComponents = 0 := by
      rw [D.numComponents_cable_of_le_one (sublinkCopies_le_one ∅)]
      simp [sublinkCopies]
    by_contra hne
    exact (D.cable (sublinkCopies ∅)).toUnorientedDiagram.numComponents_ne_zero_iff.2
      (by tauto) h
  rw [LinkDiagram.kauffmanBracket_of_numCrossings_eq_zero _ hn, hc, pow_zero, map_one]

open Classical in
/-- The value `τ₄` is the sum of the factors of the characteristic sublinks, times
`exp (-3πi σ / 8)`. -/
theorem isKirbyMelvinValue_four_iff_sum (F : SpatialFramedLink) (x : ℂ) :
    F.IsKirbyMelvinValue 4 x ↔
      x = Complex.exp (-(3 * Real.pi * Complex.I / 8)) ^ IntegralForm.signature F.linkingMatrix *
        ∑ C ∈ univ.filter (IsCharacteristicSet F.linkingMatrix), F.sublinkValue C := by
  suffices hval : ∀ D : LinkDiagram, D.RepresentsFramed F → D.kirbyMelvinValue 4 =
      Complex.exp (-(3 * Real.pi * Complex.I / 8)) ^ IntegralForm.signature F.linkingMatrix *
        ∑ C ∈ univ.filter (IsCharacteristicSet F.linkingMatrix), F.sublinkValue C by
    constructor
    · rintro ⟨-, D, hD, rfl⟩
      exact hval D hD
    · rintro rfl
      obtain ⟨D, hD⟩ := F.exists_representsFramed
      exact ⟨by norm_num, D, hD, (hval D hD).symm⟩
  intro D hD
  obtain ⟨κ, hκ⟩ := hD.exists_cable_represents
  have hκ' : D.IsFramedMatching F κ := hκ
  have hpl : D.IsPlanar := hD.represents.isPlanar
  have hn : D.numComponents = Fintype.card D.Component := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    rfl
  obtain ⟨hp, hq⟩ := hD.indices_eq_inertia
  obtain ⟨L, hL, -⟩ := hD
  have hb : (Real.sqrt (2 / (4 : ℕ)) * Real.sin (Real.pi / (4 : ℕ)) : ℝ) = 2⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    push_cast
    rw [Real.sin_pi_div_four, show (2 : ℝ) / 4 = 2 / (2 * 2) by norm_num,
      Real.sqrt_div zero_le_two, Real.sqrt_mul_self zero_le_two]
    linear_combination h2 / 4
  rw [kirbyMelvinValue, hL.bracketEval_kirbyJones, hb, IntegralForm.signature, hp, hq,
    show -(3 * (Real.pi : ℂ) * Complex.I * (((4 : ℕ) : ℂ) - 2) / (4 * (4 : ℕ))) =
      -(3 * Real.pi * Complex.I / 8) by push_cast; ring,
    mul_right_comm, mul_comm]
  congr 1
  change _ * bracketEval kirbyMelvinFourRoot (D.kirbyBracket 3) = _
  have ha := isPrimitiveRoot_kirbyMelvinFourRoot
  rw [bracketEval_kirbyBracket_three_eq_sum ha, mul_sum]
  let toSet : (D.Component → Fin 2) ≃ Finset (Fin F.numComponents) :=
    { toFun := fun k => (univ.filter fun i => k i = 0).map κ.toEmbedding
      invFun := fun C i => if κ i ∈ C then 0 else 1
      left_inv := fun k => funext fun i => by
        simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_filter, mem_univ, true_and]
        rcases Fin.exists_fin_two.1 ⟨k i, rfl⟩ with h | h <;> simp [h]
      right_inv := fun C => Finset.ext fun i => by simp [Finset.mem_map_equiv] }
  rw [← Finset.sum_filter_add_sum_filter_not univ fun k => IsCharacteristicSet F.linkingMatrix
    (toSet k)]
  have hterm : ∀ k, (((2 : ℝ)⁻¹ : ℝ) : ℂ) ^ D.numComponents *
      ((∏ i, threeColourCoeff kirbyMelvinFourRoot (k i)) *
        bracketEval kirbyMelvinFourRoot (D.cable fun i => (k i : ℕ) + 1).kauffmanBracket) =
      if IsCharacteristicSet F.linkingMatrix (toSet k) then F.sublinkValue (toSet k) else 0 := by
    intro k
    let S : Finset D.Component := univ.filter fun i => k i = 0
    have hk : (fun i => (k i : ℕ) + 1) = D.mixedCopies S := funext fun i => by
      rcases Fin.exists_fin_two.1 ⟨k i, rfl⟩ with h | h <;> simp [mixedCopies, S, h]
    have hcoeff : ∏ i, threeColourCoeff kirbyMelvinFourRoot (k i) =
        bracketEval kirbyMelvinFourRoot circleValue ^ S.card := by
      rw [← Finset.prod_const, Finset.prod_filter]
      refine prod_congr rfl fun i _ => ?_
      rcases Fin.exists_fin_two.1 ⟨k i, rfl⟩ with h | h <;> simp [threeColourCoeff, h]
    rw [hk, hcoeff]
    split_ifs with hC
    · rw [bracketEval_cable_mixedCopies hpl ((hκ'.isCharacteristicSet_iff hpl S).1 hC) ha,
        sublinkValue_eq hκ', show (toSet k).map κ.symm.toEmbedding = S from Finset.ext fun i => by
          simp [toSet, S, Finset.mem_map_equiv],
        sublinkFactor, hn, ← Finset.card_add_card_compl S, pow_add, div_pow]
      push_cast
      have h1 : (2 : ℂ)⁻¹ ^ Sᶜ.card * 2 ^ Sᶜ.card = 1 := by rw [← mul_pow]; norm_num
      rw [inv_pow (2 : ℂ) S.card]
      linear_combination ((2 : ℂ) ^ S.card)⁻¹ *
        bracketEval kirbyMelvinFourRoot circleValue ^ S.card *
        bracketEval kirbyMelvinFourRoot (D.cable (sublinkCopies S)).kauffmanBracket * h1
    · rw [bracketEval_cable_mixedCopies_eq_zero hpl
        (mt (hκ'.isCharacteristicSet_iff hpl S).2 hC) ha, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun k hk => (hterm k).trans (if_pos (mem_filter.1 hk).2),
    Finset.sum_eq_zero fun k hk => (hterm k).trans (if_neg (mem_filter.1 hk).2), add_zero]
  exact Finset.sum_equiv toSet (by simp) fun _ _ => rfl

end SpatialFramedLink

end Canon

end
