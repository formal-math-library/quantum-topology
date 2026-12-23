/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechAugmentation
import Canon.Lemmas.OblomkovRozansky.CechMap
import Canon.Lemmas.OblomkovRozansky.RelativeAugmentation
import Canon.Lemmas.OblomkovRozansky.SectionRetraction
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# The Čech homology along the quotient of a Koszul complex

Let the space of a factorisation of zero on `S` be split along monomials `θ^A` so that the group
preserves `|A|`, the differential and the corrections lower `|A|` by at most one, and the part
doing so is the contraction with invariant functions presenting a subset.  If the coefficient of
`θ^∅`, restricted to that subset, is a map onto a factorisation there, then it is an augmentation
of the Čech modules of a cover, so their homologies agree, the weights shifted by the character
and the parity of the bottom.  The strongly acting group may act on the representations: a section
moves the cycles to invariant ones.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.IsKoszulQuotient`: the data.
* `MatrixFactorization.BorelSpace.CoverFamily.along`: a cover carried along a map.

## Main results

* `MatrixFactorization.IsKoszulQuotient.nonempty_homology`: the homologies agree.
-/

noncomputable section

open LocalizedCech MvPolynomial
open OblomkovRozansky (componentAt monomialAt degreePart koszulCoeff)

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- A character of the group is trivial on the root subgroups, as the torus dilates them. -/
theorem map_rootSubgroup_eq_one {M : Type*} [CommGroup M] (c : EquivGroup G n ℓ →* M)
    (a : Root n ℓ) (t : ℂ) : c (rootSubgroup a t) = 1 := by
  let x : Fin ℓ → Fin n → ℂˣ := Function.update 1 a.copy
    (Function.update 1 a.row (Units.mk0 2 two_ne_zero))
  have h := congrArg c (strongIncl_mul_rootSubgroup ((1, x, 1) : StrongGroup G n ℓ) a t)
  rw [map_mul, map_mul, mul_comm] at h
  have h2 : (((x a.copy a.row * (x a.copy a.col)⁻¹ : ℂˣ) : ℂ)) = 2 := by
    simp [x, Function.update_of_ne a.row_lt_col.ne']
  have h3 := mul_right_cancel h
  rw [show ((((1, x, 1) : StrongGroup G n ℓ).2.1 a.copy a.row *
    (((1, x, 1) : StrongGroup G n ℓ).2.1 a.copy a.col)⁻¹ : ℂˣ) : ℂ) = 2 from h2, two_mul,
    rootSubgroup_add, map_mul] at h3
  exact left_eq_mul.1 h3

namespace BorelSpace

variable {S S' : BorelSpace G R₀ n ℓ}

/-- A finite set of basis vectors supports all values of a regular map. -/
theorem exists_support_of_mem_regularMaps {Z V κ : Type*} [AddCommGroup V] [Module ℂ V]
    [DecidableEq κ] {R : Subalgebra ℂ (Z → ℂ)} (b : Module.Basis κ ℂ V) {f : Z → V}
    (hf : f ∈ regularMaps R V) : ∃ K : Finset κ, ∀ z, ∀ k ∉ K, b.coord k (f z) = 0 := by
  refine regularMaps_induction (P := fun f => ∃ K : Finset κ, ∀ z, ∀ k ∉ K, b.coord k (f z) = 0)
    hf (fun a _ v => ⟨(b.repr v).support, fun z k hk => ?_⟩) ?_
  · rw [map_smul, Module.Basis.coord_apply, Finsupp.notMem_support_iff.1 hk, smul_zero]
  · rintro f g ⟨K, hK⟩ ⟨L, hL⟩
    refine ⟨K ∪ L, fun z k hk => ?_⟩
    rw [Finset.mem_union, not_or] at hk
    rw [Pi.add_apply, map_add, hK z k hk.1, hL z k hk.2, add_zero]

/-- A presentation contracts regular invariant families with values in any space. -/
theorem exists_contraction_eq_of_presentation {ι : Type} [Fintype ι] [LinearOrder ι]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {row : ι → S.leftInvariants}
    {Z : SubMulAction (EquivGroup G n ℓ) S.Point} (hP : IsRelativePresentation S ⊤ Z row) {j : ℕ}
    (g : Finset ι → S.Point → V) (hg : ∀ A, g A ∈ regularMaps S.leftInvariants V)
    (hsupp : ∀ A, A.card ≠ j → g A = 0) (hzero : j = 0 → ∀ z ∈ Z, g ∅ z = 0)
    (hcyc : j ≠ 0 → ∀ z A', A'.card + 1 = j → KoszulForms.contraction
      (fun a => (row a : S.Point → ℂ) z) Finset.univ (fun A => g A z) A' = 0) :
    ∃ y : Finset ι → S.Point → V, (∀ A, y A ∈ regularMaps S.leftInvariants V) ∧
      (∀ A, A.card ≠ j + 1 → y A = 0) ∧ ∀ z A', A'.card = j → KoszulForms.contraction
        (fun a => (row a : S.Point → ℂ) z) Finset.univ (fun A => y A z) A' = g A' z := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  choose K hK using fun A => exists_support_of_mem_regularMaps b (hg A)
  choose c hc using fun k A =>
    show ∃ c : S.leftInvariants, (c : S.Point → ℂ) = fun z => b.coord k (g A z) from
      ⟨⟨_, regularMaps_complex.1 (linearMap_comp_mem_regularMaps (b.coord k) (hg A))⟩, rfl⟩
  have hsol := fun k => hP.exact j (c k)
    (fun A hA => Subtype.ext (by rw [hc]; funext z; simp [hsupp A hA]))
    (fun h0 z hz => by simp only [hc, hzero h0 z hz, map_zero])
    fun h0 z _ A' hA' => by
      simpa only [hc, KoszulAugmentation.map_contraction, map_zero] using
        congrArg (b.coord k) (hcyc h0 z A' hA')
  choose y hy hy' using hsol
  let K₀ := Finset.univ.biUnion K
  refine ⟨fun A => ∑ k ∈ K₀, fun z => (y k A : S.Point → ℂ) z • b k, fun A =>
    Submodule.sum_mem _ fun k _ => smul_vec_mem_regularMaps (y k A).2 _, fun A hA => ?_,
    fun z A' hA' => b.ext_elem fun k => ?_⟩
  · refine Finset.sum_eq_zero fun k _ => funext fun z => ?_
    rw [hy k A hA]
    simp
  · rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply,
      KoszulAugmentation.map_contraction]
    have hcoord : ∀ A, b.coord k ((∑ i ∈ K₀, fun z => (y i A : S.Point → ℂ) z • b i) z) =
        if k ∈ K₀ then (y k A : S.Point → ℂ) z else 0 := fun A => by
      simp [Finset.sum_apply, Finsupp.single_apply]
    simp only [hcoord]
    by_cases hk : k ∈ K₀
    · simp only [if_pos hk, hy' k z trivial A' hA', hc]
    · simp only [if_neg hk]
      rw [hK A' z k fun h => hk (Finset.mem_biUnion.2 ⟨A', Finset.mem_univ _, h⟩)]
      simp [KoszulForms.contraction_apply]

/-- A cover carried along a map that commutes with the group. -/
def CoverFamily.along {κ : Type} (φ : S.CoverFamily κ) (j : S'.Point → S.Point)
    (hsmul : ∀ (h : EquivGroup G n ℓ) z, j (h • z) = h • j z)
    (hreg : ∀ a ∈ S.ring, (fun z => a (j z)) ∈ S'.ring) : S'.CoverFamily κ where
  fn i := ⟨fun z => (φ.fn i : S.Point → ℂ) (j z),
    ⟨hreg _ (φ.fn i).2.1.1, fun g z => by
      show (φ.fn i : S.Point → ℂ) (j _) = _
      rw [hsmul]
      exact (φ.fn i).2.1.2 g _⟩,
    fun r t z => by
      show (φ.fn i : S.Point → ℂ) (j _) = _
      rw [hsmul]
      exact (φ.fn i).2.2 r t _⟩
  weight := φ.weight
  fn_smul i s z := by
    show (φ.fn i : S.Point → ℂ) (j _) = _
    rw [hsmul]
    exact φ.fn_smul i s _

theorem CoverFamily.eval_along {κ : Type} (φ : S.CoverFamily κ) (j : S'.Point → S.Point)
    (hsmul : ∀ (h : EquivGroup G n ℓ) z, j (h • z) = h • j z)
    (hreg : ∀ a ∈ S.ring, (fun z => a (j z)) ∈ S'.ring) (p : MvPolynomial κ ℂ) (z : S'.Point) :
    ((φ.along j hsmul hreg).eval p : S'.Point → ℂ) z = (φ.eval p : S.Point → ℂ) (j z) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [CoverFamily.eval]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    show ((φ.along j hsmul hreg).eval p : S'.Point → ℂ) z *
        ((φ.along j hsmul hreg).eval (X i) : S'.Point → ℂ) z =
      (φ.eval p : S.Point → ℂ) (j z) * (φ.eval (X i) : S.Point → ℂ) (j z)
    rw [hp]
    simp [CoverFamily.eval, CoverFamily.along]

end BorelSpace

open BorelSpace

variable {S S' : BorelSpace G R₀ n ℓ} {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type*}
  [AddCommGroup V] [Module ℂ V] {F : S.Point → ℂ} {F' : S'.Point → ℂ}
  {P : MixedFactorization S F} {Q : MixedFactorization S' F'}

/-- `Q` is the quotient of `P` by a Koszul complex: `P` splits along monomials `θ^A` preserved in
degree by the group, its differential lowers `|A|` by at most one, by the contraction with `row`,
and `π` is the coefficient of `θ^∅` read on the image of `j`, up to the character `c` and the
parity `p`. -/
structure IsKoszulQuotient (j : S'.Point → S.Point) (Φ : P.carrier ≃ₗ[ℂ] (Finset ι → V))
    (row : ι → S.leftInvariants) (π : P.carrier →ₗ[ℂ] Q.carrier) (c : EquivGroup G n ℓ →* ℂˣ)
    (p : ℕ) : Prop where
  equivariant : ∀ (h : EquivGroup G n ℓ) z, j (h • z) = h • j z
  regular : ∀ a ∈ S.ring, (fun z => a (j z)) ∈ S'.ring
  lift : ∀ a ∈ S'.ring, ∃ b ∈ S.ring, ∀ z, b (j z) = a z
  graded : ∀ h, ∀ A A' : Finset ι, A.card ≠ A'.card → ∀ v,
    componentAt Φ A' (P.rep h (monomialAt Φ A v)) = 0
  graded_sign : ∀ A A' : Finset ι, A.card ≠ A'.card → ∀ v,
    componentAt Φ A' (P.sign (monomialAt Φ A v)) = 0
  low : ∀ T z, ∀ A A' : Finset ι, A'.card < A.card → (T ≠ ∅ ∨ A'.card + 1 < A.card) → ∀ v,
    componentAt Φ A' (P.diff T z (monomialAt Φ A v)) = 0
  lead : ∀ z, ∀ A A' : Finset ι, A'.card + 1 = A.card → ∀ v,
    componentAt Φ A' (P.diff ∅ z (monomialAt Φ A v)) =
      koszulCoeff (fun a => (row a : S.Point → ℂ)) z A A' • v
  surjective : Function.Surjective π
  ker : ∀ w, π w = 0 ↔ componentAt Φ ∅ w = 0
  left : ∀ g, c (g, 1, 1) = 1
  rep : ∀ h w, Q.rep h (π w) = (c h : ℂ) • π (P.rep h w)
  sign : ∀ w, Q.sign (π w) = (-1 : ℂ) ^ p • π (P.sign w)
  diff : ∀ T z w, π (P.diff T (j z) w) = Q.diff T z (π w)

namespace IsKoszulQuotient

variable {j : S'.Point → S.Point} {Φ : P.carrier ≃ₗ[ℂ] (Finset ι → V)}
  {row : ι → S.leftInvariants} {π : P.carrier →ₗ[ℂ] Q.carrier} {c : EquivGroup G n ℓ →* ℂˣ}
  {p : ℕ}

omit [Fintype ι] [LinearOrder ι] in
theorem ext_componentAt {w w' : P.carrier} (h : ∀ A, componentAt Φ A w = componentAt Φ A w') :
    w = w' :=
  Φ.injective (funext h)

/-- An operator preserving the degree commutes with the projections on the degrees. -/
theorem degreePart_comm {L : P.carrier →ₗ[ℂ] P.carrier}
    (hL : ∀ A A' : Finset ι, A.card ≠ A'.card → ∀ v,
      componentAt Φ A' (L (monomialAt Φ A v)) = 0) (i : ℤ) (w : P.carrier) :
    degreePart Φ i (L w) = L (degreePart Φ i w) := by
  rw [← OblomkovRozansky.sum_monomialAt_componentAt Φ w]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hm : degreePart Φ i (monomialAt Φ A (componentAt Φ A w)) =
      if (A.card : ℤ) = i then monomialAt Φ A (componentAt Φ A w) else 0 :=
      ext_componentAt (Φ := Φ) fun B => by
    rw [OblomkovRozansky.componentAt_degreePart]
    by_cases hB : B = A
    · subst hB
      split_ifs <;> simp
    · rw [OblomkovRozansky.componentAt_monomialAt_of_ne Φ hB, ite_self]
      split_ifs <;> simp [OblomkovRozansky.componentAt_monomialAt_of_ne Φ hB]
  refine ext_componentAt (Φ := Φ) fun B => ?_
  rw [OblomkovRozansky.componentAt_degreePart, hm]
  by_cases hAB : A.card = B.card
  · rw [hAB]
    split_ifs <;> simp
  · rw [hL A B hAB]
    split_ifs <;> simp [hL A B hAB]

variable (hQ : IsKoszulQuotient j Φ row π c p)
include hQ

omit [Fintype ι] in
theorem proj_degreePart (i : ℤ) (w : P.carrier) :
    π (degreePart Φ i w) = if i = 0 then π w else 0 := by
  split_ifs with hi
  · rw [← sub_eq_zero, ← map_sub, hQ.ker, map_sub, OblomkovRozansky.componentAt_degreePart]
    simp [hi]
  · rw [hQ.ker, OblomkovRozansky.componentAt_degreePart, if_neg]
    simpa using Ne.symm hi

omit [Fintype ι] in
/-- Values under `π` of a map of the forms along `j`. -/
theorem lie_proj (a : Root n ℓ) {f : S.Point → P.carrier}
    (hf : f ∈ regularMaps S.ring P.carrier) :
    S'.lie Q.rep a (fun z => π (f (j z))) = fun z => π (S.lie P.rep a f (j z)) := by
  let L : (S.Point → P.carrier) →ₗ[ℂ] S'.Point → Q.carrier :=
    LinearMap.pi fun z => π ∘ₗ LinearMap.proj (j z)
  refine Eq.trans ?_ (curveDeriv_linearMap L (curve_mem P.rational a hf))
  refine congrArg curveDeriv (funext fun t => funext fun z => ?_)
  show Q.rep (rootSubgroup a t) (π (f (j ((rootSubgroup a t)⁻¹ • z)))) =
    π (P.rep (rootSubgroup a t) (f ((rootSubgroup a t)⁻¹ • j z)))
  rw [hQ.rep, map_rootSubgroup_eq_one c a t, Units.val_one, one_smul, hQ.equivariant]

omit [Fintype ι] in
/-- The bottom on the image of `j` commutes with the total operators. -/
theorem proj_total {m : Finset (Root n ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.cochains P.carrier) (T : Finset (Root n ℓ)) (z : S'.Point) :
    π (P.total m T (j z)) = Q.total (fun T z => π (m T (j z))) T z := by
  have hlie : ∀ (a : Root n ℓ) T z, S'.lie Q.rep a (fun z => π (m T (j z))) z =
      π (S.lie P.rep a (m T) (j z)) := fun a T z => congrFun (hQ.lie_proj a (hm T)) z
  show π (S.ceOn P.rep Finset.univ m T (j z) + S.act P.sign P.sign P.diff m T (j z)) =
    S'.ceOn Q.rep Finset.univ (fun T z => π (m T (j z))) T z +
      S'.act Q.sign Q.sign Q.diff (fun T z => π (m T (j z))) T z
  rw [map_add]
  congr 1
  · simp only [ceOn, Finset.sum_apply, Pi.sub_apply, map_sum, map_sub, Forms.ext_apply,
      bracketForm, Forms.int, lieForm, hlie, apply_ite (DFunLike.coe π), map_zero, map_smul]
  · simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_apply,
      P.homogeneous.conjParity_pow P.sign_sign, Q.homogeneous.conjParity_pow Q.sign_sign,
      LinearMap.smul_apply, hQ.diff]

/-- The component in the degree `A'` of the total operator on a form of one degree above it. -/
theorem componentAt_total {m : Finset (Root n ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.cochains P.carrier) {i : ℤ} (hi : ∀ T z, degreePart Φ i (m T z) = m T z)
    {A' : Finset ι} (hA' : (A'.card : ℤ) + 1 ≤ i) (T : Finset (Root n ℓ)) (z : S.Point) :
    componentAt Φ A' (P.total m T z) =
      if (A'.card : ℤ) + 1 = i then (-1 : ℂ) ^ T.card • KoszulForms.contraction
        (fun a => (row a : S.Point → ℂ) z) Finset.univ (fun A => componentAt Φ A (m T z)) A'
      else 0 := by
  have hmi : Forms.applyMap (fun _ : S.Point => degreePart Φ i) m = m := funext fun U => funext
    fun w => hi U w
  have hce : componentAt Φ A' (S.ceOn P.rep Finset.univ m T z) = 0 := by
    have h := ceOn_applyMap (S := S) (ρ' := P.rep) P.rational
      (L := fun _ => degreePart Φ i) (fun a t _ w => degreePart_comm (hQ.graded _) i w)
      Finset.univ hm
    rw [hmi] at h
    rw [h]
    show componentAt Φ A' (degreePart Φ i _) = 0
    rw [OblomkovRozansky.componentAt_degreePart, if_neg (by omega)]
  have hcomp : ∀ U A, (A.card : ℤ) ≠ i → componentAt Φ A (m U z) = 0 := fun U A hA => by
    rw [← hi U z, OblomkovRozansky.componentAt_degreePart, if_neg hA]
  have hdiff : ∀ U w, (∀ A : Finset ι, (A.card : ℤ) ≠ i → componentAt Φ A w = 0) →
      componentAt Φ A' (P.diff U z w) = if U = ∅ ∧ (A'.card : ℤ) + 1 = i then
        KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z) Finset.univ
          (fun A => componentAt Φ A w) A' else 0 := fun U w hw => by
    conv_lhs => rw [← OblomkovRozansky.sum_monomialAt_componentAt Φ w, map_sum, map_sum]
    split_ifs with hU
    · rw [hU.1, ← OblomkovRozansky.sum_mul_koszulCoeff]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hA : (A.card : ℤ) = i
      · exact hQ.lead z A A' (by omega) _
      · simp [hw A hA]
    · refine Finset.sum_eq_zero fun A _ => ?_
      by_cases hA : (A.card : ℤ) = i
      · refine hQ.low U z A A' (by omega) ?_ _
        by_contra hn
        rw [not_or, not_not] at hn
        exact hU ⟨hn.1, by omega⟩
      · simp [hw A hA]
  show componentAt Φ A' (S.ceOn P.rep Finset.univ m T z + S.act P.sign P.sign P.diff m T z) = _
  rw [map_add, hce, zero_add]
  simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_apply,
    P.homogeneous.conjParity_pow P.sign_sign, LinearMap.smul_apply,
    fun U => hdiff U _ (hcomp (T \ U))]
  rw [Finset.sum_eq_single ∅ (fun U _ hU => by simp [hU]) (by simp)]
  split_ifs with h h' h'
  · simp
  · exact absurd h.2 h'
  · exact absurd ⟨rfl, h'⟩ h
  · simp

omit hQ in
/-- The projection of the fixed cochains on a degree. -/
theorem degreePart_mem_fixedCochains (hQ : IsKoszulQuotient j Φ row π c p) (i : ℤ)
    {m : Finset (Root n ℓ) → S.Point → P.carrier} (hm : m ∈ S.fixedCochains P.rep) :
    (fun T z => degreePart Φ i (m T z)) ∈ S.fixedCochains P.rep := by
  refine ⟨fun T => linearMap_comp_mem_regularMaps (degreePart Φ i) (hm.1 T), fun g => ?_⟩
  funext T z
  have h := congrFun (congrFun (hm.2 g) T) z
  simp only [formRep, Pi.smul_apply, mapRep_apply, strongIncl_left] at h ⊢
  rw [← degreePart_comm (hQ.graded _), ← map_smul, h]

omit [Fintype ι] in
/-- Values on the image of `j` of fixed cochains are fixed. -/
theorem proj_mem_fixedCochains {m : Finset (Root n ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.fixedCochains P.rep) :
    (fun T z => π (m T (j z))) ∈ S'.fixedCochains Q.rep := by
  refine ⟨fun T => linearMap_comp_mem_regularMaps π (comp_mem_regularMaps j hQ.regular (hm.1 T)),
    fun g => funext fun T => funext fun z => ?_⟩
  have h := congrFun (congrFun (hm.2 g) T) (j z)
  simp only [formRep, Pi.smul_apply, mapRep_apply, strongIncl_left] at h ⊢
  rw [hQ.rep, hQ.left, Units.val_one, one_smul, hQ.equivariant, ← map_smul, h]

omit [Fintype ι] in
/-- The bottom on the image of `j` is equivariant up to the twist. -/
theorem proj_fixedAction (m : S.fixedCochains P.rep) (x : ScaledTorus n ℓ × ℤˣ) :
    (Q.fixedAction x ⟨fun T z => π (m.1 T (j z)), hQ.proj_mem_fixedCochains m.2⟩).1 =
      (twistCharacter (c.comp (torusIncl G n ℓ)) p x : ℂ) •
        fun T z => π ((P.fixedAction x m).1 T (j z)) := by
  obtain ⟨s, u⟩ := x
  funext T z
  rw [twistCharacter_apply, MonoidHom.comp_apply]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [Q.fixedAction_one_right, P.fixedAction_one_right]
    simp only [formsAction_apply, Pi.smul_apply, mapRep_apply]
    rw [hQ.rep, hQ.equivariant, map_smul, smul_comm]
    simp [smul_smul, mul_comm]
  · rw [Q.fixedAction_neg_one, P.fixedAction_neg_one]
    simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, Forms.totalSign]
    rw [hQ.sign, hQ.equivariant]
    simp only [map_smul, hQ.rep, smul_smul, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one]
    congr 1
    ring

variable (γ : StrongSection S)

omit hQ in
/-- A cochain moved to a fixed one by the section. -/
theorem frame_mem_fixedCochains {u : Finset (Root n ℓ) → S.Point → P.carrier}
    (hu : u ∈ S.cochains P.carrier)
    (hinv : ∀ (g : G) T z, u T (((g, 1, 1) : EquivGroup G n ℓ) • z) = u T z) :
    (fun T z => P.rep (γ.frame z) (u T z)) ∈ S.fixedCochains P.rep := by
  refine ⟨fun T => apply_mem_regularMaps (γ.frame_mem_regularMaps P.rational) (hu T),
    fun g => funext fun T => funext fun z => ?_⟩
  simp only [formRep, Pi.smul_apply, mapRep_apply, strongIncl_left, monomialWeight_left,
    Units.val_one, one_smul]
  rw [show (((g, 1, 1) : EquivGroup G n ℓ)⁻¹ • z : S.Point) =
    ((g⁻¹, 1, 1) : EquivGroup G n ℓ) • z by simp, hinv, ← Module.End.mul_apply, ← map_mul]
  congr 2
  exact Prod.ext (by simp [StrongSection.frame, γ.equivariant])
    (by simp [StrongSection.frame])

omit hQ in
/-- A cochain evaluated on the slice of the section, in invariant functions. -/
theorem slice_mem {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {f : S.Point → V'}
    (hf : f ∈ regularMaps S.ring V') :
    (fun z => f (γ.frameInv z • z)) ∈ regularMaps S.leftInvariants V' := by
  refine regularMaps_induction (P := fun f => (fun z => f (γ.frameInv z • z)) ∈
    regularMaps S.leftInvariants V') hf (fun a ha v => ?_) fun f g hf hg => add_mem hf hg
  exact smul_vec_mem_regularMaps (γ.retraction ⟨a, ha⟩).2 v

omit hQ in
/-- A fixed cochain is moved by the section from its value on the slice. -/
theorem frame_slice {m : Finset (Root n ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.fixedCochains P.rep) (T : Finset (Root n ℓ)) (z : S.Point) :
    P.rep (γ.frame z) (m T (γ.frameInv z • z)) = m T z := by
  have h := congrFun (congrFun (hm.2 (γ.toFun z)) T) z
  simp only [formRep, Pi.smul_apply, mapRep_apply, strongIncl_left, monomialWeight_left,
    Units.val_one, one_smul] at h
  rwa [show γ.frameInv z = (((γ.toFun z, 1, 1) : EquivGroup G n ℓ))⁻¹ by
    simp [StrongSection.frameInv]]

omit [Fintype ι] in
include γ in
/-- Every fixed cochain on the image is the bottom of a fixed one. -/
theorem exists_proj_eq {m' : Finset (Root n ℓ) → S'.Point → Q.carrier}
    (hm' : m' ∈ S'.fixedCochains Q.rep) :
    ∃ m ∈ S.fixedCochains P.rep, ∀ T z, π (m T (j z)) = m' T z := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π
    (LinearMap.range_eq_top.2 hQ.surjective)
  have hlift : ∀ T, ∃ x ∈ regularMaps S.ring Q.carrier, ∀ z, x (j z) = m' T z := fun T => by
    refine regularMaps_induction (P := fun f => ∃ x ∈ regularMaps S.ring Q.carrier,
      ∀ z, x (j z) = f z) (hm'.1 T) (fun a ha v => ?_) ?_
    · obtain ⟨b, hb, hba⟩ := hQ.lift a ha
      exact ⟨_, smul_vec_mem_regularMaps hb v, fun z => by simp [hba z]⟩
    · rintro f g ⟨x, hx, hxf⟩ ⟨y, hy, hyg⟩
      exact ⟨x + y, add_mem hx hy, fun z => by simp [hxf z, hyg z]⟩
  choose x hx hxj using hlift
  refine ⟨_, frame_mem_fixedCochains γ (u := fun T z => s (x T (γ.frameInv z • z)))
    (fun T => linearMap_comp_mem_regularMaps s ?_)
    (fun g T z => by rw [γ.frameInv_smul_translate]), fun T z => ?_⟩
  · exact regularMaps_induction (P := fun f => f ∈ regularMaps S.ring Q.carrier)
      (slice_mem γ (hx T)) (fun a ha v => smul_vec_mem_regularMaps ha.1 v)
      fun f g hf hg => add_mem hf hg
  · have h := congrFun (congrFun (hm'.2 (γ.toFun (j z))) T) z
    simp only [formRep, Pi.smul_apply, mapRep_apply, strongIncl_left, monomialWeight_left,
      Units.val_one, one_smul] at h
    have hπ : ∀ w, π (P.rep (γ.frame (j z)) w) = Q.rep (γ.frame (j z)) (π w) := fun w => by
      rw [hQ.rep, show c (γ.frame (j z)) = 1 from hQ.left _, Units.val_one, one_smul]
    rw [hπ, show π (s (x T (γ.frameInv (j z) • j z))) = x T (γ.frameInv (j z) • j z) from
      LinearMap.congr_fun hs _, ← hQ.equivariant, hxj,
      show γ.frameInv (j z) = (((γ.toFun (j z), 1, 1) : EquivGroup G n ℓ))⁻¹ by
        simp [StrongSection.frameInv]]
    exact h

variable {Z : SubMulAction (EquivGroup G n ℓ) S.Point} (hP : IsRelativePresentation S ⊤ Z row)
  (hZ : ∀ z ∈ Z, ∃ z', j z' = z)

include γ hP hZ in
/-- The leading part is exact on the fixed cochains killed by the bottom. -/
theorem exists_primitive {i : ℕ} {m : Finset (Root n ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.fixedCochains P.rep) (hi : ∀ T z, degreePart Φ (i : ℤ) (m T z) = m T z)
    (hf : ∀ T z, π (m T (j z)) = 0)
    (hd : ∀ T z, degreePart Φ ((i : ℤ) + -1) (P.total m T z) = 0) :
    ∃ y ∈ S.fixedCochains P.rep, (∀ T z, degreePart Φ ((i : ℤ) + 1) (y T z) = y T z) ∧
      ∀ T z, degreePart Φ (i : ℤ) (P.total y T z) = m T z := by
  have hrow : ∀ z : S.Point, (fun a => (row a : S.Point → ℂ) (γ.frameInv z • z)) =
      fun a => (row a : S.Point → ℂ) z := fun z => funext fun a => (row a).2.2 _ z
  have hκ : ∀ T z A', A'.card + 1 = i → KoszulForms.contraction
      (fun a => (row a : S.Point → ℂ) z) Finset.univ (fun A => componentAt Φ A (m T z)) A' = 0 :=
    fun T z A' hA' => by
      have h := congrArg (componentAt Φ A') (hd T z)
      rw [OblomkovRozansky.componentAt_degreePart, if_pos (by omega), map_zero,
        componentAt_total hQ hm.1 hi (by omega), if_pos (by omega)] at h
      exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
  have hg : ∀ T, ∃ y : Finset ι → S.Point → V, (∀ A, y A ∈ regularMaps S.leftInvariants V) ∧
      (∀ A, A.card ≠ i + 1 → y A = 0) ∧ ∀ z A', A'.card = i → KoszulForms.contraction
        (fun a => (row a : S.Point → ℂ) z) Finset.univ (fun A => y A z) A' =
          componentAt Φ A' (m T (γ.frameInv z • z)) := fun T => by
    refine exists_contraction_eq_of_presentation hP
      (fun A z => componentAt Φ A (m T (γ.frameInv z • z))) (fun A =>
        linearMap_comp_mem_regularMaps (componentAt Φ A) (slice_mem γ (hm.1 T))) (fun A hA => ?_)
      (fun h0 z hz => ?_) fun h0 z A' hA' => ?_
    · funext z
      rw [← hi, OblomkovRozansky.componentAt_degreePart, if_neg (by omega)]
      rfl
    · obtain ⟨z', hz'⟩ := hZ _ (Z.smul_mem (γ.frameInv z) hz)
      rw [← hQ.ker, ← hz']
      exact hf T z'
    · rw [← hrow]
      exact hκ T _ A' hA'
  choose y hy hysupp hyκ using hg
  let u : Finset (Root n ℓ) → S.Point → P.carrier := fun T z =>
    (-1 : ℂ) ^ T.card • ∑ A, monomialAt Φ A (y T A z)
  have hu : u ∈ S.cochains P.carrier := fun T => by
    refine Submodule.smul_mem _ _ ?_
    rw [show (fun z => ∑ A, monomialAt Φ A (y T A z)) =
      ∑ A, fun z => monomialAt Φ A (y T A z) from funext fun z => by rw [Finset.sum_apply]]
    refine Submodule.sum_mem _ fun A _ => linearMap_comp_mem_regularMaps (monomialAt Φ A) ?_
    exact regularMaps_induction (P := fun f => f ∈ regularMaps S.ring V) (hy T A)
      (fun a ha v => smul_vec_mem_regularMaps ha.1 v) fun f g hf hg => add_mem hf hg
  have hinv : ∀ (g : G) T z, u T (((g, 1, 1) : EquivGroup G n ℓ) • z) = u T z := fun g T z => by
    simp only [u]
    congr 1
    refine Finset.sum_congr rfl fun A _ => congrArg _ ?_
    exact regularMaps_induction (P := fun f => f (((g, 1, 1) : EquivGroup G n ℓ) • z) = f z)
      (hy T A) (fun a ha v => by simp [ha.2]) fun a b ha hb => by simp [ha, hb]
  have hcompu : ∀ T z A, componentAt Φ A (u T z) = (-1 : ℂ) ^ T.card • y T A z := fun T z A => by
    simp only [u, map_smul, map_sum]
    rw [Finset.sum_eq_single A
      (fun B _ hB => OblomkovRozansky.componentAt_monomialAt_of_ne Φ hB.symm _) (by simp),
      OblomkovRozansky.componentAt_monomialAt_self]
  have hdeg : ∀ T z, degreePart Φ ((i : ℤ) + 1) (u T z) = u T z := fun T z =>
    ext_componentAt (Φ := Φ) fun A => by
      rw [OblomkovRozansky.componentAt_degreePart, hcompu]
      split_ifs with h
      · rfl
      · rw [hysupp T A (by omega), Pi.zero_apply, smul_zero]
  have hY := frame_mem_fixedCochains (P := P) γ hu hinv
  have hYdeg : ∀ T z, degreePart Φ ((i : ℤ) + 1) (P.rep (γ.frame z) (u T z)) =
      P.rep (γ.frame z) (u T z) := fun T z => by
    rw [degreePart_comm (hQ.graded _), hdeg]
  refine ⟨_, hY, hYdeg, fun T z => ?_⟩
  rw [← frame_slice γ (degreePart_mem_fixedCochains hQ i
      (P.total_mem_fixedCochains hY)) T z, ← frame_slice γ hm T z]
  refine congrArg (P.rep (γ.frame z)) (ext_componentAt (Φ := Φ) fun A' => ?_)
  rw [OblomkovRozansky.componentAt_degreePart]
  by_cases hA' : (A'.card : ℤ) = i
  · rw [if_pos hA', componentAt_total hQ hY.1 hYdeg (by omega), if_pos (by omega),
      show γ.frame (γ.frameInv z • z) = 1 by
        refine Prod.ext ?_ rfl
        simp [StrongSection.frame, StrongSection.frameInv, γ.equivariant], map_one]
    simp only [Module.End.one_apply, hcompu]
    rw [show (fun A => (-1 : ℂ) ^ T.card • y T A (γ.frameInv z • z)) =
      (-1 : ℂ) ^ T.card • fun A => y T A z from funext fun A => by
        rw [Pi.smul_apply]
        congr 1
        exact regularMaps_induction (P := fun f => f (γ.frameInv z • z) = f z) (hy T A)
          (fun a ha v => by simp [StrongSection.frameInv, ha.2]) fun a b ha hb => by simp [ha, hb],
      map_smul, Pi.smul_apply, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul,
      hrow, hyκ T z A' (by omega)]
  · rw [if_neg hA', ← hi T, OblomkovRozansky.componentAt_degreePart, if_neg hA']

omit hQ in
include γ hP hZ in
/-- **The homology of a factorisation of zero is that of its quotient.** -/
theorem nonempty_homology {P : MixedFactorization S (0 : S.Point → ℂ)}
    {Q : MixedFactorization S' (0 : S'.Point → ℂ)} {Φ : P.carrier ≃ₗ[ℂ] (Finset ι → V)}
    {π : P.carrier →ₗ[ℂ] Q.carrier} (hQ : IsKoszulQuotient j Φ row π c p)
    {κ : Type} [Fintype κ] [LinearOrder κ] (φ : S.CoverFamily κ)
    (d : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Nonempty ((P.cechModule φ).Homology Finset.univ d ≃ₗ[ℂ]
      (Q.cechModule (φ.along j hQ.equivariant hQ.regular)).Homology Finset.univ
        (d * twistCharacter (c.comp (torusIncl G n ℓ)) p)) := by
  let M : WeightedModule φ.signedWeight (degreeCharacter n ℓ (-1)) := P.cechModule φ
  let M' : WeightedModule φ.signedWeight (degreeCharacter n ℓ (-1)) :=
    Q.cechModule (φ.along j hQ.equivariant hQ.regular)
  let f : M.carrier →ₗ[MvPolynomial κ ℂ] M'.carrier :=
    { toFun := fun m => ⟨fun T z => π (m.1 T (j z)), hQ.proj_mem_fixedCochains m.2⟩
      map_add' := fun m m' => Subtype.ext (funext fun T => funext fun z => map_add π _ _)
      map_smul' := fun q m => Subtype.ext (funext fun T => funext fun z => by
        show π ((φ.eval q : S.Point → ℂ) (j z) • m.1 T (j z)) =
          ((φ.along j hQ.equivariant hQ.regular).eval q : S'.Point → ℂ) z • π (m.1 T (j z))
        rw [map_smul, CoverFamily.eval_along]) }
  let e : ℤ → Module.End (MvPolynomial κ ℂ) M.carrier := fun i =>
    { toFun := fun m => ⟨fun T z => degreePart Φ i (m.1 T z),
        degreePart_mem_fixedCochains hQ i m.2⟩
      map_add' := fun m m' => Subtype.ext (funext fun T => funext fun z => map_add _ _ _)
      map_smul' := fun q m => Subtype.ext (funext fun T => funext fun z =>
        map_smul (degreePart Φ i) _ (m.1 T z)) }
  have he : ∀ i (m : M.carrier) T z, (e i m).1 T z = degreePart Φ i (m.1 T z) :=
    fun _ _ _ _ => rfl
  have hsum : ∀ (s : Finset ℤ) (m : M.carrier) T z,
      ((∑ i ∈ s, e i) m).1 T z = ∑ i ∈ s, degreePart Φ i (m.1 T z) := fun s m T z => by
    rw [LinearMap.sum_apply]
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  have haug : WeightedModule.IsAugmentation f (twistCharacter (c.comp (torusIncl G n ℓ)) p) e
      0 (Fintype.card ι + 1) (-1) := by
    constructor
    · intro m'
      obtain ⟨m, hm, h⟩ := hQ.exists_proj_eq γ m'.2
      exact ⟨⟨m, hm⟩, Subtype.ext (funext fun T => funext fun z => h T z)⟩
    · rintro x (m : S.fixedCochains P.rep)
      exact Subtype.ext (hQ.proj_fixedAction m x)
    · intro m
      exact Subtype.ext (funext fun T => funext fun z => hQ.proj_total m.2.1 T z)
    · refine LinearMap.ext fun m => Subtype.ext ?_
      show P.total (P.total m.1) = 0
      rw [show P.total (P.total m.1) = S.potentialMul 0 m.1 from P.total_total _ m.2.1]
      funext T z
      simp [potentialMul]
    · intro i k
      refine LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => ?_)
      rw [Module.End.mul_apply, he, he]
      split_ifs with h
      · subst h
        refine ext_componentAt (Φ := Φ) fun A => ?_
        rw [OblomkovRozansky.componentAt_degreePart, he,
          OblomkovRozansky.componentAt_degreePart]
        split_ifs <;> rfl
      · refine ext_componentAt (Φ := Φ) fun A => ?_
        rw [OblomkovRozansky.componentAt_degreePart, OblomkovRozansky.componentAt_degreePart]
        show _ = componentAt Φ A (0 : P.carrier)
        split_ifs with h₁ h₂
        · exact absurd (h₁.symm.trans h₂) h
        all_goals rw [map_zero]
    · intro i hi
      refine LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z =>
        ext_componentAt (Φ := Φ) fun A => ?_)
      rw [he, OblomkovRozansky.componentAt_degreePart, if_neg]
      · exact (map_zero _).symm
      · have := A.card_le_univ
        omega
    · refine LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z =>
        ext_componentAt (Φ := Φ) fun A => ?_)
      rw [hsum, map_sum]
      simp only [OblomkovRozansky.componentAt_degreePart]
      rw [Finset.sum_ite_eq, if_pos]
      · rfl
      · have := A.card_le_univ
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · intro i m hm
      refine Subtype.ext (funext fun T => funext fun z => ?_)
      show π (degreePart Φ i (m.1 T (j z))) = 0
      rw [hQ.proj_degreePart]
      split_ifs
      · exact congrFun (congrFun (congrArg Subtype.val hm) T) z
      · rfl
    · intro i k hik
      refine LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z =>
        ext_componentAt (Φ := Φ) fun A => ?_)
      rw [Module.End.mul_apply, Module.End.mul_apply, he, OblomkovRozansky.componentAt_degreePart]
      split_ifs with hA
      · show componentAt Φ A (P.total (e i m).1 T z) = componentAt Φ A (0 : P.carrier)
        rw [componentAt_total hQ (i := i) (e i m).2.1 (fun U w =>
            ext_componentAt (Φ := Φ) fun B => by
            rw [he, OblomkovRozansky.componentAt_degreePart,
              OblomkovRozansky.componentAt_degreePart]
            split_ifs <;> rfl) (by omega),
          if_neg (by omega), map_zero]
      · exact (map_zero _).symm
    · intro i m hm hfm hdm
      have hm' : ∀ T z, degreePart Φ i (m.1 T z) = m.1 T z := fun T z =>
        congrFun (congrFun (congrArg Subtype.val hm) T) z
      rcases lt_or_ge i 0 with hi | hi
      · refine ⟨0, map_zero _, map_zero _, ?_⟩
        rw [map_zero, map_zero]
        refine Subtype.ext (funext fun T => funext fun z => ext_componentAt (Φ := Φ) fun A => ?_)
        rw [← hm', OblomkovRozansky.componentAt_degreePart, if_neg (by omega)]
        exact map_zero _
      · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
        obtain ⟨y, hy, hyi, hyd⟩ := hQ.exists_primitive γ hP hZ (i := i) m.2 hm'
          (fun T z => congrFun (congrFun (congrArg Subtype.val hfm) T) z)
          fun T z => congrFun (congrFun (congrArg Subtype.val hdm) T) z
        refine ⟨⟨y, hy⟩, Subtype.ext (funext fun T => funext fun z => ?_),
          Subtype.ext (funext fun T => funext fun z => ?_),
          Subtype.ext (funext fun T => funext fun z => hyd T z)⟩
        · show degreePart Φ ((i : ℤ) - -1) (y T z) = y T z
          rw [sub_neg_eq_add]
          exact hyi T z
        · show π (y T (j z)) = 0
          rw [← hyi, hQ.proj_degreePart, if_neg (by omega)]
  exact haug.nonempty_homology Finset.univ d

end IsKoszulQuotient

end MatrixFactorization
