/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechLevels
import Canon.Lemmas.OblomkovRozansky.KoszulQuotient

/-!
# The levels of a factorisation whose lowering part is a Koszul contraction

Let the space of a factorisation of zero on `S` have a finite grading preserved by the group, whose
components of the differential lower it by at most one, the part doing so being, along monomials
`θ^A`, the contraction with invariant functions presenting a subset.  The group may lower `|A|`
inside a level.  If the monomials `θ^∅` of each level form, on that subset, a factorisation there,
the Čech homology is that of the one level which is not acyclic.  With no function at all the
levels are the pieces of a triangular factorisation.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.contractionAt`: the contraction, along the monomials.
* `MatrixFactorization.IsKoszulLevels`: the data.

## Main results

* `MatrixFactorization.IsKoszulLevels.nonempty_homology`: the homology of the one level.
-/

noncomputable section

open LocalizedCech MvPolynomial
open OblomkovRozansky (componentAt monomialAt degreePart)

namespace MatrixFactorization

open BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S S' : BorelSpace G R₀ n ℓ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The contraction with the values `r`, along the monomials of `Φ`. -/
def contractionAt {W : Type*} [AddCommGroup W] [Module ℂ W] (Φ : W ≃ₗ[ℂ] (Finset ι → V))
    (r : ι → ℂ) : W →ₗ[ℂ] W :=
  Φ.symm.toLinearMap ∘ₗ KoszulForms.contraction r Finset.univ ∘ₗ Φ.toLinearMap

theorem componentAt_contractionAt {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Φ : W ≃ₗ[ℂ] (Finset ι → V)) (r : ι → ℂ) (w : W) (A : Finset ι) :
    componentAt Φ A (contractionAt Φ r w) =
      KoszulForms.contraction r Finset.univ (fun A => componentAt Φ A w) A := by
  simp [componentAt, contractionAt]

omit [Fintype ι] [LinearOrder ι] in
theorem degreePart_zero_idem {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Φ : W ≃ₗ[ℂ] (Finset ι → V)) (w : W) :
    degreePart Φ 0 (degreePart Φ 0 w) = degreePart Φ 0 w := by
  refine Φ.injective (funext fun A => ?_)
  show componentAt Φ A _ = componentAt Φ A _
  simp only [OblomkovRozansky.componentAt_degreePart]
  split_ifs <;> rfl

/-- The contraction kills the monomial of degree zero. -/
theorem contractionAt_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Φ : W ≃ₗ[ℂ] (Finset ι → V)) (r : ι → ℂ) {w : W} (hw : degreePart Φ 0 w = w) :
    contractionAt Φ r w = 0 := by
  refine Φ.injective (funext fun A => ?_)
  show componentAt Φ A _ = componentAt Φ A 0
  rw [componentAt_contractionAt, KoszulForms.contraction_apply, map_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← hw, OblomkovRozansky.componentAt_degreePart, if_neg (by simp [Finset.card_eq_zero])]
  simp

variable {P : MixedFactorization S (0 : S.Point → ℂ)}

/-- A linear map of the values commuting with `G` keeps fixed cochains. -/
theorem map_mem_fixedCochains {L : P.carrier →ₗ[ℂ] P.carrier}
    (hG : ∀ g : G, ∀ w, L (P.rep ((g, 1, 1) : EquivGroup G n ℓ) w) =
      P.rep ((g, 1, 1) : EquivGroup G n ℓ) (L w))
    {x : Finset (Root n ℓ) → S.Point → P.carrier} (hx : x ∈ S.fixedCochains P.rep) :
    (fun T z => L (x T z)) ∈ S.fixedCochains P.rep := by
  refine ⟨fun T => linearMap_comp_mem_regularMaps L (hx.1 T), fun g => ?_⟩
  funext T z
  have h := congrFun (congrFun (hx.2 g) T) z
  simp only [formRep, Pi.smul_apply, mapRep_apply, strongIncl_left] at h ⊢
  rw [← hG, ← map_smul, h]

/-- The grading `π` of `P` in the degrees below `m`, lowered by at most one by the contraction
with `row`, and the factorisations `Q k` on the image of `j` of the monomials `θ^∅` of each
level. -/
structure IsKoszulLevels (j : S'.Point → S.Point) (Φ : P.carrier ≃ₗ[ℂ] (Finset ι → V))
    (row : ι → S.leftInvariants) (π : ℕ → P.carrier →ₗ[ℂ] P.carrier) (m : ℕ)
    (Q : ℕ → MixedFactorization S' (0 : S'.Point → ℂ))
    (incl : ∀ k, (Q k).carrier →ₗ[ℂ] P.carrier) (proj : ∀ k, P.carrier →ₗ[ℂ] (Q k).carrier) :
    Prop where
  equivariant : ∀ (h : EquivGroup G n ℓ) z, j (h • z) = h • j z
  regular : ∀ a ∈ S.ring, (fun z => a (j z)) ∈ S'.ring
  lift : ∀ a ∈ S'.ring, ∃ b ∈ S.ring, ∀ z, b (j z) = a z
  sum_eq : ∀ w, ∑ k ∈ Finset.range m, π k w = w
  orthogonal : ∀ i k w, π i (π k w) = if i = k then π i w else 0
  eq_zero : ∀ k, m ≤ k → π k = 0
  proj_rep : ∀ h k w, π k (P.rep h w) = P.rep h (π k w)
  proj_sign : ∀ k w, π k (P.sign w) = P.sign (π k w)
  proj_degree : ∀ k (i : ℤ) w, π k (degreePart Φ i w) = degreePart Φ i (π k w)
  graded : ∀ s (i : ℤ) w, degreePart Φ i (P.rep (strongIncl G n ℓ s) w) =
    P.rep (strongIncl G n ℓ s) (degreePart Φ i w)
  graded_sign : ∀ (i : ℤ) w, degreePart Φ i (P.sign w) = P.sign (degreePart Φ i w)
  bottom : ∀ w, degreePart Φ 0 (π 0 w) = π 0 w
  lower : ∀ T z i k, k + 1 < i ∨ (k + 1 = i ∧ T ≠ ∅) → ∀ w, π k (P.diff T z (π i w)) = 0
  lead : ∀ z k w, π k (P.diff ∅ z (π (k + 1) w)) =
    contractionAt Φ (fun a => (row a : S.Point → ℂ) z) (π (k + 1) w)
  proj_incl : ∀ k v, proj k (incl k v) = v
  incl_proj : ∀ k w, incl k (proj k w) = degreePart Φ 0 (π k w)
  incl_rep : ∀ h k v, incl k ((Q k).rep h v) = P.rep h (incl k v)
  incl_sign : ∀ k v, incl k ((Q k).sign v) = P.sign (incl k v)
  incl_diff : ∀ T z k v, incl k ((Q k).diff T z v) = π k (P.diff T (j z) (incl k v))

namespace IsKoszulLevels

variable {j : S'.Point → S.Point} {Φ : P.carrier ≃ₗ[ℂ] (Finset ι → V)}
  {row : ι → S.leftInvariants} {π : ℕ → P.carrier →ₗ[ℂ] P.carrier} {m : ℕ}
  {Q : ℕ → MixedFactorization S' (0 : S'.Point → ℂ)}
  {incl : ∀ k, (Q k).carrier →ₗ[ℂ] P.carrier} {proj : ∀ k, P.carrier →ₗ[ℂ] (Q k).carrier}
  (hL : IsKoszulLevels j Φ row π m Q incl proj)
include hL

theorem incl_injective (k : ℕ) : Function.Injective (incl k) :=
  Function.LeftInverse.injective (hL.proj_incl k)

theorem proj_proj (k : ℕ) (w : P.carrier) : proj k (π k w) = proj k w :=
  hL.incl_injective k (by rw [hL.incl_proj, hL.incl_proj, hL.orthogonal, if_pos rfl])

theorem proj_incl_self (k : ℕ) (v : (Q k).carrier) : π k (incl k v) = incl k v := by
  conv_lhs => rw [← hL.proj_incl k v, hL.incl_proj, hL.proj_degree, hL.orthogonal, if_pos rfl,
    ← hL.incl_proj, hL.proj_incl]

theorem degree_incl (k : ℕ) (v : (Q k).carrier) : degreePart Φ 0 (incl k v) = incl k v := by
  conv_lhs => rw [← hL.proj_incl k v, hL.incl_proj, degreePart_zero_idem, ← hL.incl_proj,
    hL.proj_incl]

theorem proj_strong (k : ℕ) (s : StrongGroup G n ℓ) (w : P.carrier) :
    proj k (P.rep (strongIncl G n ℓ s) w) = (Q k).rep (strongIncl G n ℓ s) (proj k w) :=
  hL.incl_injective k (by
    rw [hL.incl_proj, hL.incl_rep, hL.incl_proj, hL.proj_rep, hL.graded])

theorem proj_sign_eq (k : ℕ) (w : P.carrier) : proj k (P.sign w) = (Q k).sign (proj k w) :=
  hL.incl_injective k (by
    rw [hL.incl_proj, hL.incl_sign, hL.incl_proj, hL.proj_sign, hL.graded_sign])

/-- The contraction takes each level to the one below. -/
theorem proj_contractionAt (k : ℕ) (z : S.Point) (w : P.carrier) :
    π k (contractionAt Φ (fun a => (row a : S.Point → ℂ) z) w) =
      contractionAt Φ (fun a => (row a : S.Point → ℂ) z) (π (k + 1) w) := by
  have h0 : contractionAt Φ (fun a => (row a : S.Point → ℂ) z) (π 0 w) = 0 :=
    contractionAt_eq_zero Φ _ (hL.bottom w)
  conv_lhs => rw [← hL.sum_eq w, map_sum, map_sum]
  rw [Finset.sum_eq_single (k + 1)]
  · rw [← hL.lead, hL.orthogonal, if_pos rfl]
  · intro i _ hi
    cases i with
    | zero => rw [h0, map_zero]
    | succ i => rw [← hL.lead, hL.orthogonal, if_neg (by omega)]
  · intro hk
    rw [Finset.mem_range] at hk
    rcases Nat.lt_or_ge k m with h | h
    · rw [hL.eq_zero (k + 1) (by omega)]
      simp
    · rw [hL.eq_zero k h]
      simp

/-- A component below a level of the total operator on a form in it. -/
theorem proj_total {i k : ℕ} (hik : k + 1 ≤ i) {x : Finset (Root n ℓ) → S.Point → P.carrier}
    (hx : x ∈ S.cochains P.carrier) (T : Finset (Root n ℓ)) (z : S.Point) :
    π k (P.total (fun U w => π i (x U w)) T z) =
      if k + 1 = i then (-1 : ℂ) ^ T.card •
        contractionAt Φ (fun a => (row a : S.Point → ℂ) z) (π i (x T z)) else 0 := by
  have hy : (fun U w => π i (x U w)) ∈ S.cochains P.carrier := fun U =>
    linearMap_comp_mem_regularMaps (π i) (hx U)
  have hce : π k (S.ceOn P.rep Finset.univ (fun U w => π i (x U w)) T z) = 0 := by
    have h := ceOn_applyMap (S := S) (ρ' := P.rep) P.rational (L := fun _ => π k)
      (fun a t _ w => hL.proj_rep _ k w) Finset.univ hy
    have h0 : Forms.applyMap (fun _ : S.Point => π k) (fun U w => π i (x U w)) = 0 :=
      funext fun U => funext fun w => by
        show π k (π i (x U w)) = 0
        rw [hL.orthogonal, if_neg (by omega)]
    rw [h0, ceOn_zero P.rational] at h
    exact (congrFun (congrFun h T) z).symm
  show π k (S.ceOn P.rep Finset.univ (fun U w => π i (x U w)) T z +
    S.act P.sign P.sign P.diff (fun U w => π i (x U w)) T z) = _
  rw [map_add, hce, zero_add]
  simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_apply,
    P.homogeneous.conjParity_pow P.sign_sign, LinearMap.smul_apply]
  rw [Finset.sum_eq_single ∅]
  · by_cases hk : k + 1 = i
    · subst hk
      simp [hL.lead]
    · simp [hL.lower ∅ z i k (Or.inl (by omega)), hk]
  · intro U _ hU
    rw [hL.lower U z i k ((lt_or_eq_of_le hik).imp id fun h => ⟨h, hU⟩), smul_zero, smul_zero]
  · simp

theorem proj_mem_fixedCochains (k : ℕ) {x : Finset (Root n ℓ) → S.Point → P.carrier}
    (hx : x ∈ S.fixedCochains P.rep) : (fun T z => π k (x T z)) ∈ S.fixedCochains P.rep :=
  map_mem_fixedCochains (fun _ => hL.proj_rep _ k) hx

/-- The values on the image of `j` in a level, of fixed cochains, are fixed. -/
theorem restrict_mem_fixedCochains (k : ℕ) {x : Finset (Root n ℓ) → S.Point → P.carrier}
    (hx : x ∈ S.fixedCochains P.rep) :
    (fun T z => proj k (x T (j z))) ∈ S'.fixedCochains (Q k).rep := by
  refine ⟨fun T => linearMap_comp_mem_regularMaps (proj k)
    (comp_mem_regularMaps j hL.regular (hx.1 T)), fun g => funext fun T => funext fun z => ?_⟩
  have h := congrFun (congrFun (hx.2 g) T) (j z)
  simp only [formRep, Pi.smul_apply, mapRep_apply] at h ⊢
  rw [← hL.proj_strong, hL.equivariant, ← map_smul, h]

/-- The restriction to a level intertwines the torus and the parity. -/
theorem restrict_fixedAction (k : ℕ) (x : S.fixedCochains P.rep) (u : ScaledTorus n ℓ × ℤˣ) :
    ((Q k).fixedAction u
        ⟨fun T z => proj k (x.1 T (j z)), hL.restrict_mem_fixedCochains k x.2⟩).1 =
      fun T z => proj k ((P.fixedAction u x).1 T (j z)) := by
  obtain ⟨s, e⟩ := u
  have hs : ∀ w, (Q k).rep (torusIncl G n ℓ s) (proj k w) = proj k (P.rep (torusIncl G n ℓ s) w) :=
    fun w => (hL.proj_strong k ((1 : G), s) w).symm
  funext T z
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [(Q k).fixedAction_one_right, P.fixedAction_one_right]
    simp only [formsAction_apply, Pi.smul_apply, mapRep_apply]
    rw [hs, hL.equivariant, map_smul]
  · rw [(Q k).fixedAction_neg_one, P.fixedAction_neg_one]
    simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, Forms.totalSign]
    rw [← hL.proj_sign_eq, ← hL.equivariant, map_smul, map_smul, hs, map_smul, map_smul]

variable (γ : StrongSection S) {Z : SubMulAction (EquivGroup G n ℓ) S.Point}
  (hP : IsRelativePresentation S ⊤ Z row) (hjZ : ∀ z, z ∈ Z ↔ ∃ z', j z' = z)

include γ in
/-- Every fixed cochain of a level is the restriction of one of that level without positive
monomials. -/
theorem exists_restrict_eq (k : ℕ) {x' : Finset (Root n ℓ) → S'.Point → (Q k).carrier}
    (hx' : x' ∈ S'.fixedCochains (Q k).rep) :
    ∃ x ∈ S.fixedCochains P.rep, (∀ T z, π k (x T z) = x T z) ∧
      (∀ T z, degreePart Φ 0 (x T z) = x T z) ∧ ∀ T z, proj k (x T (j z)) = x' T z := by
  have hlift : ∀ T, ∃ y ∈ regularMaps S.ring (Q k).carrier, ∀ z, y (j z) = x' T z := fun T => by
    refine regularMaps_induction (P := fun f => ∃ y ∈ regularMaps S.ring (Q k).carrier,
      ∀ z, y (j z) = f z) (hx'.1 T) (fun a ha v => ?_) ?_
    · obtain ⟨b, hb, hba⟩ := hL.lift a ha
      exact ⟨_, smul_vec_mem_regularMaps hb v, fun z => by simp [hba z]⟩
    · rintro f g ⟨y, hy, hyf⟩ ⟨y', hy', hyg⟩
      exact ⟨y + y', add_mem hy hy', fun z => by simp [hyf z, hyg z]⟩
  choose y hy hyj using hlift
  have hfr : ∀ z, γ.frame z = strongIncl G n ℓ (γ.toFun z, 1, 1) := fun z =>
    (strongIncl_left (γ.toFun z)).symm
  refine ⟨fun T z => P.rep (γ.frame z) (incl k (y T (γ.frameInv z • z))),
    IsKoszulQuotient.frame_mem_fixedCochains γ (u := fun T z => incl k (y T (γ.frameInv z • z)))
      (fun T => linearMap_comp_mem_regularMaps (incl k) ?_)
      (fun g T z => by rw [γ.frameInv_smul_translate]),
    fun T z => ?_, fun T z => ?_, fun T z => ?_⟩
  · exact regularMaps_induction (P := fun f => f ∈ regularMaps S.ring (Q k).carrier)
      (IsKoszulQuotient.slice_mem γ (hy T)) (fun a ha v => smul_vec_mem_regularMaps ha.1 v)
      fun f g hf hg => add_mem hf hg
  · show π k (P.rep _ _) = P.rep _ _
    rw [hL.proj_rep, hL.proj_incl_self]
  · show degreePart Φ 0 (P.rep _ _) = P.rep _ _
    rw [hfr, hL.graded, hL.degree_incl]
  · have h := congrFun (congrFun (hx'.2 (γ.toFun (j z))) T) z
    simp only [formRep, Pi.smul_apply, mapRep_apply, strongIncl_left, monomialWeight_left,
      Units.val_one, one_smul] at h
    show proj k (P.rep _ _) = _
    rw [← hL.incl_rep, hL.proj_incl, ← hL.equivariant, hyj,
      show γ.frameInv (j z) = (((γ.toFun (j z), 1, 1) : EquivGroup G n ℓ))⁻¹ by
        simp [StrongSection.frameInv]]
    exact h

include γ hP in
/-- The lowering part is exact in a level on the cycles that the bottom on the subset kills. -/
theorem exists_primitive {k : ℕ} {x : Finset (Root n ℓ) → S.Point → P.carrier}
    (hx : x ∈ S.fixedCochains P.rep) (hk : ∀ T z, π k (x T z) = x T z)
    (hcyc : ∀ T z, contractionAt Φ (fun a => (row a : S.Point → ℂ) z) (x T z) = 0)
    (hbot : ∀ T, ∀ z ∈ Z, componentAt Φ ∅ (x T z) = 0) :
    ∃ y ∈ S.fixedCochains P.rep,
      ∀ T z, π k (P.total (fun U w => π (k + 1) (y U w)) T z) = x T z := by
  classical
  have hrow : ∀ z : S.Point, (fun a => (row a : S.Point → ℂ) (γ.frameInv z • z)) =
      fun a => (row a : S.Point → ℂ) z := fun z => funext fun a => (row a).2.2 _ z
  let g : Finset (Root n ℓ) → Finset ι → S.Point → V :=
    fun T A z => componentAt Φ A (x T (γ.frameInv z • z))
  have hex : ∀ T i, ∃ y : Finset ι → S.Point → V, (∀ A, y A ∈ regularMaps S.leftInvariants V) ∧
      (∀ A, A.card ≠ i + 1 → y A = 0) ∧ ∀ z A', A'.card = i → KoszulForms.contraction
        (fun a => (row a : S.Point → ℂ) z) Finset.univ (fun A => y A z) A' = g T A' z := by
    intro T i
    refine (exists_contraction_eq_of_presentation hP (j := i)
      (fun A => if A.card = i then g T A else 0) (fun A => ?_) (fun A hA => if_neg hA)
      (fun h0 z hz => ?_) fun h0 z A' hA' => ?_).imp fun y h =>
        ⟨h.1, h.2.1, fun z A' hA' => (h.2.2 z A' hA').trans (by rw [if_pos hA'])⟩
    · split_ifs
      · exact linearMap_comp_mem_regularMaps (componentAt Φ A)
          (IsKoszulQuotient.slice_mem γ (hx.1 T))
      · exact zero_mem _
    · rw [if_pos (by simp [h0])]
      exact hbot T _ (Z.smul_mem (γ.frameInv z) hz)
    · have h := congrArg (componentAt Φ A') (hcyc T (γ.frameInv z • z))
      rw [componentAt_contractionAt, map_zero, hrow] at h
      rw [← h, KoszulForms.contraction_apply, KoszulForms.contraction_apply]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [if_pos (by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 ha).2]
        exact hA')]
  choose y hy hysupp hyc using hex
  let Y : Finset (Root n ℓ) → Finset ι → S.Point → V :=
    fun T A => if A.card = 0 then 0 else y T (A.card - 1) A
  have hY : ∀ T A, Y T A ∈ regularMaps S.leftInvariants V := fun T A => by
    simp only [Y]
    split_ifs
    exacts [zero_mem _, hy T _ A]
  have hYc : ∀ T z A', KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z) Finset.univ
      (fun A => Y T A z) A' = g T A' z := fun T z A' => by
    rw [← hyc T A'.card z A' rfl, KoszulForms.contraction_apply, KoszulForms.contraction_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Y]
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 ha).2, if_neg (by omega),
      Nat.add_sub_cancel]
  let u : Finset (Root n ℓ) → S.Point → P.carrier := fun T z =>
    (-1 : ℂ) ^ T.card • ∑ A, monomialAt Φ A (Y T A z)
  have hu : u ∈ S.cochains P.carrier := fun T => by
    refine Submodule.smul_mem _ _ ?_
    rw [show (fun z => ∑ A, monomialAt Φ A (Y T A z)) =
      ∑ A, fun z => monomialAt Φ A (Y T A z) from funext fun z => by rw [Finset.sum_apply]]
    refine Submodule.sum_mem _ fun A _ => linearMap_comp_mem_regularMaps (monomialAt Φ A) ?_
    exact regularMaps_induction (P := fun f => f ∈ regularMaps S.ring V) (hY T A)
      (fun a ha v => smul_vec_mem_regularMaps ha.1 v) fun f g hf hg => add_mem hf hg
  have hconst : ∀ (g : G) T A z, Y T A (((g, 1, 1) : EquivGroup G n ℓ) • z) = Y T A z :=
    fun g T A z => regularMaps_induction
      (P := fun f => f (((g, 1, 1) : EquivGroup G n ℓ) • z) = f z)
      (hY T A) (fun a ha v => by simp [ha.2]) fun a b ha hb => by simp [ha, hb]
  have hinv : ∀ (g : G) T z, u T (((g, 1, 1) : EquivGroup G n ℓ) • z) = u T z := fun g T z => by
    simp only [u, hconst]
  have hF := IsKoszulQuotient.frame_mem_fixedCochains (P := P) γ hu hinv
  have hT := hL.proj_mem_fixedCochains k
    (P.total_mem_fixedCochains (hL.proj_mem_fixedCochains (k + 1) hF))
  refine ⟨_, hF, fun T z => ?_⟩
  rw [← IsKoszulQuotient.frame_slice γ hT T z, ← IsKoszulQuotient.frame_slice γ hx T z]
  refine congrArg (P.rep (γ.frame z)) ?_
  set z₀ := γ.frameInv z • z
  have hz₀ : γ.frame z₀ = 1 := by
    refine Prod.ext ?_ rfl
    simp [z₀, StrongSection.frame, StrongSection.frameInv, γ.equivariant]
  rw [hL.proj_total le_rfl hF.1, if_pos rfl, hz₀, map_one, Module.End.one_apply,
    ← hL.proj_contractionAt]
  have he : contractionAt Φ (fun a => (row a : S.Point → ℂ) z₀) (u T z₀) =
      (-1 : ℂ) ^ T.card • x T z₀ := IsKoszulQuotient.ext_componentAt (Φ := Φ) fun A' => by
    rw [componentAt_contractionAt, map_smul]
    have hc : (fun A => componentAt Φ A (u T z₀)) = (-1 : ℂ) ^ T.card • fun A => Y T A z₀ :=
      funext fun A => by
        simp only [u, map_smul, map_sum, Pi.smul_apply]
        rw [Finset.sum_eq_single A
          (fun B _ hB => OblomkovRozansky.componentAt_monomialAt_of_ne Φ hB.symm _) (by simp),
          OblomkovRozansky.componentAt_monomialAt_self]
    rw [hc, map_smul, Pi.smul_apply, hYc]
    refine congrArg _ ?_
    show componentAt Φ A' (x T (γ.frameInv z₀ • z₀)) = _
    rw [show γ.frameInv z₀ = 1 by
      refine Prod.ext ?_ rfl
      simp [z₀, StrongSection.frameInv, γ.equivariant], one_smul]
  rw [he, map_smul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, hk]

/-- In a level, values on the image of `j` without positive monomials commute with the total
operators. -/
theorem incl_total (k : ℕ) {x : Finset (Root n ℓ) → S.Point → P.carrier}
    {v : Finset (Root n ℓ) → S'.Point → (Q k).carrier} (hx : x ∈ S.cochains P.carrier)
    (hxv : ∀ T z, x T (j z) = incl k (v T z)) (hv : v ∈ S'.cochains (Q k).carrier)
    (T : Finset (Root n ℓ)) (z : S'.Point) :
    π k (P.total x T (j z)) = incl k ((Q k).total v T z) := by
  have hlie : ∀ (a : Root n ℓ) T z, incl k (S'.lie (Q k).rep a (v T) z) =
      S.lie P.rep a (x T) (j z) := fun a T z => by
    let L : (S.Point → P.carrier) →ₗ[ℂ] S'.Point → P.carrier :=
      LinearMap.funLeft ℂ P.carrier j
    let L' : (S'.Point → (Q k).carrier) →ₗ[ℂ] S'.Point → P.carrier :=
      LinearMap.pi fun z => incl k ∘ₗ LinearMap.proj z
    refine congrFun ((curveDeriv_linearMap L' (curve_mem (Q k).rational a (hv T))).symm.trans
      (Eq.trans ?_ (curveDeriv_linearMap L (curve_mem P.rational a (hx T))))) z
    refine congrArg curveDeriv (funext fun t => funext fun z => ?_)
    show incl k ((Q k).rep (rootSubgroup a t) (v T ((rootSubgroup a t)⁻¹ • z))) =
      P.rep (rootSubgroup a t) (x T ((rootSubgroup a t)⁻¹ • j z))
    rw [hL.incl_rep, ← hL.equivariant, hxv]
  show π k (S.ceOn P.rep Finset.univ x T (j z) + S.act P.sign P.sign P.diff x T (j z)) =
    incl k (S'.ceOn (Q k).rep Finset.univ v T z + S'.act (Q k).sign (Q k).sign (Q k).diff v T z)
  rw [map_add, map_add]
  congr 1
  · have h : S.ceOn P.rep Finset.univ x T (j z) =
        incl k (S'.ceOn (Q k).rep Finset.univ v T z) := by
      simp only [ceOn, Finset.sum_apply, Pi.sub_apply, map_sum, map_sub, Forms.ext_apply,
        bracketForm, Forms.int, lieForm, ← hlie, hxv, apply_ite (DFunLike.coe (incl k)),
        map_zero, map_smul]
    rw [h, hL.proj_incl_self]
  · simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_apply,
      P.homogeneous.conjParity_pow P.sign_sign, (Q k).homogeneous.conjParity_pow (Q k).sign_sign,
      LinearMap.smul_apply, hxv, ← hL.incl_diff]

include γ hP hjZ in
/-- **The homology is that of the one level which is not acyclic** in the weights next to `d`. -/
theorem nonempty_homology {κ : Type} [Fintype κ] [LinearOrder κ] (φ : S.CoverFamily κ) {k₀ : ℕ}
    (d : ScaledTorus n ℓ × ℤˣ →* ℂˣ)
    (hac : ∀ k < m, k ≠ k₀ → ∀ i : ℤ, Subsingleton
      (((Q k).cechModule (φ.along j hL.equivariant hL.regular)).Homology Finset.univ
        (d * degreeCharacter n ℓ (-1) ^ i))) :
    Nonempty ((P.cechModule φ).Homology Finset.univ d ≃ₗ[ℂ]
      ((Q k₀).cechModule (φ.along j hL.equivariant hL.regular)).Homology Finset.univ d) := by
  let M : WeightedModule φ.signedWeight (degreeCharacter n ℓ (-1)) := P.cechModule φ
  let L : ℕ → WeightedModule φ.signedWeight (degreeCharacter n ℓ (-1)) :=
    fun k => (Q k).cechModule (φ.along j hL.equivariant hL.regular)
  let e : ℕ → Module.End (MvPolynomial κ ℂ) M.carrier := fun k =>
    { toFun := fun x => ⟨fun T z => π k (x.1 T z), hL.proj_mem_fixedCochains k x.2⟩
      map_add' := fun x y => Subtype.ext (funext fun T => funext fun z => map_add _ _ _)
      map_smul' := fun p x => Subtype.ext (funext fun T => funext fun z =>
        map_smul (π k) _ (x.1 T z)) }
  let q : ∀ k, M.carrier →ₗ[MvPolynomial κ ℂ] (L k).carrier := fun k =>
    { toFun := fun x => ⟨fun T z => proj k (x.1 T (j z)), hL.restrict_mem_fixedCochains k x.2⟩
      map_add' := fun x y => Subtype.ext (funext fun T => funext fun z => map_add (proj k) _ _)
      map_smul' := fun p x => Subtype.ext (funext fun T => funext fun z => by
        show proj k ((φ.eval p : S.Point → ℂ) (j z) • x.1 T (j z)) =
          ((φ.along j hL.equivariant hL.regular).eval p : S'.Point → ℂ) z •
            proj k (x.1 T (j z))
        rw [map_smul, CoverFamily.eval_along]) }
  have hsum : ∀ (s : Finset ℕ) (x : M.carrier) T z,
      ((∑ i ∈ s, e i) x).1 T z = ∑ i ∈ s, π i (x.1 T z) := fun s x T z => by
    rw [LinearMap.sum_apply]
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  have hval : ∀ {k} {x : M.carrier}, e k x = x → ∀ T z, π k (x.1 T z) = x.1 T z :=
    fun hx T z => congrFun (congrFun (congrArg Subtype.val hx) T) z
  have hcycle : ∀ {k} {x : M.carrier}, e k x = x →
      (∀ i < k, e i (M.differential x) = 0) →
      ∀ T z, contractionAt Φ (fun a => (row a : S.Point → ℂ) z) (x.1 T z) = 0 := by
    intro k x hx hd T z
    cases k with
    | zero =>
      refine contractionAt_eq_zero Φ _ ?_
      rw [← hval hx T z, hL.bottom]
    | succ k =>
      have h := congrFun (congrFun (congrArg Subtype.val (hd k (Nat.lt_succ_self k))) T) z
      change π k (P.total x.1 T z) = 0 at h
      rw [show x.1 = fun U w => π (k + 1) (x.1 U w) from
        funext fun U => funext fun w => (hval hx U w).symm, hL.proj_total le_rfl x.2.1,
        if_pos rfl, hval hx] at h
      exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
  have hprim : ∀ {k} {x : M.carrier}, e k x = x → (∀ i < k, e i (M.differential x) = 0) →
      q k x = 0 → ∃ y, e k (M.differential (e (k + 1) y)) = x := by
    intro k x hx hd hq
    obtain ⟨y, hy, hyx⟩ := hL.exists_primitive γ hP x.2 (hval hx) (hcycle hx hd) fun T z hz => by
      obtain ⟨z', rfl⟩ := (hjZ z).1 hz
      have h : proj k (x.1 T (j z')) = 0 := congrFun (congrFun (congrArg Subtype.val hq) T) z'
      have h' := congrArg (componentAt Φ ∅) (hL.incl_proj k (x.1 T (j z')))
      rwa [h, map_zero, map_zero, OblomkovRozansky.componentAt_degreePart, if_pos (by simp),
        hval hx, eq_comm] at h'
    exact ⟨⟨y, hy⟩, Subtype.ext (funext fun T => funext fun z => hyx T z)⟩
  have hboundary : ∀ k (x : M.carrier) T z',
      π k ((M.differential (e (k + 1) x)).1 T (j z')) = 0 := fun k x T z' => by
    show π k (P.total (fun U w => π (k + 1) (x.1 U w)) T (j z')) = 0
    have hrow : (fun a => (row a : S.Point → ℂ) (j z')) = 0 :=
      funext fun a => hP.vanishes a _ ((hjZ _).2 ⟨z', rfl⟩)
    have h0 : contractionAt Φ (0 : ι → ℂ) (π (k + 1) (x.1 T (j z'))) = 0 :=
      IsKoszulQuotient.ext_componentAt (Φ := Φ) fun A => by
        rw [componentAt_contractionAt, KoszulForms.contraction_apply, map_zero]
        exact Finset.sum_eq_zero fun a _ => by simp
    rw [hL.proj_total le_rfl x.2.1, if_pos rfl, hrow, h0, smul_zero]
  have hlevels : WeightedModule.IsLevels e m L q := by
    constructor
    · refine LinearMap.ext fun x => Subtype.ext ?_
      show P.total (P.total x.1) = 0
      rw [show P.total (P.total x.1) = S.potentialMul 0 x.1 from P.total_total _ x.2.1]
      funext T z
      simp [potentialMul]
    · refine LinearMap.ext fun x => Subtype.ext (funext fun T => funext fun z => ?_)
      rw [hsum]
      exact hL.sum_eq _
    · intro i k
      refine LinearMap.ext fun x => Subtype.ext (funext fun T => funext fun z => ?_)
      show π i (π k (x.1 T z)) = _
      rw [hL.orthogonal]
      split_ifs <;> rfl
    · intro k hk
      refine LinearMap.ext fun x => Subtype.ext (funext fun T => funext fun z => ?_)
      show π k (x.1 T z) = 0
      rw [hL.eq_zero k hk]
      rfl
    · rintro k ⟨s, u⟩ (x : S.fixedCochains P.rep)
      refine Subtype.ext (funext fun T => funext fun z => ?_)
      show π k ((P.fixedAction (s, u) x).1 T z) =
        (P.fixedAction (s, u) ⟨fun T z => π k (x.1 T z), hL.proj_mem_fixedCochains k x.2⟩).1 T z
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [P.fixedAction_one_right, P.fixedAction_one_right]
        simp only [formsAction_apply, Pi.smul_apply, mapRep_apply]
        rw [map_smul, hL.proj_rep]
      · rw [P.fixedAction_neg_one, P.fixedAction_neg_one]
        simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, Forms.totalSign]
        simp only [map_smul, hL.proj_rep, hL.proj_sign]
    · intro i k hik
      refine LinearMap.ext fun x => Subtype.ext (funext fun T => funext fun z => ?_)
      show π k (P.total (fun U w => π i (x.1 U w)) T z) = 0
      rw [hL.proj_total hik.le x.2.1, if_neg hik.ne]
    · intro k x
      exact Subtype.ext (funext fun T => funext fun z => hL.proj_proj k _)
    · rintro k u (x : S.fixedCochains P.rep)
      exact Subtype.ext (hL.restrict_fixedAction k x u)
    · intro k x
      refine Subtype.ext (funext fun T => funext fun z' => ?_)
      show proj k ((M.differential (e (k + 1) x)).1 T (j z')) = 0
      rw [← hL.proj_proj, hboundary, map_zero]
    · exact fun k x hx hd hq => hprim hx hd hq
    · intro k y
      obtain ⟨x, hx, hxk, hx0, hxy⟩ := hL.exists_restrict_eq γ k y.2
      refine ⟨⟨x, hx⟩, Subtype.ext (funext fun T => funext fun z => hxk T z), fun i hi => ?_,
        Subtype.ext (funext fun T => funext fun z => hxy T z)⟩
      refine Subtype.ext (funext fun T => funext fun z => ?_)
      show π i (P.total x T z) = 0
      rw [show x = fun U w => π k (x U w) from funext fun U => funext fun w => (hxk U w).symm,
        hL.proj_total (by omega) hx.1]
      split_ifs
      · rw [hxk, contractionAt_eq_zero Φ _ (hx0 T z), smul_zero]
      · rfl
    · intro k x hx hd
      obtain ⟨x₀, hx₀, hxk, hx0, hxy⟩ := hL.exists_restrict_eq γ k (q k x).2
      let x₁ : M.carrier := ⟨x₀, hx₀⟩
      have hk₁ : e k x₁ = x₁ := Subtype.ext (funext fun T => funext fun z => hxk T z)
      have hd₁ : ∀ i < k, e i (M.differential x₁) = 0 := fun i hi => by
        refine Subtype.ext (funext fun T => funext fun z => ?_)
        show π i (P.total x₀ T z) = 0
        rw [show x₀ = fun U w => π k (x₀ U w) from funext fun U => funext fun w => (hxk U w).symm,
          hL.proj_total (by omega) hx₀.1]
        split_ifs
        · rw [hxk, contractionAt_eq_zero Φ _ (hx0 T z), smul_zero]
        · rfl
      obtain ⟨y, hy⟩ := hprim (x := x - x₁) (by rw [map_sub, hx, hk₁])
        (fun i hi => by rw [map_sub, map_sub, hd i hi, hd₁ i hi, sub_self])
        (by rw [map_sub, sub_eq_zero]
            exact Subtype.ext (funext fun T => funext fun z => (hxy T z).symm))
      have hj : ∀ T z, x.1 T (j z) = incl k ((q k x).1 T z) := fun T z => by
        have h : x.1 T (j z) - x₀ T (j z) = 0 :=
          (congrFun (congrFun (congrArg Subtype.val hy) T) (j z)).symm.trans (hboundary k y T z)
        rw [sub_eq_zero.1 h, ← hxy, hL.incl_proj, hxk, hx0]
      refine Subtype.ext (funext fun T => funext fun z => ?_)
      show proj k (P.total x.1 T (j z)) = (Q k).total (q k x).1 T z
      rw [← hL.proj_proj, hL.incl_total k x.2.1 hj (q k x).2.1, hL.proj_incl]
  exact hlevels.nonempty_homology_equiv (I := Finset.univ) d hac

end IsKoszulLevels

end MatrixFactorization

end
