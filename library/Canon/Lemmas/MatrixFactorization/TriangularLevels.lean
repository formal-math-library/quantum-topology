/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.QuotientObj
import Canon.Lemmas.MatrixFactorization.Subquotient
import Canon.Lemmas.MatrixFactorization.WeightedCechLevels
import Canon.Lemmas.OblomkovRozansky.FactorisationCech
import Canon.MatrixFactorization.Equivariant.PotentialEq

/-!
# The levels of a triangular factorisation

Let the space of a factorisation of zero have a finite grading preserved by the strong group and
the parity that neither the group nor the operators lower.  Each level is then a factorisation,
and when all of them but one are acyclic the Čech homology is that of this one.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.IsTriangularLevels`: the hypotheses.
* `MatrixFactorization.IsTriangularLevels.levelObj`: the factorisation of one level.

## Main results

* `MatrixFactorization.IsTriangularLevels.nonempty_homology`: the homology of the one level.
-/

noncomputable section

open LocalizedCech

namespace MatrixFactorization

open BorelSpace EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- A linear map of the values commuting with `G` carries fixed cochains to fixed cochains. -/
theorem linearMap_mem_fixedCochains {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
    {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} (L : W →ₗ[ℂ] W')
    (hL : ∀ g : G, ∀ w, L (ρ (g, 1, 1) w) = ρ' (g, 1, 1) (L w))
    {x : Finset (Root n ℓ) → S.Point → W} (hx : x ∈ S.fixedCochains ρ) :
    (fun T z => L (x T z)) ∈ S.fixedCochains ρ' := by
  refine ⟨fun T => linearMap_comp_mem_regularMaps L (hx.1 T), fun g => ?_⟩
  funext T z
  have h := congrFun (congrFun (hx.2 g) T) z
  simp only [formRep, Pi.smul_apply, mapRep_apply, strongIncl_left] at h ⊢
  rw [← hL, ← map_smul, h]

/-- A linear map of the values commuting with the torus and the parity commutes with the actions on
the fixed cochains. -/
theorem linearMap_fixedAction {F F' : S.Point → ℂ} {P : MixedFactorization S F}
    {Q : MixedFactorization S F'} (L : P.carrier →ₗ[ℂ] Q.carrier)
    (hrep : ∀ s w, L (P.rep (torusIncl G n ℓ s) w) = Q.rep (torusIncl G n ℓ s) (L w))
    (hsign : ∀ w, L (P.sign w) = Q.sign (L w)) (x : S.fixedCochains P.rep)
    (hx : (fun T z => L (x.1 T z)) ∈ S.fixedCochains Q.rep) (u : ScaledTorus n ℓ × ℤˣ) :
    (Q.fixedAction u ⟨_, hx⟩).1 = fun T z => L ((P.fixedAction u x).1 T z) := by
  obtain ⟨s, e⟩ := u
  funext T z
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [Q.fixedAction_one_right, P.fixedAction_one_right]
    simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, map_smul, hrep]
  · rw [Q.fixedAction_neg_one, P.fixedAction_neg_one]
    simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, Forms.totalSign, map_smul, hrep,
      hsign]

/-- A grading `π` in the degrees below `m` that nothing lowers. -/
structure IsTriangularLevels (P : MixedFactorization S (0 : S.Point → ℂ))
    (π : ℕ → P.carrier →ₗ[ℂ] P.carrier) (m : ℕ) : Prop where
  sum_eq : ∀ w, ∑ k ∈ Finset.range m, π k w = w
  orthogonal : ∀ i k w, π i (π k w) = if i = k then π i w else 0
  eq_zero : ∀ k, m ≤ k → π k = 0
  proj_strong : ∀ s k w,
    π k (P.rep (strongIncl G n ℓ s) w) = P.rep (strongIncl G n ℓ s) (π k w)
  proj_sign : ∀ k w, π k (P.sign w) = P.sign (π k w)
  rep_lower : ∀ h i k, k < i → ∀ w, π k (P.rep h (π i w)) = 0
  diff_lower : ∀ T z i k, k < i → ∀ w, π k (P.diff T z (π i w)) = 0

namespace IsTriangularLevels

variable {P : MixedFactorization S (0 : S.Point → ℂ)}
  {π : ℕ → P.carrier →ₗ[ℂ] P.carrier} {m : ℕ} (hP : IsTriangularLevels P π m)

/-- The elements in the degrees at least `k`. -/
def levelsAbove (π : ℕ → P.carrier →ₗ[ℂ] P.carrier) (k : ℕ) : Submodule ℂ P.carrier :=
  ⨅ i, ⨅ _ : i < k, LinearMap.ker (π i)

theorem mem_levelsAbove {k : ℕ} {w : P.carrier} :
    w ∈ levelsAbove π k ↔ ∀ i < k, π i w = 0 := by
  simp [levelsAbove]

/-- The component in a degree, on the subquotient. -/
def levelMap (π : ℕ → P.carrier →ₗ[ℂ] P.carrier) (k : ℕ) :
    (levelsAbove π k ⧸ withinCarrier (levelsAbove π k) (levelsAbove π (k + 1))) →ₗ[ℂ]
      LinearMap.range (π k) :=
  (withinCarrier (levelsAbove π k) (levelsAbove π (k + 1))).liftQ
    ((π k).rangeRestrict ∘ₗ (levelsAbove π k).subtype)
    fun _ ha => LinearMap.mem_ker.2 (Subtype.ext (mem_levelsAbove.1 ha k k.lt_succ_self))

theorem coe_rangeRestrict (k : ℕ) (w : P.carrier) : ((π k).rangeRestrict w : P.carrier) = π k w :=
  rfl

include hP

theorem proj_mem_levelsAbove {i k : ℕ} (h : k ≤ i) (w : P.carrier) : π i w ∈ levelsAbove π k :=
  mem_levelsAbove.2 fun j hj => by rw [hP.orthogonal, if_neg (by omega)]

theorem map_mem_levelsAbove {L : P.carrier →ₗ[ℂ] P.carrier}
    (hL : ∀ i k, k < i → ∀ w, π k (L (π i w)) = 0) {k : ℕ} {w : P.carrier}
    (hw : w ∈ levelsAbove π k) : L w ∈ levelsAbove π k :=
  mem_levelsAbove.2 fun j hj => by
    rw [← hP.sum_eq w, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases lt_or_ge j i with h | h
    · exact hL i j h w
    · rw [mem_levelsAbove.1 hw i (by omega), map_zero, map_zero]

theorem sign_lower (i k : ℕ) (h : k < i) (w : P.carrier) : π k (P.sign (π i w)) = 0 := by
  rw [hP.proj_sign, hP.orthogonal, if_neg h.ne, map_zero]

theorem isStableAlong (k : ℕ) : P.IsStableAlong (id : S.Point → S.Point) (levelsAbove π k) :=
  ⟨fun g _ hw => hP.map_mem_levelsAbove (hP.rep_lower g) hw,
    fun _ hw => hP.map_mem_levelsAbove hP.sign_lower hw,
    fun T z _ hw => hP.map_mem_levelsAbove (hP.diff_lower T z) hw⟩

theorem levelMap_surjective (k : ℕ) : Function.Surjective (levelMap π k) := by
  rintro ⟨_, w, rfl⟩
  refine ⟨Submodule.Quotient.mk ⟨π k w, hP.proj_mem_levelsAbove le_rfl w⟩, Subtype.ext ?_⟩
  show π k (π k w) = π k w
  rw [hP.orthogonal, if_pos rfl]

omit hP in
theorem levelMap_map_eq_zero {k : ℕ}
    (L : (levelsAbove π k ⧸ withinCarrier (levelsAbove π k) (levelsAbove π (k + 1))) →ₗ[ℂ]
      (levelsAbove π k ⧸ withinCarrier (levelsAbove π k) (levelsAbove π (k + 1))))
    {q : levelsAbove π k ⧸ withinCarrier (levelsAbove π k) (levelsAbove π (k + 1))}
    (h : levelMap π k q = 0) : levelMap π k (L q) = 0 := by
  have hq : q = 0 := by
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      refine (Submodule.Quotient.mk_eq_zero _).2 (mem_levelsAbove.2 fun i hi => ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hik | rfl
      · exact mem_levelsAbove.1 a.2 i hik
      · exact congrArg Subtype.val h
  rw [hq, map_zero, map_zero]

/-- The subquotient of one level. -/
abbrev spanObj (k : ℕ) : MixedFactorization S fun z => (0 : S.Point → ℂ) (id z) :=
  subquotient (j := id) (fun _ _ => rfl) (fun _ ha => ha) (hP.isStableAlong k)
    (hP.isStableAlong (k + 1))

/-- **The factorisation of one level.** -/
def levelObj (k : ℕ) : MixedFactorization S (0 : S.Point → ℂ) :=
  ofPotentialEqObj (fun _ => rfl)
    ((hP.spanObj k).quotientObj (π := levelMap π k) (hP.levelMap_surjective k)
      (fun h _ hq => levelMap_map_eq_zero ((hP.spanObj k).rep h) hq)
      (fun _ hq => levelMap_map_eq_zero (hP.spanObj k).sign hq)
      (fun T z _ hq => levelMap_map_eq_zero ((hP.spanObj k).diff T z) hq))

theorem range_proj {k : ℕ} (v : LinearMap.range (π k)) : π k v.1 = v.1 := by
  obtain ⟨_, w, rfl⟩ := v
  show π k (π k w) = π k w
  rw [hP.orthogonal, if_pos rfl]

theorem levelMap_incl (k : ℕ) (v : LinearMap.range (π k)) :
    levelMap π k (Submodule.Quotient.mk
      ⟨v.1, hP.range_proj v ▸ hP.proj_mem_levelsAbove le_rfl v.1⟩) = v :=
  Subtype.ext (hP.range_proj v)

theorem levelObj_rep (k : ℕ) (h : EquivGroup G n ℓ) (v : LinearMap.range (π k)) :
    (hP.levelObj k).rep h v = (π k).rangeRestrict (P.rep h v.1) := by
  conv_lhs => rw [← hP.levelMap_incl k v]
  exact (hP.spanObj k).quotientObj_rep (π := levelMap π k) (hP.levelMap_surjective k)
    (fun g _ hq => levelMap_map_eq_zero ((hP.spanObj k).rep g) hq)
    (fun _ hq => levelMap_map_eq_zero (hP.spanObj k).sign hq)
    (fun U y _ hq => levelMap_map_eq_zero ((hP.spanObj k).diff U y) hq) h _

theorem levelObj_sign (k : ℕ) (v : LinearMap.range (π k)) :
    (hP.levelObj k).sign v = (π k).rangeRestrict (P.sign v.1) := by
  conv_lhs => rw [← hP.levelMap_incl k v]
  exact (hP.spanObj k).quotientObj_sign (π := levelMap π k) (hP.levelMap_surjective k)
    (fun g _ hq => levelMap_map_eq_zero ((hP.spanObj k).rep g) hq)
    (fun _ hq => levelMap_map_eq_zero (hP.spanObj k).sign hq)
    (fun U y _ hq => levelMap_map_eq_zero ((hP.spanObj k).diff U y) hq) _

theorem levelObj_diff (k : ℕ) (T : Finset (Root n ℓ)) (z : S.Point) (v : LinearMap.range (π k)) :
    (hP.levelObj k).diff T z v = (π k).rangeRestrict (P.diff T z v.1) := by
  conv_lhs => rw [← hP.levelMap_incl k v]
  exact (hP.spanObj k).quotientObj_diff (π := levelMap π k) (hP.levelMap_surjective k)
    (fun g _ hq => levelMap_map_eq_zero ((hP.spanObj k).rep g) hq)
    (fun _ hq => levelMap_map_eq_zero (hP.spanObj k).sign hq)
    (fun U y _ hq => levelMap_map_eq_zero ((hP.spanObj k).diff U y) hq) T z _

/-! ### The cochains of a level -/

theorem proj_left (g : G) (k : ℕ) (w : P.carrier) :
    π k (P.rep ((g, 1, 1) : EquivGroup G n ℓ) w) =
      P.rep ((g, 1, 1) : EquivGroup G n ℓ) (π k w) := by
  rw [← strongIncl_left (n := n) (ℓ := ℓ) g, hP.proj_strong]

theorem restrict_mem_fixedCochains (k : ℕ) {x : Finset (Root n ℓ) → S.Point → P.carrier}
    (hx : x ∈ S.fixedCochains P.rep) :
    (fun T z => (π k).rangeRestrict (x T z)) ∈ S.fixedCochains (hP.levelObj k).rep :=
  linearMap_mem_fixedCochains (ρ' := (hP.levelObj k).rep) (π k).rangeRestrict (fun g w => by
    refine Eq.trans (Subtype.ext ?_) (hP.levelObj_rep k _ _).symm
    show π k (P.rep _ w) = π k (P.rep _ (π k w))
    rw [hP.proj_left, hP.proj_left, hP.orthogonal, if_pos rfl]) hx

theorem incl_mem_fixedCochains {k : ℕ} {y : Finset (Root n ℓ) → S.Point → LinearMap.range (π k)}
    (hy : y ∈ S.fixedCochains (hP.levelObj k).rep) :
    (fun T z => (y T z).1) ∈ S.fixedCochains P.rep :=
  linearMap_mem_fixedCochains (ρ := (hP.levelObj k).rep) (LinearMap.range (π k)).subtype
    (fun g v => by
      refine (congrArg Subtype.val (hP.levelObj_rep k _ v)).trans ?_
      exact (hP.proj_left g k _).trans (congrArg _ (hP.range_proj v))) hy

theorem proj_total_eq_zero {i k : ℕ} (hik : k < i)
    {x : Finset (Root n ℓ) → S.Point → P.carrier} (hx : x ∈ S.cochains P.carrier)
    (T : Finset (Root n ℓ)) (z : S.Point) :
    π k (P.total (fun U w => π i (x U w)) T z) = 0 :=
  mem_levelsAbove.1 (total_mem_stable (P := P) (j := id) (hP.isStableAlong i) (fun _ _ => rfl)
    (x := fun U w => π i (x U w)) (fun U => linearMap_comp_mem_regularMaps (π i) (hx U))
    (fun _ _ => hP.proj_mem_levelsAbove le_rfl _) T z) k hik

/-- The component in a degree commutes with the total operators on the forms in it. -/
theorem proj_total_eq {k : ℕ} {x : Finset (Root n ℓ) → S.Point → P.carrier}
    (hx : x ∈ S.cochains P.carrier) (hxk : ∀ T z, π k (x T z) = x T z)
    (T : Finset (Root n ℓ)) (z : S.Point) :
    (π k).rangeRestrict (P.total x T z) =
      (hP.levelObj k).total (fun U w => (π k).rangeRestrict (x U w)) T z := by
  have hlie : ∀ (a : Root n ℓ) T z, (π k).rangeRestrict (S.lie P.rep a (x T) z) =
      S.lie (hP.levelObj k).rep a (fun w => (π k).rangeRestrict (x T w)) z := fun a T z => by
    let L : (S.Point → P.carrier) →ₗ[ℂ] S.Point → LinearMap.range (π k) :=
      LinearMap.pi fun z => (π k).rangeRestrict ∘ₗ LinearMap.proj z
    refine congrFun ((curveDeriv_linearMap L (curve_mem P.rational a (hx T))).symm.trans
      (congrArg curveDeriv (funext fun t => funext fun z => ?_))) z
    show (π k).rangeRestrict (P.rep (rootSubgroup a t) (x T ((rootSubgroup a t)⁻¹ • z))) =
      (hP.levelObj k).rep (rootSubgroup a t)
        ((π k).rangeRestrict (x T ((rootSubgroup a t)⁻¹ • z)))
    rw [hP.levelObj_rep]
    exact congrArg _ (congrArg (P.rep _) (hxk _ _).symm)
  show (π k).rangeRestrict (S.ceOn P.rep Finset.univ x T z + S.act P.sign P.sign P.diff x T z) =
    S.ceOn (hP.levelObj k).rep Finset.univ (fun U w => (π k).rangeRestrict (x U w)) T z +
      S.act (hP.levelObj k).sign (hP.levelObj k).sign (hP.levelObj k).diff
        (fun U w => (π k).rangeRestrict (x U w)) T z
  rw [map_add]
  congr 1
  · simp only [ceOn, Finset.sum_apply, Pi.sub_apply, map_sum, map_sub, Forms.ext_apply,
      bracketForm, Forms.int, lieForm, hlie, apply_ite (DFunLike.coe (π k).rangeRestrict),
      map_zero, map_smul]
    rfl
  · simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_apply,
      P.homogeneous.conjParity_pow P.sign_sign,
      (hP.levelObj k).homogeneous.conjParity_pow (hP.levelObj k).sign_sign,
      LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun U _ => congrArg (_ • ·) (congrArg (_ • ·) ?_)
    refine Eq.trans (Subtype.ext ?_) (hP.levelObj_diff k U z _).symm
    show π k (P.diff U z _) = π k (P.diff U z (π k _))
    rw [hxk]

theorem restrict_fixedAction (k : ℕ) (x : S.fixedCochains P.rep) (u : ScaledTorus n ℓ × ℤˣ) :
    ((hP.levelObj k).fixedAction u
        ⟨fun T z => (π k).rangeRestrict (x.1 T z), hP.restrict_mem_fixedCochains k x.2⟩).1 =
      fun T z => (π k).rangeRestrict ((P.fixedAction u x).1 T z) :=
  linearMap_fixedAction (Q := hP.levelObj k) (π k).rangeRestrict
    (fun s w => by
      refine Eq.trans (Subtype.ext ?_) (hP.levelObj_rep k _ _).symm
      have hs : ∀ w, π k (P.rep (torusIncl G n ℓ s) w) = P.rep (torusIncl G n ℓ s) (π k w) :=
        hP.proj_strong ((1 : G), s) k
      show π k (P.rep _ w) = π k (P.rep _ (π k w))
      rw [hs, hs, hP.orthogonal, if_pos rfl])
    (fun w => by
      refine Eq.trans (Subtype.ext ?_) (hP.levelObj_sign k _).symm
      show π k (P.sign w) = π k (P.sign (π k w))
      rw [hP.proj_sign, hP.proj_sign, hP.orthogonal, if_pos rfl]) x _ u

/-- **The homology is that of the one level which is not acyclic** in the weights next to `d`. -/
theorem nonempty_homology {κ : Type} [Fintype κ] [LinearOrder κ] (φ : S.CoverFamily κ) {k₀ : ℕ}
    (d : ScaledTorus n ℓ × ℤˣ →* ℂˣ)
    (hac : ∀ k < m, k ≠ k₀ → ∀ j : ℤ, Subsingleton
      (((hP.levelObj k).cechModule φ).Homology Finset.univ (d * degreeCharacter n ℓ (-1) ^ j))) :
    Nonempty ((P.cechModule φ).Homology Finset.univ d ≃ₗ[ℂ]
      ((hP.levelObj k₀).cechModule φ).Homology Finset.univ d) := by
  let M : WeightedModule φ.signedWeight (degreeCharacter n ℓ (-1)) := P.cechModule φ
  let L : ℕ → WeightedModule φ.signedWeight (degreeCharacter n ℓ (-1)) :=
    fun k => (hP.levelObj k).cechModule φ
  let e : ℕ → Module.End (MvPolynomial κ ℂ) M.carrier := fun k =>
    { toFun := fun x => ⟨fun T z => π k (x.1 T z),
        linearMap_mem_fixedCochains (π k) (fun g => hP.proj_left g k) x.2⟩
      map_add' := fun x y => Subtype.ext (funext fun T => funext fun z => map_add _ _ _)
      map_smul' := fun p x => Subtype.ext (funext fun T => funext fun z =>
        map_smul (π k) _ (x.1 T z)) }
  let q : ∀ k, M.carrier →ₗ[MvPolynomial κ ℂ] (L k).carrier := fun k =>
    { toFun := fun x =>
        ⟨fun T z => (π k).rangeRestrict (x.1 T z), hP.restrict_mem_fixedCochains k x.2⟩
      map_add' := fun x y => Subtype.ext (funext fun T => funext fun z =>
        map_add (π k).rangeRestrict _ _)
      map_smul' := fun p x => Subtype.ext (funext fun T => funext fun z =>
        map_smul (π k).rangeRestrict _ (x.1 T z)) }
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
  have hlevels : WeightedModule.IsLevels e m L q := by
    constructor
    · refine LinearMap.ext fun x => Subtype.ext ?_
      show P.total (P.total x.1) = 0
      rw [show P.total (P.total x.1) = S.potentialMul 0 x.1 from P.total_total _ x.2.1]
      funext T z
      simp [potentialMul]
    · refine LinearMap.ext fun x => Subtype.ext (funext fun T => funext fun z => ?_)
      rw [hsum]
      exact hP.sum_eq _
    · intro i k
      refine LinearMap.ext fun x => Subtype.ext (funext fun T => funext fun z => ?_)
      show π i (π k (x.1 T z)) = _
      rw [hP.orthogonal]
      split_ifs <;> rfl
    · intro k hk
      refine LinearMap.ext fun x => Subtype.ext (funext fun T => funext fun z => ?_)
      show π k (x.1 T z) = 0
      rw [hP.eq_zero k hk]
      rfl
    · rintro k ⟨s, u⟩ (x : S.fixedCochains P.rep)
      refine Subtype.ext (funext fun T => funext fun z => ?_)
      show π k ((P.fixedAction (s, u) x).1 T z) =
        (P.fixedAction (s, u) ⟨fun T z => π k (x.1 T z),
          linearMap_mem_fixedCochains (π k) (fun g => hP.proj_left g k) x.2⟩).1 T z
      have hs : ∀ w, π k (P.rep (torusIncl G n ℓ s) w) =
          P.rep (torusIncl G n ℓ s) (π k w) := hP.proj_strong ((1 : G), s) k
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [P.fixedAction_one_right, P.fixedAction_one_right]
        simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, map_smul, hs]
      · rw [P.fixedAction_neg_one, P.fixedAction_neg_one]
        simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, Forms.totalSign, map_smul, hs,
          hP.proj_sign]
    · intro i k hik
      refine LinearMap.ext fun x => Subtype.ext (funext fun T => funext fun z => ?_)
      exact hP.proj_total_eq_zero (by omega) x.2.1 T z
    · intro k x
      refine Subtype.ext (funext fun T => funext fun z => Subtype.ext ?_)
      show π k (π k (x.1 T z)) = π k (x.1 T z)
      rw [hP.orthogonal, if_pos rfl]
    · rintro k u (x : S.fixedCochains P.rep)
      exact Subtype.ext (hP.restrict_fixedAction k x u)
    · intro k x
      refine Subtype.ext (funext fun T => funext fun z => Subtype.ext ?_)
      exact hP.proj_total_eq_zero k.lt_succ_self x.2.1 T z
    · intro k x hx _ hq
      have hzero : x = 0 := Subtype.ext (funext fun T => funext fun z => by
        rw [← hval hx T z]
        exact congrArg Subtype.val (congrFun (congrFun (congrArg Subtype.val hq) T) z))
      exact ⟨0, by rw [hzero, map_zero, map_zero, map_zero]⟩
    · intro k y
      refine ⟨⟨_, hP.incl_mem_fixedCochains y.2⟩,
        Subtype.ext (funext fun T => funext fun z => hP.range_proj _), fun i hi => ?_,
        Subtype.ext (funext fun T => funext fun z => Subtype.ext (hP.range_proj _))⟩
      refine Subtype.ext (funext fun T => funext fun z => ?_)
      show π i (P.total (fun U w => (y.1 U w).1) T z) = 0
      rw [show (fun U w => (y.1 U w).1) = fun U w => π k (y.1 U w).1 from
        funext fun U => funext fun w => (hP.range_proj _).symm]
      exact hP.proj_total_eq_zero hi
        (fun U => linearMap_comp_mem_regularMaps (LinearMap.range (π k)).subtype (y.2.1 U)) T z
    · intro k x hx _
      exact Subtype.ext (funext fun T => funext fun z => hP.proj_total_eq x.2.1 (hval hx) T z)
  exact hlevels.nonempty_homology_equiv (I := Finset.univ) d hac

end IsTriangularLevels

end MatrixFactorization

end
