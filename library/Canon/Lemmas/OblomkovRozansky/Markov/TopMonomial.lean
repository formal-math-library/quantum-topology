/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.KoszulLevels
import Canon.Lemmas.OblomkovRozansky.LeadingHomotopy
import Canon.Lemmas.OblomkovRozansky.Markov.RowWedge
import Canon.Lemmas.OblomkovRozansky.RationalInvariants
import Canon.Lemmas.OblomkovRozansky.RootOperators

/-!
# The top monomial of the wedge with the coordinates of the fibres

Let the space of a factorisation of zero on the column section be spanned by monomials `θ^A` in
the coordinates `w_c` of its fibres over the thin space.  If the operators raise `|A|` by at most
one, the part at the empty set doing so is a multiple of the wedge with `∑ w_c θ_c`, and the top
monomial is stable with operators that only depend on the point below, then its coefficient is a
factorisation on the thin space with the same Čech homology.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.IsTopMonomial`: the hypotheses.
* `OblomkovRozansky.Markov.IsTopMonomial.thinObj`: the factorisation on the thin space.

## Main results

* `OblomkovRozansky.Markov.IsTopMonomial.nonempty_homology`: the homologies agree.
-/

noncomputable section

open LocalizedCech MvPolynomial
open MatrixFactorization MatrixFactorization.BorelSpace
open MatrixFactorization.Perturbation (FiniteGrading exact_of_leading)

namespace OblomkovRozansky.Markov

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

section TopCoefficient

variable {P : MixedFactorization (columnSection n) (0 : (columnSection n).Point → ℂ)}
  {Φ : P.carrier ≃ₗ[ℂ] (Finset (Fin n) → V)}

theorem monomial_injective : Function.Injective (monomialAt Φ Finset.univ) :=
  Function.LeftInverse.injective (componentAt_monomialAt_self Φ _)

/-- The parity on the coefficient of the top monomial. -/
def thinSign (Φ : P.carrier ≃ₗ[ℂ] (Finset (Fin n) → V)) : V →ₗ[ℂ] V :=
  componentAt Φ Finset.univ ∘ₗ P.sign ∘ₗ monomialAt Φ Finset.univ

/-- The operators on the coefficient of the top monomial. -/
def thinField (Φ : P.carrier ≃ₗ[ℂ] (Finset (Fin n) → V)) : (thinSpace n).Field V V := fun T z =>
  componentAt Φ Finset.univ ∘ₗ P.diff T (liftPoint z 0) ∘ₗ monomialAt Φ Finset.univ

/-- A form on the thin space on the top monomial. -/
def topForm (Φ : P.carrier ≃ₗ[ℂ] (Finset (Fin n) → V)) :
    (Finset (Root (n + 1) 1) → ThinPoint n → V) →ₗ[ℂ]
      Finset (Root (n + 1) 1) → (columnSection n).Point → P.carrier where
  toFun m T y := monomialAt Φ Finset.univ (m T (thinPoint y))
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => map_smul _ _ _

theorem topForm_apply (m : Finset (Root (n + 1) 1) → ThinPoint n → V)
    (T : Finset (Root (n + 1) 1)) (y : (columnSection n).Point) :
    (topForm Φ) m T y = monomialAt Φ Finset.univ (m T (thinPoint y)) :=
  rfl

theorem topForm_injective : Function.Injective (topForm Φ) := fun m m' h =>
  funext fun T => funext fun z => monomial_injective (Φ := Φ) <| by
    have e := congrFun (congrFun h T) (liftPoint z 0)
    rwa [topForm_apply, topForm_apply, thinPoint_liftPoint] at e

theorem topForm_mem_cochains {m : Finset (Root (n + 1) 1) → ThinPoint n → V}
    (hm : m ∈ (thinSpace n).cochains V) : (topForm Φ) m ∈ (columnSection n).cochains P.carrier :=
  fun T => linearMap_comp_mem_regularMaps (monomialAt Φ Finset.univ)
    (comp_mem_regularMaps thinPoint (fun _ ha => ha) (hm T))

end TopCoefficient

/-- The hypotheses of the top monomial on a factorisation whose space is split along the monomials
of the coordinates, with the factor `ε` of the wedge. -/
structure IsTopMonomial
    (P : MixedFactorization (columnSection n) (0 : (columnSection n).Point → ℂ))
    (Φ : P.carrier ≃ₗ[ℂ] (Finset (Fin n) → V)) (ε : ℂ) : Prop where
  ne_zero : ε ≠ 0
  top_torus : ∀ s A v, A ≠ Finset.univ →
    componentAt Φ A (P.rep (strongIncl Unit (n + 1) 1 s) (monomialAt Φ Finset.univ v)) = 0
  top_root : ∀ r t A v, A ≠ Finset.univ →
    componentAt Φ A (P.rep (rootSubgroup r t) (monomialAt Φ Finset.univ v)) = 0
  top_sign : ∀ A v, A ≠ Finset.univ →
    componentAt Φ A (P.sign (monomialAt Φ Finset.univ v)) = 0
  top_diff : ∀ T y A v, A ≠ Finset.univ →
    componentAt Φ A (P.diff T y (monomialAt Φ Finset.univ v)) = 0
  top_thin : ∀ T y y' v, thinPoint y = thinPoint y' →
    componentAt Φ Finset.univ (P.diff T y (monomialAt Φ Finset.univ v)) =
      componentAt Φ Finset.univ (P.diff T y' (monomialAt Φ Finset.univ v))
  root_raise : ∀ r (A A' : Finset (Fin n)) v, A.card + 1 < A'.card →
    curveDeriv (fun t => componentAt Φ A' (P.rep (rootSubgroup r t) (monomialAt Φ A v))) = 0
  diff_raise : ∀ T y (A A' : Finset (Fin n)) v, A.card + 1 < A'.card →
    componentAt Φ A' (P.diff T y (monomialAt Φ A v)) = 0
  lead : ∀ y (A A' : Finset (Fin n)) v, A'.card = A.card + 1 →
    componentAt Φ A' (P.diff ∅ y (monomialAt Φ A v)) =
      ε • ∑ c ∈ Aᶜ, if A' = insert c A then (Forms.shuffle {c} A * rowDifference y c) • v else 0

namespace IsTopMonomial

variable {P : MixedFactorization (columnSection n) (0 : (columnSection n).Point → ℂ)}
  {Φ : P.carrier ≃ₗ[ℂ] (Finset (Fin n) → V)} {ε : ℂ} (hP : IsTopMonomial P Φ ε)
include hP

/-! ### The top monomial is stable -/

omit hP in
theorem eq_monomial_univ {w : P.carrier} (hw : ∀ A ≠ Finset.univ, componentAt Φ A w = 0) :
    monomialAt Φ Finset.univ (componentAt Φ Finset.univ w) = w := by
  conv_rhs => rw [← sum_monomialAt_componentAt Φ w]
  rw [Finset.sum_eq_single Finset.univ (fun A _ hA => by rw [hw A hA, map_zero]) (by simp)]

/-- The group keeps the top monomial. -/
theorem rep_top (h : EquivGroup Unit (n + 1) 1) (v : V) :
    monomialAt Φ Finset.univ (componentAt Φ Finset.univ (P.rep h (monomialAt Φ Finset.univ v))) =
      P.rep h (monomialAt Φ Finset.univ v) := by
  let U : Submodule ℂ P.carrier := LinearMap.range (monomialAt Φ Finset.univ)
  let H : Subgroup (EquivGroup Unit (n + 1) 1) :=
    { carrier := {g | (∀ w ∈ U, P.rep g w ∈ U) ∧ ∀ w ∈ U, P.rep g⁻¹ w ∈ U}
      one_mem' := ⟨fun w hw => by simpa using hw, fun w hw => by simpa using hw⟩
      mul_mem' := fun {g g'} hg hg' =>
        ⟨fun w hw => by
          rw [map_mul, Module.End.mul_apply]
          exact hg.1 _ (hg'.1 w hw), fun w hw => by
          rw [_root_.mul_inv_rev, map_mul, Module.End.mul_apply]
          exact hg'.2 _ (hg.2 w hw)⟩
      inv_mem' := fun {g} hg => ⟨hg.2, by simpa using hg.1⟩ }
  have htor : ∀ s, ∀ w ∈ U, P.rep (strongIncl Unit (n + 1) 1 s) w ∈ U := by
    rintro s _ ⟨u, rfl⟩
    exact ⟨_, eq_monomial_univ fun A hA => hP.top_torus s A u hA⟩
  have hrt : ∀ r t, ∀ w ∈ U, P.rep (rootSubgroup r t) w ∈ U := by
    rintro r t _ ⟨u, rfl⟩
    exact ⟨_, eq_monomial_univ fun A hA => hP.top_root r t A u hA⟩
  have htorH : ∀ s, strongIncl Unit (n + 1) 1 s ∈ H := fun s => by
    refine ⟨htor s, ?_⟩
    rw [← map_inv]
    exact htor s⁻¹
  let j : borelSubgroup (n + 1) →* EquivGroup Unit (n + 1) 1 :=
    { toFun := fun b => ((), fun _ => b, 1)
      map_one' := rfl
      map_mul' := fun b b' => Prod.ext rfl (Prod.ext rfl (one_mul (1 : ℂˣ × ℂˣ)).symm) }
  have hb : h.2.1 0 ∈ H.comap j := borel_mem_of_root_mem (fun c => by
      show j (borelDiag c) ∈ H
      exact htorH ((), fun _ => c, 1))
    (fun p q hpq t => by
      have e : j (borelTransvection p q hpq t) =
          rootSubgroup (⟨0, p, q, hpq⟩ : Root (n + 1) 1) t :=
        Prod.ext rfl (Prod.ext (funext fun k => by
          obtain rfl : k = 0 := Subsingleton.elim _ _
          simp [j, rootSubgroup]) rfl)
      show j _ ∈ H
      rw [e]
      refine ⟨hrt _ t, ?_⟩
      rw [rootSubgroup_inv]
      exact hrt _ (-t)) _
  have hh : h = strongIncl Unit (n + 1) 1 ((), fun _ => 1, h.2.2) * j (h.2.1 0) := by
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      simp [strongIncl, j]
    · simp [strongIncl, j]
  have hmem : h ∈ H := hh ▸ H.mul_mem (htorH _) hb
  obtain ⟨u, hu⟩ := hmem.1 _ ⟨v, rfl⟩
  rw [← hu, componentAt_monomialAt_self]

theorem sign_top (v : V) :
    monomialAt Φ Finset.univ (componentAt Φ Finset.univ (P.sign (monomialAt Φ Finset.univ v))) =
      P.sign (monomialAt Φ Finset.univ v) :=
  eq_monomial_univ fun A hA => hP.top_sign A v hA

theorem diff_top (T : Finset (Root (n + 1) 1)) (y : (columnSection n).Point) (v : V) :
    monomialAt Φ Finset.univ (componentAt Φ Finset.univ (P.diff T y (monomialAt Φ Finset.univ v))) =
      P.diff T y (monomialAt Φ Finset.univ v) :=
  eq_monomial_univ fun A hA => hP.top_diff T y A v hA

/-! ### The factorisation on the thin space -/

/-- The action on the coefficient of the top monomial. -/
def thinRep : Representation ℂ (EquivGroup Unit (n + 1) 1) V where
  toFun h := componentAt Φ Finset.univ ∘ₗ P.rep h ∘ₗ monomialAt Φ Finset.univ
  map_one' := LinearMap.ext fun v => by simp [componentAt_monomialAt_self]
  map_mul' g h := LinearMap.ext fun v => by
    show componentAt Φ Finset.univ (P.rep (g * h) _) = componentAt Φ Finset.univ (P.rep g
      (monomialAt Φ Finset.univ (componentAt Φ Finset.univ (P.rep h _))))
    rw [hP.rep_top, map_mul, Module.End.mul_apply]

theorem monomial_thinRep (h : EquivGroup Unit (n + 1) 1) (v : V) :
    monomialAt Φ Finset.univ (hP.thinRep h v) = P.rep h (monomialAt Φ Finset.univ v) :=
  hP.rep_top h v

theorem monomial_thinSign (v : V) :
    monomialAt Φ Finset.univ ((thinSign Φ) v) = P.sign (monomialAt Φ Finset.univ v) :=
  hP.sign_top v

theorem monomial_thinField (T : Finset (Root (n + 1) 1)) (y : (columnSection n).Point) (v : V) :
    monomialAt Φ Finset.univ ((thinField Φ) T (thinPoint y) v) =
      P.diff T y (monomialAt Φ Finset.univ v) := by
  rw [← hP.diff_top T y]
  exact congrArg _ (hP.top_thin T _ y v (thinPoint_liftPoint _ _))

theorem isRationalRep_thinRep : IsRationalRep unitFunctions hP.thinRep := fun v =>
  linearMap_comp_mem_regularMaps (componentAt Φ Finset.univ)
    (P.rational (monomialAt Φ Finset.univ v))

theorem thinSign_thinSign (v : V) : (thinSign Φ) ((thinSign Φ) v) = v :=
  monomial_injective (Φ := Φ) (by rw [hP.monomial_thinSign, hP.monomial_thinSign, P.sign_sign])

theorem thinSign_thinRep (h : EquivGroup Unit (n + 1) 1) (v : V) :
    (thinSign Φ) (hP.thinRep h v) = hP.thinRep h ((thinSign Φ) v) :=
  monomial_injective (Φ := Φ) (by
    rw [hP.monomial_thinSign, hP.monomial_thinRep, hP.monomial_thinRep, hP.monomial_thinSign,
      P.sign_rep])

theorem isHomogeneous_thinField :
    (thinSpace n).IsHomogeneous hP.thinRep (thinSign Φ) hP.thinRep (thinSign Φ) 1 (thinField Φ) where
  regular T v := linearMap_comp_mem_regularMaps (componentAt Φ Finset.univ)
    (comp_mem_regularMaps (fun z => liftPoint z 0) (fun _ => comp_liftPoint_mem)
      (P.homogeneous.regular T (monomialAt Φ Finset.univ v)))
  parity T z v := by
    refine monomial_injective (Φ := Φ) ?_
    rw [← thinPoint_liftPoint z 0, hP.monomial_thinSign, hP.monomial_thinField, map_smul,
      hP.monomial_thinField, hP.monomial_thinSign, P.homogeneous.parity]
  equivariant s T z v := by
    refine monomial_injective (Φ := Φ) ?_
    rw [show strongIncl Unit (n + 1) 1 s • z =
        thinPoint (strongIncl Unit (n + 1) 1 s • liftPoint z 0) by
          rw [thinPoint_smul, thinPoint_liftPoint],
      hP.monomial_thinField, hP.monomial_thinRep, map_smul, hP.monomial_thinRep,
      P.homogeneous.equivariant]
    congr 2
    rw [← hP.monomial_thinField, thinPoint_liftPoint]

/-- The top monomial commutes with the total operators. -/
theorem total_topForm {m : Finset (Root (n + 1) 1) → ThinPoint n → V}
    (hm : m ∈ (thinSpace n).cochains V) :
    P.total ((topForm Φ) m) =
      (topForm Φ) ((thinSpace n).totalOp hP.thinRep (thinSign Φ) (thinField Φ) m) := by
  have hlie : ∀ (a : Root (n + 1) 1) T y,
      monomialAt Φ Finset.univ ((thinSpace n).lie hP.thinRep a (m T) (thinPoint y)) =
        (columnSection n).lie P.rep a ((topForm Φ) m T) y := fun a T y => by
    let L : (ThinPoint n → V) →ₗ[ℂ] (columnSection n).Point → P.carrier :=
      LinearMap.pi fun y => monomialAt Φ Finset.univ ∘ₗ LinearMap.proj (thinPoint y)
    refine congrFun ((curveDeriv_linearMap L
      (curve_mem hP.isRationalRep_thinRep a (hm T))).symm.trans
        (congrArg curveDeriv (funext fun t => funext fun y => ?_))) y
    show monomialAt Φ Finset.univ (hP.thinRep (rootSubgroup a t)
        (m T ((rootSubgroup a t)⁻¹ • thinPoint y))) =
      P.rep (rootSubgroup a t)
        (monomialAt Φ Finset.univ (m T (thinPoint ((rootSubgroup a t)⁻¹ • y))))
    rw [hP.monomial_thinRep, thinPoint_smul]
  funext T y
  show (columnSection n).ceOn P.rep Finset.univ ((topForm Φ) m) T y +
      (columnSection n).act P.sign P.sign P.diff ((topForm Φ) m) T y =
    monomialAt Φ Finset.univ ((thinSpace n).ceOn hP.thinRep Finset.univ m T (thinPoint y) +
      (thinSpace n).act (thinSign Φ) (thinSign Φ) (thinField Φ) m T (thinPoint y))
  rw [map_add]
  congr 1
  · simp only [ceOn, Finset.sum_apply, Pi.sub_apply, map_sum, map_sub, Forms.ext_apply,
      bracketForm, Forms.int, lieForm, ← hlie, topForm_apply,
      apply_ite (DFunLike.coe (monomialAt Φ Finset.univ)), map_zero, map_smul]
  · simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_apply,
      P.homogeneous.conjParity_pow P.sign_sign,
      hP.isHomogeneous_thinField.conjParity_pow hP.thinSign_thinSign, LinearMap.smul_apply,
      topForm_apply, hP.monomial_thinField]

/-- **The factorisation on the thin space.** -/
def thinObj : MixedFactorization (thinSpace n) (0 : ThinPoint n → ℂ) where
  carrier := V
  rep := hP.thinRep
  rational := hP.isRationalRep_thinRep
  sign := (thinSign Φ)
  sign_sign := hP.thinSign_thinSign
  sign_rep := hP.thinSign_thinRep
  diff := (thinField Φ)
  homogeneous := hP.isHomogeneous_thinField
  filtered := by
    obtain ⟨N, F, h0, hN, hanti, hrep, hsign, hraise⟩ := P.filtered
    refine ⟨N, fun k => (F k).comap (monomialAt Φ Finset.univ), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (F 0).comap _ = ⊤
      rw [h0, Submodule.comap_top]
    · show (F N).comap _ = ⊥
      rw [hN, Submodule.comap_bot, LinearMap.ker_eq_bot.2 monomial_injective]
    · exact fun i k hik => Submodule.comap_mono (hanti hik)
    · intro k h v hv
      show monomialAt Φ Finset.univ (hP.thinRep h v) ∈ F k
      rw [hP.monomial_thinRep]
      exact hrep k h _ hv
    · intro k v hv
      show monomialAt Φ Finset.univ ((thinSign Φ) v) ∈ F k
      rw [hP.monomial_thinSign]
      exact hsign k _ hv
    · intro T hT z k v hv
      show monomialAt Φ Finset.univ ((thinField Φ) T z v) ∈ F (k + 1)
      rw [← thinPoint_liftPoint z 0, hP.monomial_thinField]
      exact hraise T hT _ k _ hv
  total_total := fun m hm => topForm_injective <| by
    have hm' : (thinSpace n).totalOp hP.thinRep (thinSign Φ) (thinField Φ) m ∈
        (thinSpace n).cochains V :=
      add_mem (ceOn_mem_cochains hP.isRationalRep_thinRep hm)
        (act_mem_cochains hP.isHomogeneous_thinField.regular hm)
    rw [← hP.total_topForm hm', ← hP.total_topForm hm]
    refine (P.total_total _ (topForm_mem_cochains hm)).trans ?_
    funext T y
    simp [potentialMul, topForm_apply]

theorem thinObj_diff (T : Finset (Root (n + 1) 1)) (y : (columnSection n).Point) (v : V) :
    hP.thinObj.diff T (thinPoint y) v =
      componentAt Φ Finset.univ (P.diff T y (monomialAt Φ Finset.univ v)) :=
  hP.top_thin T _ y v (thinPoint_liftPoint _ _)

/-! ### The lowering part -/

omit hP in
theorem componentAt_map_eq_sum (L : P.carrier →ₗ[ℂ] P.carrier) (A' : Finset (Fin n))
    (w : P.carrier) : componentAt Φ A' (L w) =
      ∑ A, componentAt Φ A' (L (monomialAt Φ A (componentAt Φ A w))) := by
  conv_lhs => rw [← sum_monomialAt_componentAt Φ w, map_sum, map_sum]

omit hP in
theorem componentAt_eq_zero_of_degree {k : ℤ} {w : P.carrier} (hw : degreePart Φ k w = w)
    {A : Finset (Fin n)} (hA : (A.card : ℤ) ≠ k) : componentAt Φ A w = 0 := by
  rw [← hw, componentAt_degreePart, if_neg hA]

omit hP in
theorem componentAt_map_eq_zero {L : P.carrier →ₗ[ℂ] P.carrier} {k : ℤ} {A' : Finset (Fin n)}
    (hL : ∀ A v, (A.card : ℤ) = k → componentAt Φ A' (L (monomialAt Φ A v)) = 0) {w : P.carrier}
    (hw : degreePart Φ k w = w) : componentAt Φ A' (L w) = 0 := by
  rw [componentAt_map_eq_sum]
  refine Finset.sum_eq_zero fun A _ => ?_
  by_cases hA : (A.card : ℤ) = k
  · exact hL A _ hA
  · rw [componentAt_eq_zero_of_degree hw hA]
    simp

/-- A root raises the degree by at most one. -/
theorem componentAt_lie (r : Root (n + 1) 1) {k : ℤ} {f : (columnSection n).Point → P.carrier}
    (hf : f ∈ regularMaps (columnSection n).ring P.carrier)
    (hfk : ∀ y, degreePart Φ k (f y) = f y) {A' : Finset (Fin n)} (hA' : k + 1 < (A'.card : ℤ))
    (y : (columnSection n).Point) :
    componentAt Φ A' ((columnSection n).lie P.rep r f y) = 0 := by
  have hdp : ∀ w, degreePart Φ k (degreePart Φ k w) = degreePart Φ k w := fun w =>
    IsKoszulQuotient.ext_componentAt (Φ := Φ) fun A => by
      simp only [componentAt_degreePart]
      split_ifs <;> rfl
  have h1 : IsRationalRep unitFunctions
      (1 : Representation ℂ (EquivGroup Unit (n + 1) 1) ℂ) := fun v => const_mem_regularMaps v
  suffices ∀ f ∈ regularMaps (columnSection n).ring P.carrier, componentAt Φ A'
      ((columnSection n).lie P.rep r (fun y => degreePart Φ k (f y)) y) = 0 by
    have h := this f hf
    simp only [hfk] at h
    exact h
  intro f hf
  refine (regularMaps_induction (P := fun f => f ∈ regularMaps (columnSection n).ring P.carrier ∧
    componentAt Φ A' ((columnSection n).lie P.rep r (fun y => degreePart Φ k (f y)) y) = 0) hf
    (fun a ha v => ⟨smul_vec_mem_regularMaps ha v, ?_⟩) fun f g hf hg => ⟨add_mem hf.1 hg.1, ?_⟩).2
  · have hw : componentAt Φ A' (rootOperator P.rational r (degreePart Φ k v)) = 0 := by
      refine componentAt_map_eq_zero (fun A u hA => ?_) (hdp v)
      show componentAt Φ A' (curveDeriv fun t => P.rep (rootSubgroup r t) _) = 0
      rw [← curveDeriv_linearMap (componentAt Φ A') (rootCurve_mem P.rational r _)]
      exact hP.root_raise r A A' u (by omega)
    have hz : componentAt Φ A' (degreePart Φ k v) = 0 :=
      componentAt_eq_zero_of_degree (hdp v) (by omega)
    have h := lie_bilinear (S := columnSection n) h1 P.rational (LinearMap.lsmul ℂ P.carrier)
      (fun g c w => map_smul (P.rep g) c w) r (regularMaps_complex.2 ha)
      (const_mem_regularMaps (degreePart Φ k v))
    simp only [map_smul]
    rw [show (fun y => a y • degreePart Φ k v) =
      fun y => LinearMap.lsmul ℂ P.carrier (a y) (degreePart Φ k v) from rfl, h,
      lie_const_eq_rootOperator _ P.rational]
    simp only [Pi.add_apply, LinearMap.lsmul_apply, map_add, map_smul, hw, hz, smul_zero, add_zero]
  · rw [show (fun y => degreePart Φ k ((f + g) y)) =
      (fun y => degreePart Φ k (f y)) + fun y => degreePart Φ k (g y) from
        funext fun y => map_add _ _ _, lie_add P.rational r
          (linearMap_comp_mem_regularMaps _ hf.1) (linearMap_comp_mem_regularMaps _ hg.1),
      Pi.add_apply, map_add, hf.2, hg.2, add_zero]

/-- On one degree the part raising it by one is the wedge. -/
theorem componentAt_diff_empty (y : (columnSection n).Point) {k : ℤ} {w : P.carrier}
    (hw : degreePart Φ k w = w) {A' : Finset (Fin n)} (hA' : (A'.card : ℤ) = k + 1) :
    componentAt Φ A' (P.diff ∅ y w) =
      ε • wedgeWith (rowDifference y) (fun A => componentAt Φ A w) A' := by
  have h : ∀ A, componentAt Φ A' (P.diff ∅ y (monomialAt Φ A (componentAt Φ A w))) =
      ε • ∑ c ∈ Aᶜ, if A' = insert c A then
        (Forms.shuffle {c} A * rowDifference y c) • componentAt Φ A w else 0 := fun A => by
    by_cases hA : (A.card : ℤ) = k
    · exact hP.lead y A A' _ (by omega)
    · rw [componentAt_eq_zero_of_degree hw hA]
      simp
  rw [componentAt_map_eq_sum, Finset.sum_congr rfl fun A _ => h A, ← Finset.smul_sum,
    Finset.sum_comm' (t' := Finset.univ)
      (s' := fun c => Finset.univ.filter fun A : Finset (Fin n) => c ∉ A) (fun A c => by simp),
    wedgeWith, ← Finset.sum_subset (Finset.subset_univ A')]
  · congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_eq_single (A'.erase c)]
    · rw [if_pos (Finset.insert_erase hc).symm, shuffle_singleton, mul_smul,
        Int.cast_smul_eq_zsmul]
    · intro A hA hne
      rw [if_neg fun e => hne ?_]
      rw [e, Finset.erase_insert (Finset.mem_filter.1 hA).2]
    · simp
  · intro c _ hc
    exact Finset.sum_eq_zero fun A _ => if_neg fun e => hc (by rw [e]; simp)

/-- The components of the total operator that lower the level. -/
theorem componentAt_total {b : Finset (Root (n + 1) 1) → (columnSection n).Point → P.carrier}
    (hb : b ∈ (columnSection n).cochains P.carrier) {i : ℤ}
    (hbi : ∀ T y, degreePart Φ (n + T.card - i) (b T y) = b T y) (T : Finset (Root (n + 1) 1))
    (y : (columnSection n).Point) {A' : Finset (Fin n)}
    (hA' : n + (T.card : ℤ) - i + 1 ≤ A'.card) :
    componentAt Φ A' (P.total b T y) = if (A'.card : ℤ) = n + T.card - i + 1 then
      ((-1 : ℂ) ^ T.card * ε) •
        wedgeWith (rowDifference y) (fun A => componentAt Φ A (b T y)) A' else 0 := by
  have hce : componentAt Φ A' ((columnSection n).ceOn P.rep Finset.univ b T y) = 0 := by
    simp only [ceOn, Finset.sum_apply, Pi.sub_apply, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Forms.ext_apply, map_sub]
    simp only [bracketForm, Finset.sum_apply, Forms.ext_apply, lieForm, map_sum]
    rw [Finset.sum_eq_zero fun j _ => ?_, sub_zero]
    · split_ifs with ha
      · have hc : ((T.erase a).card : ℤ) + 1 = T.card := by
          exact_mod_cast Finset.card_erase_add_one ha
        rw [map_smul, hP.componentAt_lie a (hb _) (hbi _) (by omega), smul_zero]
      · exact map_zero _
    · split_ifs with hb' hc
      · simp only [Forms.int]
        split_ifs with hi
        · simp
        · have h₁ := Finset.card_erase_add_one hc
          have h₂ := Finset.card_erase_add_one hb'
          have hcard := Finset.card_insert_of_notMem hi
          simp only [map_smul]
          rw [componentAt_eq_zero_of_degree (hbi _ y) (by rw [hcard]; push_cast; omega)]
          simp
      · simp
      · exact map_zero _
  show componentAt Φ A' ((columnSection n).ceOn P.rep Finset.univ b T y +
    (columnSection n).act P.sign P.sign P.diff b T y) = _
  rw [map_add, hce, zero_add]
  simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_apply,
    P.homogeneous.conjParity_pow P.sign_sign, LinearMap.smul_apply]
  rw [Finset.sum_eq_single ∅]
  · simp only [Forms.shuffle_empty_left, Finset.sdiff_empty, Finset.card_empty, Nat.cast_zero,
      add_zero, zpow_one, one_smul]
    split_ifs with hk
    · rw [hP.componentAt_diff_empty y (hbi T y) hk, smul_smul]
    · rw [componentAt_map_eq_zero (fun A v hA => hP.diff_raise ∅ y A A' v (by omega)) (hbi T y),
        smul_zero]
  · intro U hU hne
    have h₁ := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hU)
    have h₂ := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    rw [componentAt_map_eq_zero (fun A v hA => hP.diff_raise U y A A' v (by omega))
      (hbi (T \ U) y), smul_zero, smul_zero]
  · simp

/-! ### The cone of the inclusion -/

omit hP in
theorem degreePart_degreePart (i j : ℤ) (w : P.carrier) :
    degreePart Φ i (degreePart Φ j w) = if i = j then degreePart Φ i w else 0 := by
  refine IsKoszulQuotient.ext_componentAt (Φ := Φ) fun A => ?_
  by_cases hij : i = j
  · subst hij
    simp only [componentAt_degreePart, if_true]
    split_ifs <;> rfl
  · rw [if_neg hij, componentAt_degreePart, componentAt_degreePart, map_zero]
    split_ifs with h h'
    exacts [absurd (h.symm.trans h') hij, rfl, rfl]

/-- The pairs of cochains of the cone. -/
abbrev ConePair (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (P : MixedFactorization (columnSection n) (0 : (columnSection n).Point → ℂ)) : Type :=
  (thinSpace n).cochains V × (columnSection n).cochains P.carrier

omit hP in
/-- The level `i` of the pairs. -/
def conePiece (Φ : P.carrier ≃ₗ[ℂ] (Finset (Fin n) → V)) (i : ℤ) :
    ConePair n V P →ₗ[ℂ] ConePair n V P where
  toFun x :=
    (⟨fun T z => if (T.card : ℤ) + 1 = i then x.1.1 T z else 0, fun T => by
        by_cases h : (T.card : ℤ) + 1 = i
        · simp only [if_pos h]
          exact x.1.2 T
        · simp only [if_neg h]
          exact zero_mem _⟩,
      ⟨fun T y => degreePart Φ (n + T.card - i) (x.2.1 T y), fun T =>
        linearMap_comp_mem_regularMaps _ (x.2.2 T)⟩)
  map_add' x x' := Prod.ext
    (Subtype.ext <| funext fun T => funext fun z => by
      show (if (T.card : ℤ) + 1 = i then x.1.1 T z + x'.1.1 T z else 0) =
        (if (T.card : ℤ) + 1 = i then x.1.1 T z else 0) +
          if (T.card : ℤ) + 1 = i then x'.1.1 T z else 0
      split_ifs <;> simp)
    (Subtype.ext <| funext fun T => funext fun y => map_add _ _ _)
  map_smul' c x := Prod.ext
    (Subtype.ext <| funext fun T => funext fun z => by
      show (if (T.card : ℤ) + 1 = i then c • x.1.1 T z else 0) =
        c • if (T.card : ℤ) + 1 = i then x.1.1 T z else 0
      split_ifs <;> simp)
    (Subtype.ext <| funext fun T => funext fun y => map_smul _ _ _)

omit hP in
/-- The grading of the pairs. -/
def coneGrading (Φ : P.carrier ≃ₗ[ℂ] (Finset (Fin n) → V)) : FiniteGrading (ConePair n V P) where
  lo := 0
  hi := n + Fintype.card (Root (n + 1) 1) + 2
  π i := (conePiece Φ i).toAddMonoidHom
  π_self i x := Prod.ext
    (Subtype.ext <| funext fun T => funext fun z => by
      show (if (T.card : ℤ) + 1 = i then (if (T.card : ℤ) + 1 = i then x.1.1 T z else 0) else 0) =
        if (T.card : ℤ) + 1 = i then x.1.1 T z else 0
      split_ifs <;> rfl)
    (Subtype.ext <| funext fun T => funext fun y =>
      (degreePart_degreePart _ _ _).trans (if_pos rfl))
  π_of_ne {i j} hij x := Prod.ext
    (Subtype.ext <| funext fun T => funext fun z => by
      show (if (T.card : ℤ) + 1 = i then (if (T.card : ℤ) + 1 = j then x.1.1 T z else 0) else 0) = 0
      split_ifs with h h'
      exacts [absurd (h.symm.trans h') hij, rfl, rfl])
    (Subtype.ext <| funext fun T => funext fun y =>
      (degreePart_degreePart _ _ _).trans (if_neg (by omega)))
  π_eq_zero {i} hi x := Prod.ext
    (Subtype.ext <| funext fun T => funext fun z => by
      have := T.card_le_univ
      show (if (T.card : ℤ) + 1 = i then x.1.1 T z else 0) = 0
      rw [if_neg (by omega)])
    (Subtype.ext <| funext fun T => funext fun y =>
      IsKoszulQuotient.ext_componentAt (Φ := Φ) fun A => by
        have := T.card_le_univ
        have h := A.card_le_univ
        rw [Fintype.card_fin] at h
        show componentAt Φ A (degreePart Φ _ _) = componentAt Φ A 0
        rw [componentAt_degreePart, if_neg (by omega), map_zero])
  sum_π x := Prod.ext
    (Subtype.ext <| funext fun T => funext fun z => by
      have := T.card_le_univ
      rw [Prod.fst_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
      show ∑ i ∈ Finset.Ico _ _, (if (T.card : ℤ) + 1 = i then x.1.1 T z else 0) = _
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_Ico.2 ⟨by omega, by omega⟩)])
    (Subtype.ext <| funext fun T => funext fun y => by
      rw [Prod.snd_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
      refine IsKoszulQuotient.ext_componentAt (Φ := Φ) fun A => ?_
      show componentAt Φ A (∑ i ∈ Finset.Ico _ _, degreePart Φ _ (x.2.1 T y)) = _
      have := T.card_le_univ
      have h := A.card_le_univ
      rw [Fintype.card_fin] at h
      simp only [map_sum, componentAt_degreePart]
      rw [Finset.sum_eq_single (n + (T.card : ℤ) - A.card) (fun i _ hi => if_neg (by omega))
        (fun h => absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h), if_pos (by omega)])

/-- The differential of the cone. -/
def coneDifferential : ConePair n V P →+ ConePair n V P :=
  AddMonoidHom.mk' (fun x =>
    (⟨hP.thinObj.total x.1.1, hP.thinObj.total_mem_cochains x.1.2⟩,
      ⟨(topForm Φ) x.1.1 - P.total x.2.1,
        sub_mem (topForm_mem_cochains x.1.2) (P.total_mem_cochains x.2.2)⟩))
    fun x x' => Prod.ext (Subtype.ext (hP.thinObj.total_add x.1.2 x'.1.2))
      (Subtype.ext (by
        show (topForm Φ) (x.1.1 + x'.1.1) - P.total (x.2.1 + x'.2.1) =
          (topForm Φ) x.1.1 - P.total x.2.1 + ((topForm Φ) x'.1.1 - P.total x'.2.1)
        rw [map_add, P.total_add x.2.2 x'.2.2]
        abel))

theorem coneDifferential_sq (x : ConePair n V P) :
    hP.coneDifferential (hP.coneDifferential x) = 0 := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · refine (hP.thinObj.total_total x.1.1 x.1.2).trans ?_
    funext T z
    exact zero_smul ℂ _
  · show (topForm Φ) (hP.thinObj.total x.1.1) - P.total ((topForm Φ) x.1.1 - P.total x.2.1) = 0
    rw [show (topForm Φ) (hP.thinObj.total x.1.1) = P.total ((topForm Φ) x.1.1) from
      (hP.total_topForm x.1.2).symm, show P.total ((topForm Φ) x.1.1 - P.total x.2.1) =
        P.total ((topForm Φ) x.1.1) - P.total (P.total x.2.1) from
      eq_sub_of_add_eq (by
        rw [← P.total_add (sub_mem (topForm_mem_cochains x.1.2) (P.total_mem_cochains x.2.2))
          (P.total_mem_cochains x.2.2), sub_add_cancel]),
      sub_sub_cancel]
    refine (P.total_total x.2.1 x.2.2).trans ?_
    funext T y
    exact zero_smul ℂ _

theorem coneDifferential_lower (i j : ℤ) (hj : j < i + -1) (x : ConePair n V P) :
    conePiece Φ j (hP.coneDifferential (conePiece Φ i x)) = 0 := by
  refine Prod.ext (Subtype.ext <| funext fun T => funext fun z => ?_)
    (Subtype.ext <| funext fun T => funext fun y => ?_)
  · show (if (T.card : ℤ) + 1 = j then hP.thinObj.total (conePiece Φ i x).1.1 T z else 0) = 0
    split_ifs with hT
    · rw [hP.thinObj.total_apply_of_lower (m := (conePiece Φ i x).1.1) (T := T)
          (fun U hU => funext fun z' => if_neg (by omega)),
        show (conePiece Φ i x).1.1 T z = 0 from if_neg (by omega)]
      exact (congrArg _ (map_zero _)).trans (smul_zero _)
    · rfl
  · refine IsKoszulQuotient.ext_componentAt (Φ := Φ) fun A => ?_
    show componentAt Φ A (degreePart Φ _ ((topForm Φ) (conePiece Φ i x).1.1 T y -
      P.total (conePiece Φ i x).2.1 T y)) = componentAt Φ A 0
    rw [componentAt_degreePart, map_zero]
    split_ifs with hA
    swap
    · rfl
    rw [map_sub, hP.componentAt_total (i := i) (conePiece Φ i x).2.2
      (fun U w => (degreePart_degreePart _ _ _).trans (if_pos rfl)) T y (by omega),
      if_neg (by omega), sub_zero, topForm_apply]
    show componentAt Φ A (monomialAt Φ Finset.univ
      (if (T.card : ℤ) + 1 = i then x.1.1 T (thinPoint y) else 0)) = 0
    rcases eq_or_ne A Finset.univ with rfl | hne
    · rw [Finset.card_univ, Fintype.card_fin] at hA
      rw [componentAt_monomialAt_self, if_neg (by omega)]
    · exact componentAt_monomialAt_of_ne Φ hne _

/-- The leading part of the cone is exact. -/
theorem coneDifferential_exact (i : ℤ) (x : ConePair n V P) (hx : conePiece Φ i x = x)
    (hDx : conePiece Φ (i + -1) (hP.coneDifferential x) = 0) :
    ∃ x', conePiece Φ (i - -1) x' = x' ∧ conePiece Φ i (hP.coneDifferential x') = x := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
  have ha' : ∀ T, (T.card : ℤ) + 1 ≠ i → ∀ z, a T z = 0 := fun T hT z => by
    have h := congrFun (congrFun (congrArg (fun p => (p.1 : Finset (Root (n + 1) 1) →
      ThinPoint n → V)) hx) T) z
    exact h.symm.trans (if_neg hT)
  have hb' : ∀ T y, degreePart Φ (n + T.card - i) (b T y) = b T y := fun T y =>
    congrFun (congrFun (congrArg (fun p => (p.2 : Finset (Root (n + 1) 1) →
      (columnSection n).Point → P.carrier)) hx) T) y
  -- the lowering part kills the pair
  have hlow : ∀ (T : Finset (Root (n + 1) 1)) y (A : Finset (Fin n)),
      (A.card : ℤ) = n + T.card - i + 1 →
      componentAt Φ A (monomialAt Φ Finset.univ (a T (thinPoint y))) =
        ((-1 : ℂ) ^ T.card * ε) •
          wedgeWith (rowDifference y) (fun A => componentAt Φ A (b T y)) A := fun T y A hA => by
    have h := congrArg (componentAt Φ A) (congrFun (congrFun (congrArg (fun p =>
      (p.2 : Finset (Root (n + 1) 1) → (columnSection n).Point → P.carrier)) hDx) T) y)
    change componentAt Φ A (degreePart Φ _ ((topForm Φ) a T y - P.total b T y)) =
      componentAt Φ A 0 at h
    rw [componentAt_degreePart, if_pos (by omega), map_sub, map_zero, sub_eq_zero,
      hP.componentAt_total hb hb' T y (by omega), if_pos hA] at h
    exact h
  have ha0 : ∀ T z, a T z = 0 := fun T z => by
    by_cases hT : (T.card : ℤ) + 1 = i
    · have h := hlow T (liftPoint z 0) Finset.univ (by simp; omega)
      rw [componentAt_monomialAt_self, thinPoint_liftPoint, rowDifference_liftPoint,
        wedgeWith_eq_zero (0 : Fin n → ℂ) fun c _ => Or.inl rfl, smul_zero] at h
      exact h
    · exact ha' T hT z
  have hc0 : ∀ T : Finset (Root (n + 1) 1), (-1 : ℂ) ^ T.card * ε ≠ 0 := fun T =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hP.ne_zero
  -- the constants in top degree
  let a' : Finset (Root (n + 1) 1) → ThinPoint n → V := fun T z =>
    componentAt Φ Finset.univ (b T (liftPoint z 0))
  have haReg : a' ∈ (thinSpace n).cochains V := fun T =>
    linearMap_comp_mem_regularMaps (componentAt Φ Finset.univ)
      (comp_mem_regularMaps (fun z => liftPoint z 0) (fun _ => comp_liftPoint_mem) (hb T))
  have haLevel : ∀ T, (T.card : ℤ) ≠ i → ∀ z, a' T z = 0 := fun T hT z =>
    componentAt_eq_zero_of_degree (hb' T _) (by simp; omega)
  let g : Finset (Root (n + 1) 1) → Finset (Fin n) → (columnSection n).Point → V := fun T A y =>
    componentAt Φ A (b T y - monomialAt Φ Finset.univ (a' T (thinPoint y)))
  have hsol := fun T => exists_rowWedge_eq (g T) (fun A =>
      linearMap_comp_mem_regularMaps (componentAt Φ A)
        (sub_mem (hb T) (linearMap_comp_mem_regularMaps (monomialAt Φ Finset.univ)
          (comp_mem_regularMaps thinPoint (fun _ h => h) (haReg T)))))
    (k := n + T.card - i) (fun A hA => funext fun y => by
      show componentAt Φ A (b T y - _) = 0
      rw [map_sub, componentAt_eq_zero_of_degree (hb' T y) hA, zero_sub, neg_eq_zero]
      rcases eq_or_ne A Finset.univ with rfl | hne
      · rw [componentAt_monomialAt_self]
        exact haLevel T (by simp at hA; omega) _
      · exact componentAt_monomialAt_of_ne Φ hne _)
    (fun z => by simp [g, a', thinPoint_liftPoint, componentAt_monomialAt_self])
    (fun y A => by
      rw [show (fun B => g T B y) = (fun B => componentAt Φ B (b T y)) -
        fun B => componentAt Φ B (monomialAt Φ Finset.univ (a' T (thinPoint y))) from
          funext fun B => map_sub _ _ _, wedgeWith_sub,
        wedgeWith_eq_zero (g := fun B => componentAt Φ B (monomialAt Φ Finset.univ _))
          _ fun c _ => Or.inr (componentAt_monomialAt_of_ne Φ
            (by
              intro e
              exact Finset.notMem_erase c A (by rw [e]; exact Finset.mem_univ c)) _), sub_zero]
      by_cases hA : (A.card : ℤ) = n + T.card - i + 1
      · have h := hlow T y A hA
        rw [ha0, map_zero, map_zero, eq_comm, smul_eq_zero] at h
        exact h.resolve_left (hc0 T)
      · exact wedgeWith_eq_zero _ fun c hc => Or.inr (componentAt_eq_zero_of_degree (hb' T y) (by
          have := Finset.card_erase_add_one hc
          omega)))
  choose u hu hus huw using hsol
  let b' : Finset (Root (n + 1) 1) → (columnSection n).Point → P.carrier := fun T y =>
    (-((-1 : ℂ) ^ T.card * ε)⁻¹) • ∑ A, monomialAt Φ A (u T A y)
  have hb'Reg : b' ∈ (columnSection n).cochains P.carrier := fun T => by
    rw [show b' T = (-((-1 : ℂ) ^ T.card * ε)⁻¹) • ∑ A, fun y => monomialAt Φ A (u T A y) from
      funext fun y => by simp [b', Finset.sum_apply]]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun A _ =>
      linearMap_comp_mem_regularMaps _ (hu T A))
  have hcomp : ∀ T y A, componentAt Φ A (b' T y) =
      (-((-1 : ℂ) ^ T.card * ε)⁻¹) • u T A y := fun T y A => by
    simp only [b', map_smul, map_sum]
    rw [Finset.sum_eq_single A (fun B _ hB => componentAt_monomialAt_of_ne Φ hB.symm _) (by simp),
      componentAt_monomialAt_self]
  have hb'Level : ∀ T y, degreePart Φ (n + T.card - (i + 1)) (b' T y) = b' T y := fun T y =>
    IsKoszulQuotient.ext_componentAt (Φ := Φ) fun A => by
      rw [componentAt_degreePart, hcomp]
      split_ifs with hA
      · rfl
      · rw [hus T A (by omega)]
        simp
  refine ⟨(⟨a', haReg⟩, ⟨b', hb'Reg⟩), ?_, ?_⟩
  · refine Prod.ext (Subtype.ext <| funext fun T => funext fun z => ?_)
      (Subtype.ext <| funext fun T => funext fun y => ?_)
    · show (if _ then a' T z else 0) = a' T z
      split_ifs with hT
      · rfl
      · exact (haLevel T (by omega) z).symm
    · show degreePart Φ _ (b' T y) = b' T y
      rw [sub_neg_eq_add]
      exact hb'Level T y
  · refine Prod.ext (Subtype.ext <| funext fun T => funext fun z => ?_)
      (Subtype.ext <| funext fun T => funext fun y => ?_)
    · show (if (T.card : ℤ) + 1 = i then hP.thinObj.total a' T z else 0) = a T z
      rw [ha0]
      split_ifs with hT
      · rw [hP.thinObj.total_apply_of_lower (m := a') (T := T)
          (fun U hU => funext fun z' => haLevel U (by omega) z'), haLevel T (by omega) z]
        exact (congrArg _ (map_zero _)).trans (smul_zero _)
      · rfl
    · show degreePart Φ _ ((topForm Φ) a' T y - P.total b' T y) = b T y
      refine IsKoszulQuotient.ext_componentAt (Φ := Φ) fun A => ?_
      rw [componentAt_degreePart]
      split_ifs with hA
      swap
      · exact (componentAt_eq_zero_of_degree (hb' T y) hA).symm
      rw [map_sub, hP.componentAt_total hb'Reg hb'Level T y (by omega), if_pos (by omega),
        show (fun A => componentAt Φ A (b' T y)) =
          (-((-1 : ℂ) ^ T.card * ε)⁻¹) • fun A => u T A y from funext (hcomp T y),
        wedgeWith_smul, huw, smul_smul, mul_neg, mul_inv_cancel₀ (hc0 T), neg_one_smul,
        sub_neg_eq_add, topForm_apply]
      show _ + componentAt Φ A (b T y - monomialAt Φ Finset.univ (a' T (thinPoint y))) = _
      rw [map_sub, add_sub_cancel]

/-- A pair killed by the cone is a boundary. -/
theorem exists_cone_primitive {a : Finset (Root (n + 1) 1) → ThinPoint n → V}
    (ha : a ∈ (thinSpace n).cochains V)
    {b : Finset (Root (n + 1) 1) → (columnSection n).Point → P.carrier}
    (hb : b ∈ (columnSection n).cochains P.carrier) (hda : hP.thinObj.total a = 0)
    (hab : (topForm Φ) a = P.total b) :
    ∃ a' ∈ (thinSpace n).cochains V, ∃ b' ∈ (columnSection n).cochains P.carrier,
      hP.thinObj.total a' = a ∧ (topForm Φ) a' - P.total b' = b := by
  let G : FiniteGrading (ConePair n V P) := coneGrading Φ
  have hex : Function.Exact hP.coneDifferential hP.coneDifferential :=
    exact_of_leading G G G _ _ hP.coneDifferential_sq (hP.coneDifferential_lower ·)
      (hP.coneDifferential_lower ·) hP.coneDifferential_exact
  obtain ⟨⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩, h⟩ := (hex (⟨a, ha⟩, ⟨b, hb⟩)).1
    (Prod.ext (Subtype.ext hda) (Subtype.ext (sub_eq_zero.2 hab)))
  exact ⟨a', ha', b', hb', congrArg (fun p => p.1.1) h, congrArg (fun p => p.2.1) h⟩

/-- **The Čech homology is that of the factorisation on the thin space.** -/
theorem nonempty_homology {κ : Type} [Fintype κ] [LinearOrder κ]
    (φ : (thinSpace n).CoverFamily κ) (d : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ) :
    Nonempty ((P.cechModule (φ.along thinPoint thinPoint_smul fun _ ha => ha)).Homology
        Finset.univ d ≃ₗ[ℂ]
      (hP.thinObj.cechModule φ).Homology Finset.univ d) := by
  let ψ := φ.along thinPoint thinPoint_smul (S' := columnSection n) fun _ ha => ha
  let f : (hP.thinObj.cechModule φ).carrier →ₗ[MvPolynomial κ ℂ] (P.cechModule ψ).carrier :=
    { toFun := fun m => ⟨(topForm Φ) m.1,
        mem_fixedCochains_unit.2 (topForm_mem_cochains m.2.1)⟩
      map_add' := fun m m' => Subtype.ext (map_add (topForm Φ) m.1 m'.1)
      map_smul' := fun p m => Subtype.ext (funext fun T => funext fun y => by
        show monomialAt Φ Finset.univ ((φ.eval p : ThinPoint n → ℂ) (thinPoint y) •
          m.1 T (thinPoint y)) = (ψ.eval p : (columnSection n).Point → ℂ) y • _
        rw [show (ψ.eval p : (columnSection n).Point → ℂ) y =
          (φ.eval p : ThinPoint n → ℂ) (thinPoint y) from CoverFamily.eval_along _ _ _ _ _ _]
        exact map_smul (monomialAt Φ Finset.univ) _ (m.1 T (thinPoint y))) }
  have hA : (hP.thinObj.cechModule φ).differential * (hP.thinObj.cechModule φ).differential = 0 :=
    LinearMap.ext fun m => Subtype.ext <| (hP.thinObj.total_total m.1 m.2.1).trans <|
      funext fun T => funext fun z => zero_smul ℂ _
  have hB : (P.cechModule ψ).differential * (P.cechModule ψ).differential = 0 :=
    LinearMap.ext fun m => Subtype.ext <| (P.total_total m.1 m.2.1).trans <|
      funext fun T => funext fun z => zero_smul ℂ _
  have hf : WeightedModule.ShiftsWeights f 1 := by
    rintro ⟨s, u⟩ m
    refine Subtype.ext (funext fun T => funext fun y => ?_)
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    show (P.fixedAction (s, u) _).1 T y =
      monomialAt Φ Finset.univ ((hP.thinObj.fixedAction (s, u) m).1 T (thinPoint y))
    rcases Int.units_eq_one_or u with rfl | rfl
    · refine (congrFun (congrFun (P.fixedAction_one_right s _) T) y).trans (Eq.trans ?_
        (congrArg (monomialAt Φ Finset.univ)
          (congrFun (congrFun (hP.thinObj.fixedAction_one_right s m) T) (thinPoint y))).symm)
      show (monomialWeight Unit T ((1 : Unit), s) : ℂ) • P.rep (torusIncl Unit (n + 1) 1 s)
          (monomialAt Φ Finset.univ (m.1 T (thinPoint ((torusIncl Unit (n + 1) 1 s)⁻¹ • y)))) =
        monomialAt Φ Finset.univ ((monomialWeight Unit T ((1 : Unit), s) : ℂ) •
          hP.thinRep (torusIncl Unit (n + 1) 1 s)
            (m.1 T ((torusIncl Unit (n + 1) 1 s)⁻¹ • thinPoint y)))
      rw [map_smul (monomialAt Φ Finset.univ), thinPoint_smul]
      exact congrArg (_ • ·) (hP.monomial_thinRep _ _).symm
    · refine (congrFun (congrFun (P.fixedAction_neg_one s _) T) y).trans (Eq.trans ?_
        (congrArg (monomialAt Φ Finset.univ)
          (congrFun (congrFun (hP.thinObj.fixedAction_neg_one s m) T) (thinPoint y))).symm)
      show (monomialWeight Unit T ((1 : Unit), s) : ℂ) • P.rep (torusIncl Unit (n + 1) 1 s)
          ((-1 : ℂ) ^ T.card • P.sign (monomialAt Φ Finset.univ
            (m.1 T (thinPoint ((torusIncl Unit (n + 1) 1 s)⁻¹ • y))))) =
        monomialAt Φ Finset.univ ((monomialWeight Unit T ((1 : Unit), s) : ℂ) •
          hP.thinRep (torusIncl Unit (n + 1) 1 s) ((-1 : ℂ) ^ T.card •
            thinSign Φ (m.1 T ((torusIncl Unit (n + 1) 1 s)⁻¹ • thinPoint y))))
      rw [map_smul (monomialAt Φ Finset.univ), thinPoint_smul]
      exact congrArg (_ • ·) (((hP.monomial_thinRep _ _).trans (congrArg (P.rep _)
        ((map_smul (monomialAt Φ Finset.univ) _ _).trans
          (congrArg (_ • ·) (hP.monomial_thinSign _))))).symm)
  have hd : ∀ m, f ((hP.thinObj.cechModule φ).differential m) =
      (P.cechModule ψ).differential (f m) :=
    fun m => Subtype.ext (hP.total_topForm m.2.1).symm
  have hex : WeightedModule.IsExactCone f := fun a b ha hab => by
    obtain ⟨a', ha', b', hb', h₁, h₂⟩ := hP.exists_cone_primitive a.2.1 b.2.1
      (congrArg Subtype.val ha) (congrArg Subtype.val hab)
    let y : (P.cechModule ψ).carrier := ⟨b', mem_fixedCochains_unit.2 hb'⟩
    refine ⟨⟨a', mem_fixedCochains_unit.2 ha'⟩, -y, Subtype.ext h₁, ?_⟩
    rw [(P.cechModule ψ).differential.map_neg y, ← sub_eq_add_neg]
    exact Subtype.ext h₂
  obtain ⟨e⟩ := WeightedModule.nonempty_homology_equiv_of_exact_cone hA hB hf hex hd Finset.univ d
  refine (congrArg (fun c => Nonempty ((P.cechModule ψ).Homology Finset.univ c ≃ₗ[ℂ]
    (hP.thinObj.cechModule φ).Homology Finset.univ d)) (mul_one d)).mp ⟨e.symm⟩

end IsTopMonomial

end OblomkovRozansky.Markov
