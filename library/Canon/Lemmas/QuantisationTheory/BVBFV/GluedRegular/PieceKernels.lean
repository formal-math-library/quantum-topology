/-
The dependence of a piece on seam fields as forms on the seam and the glued boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Formal
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.PieceForm
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.SeamTails
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.SeparatedTerms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.KernelExpansion

/-!
# Seam fields of a piece next to fields of the glued manifold

A piece depends on seam fields and restrictions of fields of the glued manifold as a sum of terms
with one field at each point.  So each coefficient is a sum of integrals over points of the seam
and of the glued boundary of fixed forms with logarithmic corners wedged with all these fields,
each times a function of the two total degrees and the signs of the orders of the fields.

## Main definitions

* `QuantisationTheory.BVBFV.GluedRegular.letterKinds`: the kinds of fields of one letter.
* `QuantisationTheory.BVBFV.GluedRegular.seamPoint`: a field of one letter on the seam, as variable.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.exists_pieceTerms`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

section Generic

/-- Two lists change places with the sign of Koszul. -/
theorem formalFunctionals_swap_blocks {W : GradedSpace} {R : Type*} [CommRing R] [Algebra ℝ R]
    {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) (A B C : List W.Point) :
    f (A ++ (B ++ C)) =
      koszulSign R (W.listDegree A) (W.listDegree B) * f (B ++ (A ++ C)) := by
  induction B generalizing f with
  | nil => simp [GradedSpace.listDegree]
  | cons b B ih =>
    rw [List.cons_append, formalFunctionals_perm_cons hf, listDegree_cons, koszulSign_add_right,
      mul_assoc]
    exact congrArg (_ * ·) (ih (insertion_mem hf b))

variable {n k m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N}

/-- A field with its kind, as a form at a point of a configuration. -/
theorem pointForm_congr {c c' : FieldKind ι} {x : KindForms n N aPart c}
    {x' : KindForms n N aPart c'}
    (h : (⟨c, x⟩ : Σ j, KindForms n N aPart j) = ⟨c', x'⟩) {l : ℕ} (i : Fin l) (y : Fin l → N) :
    (⟨c.2.2, pointForm i x.1 y⟩ : HomForm (PowerVector n l)) = ⟨c'.2.2, pointForm i x'.1 y⟩ :=
  congrArg (fun p : Σ j, KindForms n N aPart j =>
    (⟨p.1.2.2, pointForm i p.2.1 y⟩ : HomForm (PowerVector n l))) h

/-- Two families of fields form one. -/
theorem exists_appendFields (cs : Fin k → WordKind ι) (c : Fin m → WordKind ι) (u : Fin k → ℕ)
    (q : Fin m → ℕ) (βs : ∀ r, KindForms n N aPart ((cs r).inDegree (u r)))
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    ∃ β' : ∀ a, KindForms n N aPart ((Fin.append cs c a).inDegree (Fin.append u q a)),
      (∀ r, (⟨_, β' (Fin.castAdd m r)⟩ : Σ j, KindForms n N aPart j) = ⟨_, βs r⟩) ∧
      ∀ a, (⟨_, β' (Fin.natAdd k a)⟩ : Σ j, KindForms n N aPart j) = ⟨_, β a⟩ := by
  have key : ∀ a, ∃ x : KindForms n N aPart ((Fin.append cs c a).inDegree (Fin.append u q a)),
      (⟨_, x⟩ : Σ j, KindForms n N aPart j) =
        Fin.addCases (motive := fun _ => Σ j, KindForms n N aPart j)
          (fun r => ⟨_, βs r⟩) (fun a => ⟨_, β a⟩) a := by
    intro a
    induction a using Fin.addCases with
    | left r => rw [Fin.append_left, Fin.append_left]; exact ⟨βs r, by rw [Fin.addCases_left]⟩
    | right a => rw [Fin.append_right, Fin.append_right]; exact ⟨β a, by rw [Fin.addCases_right]⟩
  choose β' hβ' using key
  exact ⟨β', fun r => (hβ' _).trans (Fin.addCases_left r),
    fun a => (hβ' _).trans (Fin.addCases_right a)⟩

/-- A term with one field at each point on two families of fields. -/
theorem value_formTerm_append [T2Space N] [CompactSpace N] {D : ℕ}
    (oN : Manifold.Orientation (𝓡 n) N)
    (γ : (Fin (k + m) → N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ) {cs : Fin k → WordKind ι}
    {c : Fin m → WordKind ι} {u : Fin k → ℕ} {q : Fin m → ℕ}
    {βs : ∀ r, KindForms n N aPart ((cs r).inDegree (u r))}
    {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))}
    {β' : ∀ a, KindForms n N aPart ((Fin.append cs c a).inDegree (Fin.append u q a))}
    (hl : ∀ r, (⟨_, β' (Fin.castAdd m r)⟩ : Σ j, KindForms n N aPart j) = ⟨_, βs r⟩)
    (hr : ∀ a, (⟨_, β' (Fin.natAdd k a)⟩ : Σ j, KindForms n N aPart j) = ⟨_, β a⟩) :
    (formTerm γ).value oN (Fin.append cs c) (Fin.append u q) β' =
      signParity (((∑ r, (compositeDegree n (cs r).1 (cs r).2.1.length - (u r : ℤ))) +
            ∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ))) *
            (((k + m : ℕ) : ℤ) * n + D) +
          (orderExponent n cs u + orderExponent n c q +
            (∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ))) *
              ∑ r, (u r : ℤ))) *
        formIntegral oN γ (fun y =>
          List.ofFn (fun r => ⟨u r, pointForm (Fin.castAdd m r) (βs r).1 y⟩) ++
            List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (β a).1 y⟩) := by
  have hint : configurationIntegral (emptyOrientation n) oN ((formTerm γ).integrand
      (fun a => (Fin.append cs c a).inDegree (Fin.append u q a)) β') =
      formIntegral oN γ (fun y =>
        List.ofFn (fun r => ⟨u r, pointForm (Fin.castAdd m r) (βs r).1 y⟩) ++
          List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (β a).1 y⟩) := by
    refine congrArg _ (funext fun _ => funext fun y => funext fun w => ?_)
    refine congrArg (fun L : List (HomForm (PowerVector n (k + m))) =>
      (wedgeValue (⟨D, γ y⟩ :: L) (fun a => (w a).2) : ℂ)) ?_
    rw [List.ofFn_add]
    exact congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun a => pointForm_congr (hl a) _ y))
      (congrArg List.ofFn (funext fun a => pointForm_congr (hr a) _ y))
  rw [CornerTerm.value, one_mul, hint, parameterExponent_formTerm, orderExponent_append,
    Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

/-- The kinds of fields of one letter. -/
abbrev letterKinds (inA : Bool) (i : Fin k → ι) : Fin k → WordKind ι :=
  fun r => (inA, ⟨[i r], List.cons_ne_nil _ _⟩)

/-- The sign of the orders of fields of one letter. -/
theorem signParity_orderExponent_letters (inA : Bool) (i : Fin k → ι) (u : Fin k → ℕ) :
    signParity (orderExponent n (letterKinds inA i) u) =
      degreePairSign n inA u := by
  rw [degreePairSign, signParity]
  refine congrArg (fun z : ℤ => (((z.negOnePow : ℤˣ) : ℤ) : ℂ)) ?_
  simp only [orderExponent, List.length_singleton, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

end Generic

variable {n k m : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {ι ρ : Type}
  {deg : ρ → ℕ} {Q : PolarisedManifold n}

/-- A field of one letter on a seam, as a variable. -/
def seamPoint {σ : G.S → Q.N} {inA : Bool}
    (hside : range σ ⊆ bif inA then Q.aPart else Q.aPartᶜ) (i : ι) {u : ℕ}
    (β : formsOn Q (range σ) u) : (compositeSpace n Q.N ι ρ Q.aPart deg).Point :=
  ⟨Sum.inr (inA, ⟨[i], List.cons_ne_nil _ _⟩, u),
    (⟨β.1, β.2.1, fun y hy => β.2.2 y fun h => hy (hside h)⟩ :
      sideForms n Q.N (bif inA then Q.aPart else Q.aPartᶜ) u)⟩

/-- **Seam fields change places with the residual variables** and form one family with the
others. -/
theorem exists_apply_seamPoints {f : List (compositeSpace n Q.N ι ρ Q.aPart deg).Point → StateRing}
    (hf : f ∈ formalFunctionals (compositeSpace n Q.N ι ρ Q.aPart deg) StateRing)
    {σ : G.S → Q.N} {inA : Bool} (hside : range σ ⊆ bif inA then Q.aPart else Q.aPartᶜ)
    (i : Fin k → ι) (K : ℕ) (e : ℤ) (r : List ((Bool × ι × ρ) × ℝ)) (c : Fin m → WordKind ι)
    (u : Fin k → ℕ) (βs : ∀ a, formsOn Q (range σ) (u a)) (q : Fin m → ℕ)
    (β : ∀ a, KindForms n Q.N Q.aPart ((c a).inDegree (q a))) :
    ∃ β' : ∀ a, KindForms n Q.N Q.aPart (((Fin.append
        (letterKinds inA i) c a).inDegree (Fin.append u q a))),
      (∀ a, (⟨_, β' (Fin.castAdd m a)⟩ : Σ j, KindForms n Q.N Q.aPart j) =
        ⟨(inA, ⟨[i a], List.cons_ne_nil _ _⟩, u a),
          ⟨(βs a).1, (βs a).2.1, fun y hy => (βs a).2.2 y fun h => hy (hside h)⟩⟩) ∧
      (∀ a, (⟨_, β' (Fin.natAdd k a)⟩ : Σ j, KindForms n Q.N Q.aPart j) = ⟨_, β a⟩) ∧
      (PowerSeries.coeff K (f (List.ofFn (fun a => seamPoint G hside (i a) (βs a)) ++
          variableList r (fun a => (c a).inDegree (q a)) β))).coeff e =
        signParity (((k : ℤ) * compositeDegree n inA 1 - ∑ a, (u a : ℤ)) *
            (compositeSpace n Q.N ι ρ Q.aPart deg).listDegree (r.map residualVariable)) *
          (PowerSeries.coeff K (f (variableList r (fun a => (Fin.append
            (letterKinds inA i) c a).inDegree (Fin.append u q a)) β'))).coeff e := by
  obtain ⟨β', hl, hr⟩ := exists_appendFields (n := n) (N := Q.N) (aPart := Q.aPart)
    (letterKinds inA i) c u q
    (fun a => ⟨(βs a).1, (βs a).2.1, fun y hy => (βs a).2.2 y fun h => hy (hside h)⟩) β
  refine ⟨β', hl, hr, ?_⟩
  have hlist : r.map residualVariable ++ (List.ofFn (fun a => seamPoint G hside (i a) (βs a)) ++
      List.ofFn fun a => (⟨Sum.inr ((c a).inDegree (q a)), β a⟩ :
        (compositeSpace n Q.N ι ρ Q.aPart deg).Point)) =
      variableList r (fun a => (Fin.append (letterKinds inA i) c a).inDegree (Fin.append u q a))
        β' := by
    rw [variableList, List.ofFn_add]
    refine congrArg (_ ++ ·) (congrArg₂ (· ++ ·)
      (congrArg List.ofFn (funext fun a => ?_)) (congrArg List.ofFn (funext fun a => ?_)))
    · exact (congrArg (fun p : Σ j, KindForms n Q.N Q.aPart j =>
        (⟨Sum.inr p.1, p.2⟩ : (compositeSpace n Q.N ι ρ Q.aPart deg).Point)) (hl a)).symm
    · exact (congrArg (fun p : Σ j, KindForms n Q.N Q.aPart j =>
        (⟨Sum.inr p.1, p.2⟩ : (compositeSpace n Q.N ι ρ Q.aPart deg).Point)) (hr a)).symm
  have hdeg : (compositeSpace n Q.N ι ρ Q.aPart deg).listDegree
      (List.ofFn fun a => seamPoint G hside (i a) (βs a)) =
      (k : ℤ) * compositeDegree n inA 1 - ∑ a, (u a : ℤ) := by
    simp [GradedSpace.listDegree, seamPoint, compositeSpace, Function.comp_def, List.sum_ofFn,
      Finset.sum_sub_distrib]
  rw [variableList, formalFunctionals_swap_blocks hf, hdeg, hlist, coeff_koszulSign_mul]
  rw [show ∀ (a : ℂ) (x : LaurentPolynomial ℂ), (hbarMonomial a 0 * x).coeff e = a * x.coeff e from
    fun a x => by simp [hbarMonomial, ← LaurentPolynomial.smul_eq_C_mul,
      AddMonoidAlgebra.coeff_smul]]
  rfl

/-- **The dependence of a piece on seam fields and glued fields.** -/
theorem exists_pieceTerms (hn : 1 ≤ n) {σ : G.S → Q.N} {ε : ℝ}
    (hσ : IsSeamMap G.seamOrientation Q.boundaryOrientation σ ε) {j : Q.N → P₁.N ⊕ P₂.N}
    (hj : Injective j)
    (hjmap : IsPointMap Q.boundaryOrientation (P₁.boundaryOrientation.sum P₂.boundaryOrientation)
      j (range σ)ᶜ 1)
    (hjd : ∀ z v, mfderiv (𝓡 n) (𝓡 n) j z v = v) (hjopen : IsClopen (G.outer ⁻¹' range j))
    (hrange : j '' (range σ)ᶜ = range G.outer ∩ range j)
    {inA : Bool} (hside : range σ ⊆ bif inA then Q.aPart else Q.aPartᶜ)
    {R : ∀ c : FieldKind ι, KindForms n P.N P.aPart c →ₗ[ℝ] KindForms n Q.N Q.aPart c}
    (hR0 : ∀ c β s, (R c β).1 (σ s) = 0)
    (hRj : ∀ c β z x, G.outer z = j x → ∀ v : Fin c.2.2 → EuclideanSpace ℝ (Fin n),
      β.1 z v = (R c β).1 x fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (v i))
    {f : List (compositeSpace n Q.N ι ρ Q.aPart deg).Point → StateRing}
    (hf : f ∈ formalFunctionals (compositeSpace n Q.N ι ρ Q.aPart deg) StateRing)
    (hlog : ∀ (l : ℕ) (c : Fin l → WordKind ι) (K : ℕ) (e : ℤ)
      (r : List ((Bool × ι × ρ) × ℝ)), HasLogTerms (aPart := Q.aPart) Q.boundaryOrientation c
        fun q β => (PowerSeries.coeff K
          (f (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e)
    (i : Fin k → ι) (K : ℕ) (e : ℤ) (r : List ((Bool × ι × ρ) × ℝ))
    (c : Fin m → WordKind ι) :
    ∃ (T : ℕ) (D : Fin T → ℕ)
      (δ : ∀ t, (Fin (k + m) → G.S ⊕ P.N) → PowerVector n (k + m) [⋀^Fin (D t)]→L[ℝ] ℝ)
      (s : Fin T → ℕ → ℕ → ℂ),
      (∀ t, IsLogForm (δ t) ∧
        ∀ y, δ t y ≠ 0 → IsHeadTail (fun _ => G.outer ⁻¹' range j) y) ∧
      ∀ (u : Fin k → ℕ) (βs : ∀ a, formsOn Q (range σ) (u a)) (q : Fin m → ℕ)
        (β : ∀ a, KindForms n P.N P.aPart ((c a).inDegree (q a))),
        (PowerSeries.coeff K (f (List.ofFn (fun a => seamPoint G hside (i a) (βs a)) ++
            variableList r (fun a => (c a).inDegree (q a)) fun a => R _ (β a)))).coeff e =
          ∑ t, s t (∑ a, u a) (∑ a, q a) * degreePairSign n inA u *
            signParity (orderExponent n c q) *
            formIntegral (G.seamOrientation.sum P.boundaryOrientation) (δ t) (fun y =>
              List.ofFn (fun a => ⟨u a, pointForm (Fin.castAdd m a)
                (seamHead (Manifold.pullback (𝓡 n) (𝓡 n) σ (βs a).1)) y⟩) ++
              List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (boundaryTail (β a).1) y⟩) := by
  let cs : Fin k → WordKind ι := letterKinds inA i
  obtain ⟨ts, hts, hv⟩ := hlog (k + m) (Fin.append cs c) K e r
  choose δ hδ hsupp hval using fun t : Fin ts.length =>
    exists_seamPieceForm G hn hσ hj hjmap hjd hjopen hrange (k := k) (m := m)
      (hts (ts.get t) (ts.get_mem t))
  -- the degrees of the seam fields and of the residual variables
  set dres : ℤ := (compositeSpace n Q.N ι ρ Q.aPart deg).listDegree (r.map residualVariable)
  set Cs : ℤ := k * compositeDegree n inA 1
  set C : ℤ := ∑ a, compositeDegree n (c a).1 (c a).2.1.length
  refine ⟨ts.length, fun t => (ts.get t).2.1, δ, fun t U V => (ts.get t).1 * (ε : ℂ) ^ k *
    signParity ((Cs - U) * dres + (Cs - U + (C - V)) * (((k + m : ℕ) : ℤ) * n + (ts.get t).2.1) +
      (C - V) * U), fun t => ⟨hδ t, hsupp t⟩, fun u βs q β => ?_⟩
  obtain ⟨β', hl, hr, hval'⟩ := exists_apply_seamPoints G hf hside i K e r c u βs q
    fun a => R _ (β a)
  have hC : ∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) = C - ∑ a, q a := by
    simp [C, Finset.sum_sub_distrib]
  refine hval'.trans ((congrArg (_ * ·) (hv _ β')).trans ?_)
  rw [← Fin.sum_univ_fun_getElem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [List.get_eq_getElem]
  rw [value_formTerm_append _ _ hl hr, hC,
    show ∑ a, (compositeDegree n (cs a).1 (cs a).2.1.length - (u a : ℤ)) = Cs - ∑ a, u a by
      simp [cs, Cs, Finset.sum_sub_distrib]]
  have hI := hval t u βs q (fun a => (R _ (β a)).1) (fun a => (β a).1) (fun a => (R _ (β a)).2.1)
    (fun a => (β a).2.1) (fun a => hR0 _ _) fun a => hRj ((c a).inDegree (q a)) (β a)
  simp only [List.get_eq_getElem] at hI ⊢
  rw [hI]
  simp only [signParity_add, signParity_orderExponent_letters, Nat.cast_sum]
  simp only [signParity]
  ring

end QuantisationTheory.BVBFV.GluedRegular

end
