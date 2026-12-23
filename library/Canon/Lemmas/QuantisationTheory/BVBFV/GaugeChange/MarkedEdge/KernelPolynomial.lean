/-
The kernel with a mark along a polynomial family of propagators.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.FaceKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.KernelDegree

/-!
# The kernel with a mark along a polynomial family

Up to the factor `-iℏ⁻¹` the kernel with a mark is the collapsing field of the sums over the
internal edges of the forms of the faces with the mark there.  So along a polynomial family of
propagators its values are polynomials in the parameter, with collapsing fields of degree zero as
coefficients.

## Main definitions

* `QuantisationTheory.BVBFV.markedFormSum`: the forms of the faces with a mark, with their signs.
* `QuantisationTheory.BVBFV.markedFormFamily`: those for another propagator.

## Main results

* `QuantisationTheory.BVBFV.listKernelValue_markedKernel_eq_faceKernel`: the kernel as a field of
  forms.
* `QuantisationTheory.BVBFV.exists_markedKernel_polynomial`: **the coefficients along a family.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- A real number as a constant series. -/
theorem algebraMap_stateRing_eq (r : ℝ) :
    algebraMap ℝ StateRing r = constantCoefficient (r : ℂ) 0 :=
  ext_seriesCoefficient fun K e => by
    simp [seriesCoefficient, constantCoefficient, hbarMonomial, PowerSeries.algebraMap_apply]

/-- A real multiple of a constant series. -/
theorem realSMul_constantCoefficient (r : ℝ) (c : ℂ) (e : ℤ) :
    r • constantCoefficient c e = constantCoefficient ((r : ℂ) * c) e := by
  rw [Algebra.smul_def, algebraMap_stateRing_eq]
  simp only [constantCoefficient, hbarMonomial, ← map_mul]
  simp [map_mul, mul_assoc]

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N)

/-- The sign of a collapse of degree zero over that of a collapse of degree one. -/
def markedSign {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial} (S : List (G.variables ι).Point)
    (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) : ℝ :=
  let f : ℤ := (k' : ℤ) * (n + 1) + (boundaryCount G S : ℤ) * n
  let dimP : ℤ := ((k' : ℤ) + 1) * (n + 1) + (boundaryCount G S : ℤ) * n
  signValue (markCollapseSign Q * (dimP + f * (externalTotal Q + 1)).negOnePow)

open Classical in
/-- The forms of the faces with `λ` on one internal edge, summed with the sign of a collapse of
degree zero. -/
def markedFormSum (lam : P.PairForm q) (oN : Manifold.Orientation (𝓡 n) P.N) (inA : Bool) {k' : ℕ}
    (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
    (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin (boundaryFaceDegree V G S τ Q - 1)]→L[ℝ] ℝ :=
  markedSign V G S Q •
    ∑ h ∈ internalHeads V G τ S Q, markedFaceForm lam Q h oN inA

/-- The constant of a collapse with a mark. -/
theorem markedScalar_eq_mul_collapseScalar (inA : Bool) {k' : ℕ}
    (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
    (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    markedScalar V G inA τ S Q =
      markedSign V G S Q • (constantCoefficient (-Complex.I) (-1) *
        collapseScalar V G inA τ S Q) := by
  simp only [markedScalar, collapseScalar, constantCoefficient, hbarMonomial, ← map_mul]
  rw [show ∀ (a b : ℂ) (i j : ℤ), LaurentPolynomial.C a * LaurentPolynomial.T i *
      (LaurentPolynomial.C b * LaurentPolynomial.T j) =
      (LaurentPolynomial.C (a * b) * LaurentPolynomial.T (i + j) : LaurentPolynomial ℂ) from
    fun a b i j => by rw [map_mul, LaurentPolynomial.T_add]; ring]
  refine Eq.trans ?_ (realSMul_constantCoefficient _ _ _).symm
  simp only [constantCoefficient, hbarMonomial]
  have hsq : ∀ s : ℤˣ, (((s : ℤˣ) : ℤ) : ℂ) * (((s : ℤˣ) : ℤ) : ℂ) = 1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  refine congrArg PowerSeries.C
    (congrArg₂ (fun a b => LaurentPolynomial.C a * LaurentPolynomial.T b)
    ?_ (by ring))
  simp only [markedSign, signValue, externalTotal, Units.val_mul, Int.cast_mul,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  have key : ∀ a m u J : ℂ, u * u = 1 → a * m * J =
      m * u * (-Complex.I * (a * u * Complex.I * J)) := fun a m u J hu => by
    linear_combination (-a * m * J) * hu + (a * m * J * (u * u)) * Complex.I_mul_I
  simp only [mul_assoc]
  simpa only [mul_assoc] using key _ _ _ _ (hsq _)

variable [T2Space P.N] [CompactSpace P.N]

open Classical in
/-- **The kernel with a mark is a multiple of a field of forms.** -/
theorem listKernelValue_markedKernel_eq_faceKernel (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hA : IsClopen G.aPart) {lam : P.PairForm q}
    (hlam : IsSmoothOnTwoPoints P lam) (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ)
    (S : List (G.variables ι).Point) {g : List (G.variables ι).Point → StateRing}
    (hg : g ∈ formalFunctionals (G.variables ι) StateRing) :
    listKernelValue (markedKernel V G lam oN K S) g =
      constantCoefficient (-Complex.I) (-1) *
        listKernelValue (faceKernel V G oN K
          (q := fun _ τ S Q => boundaryFaceDegree V G S τ Q - 1)
          (fun inA _ τ S Q => markedFormSum V G lam oN inA τ S Q) S) g := by
  simp only [markedKernel, faceKernel, listKernelValue_flatMap]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun inA _ => ?_)
  split_ifs with hS
  swap
  · simp
  simp only [listKernelValue_flatMap, Finset.sum_map_toList]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun k' _ => ?_)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Q hQ => ?_
  have hQ' := (Finset.mem_filter.1 hQ).2
  obtain ⟨L, hL⟩ := exists_linearMap_collapsedEntry oN inA (externalWord V G τ S Q)
    (boundaryFaceDegree V G S τ Q - 1) hg
  simp only [markedEntry, listKernelValue_map_mul]
  let σ : HalfEdge V G τ S → sideForms n P.N (bif inA then G.aPart else G.aPartᶜ)
      (boundaryFaceDegree V G S τ Q - 1) := fun h =>
    ⟨markedFaceForm lam Q h oN inA,
      markedFaceForm_mem_sideForms hincl heta hA hlam hS hQ'.1 h oN⟩
  have hσ : markedFormSum V G lam oN inA τ S Q =
      (markedSign V G S Q • ∑ h ∈ internalHeads V G τ S Q, σ h : sideForms n P.N _ _).1 := by
    simp [markedFormSum, σ]
  rw [hσ, ← hL, map_smul, map_sum, markedScalar_eq_mul_collapseScalar]
  simp only [Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hL]
  refine congrArg (_ • ·) ?_
  simp only [σ]
  ring

section Propagator

variable {V G} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}
  {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (η : P.PairForm n)

omit [T2Space P.N] [CompactSpace P.N] in
/-- The internal factors with given forms do not see the propagator. -/
theorem internalFactorsWith_with_eta (η' : HalfEdge V G τ S → Σ r, P.PairForm r)
    (x : Fin (k' + 1) → P.M) (yb : Fin (boundaryCount G S) → P.N) :
    internalFactorsWith (G := { G with eta := η }) η' Q x yb =
      internalFactorsWith (G := G) η' Q x yb := by
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl (List.map_congr_left fun b _ => ?_))
    (List.filterMap_congr fun (h : HalfEdge V G τ S) _ => ?_)
  · exact Prod.ext (sigma_comp_congr (boundaryForm_with_eta η _ (yb b)) rfl) rfl
  · rcases Q h with - | h'
    · rfl
    · rcases hf : h.field with i | i <;> have hf' := (field_with_eta η h).trans hf
      · simp only [hf']
        exact congrArg some (Prod.ext (sigma_comp_congr
          (congrArg (fun p : P.M × P.M => (⟨(η' h).1, (η' h).2 p⟩ :
              HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))))
            (Prod.ext (point_with_eta η x yb h) (point_with_eta η x yb h')))
          (congrArg₂ ContinuousLinearMap.prod (pointDeriv_with_eta η yb h)
            (pointDeriv_with_eta η yb h'))) rfl)
      · simp only [hf']
        rfl

omit [T2Space P.N] [CompactSpace P.N] in
/-- The forms of the faces with given forms do not see the propagator. -/
theorem variedFaceForm_with_eta (η' : HalfEdge V G τ S → Σ r, P.PairForm r)
    (oN : Manifold.Orientation (𝓡 n) P.N) (inA : Bool) (r : ℕ) :
    variedFaceForm (G := { G with eta := η }) η' Q oN inA r =
      variedFaceForm (G := G) η' Q oN inA r := by
  classical
  funext y
  unfold variedFaceForm
  refine if_congr Iff.rfl (congrArg formOfValues (funext fun v => congrArg (_ * ·) ?_)) rfl
  refine congrArg (fun F : ConfigurationVector n k' (boundaryCount G S) → ℝ =>
    ∫ u in relativeDomain (boundaryCount G S), F u) (funext fun u => ?_)
  refine congrArg (Filter.limUnder (nhdsWithin 0 (Set.Ioi 0))) (funext fun t => ?_)
  exact congrArg (fun l : List (Factor n (k' + 1) (boundaryCount G S) S.length) => wedgeValue
    (l.map fun f => (⟨f.1.1, f.1.2.compContinuousLinearMap (collapseDeriv G y t (0, u))⟩ :
      HomForm (EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' (boundaryCount G S))))
    (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)))
    (internalFactorsWith_with_eta η η' (collapsePoints G y t (0, u)).1
      (collapsePoints G y t (0, u)).2)

omit [T2Space P.N] [CompactSpace P.N] in
/-- The internal heads do not see the propagator. -/
theorem isInternalHead_with_eta (h : HalfEdge V G τ S) :
    isInternalHead (G := { G with eta := η }) Q h = isInternalHead (G := G) Q h :=
  congrArg (fun f : ι ⊕ ι => (Q h).isSome && f.isLeft) (field_with_eta η h)

omit [T2Space P.N] [CompactSpace P.N] in
/-- The degrees before an edge do not see the propagator. -/
theorem headDegreeSum_with_eta (h : HalfEdge V G τ S) :
    headDegreeSum (G := { G with eta := η }) Q h = headDegreeSum (G := G) Q h := by
  classical
  have hslots : subgraphFactorSlots (G := { G with eta := η }) Q =
      subgraphFactorSlots (G := G) Q := by
    unfold subgraphFactorSlots
    exact congrArg₂ (· ++ ·) rfl (congrArg (List.map Sum.inr)
      (List.filter_congr fun (g : HalfEdge V G τ S) _ => isInternalHead_with_eta η g))
  unfold headDegreeSum
  rw [hslots]
  refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  rcases z with (v | b) | g
  · rfl
  · refine congrArg Nat.cast (?_ : variableFormDegree { G with eta := η }
        (S.get ((boundaryPositions G S).get b)).1 =
      variableFormDegree G (S.get ((boundaryPositions G S).get b)).1)
    rcases (S.get ((boundaryPositions G S).get b)).1 with ⟨_ | _, _, r⟩ | c <;> rfl
  · rfl

omit [T2Space P.N] [CompactSpace P.N] in
/-- The sign of a marked collapse does not see the propagator. -/
theorem markedSign_with_eta :
    markedSign V { G with eta := η } S Q = markedSign V G S Q := by
  have hext : ((externalInsertions V { G with eta := η } τ S Q).map
      fun h => fieldDegree n (HalfEdge.field (G := { G with eta := η }) h)) =
        (externalInsertions V G τ S Q).map fun h => fieldDegree n h.field :=
    List.map_congr_left fun (h : HalfEdge V G τ S) _ =>
      congrArg (fieldDegree n) (field_with_eta η h)
  unfold markedSign markCollapseSign externalTotal
  rw [hext]
  rfl

variable (lam : P.PairForm q) (hincl : G.incl = P.incl) {inA : Bool}
  (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) (hQ : IsJoining V G τ S Q)

include hincl hS hQ in
omit [T2Space P.N] [CompactSpace P.N] in
open Classical in
/-- With `λ` at one head and a polynomial family elsewhere the form of a face is a polynomial. -/
theorem exists_variedFaceForm_mark_polynomial (hlam : IsSmoothOnTwoPoints P lam)
    (hA : IsClopen G.aPart) {D : ℕ} {e : Fin D → P.PairForm n}
    (he : ∀ i, IsSmoothOnTwoPoints P (e i)) (oN : Manifold.Orientation (𝓡 n) P.N)
    (h : HalfEdge V G τ S) (r : ℕ) :
    ∃ β : ℕ → (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ,
      (∀ i, β i ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) r) ∧
      ∀ m', (internalHeads V G τ S Q).card * D + 1 ≤ m' → ∀ t : ℝ,
        variedFaceForm (update (fun _ => ⟨n, ∑ i : Fin D, t ^ (i : ℕ) • e i⟩) h ⟨q, lam⟩)
          Q oN inA r = ∑ i ∈ Finset.range m', t ^ i • β i := by
  let d : HalfEdge V G τ S → ℕ := fun g => if g = h then q else n
  let cast' : ∀ {a b : ℕ}, a = b → P.PairForm b → P.PairForm a := fun e x => e ▸ x
  let f : ∀ g, Option (Fin D) → P.PairForm (d g) := fun g i =>
    if hg : g = h then cast' (if_pos hg) lam else cast' (if_neg hg) (i.elim 0 e)
  let χ : HalfEdge V G τ S → Option (Fin D) → ℝ := fun g i =>
    if g = h then (i.elim 1 fun _ => 0) else i.elim 0 fun _ => 1
  let w : Option (Fin D) → ℕ := fun i => i.elim 0 fun j => j
  have hcast : ∀ {a b : ℕ} (e : a = b) (x : P.PairForm b), IsSmoothOnTwoPoints P x →
      IsSmoothOnTwoPoints P (cast' e x) := by
    intro a b e x hx
    subst e
    exact hx
  have hlin : ∀ {a b : ℕ} (e : a = b) (s : Option (Fin D) → ℝ)
      (x : Option (Fin D) → P.PairForm b),
      (⟨a, ∑ i, s i • cast' e (x i)⟩ : Σ r, P.PairForm r) = ⟨b, ∑ i, s i • x i⟩ := by
    intro a b e s x
    subst e
    rfl
  have hf : ∀ g i, IsSmoothOnTwoPoints P (f g i) := by
    intro g i
    have hzero : IsSmoothOnTwoPoints P (0 : P.PairForm n) := by
      simpa using isSmoothOnTwoPoints_sum (P := P) (q := n) (∅ : Finset Empty) (fun _ => 0)
        (e := fun i => i.elim) fun i => i.elim
    dsimp only [f]
    split_ifs with hg
    · exact hcast (if_pos hg) _ hlam
    · rcases i with _ | j
      · exact hcast (if_neg hg) _ hzero
      · exact hcast (if_neg hg) _ (he j)
  let F := fun c : internalHeads V G τ S Q → Option (Fin D) =>
    (∏ g, χ g.1 (c g)) • variedFaceForm (edgeChoice f c) Q oN inA r
  refine ⟨fun i => ∑ c ∈ Finset.univ.filter (fun c => ∑ g, w (c g) = i), F c,
    fun i => Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (variedFaceForm_mem_sideForms
      hincl (isSmoothOnTwoPoints_edgeChoice hf c) hS hQ oN hA _), fun m' hm t => ?_⟩
  have hdeg : ∀ c : internalHeads V G τ S Q → Option (Fin D),
      ∑ g, w (c g) ∈ Finset.range m' := fun c => Finset.mem_range.2 (by
    have h₁ : ∑ g, w (c g) ≤ (internalHeads V G τ S Q).card * D :=
      (Finset.sum_le_sum fun g _ => show w (c g) ≤ D by
        rcases c g with _ | j
        · exact Nat.zero_le _
        · exact j.2.le).trans_eq (by simp)
    omega)
  have hη : update (fun _ => (⟨n, ∑ i : Fin D, t ^ (i : ℕ) • e i⟩ : Σ r, P.PairForm r)) h
      ⟨q, lam⟩ = fun g => ⟨d g, ∑ i, (χ g i * t ^ w i) • f g i⟩ := by
    funext g
    rcases eq_or_ne g h with rfl | hne
    · rw [update_self,
        show f g = fun _ => cast' (if_pos rfl) lam from funext fun i => dif_pos rfl,
        show χ g = fun i => i.elim 1 fun _ => 0 from funext fun i => if_pos rfl,
        hlin (if_pos rfl) _ fun _ => lam]
      simp [Fintype.sum_option, w]
    · rw [update_of_ne hne,
        show f g = fun i => cast' (if_neg hne) (i.elim 0 e) from funext fun i => dif_neg hne,
        show χ g = fun i => i.elim 0 fun _ => 1 from funext fun i => if_neg hne,
        hlin (if_neg hne) _ fun i => i.elim 0 e]
      simp [Fintype.sum_option, w]
  rw [hη, variedFaceForm_sum hincl hS hQ (fun g i => χ g i * t ^ w i) hf oN r,
    ← Finset.sum_fiberwise_of_maps_to (fun c _ => hdeg c)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (Finset.mem_filter.1 hc).2]
  simp only [F, smul_smul, mul_comm]

omit [T2Space P.N] [CompactSpace P.N] in
/-- The joinings do not see the propagator. -/
theorem isJoining_with_eta (hQ : IsJoining V G τ S Q) :
    IsJoining V { G with eta := η } τ S Q := fun (h h' : HalfEdge V G τ S) hh => by
  refine ⟨(hQ h h' hh).1, ?_⟩
  have hj := (hQ h h' hh).2
  exact ⟨by rw [field_with_eta η h, field_with_eta η h']; exact hj.1, hj.2⟩

include hincl hS hQ in
omit [T2Space P.N] [CompactSpace P.N] in
open Classical in
/-- **The form of a face with a mark for another propagator.** -/
theorem markedFaceForm_with_eta (hη : IsSmoothOnTwoPoints P η) (hlam : IsSmoothOnTwoPoints P lam)
    (hq : q + 1 = n) (oN : Manifold.Orientation (𝓡 n) P.N) {h h' : HalfEdge V G τ S}
    (hh : isInternalHead Q h = true) (hg : Q h = some h') (y₁ : P.N) :
    markedFaceForm (G := { G with eta := η }) lam Q h oN inA =
      (if k' * (n + 1) + boundaryCount G S * n + 1 ≤ internalDegree V G τ S Q then
        signValue (sortingSign (actionOrder V G τ S (collapsedRank V G τ S Q HalfEdge.position)) *
          internalParity V G S τ Q y₁ * (headDegreeSum Q h).negOnePow) else 0) •
        variedFaceForm (update (fun _ => ⟨n, η⟩) h ⟨q, lam⟩) Q oN inA
          (boundaryFaceDegree V G S τ Q - 1) := by
  funext y
  have hvar : variedFaceForm (G := { G with eta := η })
      (markForms (G := { G with eta := η }) lam h) Q oN inA (boundaryFaceDegree V G S τ Q - 1) =
      variedFaceForm (G := G) (update (fun _ => ⟨n, η⟩) h ⟨q, lam⟩) Q oN inA
        (boundaryFaceDegree V G S τ Q - 1) :=
    variedFaceForm_with_eta η (update (fun _ => ⟨n, η⟩) h ⟨q, lam⟩) oN inA _
  by_cases hle : k' * (n + 1) + boundaryCount G S * n + 1 ≤ internalDegree V G τ S Q
  · rw [if_pos hle]
    refine congrArg₂ (· • ·) (congrArg signValue ?_) (congrFun hvar y)
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg sortingSign (collapsedAction_with_eta η))
      ((internalParity_eq_dataSign (G := { G with eta := η }) y).symm.trans
        (internalParity_with_eta hS hQ η hη y y₁)))
      (congrArg Int.negOnePow (headDegreeSum_with_eta η h))
  · rw [if_neg hle, zero_smul]
    refine smul_eq_zero_of_right (_ : ℝ) (variedFaceForm_markForms_eq_zero
      (G := { G with eta := η }) hincl hη
      hlam hq hS (isJoining_with_eta η hQ) ((isInternalHead_with_eta η h).trans hh) hg
      (?_ : internalDegree V G τ S Q ≠ boundaryFaceDegree V G S τ Q - 1 + 1 +
        (k' * (n + 1) + boundaryCount G S * n)) oN y)
    rw [boundaryFaceDegree]
    omega

include hincl hS hQ in
omit [T2Space P.N] [CompactSpace P.N] in
/-- **The forms of the faces with a mark along a polynomial family** are polynomials whose
coefficients are smooth forms on the part, zero where the degree is too low. -/
theorem exists_markedFormSum_polynomial (hlam : IsSmoothOnTwoPoints P lam) (hA : IsClopen G.aPart)
    (hq : q + 1 = n) {D : ℕ} {e : Fin D → P.PairForm n} (he : ∀ i, IsSmoothOnTwoPoints P (e i))
    (oN : Manifold.Orientation (𝓡 n) P.N) :
    ∃ α : ℕ → (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin (boundaryFaceDegree V G S τ Q - 1)]→L[ℝ] ℝ,
      (∀ i, α i ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ)
        (boundaryFaceDegree V G S τ Q - 1)) ∧
      (internalDegree V G τ S Q < k' * (n + 1) + boundaryCount G S * n + 1 → ∀ i, α i = 0) ∧
      ∀ m', (internalHeads V G τ S Q).card * D + 1 ≤ m' → ∀ t : ℝ,
        markedFormSum V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } lam oN inA τ S Q =
          ∑ i ∈ Finset.range m', t ^ i • α i := by
  classical
  rcases isEmpty_or_nonempty P.N with hN | ⟨⟨y₁⟩⟩
  · exact ⟨fun _ => 0, fun _ => Submodule.zero_mem _, fun _ _ => rfl,
      fun _ _ _ => funext fun y => isEmptyElim y⟩
  choose β hβ hsum using fun h => exists_variedFaceForm_mark_polynomial lam hincl hS hQ hlam hA he
    oN h (boundaryFaceDegree V G S τ Q - 1)
  let C : HalfEdge V G τ S → ℝ := fun h =>
    if k' * (n + 1) + boundaryCount G S * n + 1 ≤ internalDegree V G τ S Q then
      signValue (sortingSign (actionOrder V G τ S (collapsedRank V G τ S Q HalfEdge.position)) *
        internalParity V G S τ Q y₁ * (headDegreeSum Q h).negOnePow) else 0
  refine ⟨fun i => markedSign V G S Q • ∑ h ∈ internalHeads V G τ S Q, C h • β h i,
    fun i => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun h _ =>
      Submodule.smul_mem _ _ (hβ h i)),
    fun hlt i => by simp [C, not_le.2 hlt], fun m' hm t => ?_⟩
  have hsη : IsSmoothOnTwoPoints P (∑ i : Fin D, t ^ (i : ℕ) • e i) :=
    isSmoothOnTwoPoints_sum _ _ he
  have hheads : internalHeads V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } τ S Q =
      internalHeads V G τ S Q :=
    @Finset.filter_congr _ _ _ (_) (_) _ fun (g : HalfEdge V G τ S) _ => by
      rw [isInternalHead_with_eta _ g]
  have hterm : ∀ h ∈ internalHeads V G τ S Q,
      markedFaceForm (G := { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i }) lam Q h oN inA =
        ∑ i ∈ Finset.range m', t ^ i • (C h • β h i) := by
    intro h hh
    obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1
      (Bool.and_eq_true_iff.1 (Finset.mem_filter.1 hh).2).1
    refine (markedFaceForm_with_eta _ lam hincl hS hQ hsη hlam hq oN (Finset.mem_filter.1 hh).2
      hh' y₁).trans ?_
    rw [hsum h m' hm t, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_smul, mul_comm]
  refine Eq.trans (congrArg₂ (· • ·) (markedSign_with_eta _)
    ((congrArg (fun s : Finset (HalfEdge V G τ S) => ∑ h ∈ s,
      markedFaceForm (G := { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i }) lam Q h oN inA)
      hheads).trans (Finset.sum_congr rfl hterm))) ?_
  refine (congrArg (markedSign V G S Q • ·) Finset.sum_comm).trans (Finset.smul_sum.trans
    (Finset.sum_congr rfl fun i _ => ?_))
  exact (congrArg _ Finset.smul_sum.symm).trans ((smul_smul _ _ _).trans
    ((congrArg (· • _) (mul_comm _ _)).trans (smul_smul _ _ _).symm))

end Propagator

variable {V G}

open Classical in
/-- A field of forms of one degree less than those of the faces, zero where that degree is
negative, has degree zero, also after scaling. -/
theorem isEvenKernel_faceKernel_scaled (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) P.N)
    {K : ℕ} (a : StateRing)
    {σ : ∀ (_ : Bool) (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
      (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)),
      (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin (boundaryFaceDegree V G S τ Q - 1)]→L[ℝ] ℝ}
    (hσ : ∀ inA k' τ S Q, IsOnPart G inA S → IsCollapsedGraph V G τ S inA Q →
      internalDegree V G τ S Q < k' * (n + 1) + boundaryCount G S * n + 1 → σ inA k' τ S Q = 0)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    IsEvenKernel (fun S => (faceKernel V G oN K
      (q := fun _ τ S Q => boundaryFaceDegree V G S τ Q - 1) σ S).map
        fun c => (a * c.1, c.2)) F := by
  intro S c' hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  simp only [faceKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with hS
  swap
  · simp at hc
  simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    Finset.mem_filter, List.mem_map] at hc
  obtain ⟨k', -, τ, Q, hQ, d, hd, rfl⟩ := hc
  have hdeg := internalDegree_add hS hQ
  by_cases hle : k' * (n + 1) + boundaryCount G S * n + 1 ≤ internalDegree V G τ S Q
  · have hr : ((boundaryFaceDegree V G S τ Q - 1 : ℕ) : ℤ) = (internalDegree V G τ S Q : ℤ) -
        (k' * (n + 1) + boundaryCount G S * n : ℕ) - 1 := by
      rw [boundaryFaceDegree]
      omega
    unfold collapsedEntry at hd
    split_ifs at hd with hJ hσ' hn'
    · obtain rfl := List.mem_singleton.1 hd
      refine ⟨by simp, Or.inl ?_⟩
      simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at hdeg ⊢
      show compositeDegree n inA (externalWord V G τ S Q).length -
        ((boundaryFaceDegree V G S τ Q - 1 : ℕ) : ℤ) = (List.map _ S).sum
      omega
    · simp at hd
    · obtain rfl := List.mem_singleton.1 hd
      refine ⟨by simp, Or.inl ?_⟩
      have hJ' : (externalWord V G τ S Q).length = 0 := by
        rw [List.length_eq_zero_iff]; exact not_not.1 hJ
      have h0 : compositeDegree n inA 0 = n := by cases inA <;> simp [compositeDegree]
      rw [hJ', h0] at hdeg
      show (0 : ℤ) = (G.variables ι).listDegree S
      omega
    · simp at hd
  · have hzero := hσ inA k' τ S Q hS hQ (not_le.1 hle)
    unfold collapsedEntry at hd
    split_ifs at hd with hJ hσ' hn'
    · obtain rfl := List.mem_singleton.1 hd
      refine ⟨by simp, Or.inr fun pre post => ?_⟩
      simp only [List.singleton_append]
      have h0 := hF.2.1 pre post
        (Sum.inr (inA, ⟨externalWord V G τ S Q, hJ⟩, boundaryFaceDegree V G S τ Q - 1)) 0
        (0 : sideForms n P.N (bif inA then G.aPart else G.aPartᶜ)
          (boundaryFaceDegree V G S τ Q - 1))
      refine (congrArg (fun z => F (pre ++ ⟨_, z⟩ :: post)) (Subtype.ext ?_)).trans
        (h0.trans (zero_smul ℝ _))
      exact hzero.trans (zero_smul ℝ (0 : _)).symm
    · simp at hd
    · obtain rfl := List.mem_singleton.1 hd
      exact ⟨by simp, Or.inr fun pre post => by rw [boundaryFaceDegree] at hn'; omega⟩
    · simp at hd

variable (V G)

/-- A field of forms does not see the propagator. -/
theorem faceKernel_with_eta (η : P.PairForm n)
    (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ)
    {p : ∀ (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point),
      (HalfEdge V G τ S → Option (HalfEdge V G τ S)) → ℕ}
    (σ : ∀ (_ : Bool) (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
      (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)),
      (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin (p k' τ S Q)]→L[ℝ] ℝ)
    (S : List (G.variables ι).Point) :
    faceKernel V { G with eta := η } oN K (q := p) σ S = faceKernel V G oN K (q := p) σ S := by
  classical
  refine List.flatMap_congr fun inA _ => if_congr Iff.rfl ?_ rfl
  refine List.flatMap_congr fun k' _ => List.flatMap_congr fun τ _ => ?_
  refine Eq.trans ?_ (List.flatMap_congr (l := (@Finset.filter
      (HalfEdge V G τ S → Option (HalfEdge V G τ S)) (IsCollapsedGraph V G τ S inA)
      (fun _ => Classical.propDecidable _) Finset.univ).toList)
    (f := fun Pj => (collapsedEntry G oN inA (externalWord V { G with eta := η } τ S Pj) _
      (σ inA k' τ S Pj)).map fun c => (PowerSeries.X ^ (k' + 1) *
        (collapseScalar V { G with eta := η } inA τ S Pj * c.1), c.2)) fun Pj _ => ?_)
  · refine congrArg (fun s : Finset (HalfEdge V G τ S → Option (HalfEdge V G τ S)) =>
      s.toList.flatMap fun Pj => (collapsedEntry G oN inA
        (externalWord V { G with eta := η } τ S Pj) _ (σ inA k' τ S Pj)).map fun c =>
          (PowerSeries.X ^ (k' + 1) * (collapseScalar V { G with eta := η } inA τ S Pj * c.1),
            c.2)) ?_
    exact @Finset.filter_congr _ _ _ (_) (_) _ fun Pj _ => isCollapsedGraph_with_eta V G η inA Pj
  · rw [externalWord_with_eta V G η Pj, collapseScalar_with_eta V G η τ S inA Pj]

/-- The forms with a mark for another propagator, as forms on the subgraphs of `G`. -/
def markedFormFamily (η : P.PairForm n) (lam : P.PairForm q)
    (oN : Manifold.Orientation (𝓡 n) P.N) (inA : Bool) (k' : ℕ)
    (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
    (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin (boundaryFaceDegree V G S τ Q - 1)]→L[ℝ] ℝ :=
  markedFormSum V { G with eta := η } lam oN inA τ S Q

/-- The kernel with a mark for another propagator as a field of forms on the subgraphs of `G`. -/
theorem listKernelValue_markedKernel_with_eta (hincl : G.incl = P.incl) (hA : IsClopen G.aPart)
    {lam : P.PairForm q} (hlam : IsSmoothOnTwoPoints P lam) {η : P.PairForm n}
    (hη : IsSmoothOnTwoPoints P η) (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ)
    (S : List (G.variables ι).Point) {g : List (G.variables ι).Point → StateRing}
    (hg : g ∈ formalFunctionals (G.variables ι) StateRing) :
    listKernelValue (markedKernel V { G with eta := η } lam oN K S) g =
      constantCoefficient (-Complex.I) (-1) *
        listKernelValue (faceKernel V G oN K
          (q := fun _ τ S Q => boundaryFaceDegree V G S τ Q - 1)
          (markedFormFamily V G η lam oN) S) g := by
  rw [← faceKernel_with_eta V G η oN K (markedFormFamily V G η lam oN) S]
  exact listKernelValue_markedKernel_eq_faceKernel V { G with eta := η } hincl hη hA hlam oN K S hg

/-- **Along a polynomial family of propagators the values of the kernel with a mark are
polynomials**, with collapsing fields of degree zero as coefficients. -/
theorem exists_markedKernel_polynomial (hincl : G.incl = P.incl) (hA : IsClopen G.aPart)
    {lam : P.PairForm q} (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    {D : ℕ} {e : Fin D → P.PairForm n} (he : ∀ i, IsSmoothOnTwoPoints P (e i))
    (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ) :
    ∃ κ : ℕ → List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point),
      (∀ i, IsWordKernel G (κ i)) ∧
      (∀ i S, ∀ c ∈ κ i S, ∀ j, j = 0 ∨ K < j → PowerSeries.coeff j c.1 = 0) ∧
      (∀ i, ∀ g ∈ formalFunctionals (G.variables ι) StateRing, IsEvenKernel (κ i) g) ∧
      ∀ S : List (G.variables ι).Point,
        (∀ i, K * maxArity V * D + 1 ≤ i → κ i S = []) ∧
        ∀ g ∈ formalFunctionals (G.variables ι) StateRing, ∀ t : ℝ,
          listKernelValue (markedKernel V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i }
              lam oN K S) g =
            ∑ i ∈ Finset.range (K * maxArity V * D + 1), t ^ i • listKernelValue (κ i S) g := by
  classical
  let p : ∀ (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point),
      (HalfEdge V G τ S → Option (HalfEdge V G τ S)) → ℕ :=
    fun _ τ S Q => boundaryFaceDegree V G S τ Q - 1
  have hpoly : ∀ (inA : Bool) (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial)
      (S : List (G.variables ι).Point) (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)),
      ∃ α : ℕ → (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin (p k' τ S Q)]→L[ℝ] ℝ,
        IsOnPart G inA S → IsCollapsedGraph V G τ S inA Q →
          (∀ i, α i ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) (p k' τ S Q)) ∧
          (internalDegree V G τ S Q < k' * (n + 1) + boundaryCount G S * n + 1 →
            ∀ i, α i = 0) ∧
          ∀ m', (internalHeads V G τ S Q).card * D + 1 ≤ m' → ∀ t : ℝ,
            markedFormSum V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } lam oN inA τ S Q =
              ∑ i ∈ Finset.range m', t ^ i • α i := by
    intro inA k' τ S Q
    by_cases h : IsOnPart G inA S ∧ IsCollapsedGraph V G τ S inA Q
    swap
    · exact ⟨fun _ => 0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
    obtain ⟨α, hα⟩ := exists_markedFormSum_polynomial lam hincl h.1 h.2.1 hlam hA hq he oN
    exact ⟨α, fun _ _ => hα⟩
  choose α hα using hpoly
  refine ⟨fun i S => if i < K * maxArity V * D + 1 then
      (faceKernel V G oN K (q := p) (fun inA k' τ S Q => α inA k' τ S Q i) S).map
        fun c => (constantCoefficient (-Complex.I) (-1) * c.1, c.2) else [],
    fun i S c hc => ?_, fun i S c hc j hj => ?_, fun i g hg S c hc => ?_,
    fun S => ⟨fun i hi => if_neg (not_lt.2 hi), fun g hg t => ?_⟩⟩
  · dsimp only at hc
    split_ifs at hc with h
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      exact isWordKernel_faceKernel V G oN S c' hc'
    · exact absurd hc List.not_mem_nil
  · dsimp only at hc
    split_ifs at hc with h
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      rw [constantCoefficient, PowerSeries.coeff_C_mul, coeff_faceKernel_eq_zero V G oN hc' hj,
        mul_zero]
    · exact absurd hc List.not_mem_nil
  · dsimp only at hc
    split_ifs at hc with h
    · exact isEvenKernel_faceKernel_scaled (by omega : n ≠ 0) oN
        (constantCoefficient (-Complex.I) (-1))
        (fun inA k' τ S Q hS hQ hlt => (hα inA k' τ S Q hS hQ).2.1 hlt i) hg S c hc
    · exact absurd hc List.not_mem_nil
  refine (listKernelValue_markedKernel_with_eta V G hincl hA hlam
    (isSmoothOnTwoPoints_sum Finset.univ (fun i : Fin D => t ^ (i : ℕ)) he) oN K S hg).trans ?_
  rw [listKernelValue_faceKernel_sum V G oN (q := p) (Finset.range (K * maxArity V * D + 1))
    (fun i => t ^ i) (α := fun i inA k' τ S Q => α inA k' τ S Q i) S ?_ hg, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_smul_comm]
    refine congrArg (_ • ·) ?_
    dsimp only
    rw [if_pos (Finset.mem_range.1 hi)]
    simp only [BVBFV.listKernelValue, List.map_map, ← List.sum_map_mul_left, Function.comp_def,
      mul_assoc]
  intro inA hS k' hk τ Q hQ
  refine ⟨fun i _ => (hα inA k' τ S Q hS hQ).1 i, (hα inA k' τ S Q hS hQ).2.2 _ ?_ t⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_right D (((card_internalHeads_le V G hS hQ.1).trans
    (sum_arity_le τ)).trans (Nat.mul_le_mul_right _ hk))) 1

end QuantisationTheory.BVBFV
