/-
Gauge fixings with prescribed values on the boundary near a given one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.GaugeFixings
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarPrimitives
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.MovedGaugeFixing
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct

/-!
# Matching a gauge fixing on the boundary

Let a gauge fixing `g₀` have representatives pulled back along a collar and let `g` be another.
There is a gauge fixing with representatives of the same kind whose propagator differs from that
of `g₀` by a smooth form with the conditions and which restricts to the boundary as `g` does.

## Main definitions

* `QuantisationTheory.BVBFV.IsCollarMatched`: a form of the kind with given values on the boundary.

## Main results

* `QuantisationTheory.BVBFV.exists_gaugeFixing_boundaryMatching`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology BVBFV FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {c : P.M → P.M} {U : Set P.M}

/-- The form `θ` is zero near the part `s`, pulled back by `c` near the rest, and has the values
of `θ'` on the boundary. -/
structure IsCollarMatched (c : P.M → P.M) (s : Set P.N) {q : ℕ}
    (θ θ' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) : Prop where
  /-- It is zero near the part. -/
  zero : ∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, θ y = 0
  /-- It is pulled back near the rest. -/
  collar : ∀ z ∈ P.incl '' sᶜ, ∀ᶠ y in 𝓝 z,
    θ y = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c θ y
  /-- The values on the boundary. -/
  value : ∀ z, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl θ z = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl θ' z

variable {s : Set P.N} {q : ℕ}
  {θ θ' φ φ' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}

/-- The zero form is matched to itself. -/
theorem isCollarMatched_zero : IsCollarMatched c s
    (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) 0 :=
  ⟨fun _ _ => Eventually.of_forall fun _ => rfl,
    fun _ _ => Eventually.of_forall fun y => by rw [pullback_zero], fun _ => rfl⟩

/-- Sums of matched forms. -/
theorem IsCollarMatched.add (ha : IsCollarMatched c s θ θ') (hb : IsCollarMatched c s φ φ') :
    IsCollarMatched c s (θ + φ) (θ' + φ') := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · filter_upwards [ha.zero z hz, hb.zero z hz] with y h1 h2
    rw [Pi.add_apply, h1, h2, add_zero]
  · filter_upwards [ha.collar z hz, hb.collar z hz] with y h1 h2
    rw [pullback_add, Pi.add_apply, Pi.add_apply, ← h1, ← h2]
  · rw [pullback_add, pullback_add, Pi.add_apply, Pi.add_apply, ha.value z, hb.value z]

/-- Multiples of matched forms. -/
theorem IsCollarMatched.smul (r : ℝ) (ha : IsCollarMatched c s θ θ') :
    IsCollarMatched c s (r • θ) (r • θ') := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · filter_upwards [ha.zero z hz] with y h1
    rw [Pi.smul_apply, h1, smul_zero]
  · filter_upwards [ha.collar z hz] with y h1
    rw [Manifold.pullback_smul, Pi.smul_apply, Pi.smul_apply, ← h1]
  · rw [Manifold.pullback_smul, Manifold.pullback_smul, Pi.smul_apply, Pi.smul_apply, ha.value z]

/-- Matched values on a basis give matched values on every class. -/
theorem isCollarMatched_of_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L L' : V →ₗ[ℝ] LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q))
    {ι : Type*} (e : Module.Basis ι ℝ V) (h : ∀ i, IsCollarMatched c s (L (e i)).1.1 (L' (e i)).1.1)
    (x : V) : IsCollarMatched c s (L x).1.1 (L' x).1.1 := by
  let ev := (relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q).subtype ∘ₗ
    (LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q)).subtype
  show IsCollarMatched c s ((ev ∘ₗ L) x) ((ev ∘ₗ L') x)
  induction e.mem_span x using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | zero => rw [map_zero, map_zero]; exact isCollarMatched_zero
  | add a b _ _ ha hb => rw [map_add, map_add]; exact ha.add hb
  | smul r a _ ha => rw [map_smul, map_smul]; exact ha.smul r

/-- An exact form read in another degree is exact. -/
theorem degreeCast_extDeriv_mem_relativeExactForms {s : Set P.N} {k : ℕ}
    (ν : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s k) (q : ℕ) :
    degreeCast q (Manifold.extDeriv (𝓡∂ (n + 1)) ν.1) ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q := by
  by_cases h : k + 1 = q
  · subst h
    rw [degreeCast_self]
    exact ⟨ν, rfl⟩
  · rw [degreeCast_of_ne h]
    exact Submodule.zero_mem _

/-- Cross products see forms on the images of two linear maps only. -/
theorem crossValue_prodMap_congr {p q N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {α α' : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ}
    {β β' : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ}
    (hα : α.compContinuousLinearMap A = α'.compContinuousLinearMap A)
    (hβ : β.compContinuousLinearMap B = β'.compContinuousLinearMap B) (u : Fin N → E × E) :
    crossValue α β (fun i => (A.prodMap B) (u i)) =
      crossValue α' β' (fun i => (A.prodMap B) (u i)) := by
  have key : ∀ (α : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
      (β : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ),
      crossValue α β (fun i => (A.prodMap B) (u i)) =
        wedgeValue [HomForm.comp ⟨p, α.compContinuousLinearMap A⟩ (ContinuousLinearMap.fst ℝ E E),
          HomForm.comp ⟨q, β.compContinuousLinearMap B⟩ (ContinuousLinearMap.snd ℝ E E)] u :=
    fun α β => crossValue_comp α β (A.comp (ContinuousLinearMap.fst ℝ E E))
      (B.comp (ContinuousLinearMap.snd ℝ E E)) u
  rw [key, key, hα, hβ]

/-- Products have the values on pairs of boundary points of forms with the same values there. -/
theorem pullback_incl_productSum_congr {κ : Type} [Fintype κ] (a : κ → ℝ) {p q : κ → ℕ}
    (A A' : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (p r))
    (B B' : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (q r)) (N : ℕ)
    (hA : ∀ r z, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (A r).1 z =
      pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (A' r).1 z)
    (hB : ∀ r z, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (B r).1 z =
      pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (B' r).1 z) (z w : P.N) :
    pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl P.incl)
        (productSum a A B N) (z, w) =
      pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl P.incl)
        (productSum a A' B' N) (z, w) := by
  have hd : ∀ x, MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) P.incl x := fun x =>
    P.smooth_incl.mdifferentiableAt (by simp)
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [pullback_apply, pullback_apply, mfderiv_prodMap (hd z) (hd w)]
  refine (productSum_apply a A B N _ _).trans (Eq.trans ?_ (productSum_apply a A' B' N _ _).symm)
  refine Finset.sum_congr rfl fun r _ => congrArg (a r * ·) ?_
  exact crossValue_prodMap_congr (E := EuclideanSpace ℝ (Fin n))
    (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl w)
    (α := (A r).1 (P.incl z)) (α' := (A' r).1 (P.incl z)) (β := (B r).1 (P.incl w))
    (β' := (B' r).1 (P.incl w)) (hA r z) (hB r w) u

variable (hU : IsOpen U) (hbU : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ U)
  (hc : ∀ x ∈ U, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ c x)
  (hcb : ∀ x ∈ U, (𝓡∂ (n + 1)).IsBoundaryPoint (c x))
  (hfix : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → c y = y)

include hU hbU hc hcb hfix in
/-- A representative of the kind moved by a form pulled back near the boundary is matched. -/
theorem isCollarMatched_add {s : Set P.N} (hs : IsClopen s) {q : ℕ}
    {χ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (h0 : ∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, χ y = 0)
    (hχ : ∀ z ∈ P.incl '' sᶜ, ∀ᶠ y in 𝓝 z, χ y = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c χ y)
    (δ δ' : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q)
    (hval : ∀ z, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl δ'.1 z =
      pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl δ.1 z)
    (hev : ∀ z, ∀ᶠ y in 𝓝 (P.incl z), δ'.1 y = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c δ.1 y) :
    IsCollarMatched c s (χ + δ'.1) (χ + δ.1) := by
  have hv : ∀ z, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (χ + δ'.1) z =
      pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (χ + δ.1) z := fun z => by
    rw [pullback_add, pullback_add, Pi.add_apply, Pi.add_apply, hval]
  refine ⟨?_, ?_, hv⟩
  · rintro _ ⟨z, hz, rfl⟩
    filter_upwards [h0 _ ⟨z, hz, rfl⟩, hev z, eventually_pullback_collar_eq hU hbU hc hcb hfix
      hs.isOpen (α := δ.1) (β := 0) (fun w hw => (δ.2.2 w hw).trans (by rw [pullback_zero]; rfl))
        hz] with y h1 h2 h3
    show χ y + δ'.1 y = 0
    rw [h1, h2, h3, pullback_zero, zero_add]
    rfl
  · rintro _ ⟨z, hz, rfl⟩
    filter_upwards [hχ _ ⟨z, hz, rfl⟩, hev z, eventually_pullback_collar_eq hU hbU hc hcb hfix
      isOpen_univ (fun w _ => (hv w).symm) (mem_univ z)] with y h1 h2 h3
    refine Eq.trans ?_ h3
    rw [pullback_add, Pi.add_apply, Pi.add_apply, ← h1, ← h2]

omit hU hbU hc hcb hfix

variable {m : ℕ} {Q : PolarisedManifold (m + 1)}

/-- An admissible primitive cut off near the diagonal has a regular derivative, unchanged at the
pairs of points in the two parts. -/
theorem exists_cutoffPrimitive {lam : Q.PairForm m} (hlam : IsAdmissible Q univ lam) :
    ∃ lam' : Q.PairForm m, IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam' ∧
      Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam' ∈ pairForms Q (m + 1) ∧
      ∀ z ∈ Q.bPart, ∀ w ∈ Q.aPart,
        Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam' (Q.incl z, Q.incl w) =
          Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam (Q.incl z, Q.incl w) := by
  have hK : IsCompact ((Q.incl '' Q.bPart) ×ˢ (Q.incl '' Q.aPart)) :=
    (Q.isClopen_aPart.compl.isClosed.isCompact.image Q.smooth_incl.continuous).prod
      (Q.isClopen_aPart.isClosed.isCompact.image Q.smooth_incl.continuous)
  have hKd : (Q.incl '' Q.bPart) ×ˢ (Q.incl '' Q.aPart) ⊆ {q : Q.M × Q.M | q.1 ≠ q.2} := by
    rintro ⟨x, y⟩ ⟨⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩ h
    exact hz (injective_incl Q h ▸ hw)
  obtain ⟨θ, hθ, -, hθU, hθ1, -⟩ :=
    exists_contMDiff_eq_one_nhdsSet ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) hK
      (isClosed_diagonal (X := Q.M)).isOpen_compl hKd
  have hs : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
      (fun q => θ q • lam q) :=
    IsSmoothFormOn.isSmoothForm (IsSmoothFormOn.fun_smul hlam.smooth.1 hθ hθU)
  refine ⟨_, hs, IsRegular.mem_pairForms ⟨hs.extDeriv.isSmoothFormOn univ,
    (hlam.vanishes.fun_smul θ).extDeriv isOpen_univ
      (isSmoothOnTwoPointsIn_of_isSmoothFormOn (hs.isSmoothFormOn univ))⟩, fun z hz w hw => ?_⟩
  refine extDeriv_congr_of_eventuallyEq ((eventually_nhdsSet_iff_forall.1 hθ1 _
    ⟨⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩).mono fun q hq => ?_)
  rw [hq, one_smul]

/-- The change of the propagator for primitives of a change of representatives. -/
def changeProducts (W : ResidualSpace Q) (a : PrimitivesA W) (b : PrimitivesB W) :
    Q.PairForm (m + 1) :=
  firstSum W a W.chiDual + secondSum W W.chi b + firstSum W a (changeFormB b)

/-- **Its derivative is the change of the kernel** on a space without differential. -/
theorem extDeriv_changeProducts_add (W : ResidualSpace Q) (hW : ∀ r s, W.differential r s = 0)
    (a : PrimitivesA W) (b : PrimitivesB W)
    (hb : ∀ r, Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (changeFormB b r).1 = 0) {lam : Q.PairForm m}
    (hlam : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) (x : Q.M × Q.M)
    (w : Fin (m + 1 + 1) →
      EuclideanSpace ℝ (Fin (m + 1 + 1)) × EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
        (changeProducts W a b +
          Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) x w =
      ∑ r, kernelSign W r *
        (crossValue (((W.chi r).1 + (changeFormA a r).1) x.1)
            (((W.chiDual r).1 + (changeFormB b r).1) x.2) w -
          crossValue ((W.chi r).1 x.1) ((W.chiDual r).1 x.2) w) := by
  have hf : ∀ {B : ∀ r, relativeForms (𝓡∂ (m + 1 + 1)) Q.M (𝓡 (m + 1)) Q.incl Q.bPart
      (m + 1 + 1 - W.deg r)}, IsSmoothForm _ (firstSum W a B) :=
    isSmoothForm_productSum _ _ _ _
  have hf₂ : IsSmoothForm _ (secondSum W W.chi b) := isSmoothForm_productSum _ _ _ _
  rw [changeProducts, Manifold.extDeriv_add ((hf.add hf₂).add hf) hlam.extDeriv,
    Manifold.extDeriv_add (hf.add hf₂) hf, Manifold.extDeriv_add hf hf₂,
    Manifold.extDeriv_extDeriv hlam, add_zero]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (extDeriv_firstSum W a W.chiDual W.extDeriv_chiDual x w)
    (extDeriv_secondSum W W.chi W.extDeriv_chi b x w))
    (extDeriv_firstSum W a (changeFormB b) (fun s y v => by
      rw [hb s]
      refine (Finset.sum_eq_zero fun r _ => ?_).symm
      rw [hW r s, mul_zero, zero_mul]) x w)).trans ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Eq.trans ?_ (congrArg (fun t => kernelSign W r * (t - _))
    ((crossValue_add_left (W.chi r).1 (changeFormA a r).1 _ x.1 w).trans (congrArg₂ (· + ·)
      (crossValue_add_right _ (W.chiDual r).1 (changeFormB b r).1 x.2 w)
      (crossValue_add_right _ (W.chiDual r).1 (changeFormB b r).1 x.2 w)))).symm
  ring

/-- The products are smooth with the conditions. -/
theorem changeProducts_mem (W : ResidualSpace Q) (a : PrimitivesA W) (b : PrimitivesB W) :
    changeProducts W a b ∈ pairForms Q (m + 1) :=
  Submodule.add_mem _ (Submodule.add_mem _ (productSum_mem _ _ _ _) (productSum_mem _ _ _ _))
    (productSum_mem _ _ _ _)

/-- Without differential the change on the `A`-side is the derivative. -/
theorem coe_changeFormA_ofBases {g : GaugeFixing Q} (c₀ : ResidualBases g)
    (a : PrimitivesA (ResidualSpace.ofBases c₀)) (r : (ResidualSpace.ofBases c₀).Res) :
    (changeFormA a r).1 = degreeCast ((ResidualSpace.ofBases c₀).deg r)
      (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (a r).1) := by
  show _ + ∑ s, (0 : ℝ) • _ = _
  simp

/-- Without differential the change on the `B`-side is the derivative. -/
theorem coe_changeFormB_ofBases {g : GaugeFixing Q} (c₀ : ResidualBases g)
    (b : PrimitivesB (ResidualSpace.ofBases c₀)) (r : (ResidualSpace.ofBases c₀).Res) :
    (changeFormB b r).1 = degreeCast (m + 1 + 1 - (ResidualSpace.ofBases c₀).deg r)
      (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (b r).1) := by
  show _ + ∑ s, (_ * (0 : ℝ)) • _ = _
  simp

/-- Primitives pulled back near the boundary, with the derivatives as changes. -/
theorem exists_collarPrimitives {c' : Q.M → Q.M} {U' : Set Q.M} (hU : IsOpen U')
    (hbU : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → y ∈ U')
    (hc : ∀ x ∈ U', ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ c' x)
    (hfix : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → c' y = y) {g : GaugeFixing Q}
    (c₀ : ResidualBases g) (a₀ : PrimitivesA (ResidualSpace.ofBases c₀))
    (b₀ : PrimitivesB (ResidualSpace.ofBases c₀)) :
    ∃ (a : PrimitivesA (ResidualSpace.ofBases c₀)) (b : PrimitivesB (ResidualSpace.ofBases c₀)),
      (∀ r, (changeFormA a r).1 ∈ relativeExactForms (𝓡∂ (m + 1 + 1)) Q.M (𝓡 (m + 1))
        Q.incl Q.aPart ((ResidualSpace.ofBases c₀).deg r)) ∧
      (∀ r, (changeFormB b r).1 ∈ relativeExactForms (𝓡∂ (m + 1 + 1)) Q.M (𝓡 (m + 1))
        Q.incl Q.bPart (m + 1 + 1 - (ResidualSpace.ofBases c₀).deg r)) ∧
      ((∀ r z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (a r).1 z =
        pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (a₀ r).1 z) ∧
      ∀ r z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (b r).1 z =
        pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (b₀ r).1 z) ∧
      (∀ r z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (changeFormA a r).1 z =
          pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (changeFormA a₀ r).1 z ∧
        ∀ᶠ y in 𝓝 (Q.incl z), (changeFormA a r).1 y =
          pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) c' (changeFormA a₀ r).1 y) ∧
      ∀ r z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (changeFormB b r).1 z =
          pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (changeFormB b₀ r).1 z ∧
        ∀ᶠ y in 𝓝 (Q.incl z), (changeFormB b r).1 y =
          pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) c' (changeFormB b₀ r).1 y := by
  choose a ha0 ha using fun r => exists_collarPrimitive hU hbU hc hfix (a₀ r)
  choose b hb0 hb using fun r => exists_collarPrimitive hU hbU hc hfix (b₀ r)
  refine ⟨a, b, fun r => ?_, fun r => ?_, ⟨ha0, hb0⟩, fun r z => ?_, fun r z => ?_⟩
  · rw [coe_changeFormA_ofBases c₀]
    exact degreeCast_extDeriv_mem_relativeExactForms _ _
  · rw [coe_changeFormB_ofBases c₀]
    exact degreeCast_extDeriv_mem_relativeExactForms _ _
  · rw [coe_changeFormA_ofBases c₀, coe_changeFormA_ofBases c₀]
    exact ha r _ z
  · rw [coe_changeFormB_ofBases c₀, coe_changeFormB_ofBases c₀]
    exact hb r _ z

/-- **The gauge fixing with the representatives and the propagator of a change.** -/
theorem exists_gaugeFixing_change {g : GaugeFixing Q} (c₀ : ResidualBases g)
    (a : PrimitivesA (ResidualSpace.ofBases c₀)) (b : PrimitivesB (ResidualSpace.ofBases c₀))
    (hA : ∀ t, (changeFormA a t).1 ∈ relativeExactForms (𝓡∂ (m + 1 + 1)) Q.M (𝓡 (m + 1))
      Q.incl Q.aPart ((ResidualSpace.ofBases c₀).deg t))
    (hB : ∀ t, (changeFormB b t).1 ∈ relativeExactForms (𝓡∂ (m + 1 + 1)) Q.M (𝓡 (m + 1))
      Q.incl Q.bPart (m + 1 + 1 - (ResidualSpace.ofBases c₀).deg t))
    {lam : Q.PairForm m} (hlam : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam)
    (hlamm : Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam ∈
      pairForms Q (m + 1)) :
    ∃ gf : GaugeFixing Q, gf.propagator = g.propagator +
        (changeProducts (ResidualSpace.ofBases c₀) a b +
          Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) ∧
      (∀ t : (ResidualSpace.ofBases c₀).Res, (gf.repA _ (c₀.basisA t.1 t.2)).1.1 =
        ((ResidualSpace.ofBases c₀).chi t).1 + (changeFormA a t).1) ∧
      ∀ t : (ResidualSpace.ofBases c₀).Res, (gf.repB _ (c₀.basisB t.1 t.2)).1.1 =
        ((ResidualSpace.ofBases c₀).chiDual t).1 + (changeFormB b t).1 :=
  exists_gaugeFixing_moved (δA := changeFormA a) (δB := changeFormB b) c₀ hA hB
    (Submodule.add_mem _ (changeProducts_mem _ a b) hlamm)
    (extDeriv_changeProducts_add (ResidualSpace.ofBases c₀) (fun _ _ => rfl) a b
      (fun r => extDeriv_eq_zero_of_exact (hB r)) hlam)

variable {c : Q.M → Q.M} {U : Set Q.M}

/-- The representatives of a change are matched on the `A`-side. -/
theorem isCollarMatched_repA (hU : IsOpen U)
    (hbU : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → y ∈ U)
    (hc : ∀ x ∈ U, ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ c x)
    (hcb : ∀ x ∈ U, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint (c x))
    (hfix : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → c y = y)
    {g₀ g gf : GaugeFixing Q} (c₀ : ResidualBases g₀)
    (hA : ∀ p x, (∀ z ∈ Q.incl '' Q.aPart, ∀ᶠ y in 𝓝 z, (g₀.repA p x).1.1 y = 0) ∧
      ∀ z ∈ Q.incl '' Q.bPart, ∀ᶠ y in 𝓝 z, (g₀.repA p x).1.1 y =
        pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) c (g₀.repA p x).1.1 y)
    {a a₀ : PrimitivesA (ResidualSpace.ofBases c₀)}
    (hgA : ∀ t : (ResidualSpace.ofBases c₀).Res, (gf.repA _ (c₀.basisA t.1 t.2)).1.1 =
      ((ResidualSpace.ofBases c₀).chi t).1 + (changeFormA a t).1)
    (hgA' : ∀ t : (ResidualSpace.ofBases c₀).Res, (g.repA _ (c₀.basisA t.1 t.2)).1.1 =
      ((ResidualSpace.ofBases c₀).chi t).1 + (changeFormA a₀ t).1)
    (hvA : ∀ r z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (changeFormA a r).1 z =
        pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (changeFormA a₀ r).1 z ∧
      ∀ᶠ y in 𝓝 (Q.incl z), (changeFormA a r).1 y =
        pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) c (changeFormA a₀ r).1 y)
    (p : ℕ) (x : Q.cohomologyA p) :
    IsCollarMatched c Q.aPart (gf.repA p x).1.1 (g.repA p x).1.1 := by
  by_cases hp : p < m + 1 + 2
  · refine isCollarMatched_of_basis (gf.repA p) (g.repA p) (c₀.basisA ⟨p, hp⟩) (fun i => ?_) x
    rw [hgA ⟨⟨p, hp⟩, i⟩, hgA' ⟨⟨p, hp⟩, i⟩]
    refine isCollarMatched_add hU hbU hc hcb hfix Q.isClopen_aPart (hA p _).1 (hA p _).2
      _ _ (fun z => (hvA _ z).1) fun z => (hvA _ z).2
  · have := subsingleton_cohomologyA Q (q := p) (by omega)
    exact isCollarMatched_of_basis (gf.repA p) (g.repA p)
      (Module.Basis.empty _ : Module.Basis Empty ℝ _) (fun i => i.elim) x

/-- The representatives of a change are matched on the `B`-side. -/
theorem isCollarMatched_repB (hU : IsOpen U)
    (hbU : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → y ∈ U)
    (hc : ∀ x ∈ U, ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ c x)
    (hcb : ∀ x ∈ U, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint (c x))
    (hfix : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → c y = y)
    {g₀ g gf : GaugeFixing Q} (c₀ : ResidualBases g₀)
    (hB : ∀ p x, (∀ z ∈ Q.incl '' Q.bPart, ∀ᶠ y in 𝓝 z, (g₀.repB p x).1.1 y = 0) ∧
      ∀ z ∈ Q.incl '' Q.aPart, ∀ᶠ y in 𝓝 z, (g₀.repB p x).1.1 y =
        pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) c (g₀.repB p x).1.1 y)
    {b b₀ : PrimitivesB (ResidualSpace.ofBases c₀)}
    (hgB : ∀ t : (ResidualSpace.ofBases c₀).Res, (gf.repB _ (c₀.basisB t.1 t.2)).1.1 =
      ((ResidualSpace.ofBases c₀).chiDual t).1 + (changeFormB b t).1)
    (hgB' : ∀ t : (ResidualSpace.ofBases c₀).Res, (g.repB _ (c₀.basisB t.1 t.2)).1.1 =
      ((ResidualSpace.ofBases c₀).chiDual t).1 + (changeFormB b₀ t).1)
    (hvB : ∀ r z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (changeFormB b r).1 z =
        pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (changeFormB b₀ r).1 z ∧
      ∀ᶠ y in 𝓝 (Q.incl z), (changeFormB b r).1 y =
        pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) c (changeFormB b₀ r).1 y)
    (p : ℕ) (x : Q.cohomologyB p) :
    IsCollarMatched c Q.bPart (gf.repB p x).1.1 (g.repB p x).1.1 := by
  have hbc : Q.bPartᶜ = Q.aPart := compl_compl _
  by_cases hp : p ≤ m + 1 + 1
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k ≤ m + 1 + 1 ∧ p = m + 1 + 1 - k :=
      ⟨m + 1 + 1 - p, Nat.sub_le _ _, by omega⟩
    refine isCollarMatched_of_basis (gf.repB _) (g.repB _)
      (c₀.basisB ⟨k, Nat.lt_succ_of_le hk⟩) (fun i => ?_) x
    rw [hgB ⟨⟨k, Nat.lt_succ_of_le hk⟩, i⟩, hgB' ⟨⟨k, Nat.lt_succ_of_le hk⟩, i⟩]
    refine isCollarMatched_add hU hbU hc hcb hfix Q.isClopen_aPart.compl (hB _ _).1
      (fun z hz => (hB _ _).2 z (hbc ▸ hz)) _ _ (fun z => (hvB _ z).1) fun z => (hvB _ z).2
  · have := subsingleton_cohomologyB Q (q := p) (by omega)
    exact isCollarMatched_of_basis (gf.repB p) (g.repB p)
      (Module.Basis.empty _ : Module.Basis Empty ℝ _) (fun i => i.elim) x

/-- The propagator of a change has the values of the second on the two parts. -/
theorem pullback_incl_propagator_change {g₀ g gf : GaugeFixing Q} (c₀ : ResidualBases g₀)
    (D : SpaceChange (ResidualSpace.ofBases c₀)
      (ResidualSpace.ofBases (transportedBases c₀ g)) (Equiv.refl _))
    {a : PrimitivesA (ResidualSpace.ofBases c₀)} {b : PrimitivesB (ResidualSpace.ofBases c₀)}
    {lam : Q.PairForm m}
    (hgf : gf.propagator = g₀.propagator + (changeProducts (ResidualSpace.ofBases c₀) a b +
      Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam))
    (ha0 : ∀ r z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (a r).1 z =
      pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (D.a r).1 z)
    (hb0 : ∀ r z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (b r).1 z =
      pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (D.b r).1 z)
    (hvB : ∀ r z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (changeFormB b r).1 z =
        pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (changeFormB D.b r).1 z)
    {z w : Q.N} (hz : z ∈ Q.bPart) (hw : w ∈ Q.aPart)
    (hlame : Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam
        (Q.incl z, Q.incl w) =
      Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) D.lam (Q.incl z, Q.incl w)) :
    pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
        (Prod.map Q.incl Q.incl) gf.propagator (z, w) =
      pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
        (Prod.map Q.incl Q.incl) g.propagator (z, w) := by
  have hne : Q.incl z ≠ Q.incl w := fun e => hz (injective_incl Q e ▸ hw)
  have hS : pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
        (Prod.map Q.incl Q.incl) (changeProducts (ResidualSpace.ofBases c₀) a b) (z, w) =
      pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
        (Prod.map Q.incl Q.incl) (changeProducts (ResidualSpace.ofBases c₀) D.a D.b) (z, w) := by
    simp only [changeProducts, Manifold.pullback_add, Pi.add_apply]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (pullback_incl_productSum_congr _ a D.a _ _ _ ha0 (fun _ _ => rfl) z w)
      (pullback_incl_productSum_congr _ _ _ b D.b _ (fun _ _ => rfl) hb0 z w))
      (pullback_incl_productSum_congr _ a D.a _ _ _ ha0 hvB z w)
  have hg : g.propagator (Q.incl z, Q.incl w) = (g₀.propagator +
      (changeProducts (ResidualSpace.ofBases c₀) D.a D.b +
        Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) D.lam))
      (Q.incl z, Q.incl w) :=
    sub_eq_iff_eq_add'.1 (D.propagator_sub (Q.incl z, Q.incl w) hne)
  refine Eq.trans ?_ (congrArg (fun f : _ [⋀^Fin (m + 1)]→L[ℝ] ℝ => f.compContinuousLinearMap
    (mfderiv ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
      (Prod.map Q.incl Q.incl) (z, w))) hg).symm
  rw [hgf]
  show _ = pullback _ _ (Prod.map Q.incl Q.incl) _ (z, w)
  simp only [Manifold.pullback_add, Pi.add_apply, hS]
  refine congrArg (_ + ·) (congrArg (_ + ·) ?_)
  exact congrArg (fun f : _ [⋀^Fin (m + 1)]→L[ℝ] ℝ => f.compContinuousLinearMap
    (mfderiv ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
      (Prod.map Q.incl Q.incl) (z, w))) hlame

set_option maxHeartbeats 400000 in
/-- The gauge fixing of a change with the values of its end on the boundary. -/
theorem exists_gaugeFixing_matchingChange (hU : IsOpen U)
    (hbU : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → y ∈ U)
    (hc : ∀ x ∈ U, ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ c x)
    (hcb : ∀ x ∈ U, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint (c x))
    (hfix : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → c y = y) {g₀ g : GaugeFixing Q}
    (c₀ : ResidualBases g₀) (D : SpaceChange (ResidualSpace.ofBases c₀)
      (ResidualSpace.ofBases (transportedBases c₀ g)) (Equiv.refl _))
    (hA : ∀ p x, (∀ z ∈ Q.incl '' Q.aPart, ∀ᶠ y in 𝓝 z, (g₀.repA p x).1.1 y = 0) ∧
      ∀ z ∈ Q.incl '' Q.bPart, ∀ᶠ y in 𝓝 z, (g₀.repA p x).1.1 y =
        pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) c (g₀.repA p x).1.1 y)
    (hB : ∀ p x, (∀ z ∈ Q.incl '' Q.bPart, ∀ᶠ y in 𝓝 z, (g₀.repB p x).1.1 y = 0) ∧
      ∀ z ∈ Q.incl '' Q.aPart, ∀ᶠ y in 𝓝 z, (g₀.repB p x).1.1 y =
        pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) c (g₀.repB p x).1.1 y) :
    ∃ (gf : GaugeFixing Q) (ν : Q.PairForm (m + 1)),
      (IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν ∧ VanishesOnParts Q univ ν) ∧
      gf.propagator = g₀.propagator + ν ∧
      (∀ p x, IsCollarMatched c Q.aPart (gf.repA p x).1.1 (g.repA p x).1.1) ∧
      (∀ p x, IsCollarMatched c Q.bPart (gf.repB p x).1.1 (g.repB p x).1.1) ∧
      ∀ z ∈ Q.bPart, ∀ w ∈ Q.aPart,
        pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) gf.propagator (z, w) =
          pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) g.propagator (z, w) := by
  obtain ⟨a, b, hexA, hexB, ⟨ha0, hb0⟩, hvA, hvB⟩ :=
    exists_collarPrimitives hU hbU hc hfix c₀ D.a D.b
  obtain ⟨lam, hlam, hlamm, hlame⟩ := exists_cutoffPrimitive D.admissible
  obtain ⟨gf, hgf, hgA, hgB⟩ := exists_gaugeFixing_change c₀ a b hexA hexB hlam hlamm
  have hνr := isRegular_of_mem_pairForms (Submodule.add_mem _ (changeProducts_mem _ a b) hlamm)
  exact ⟨gf, _, ⟨hνr.smooth.isSmoothForm, hνr.vanishes⟩, hgf,
    isCollarMatched_repA hU hbU hc hcb hfix c₀ hA hgA
      (fun t => (degreeCast_self _).symm.trans (D.chi_eq t)) hvA,
    isCollarMatched_repB hU hbU hc hcb hfix c₀ hB hgB
      (fun t => (degreeCast_self _).symm.trans (D.chiDual_eq t)) hvB,
    fun z hz w hw => pullback_incl_propagator_change c₀ D hgf ha0 hb0 (fun r y => (hvB r y).1)
      hz hw (hlame z hz w hw)⟩

set_option maxHeartbeats 400000 in
/-- **A gauge fixing of the kind of `g₀` with the values of `g` on the boundary.** -/
theorem exists_gaugeFixing_boundaryMatching (hU : IsOpen U)
    (hbU : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → y ∈ U)
    (hc : ∀ x ∈ U, ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ c x)
    (hcb : ∀ x ∈ U, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint (c x))
    (hfix : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → c y = y) (g₀ g : GaugeFixing Q)
    (hA : ∀ p x, (∀ z ∈ Q.incl '' Q.aPart, ∀ᶠ y in 𝓝 z, (g₀.repA p x).1.1 y = 0) ∧
      ∀ z ∈ Q.incl '' Q.bPart, ∀ᶠ y in 𝓝 z, (g₀.repA p x).1.1 y =
        pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) c (g₀.repA p x).1.1 y)
    (hB : ∀ p x, (∀ z ∈ Q.incl '' Q.bPart, ∀ᶠ y in 𝓝 z, (g₀.repB p x).1.1 y = 0) ∧
      ∀ z ∈ Q.incl '' Q.aPart, ∀ᶠ y in 𝓝 z, (g₀.repB p x).1.1 y =
        pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) c (g₀.repB p x).1.1 y) :
    ∃ (gf : GaugeFixing Q) (ν : Q.PairForm (m + 1)),
      (IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν ∧ VanishesOnParts Q univ ν) ∧
      gf.propagator = g₀.propagator + ν ∧
      (∀ p x, IsCollarMatched c Q.aPart (gf.repA p x).1.1 (g.repA p x).1.1) ∧
      (∀ p x, IsCollarMatched c Q.bPart (gf.repB p x).1.1 (g.repB p x).1.1) ∧
      ∀ z ∈ Q.bPart, ∀ w ∈ Q.aPart,
        pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) gf.propagator (z, w) =
          pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) g.propagator (z, w) := by
  obtain ⟨c₀⟩ := nonempty_residualBases g₀
  obtain ⟨D⟩ := nonempty_spaceChange (isSameComplex_transportedBases c₀ g)
  exact exists_gaugeFixing_matchingChange hU hbU hc hcb hfix c₀ D hA hB

end QuantisationTheory.BVBFV

end
