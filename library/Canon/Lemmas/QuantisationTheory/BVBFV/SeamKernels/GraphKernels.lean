/-
The dependence of the sums over marked graphs on seam fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.StateRing
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.KernelExpansion
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.MarkedSort
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.OtherForms
import Mathlib.Data.List.GetD

/-!
# Seam fields in sums over marked graphs

At each order in the vertices the sum over the graphs respecting marks, on fields of one letter on
part of the boundary followed by given variables, is a finite sum of constants times the sign of the
degrees of these fields times integrals of the fields in front of regular factors.

## Main results

* `QuantisationTheory.BVBFV.hasSeamExpansion_markedSum`: for a space of residual fields.
* `QuantisationTheory.BVBFV.hasSeamExpansion_seamB`, `QuantisationTheory.BVBFV.hasSeamExpansion_seamA`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- A family over concatenated indices from its two parts. -/
theorem exists_family_append {α : Type*} {B : α → Type*} {k m : ℕ} (a : Fin k → α)
    (b : Fin m → α) (x : ∀ i, B (a i)) (y : ∀ j, B (b j)) :
    ∃ z : ∀ l, B (Fin.append a b l),
      (fun l => (⟨_, z l⟩ : Σ c, B c)) =
        Fin.append (fun i => ⟨a i, x i⟩) fun j => ⟨b j, y j⟩ := by
  have h : ∀ l, (Fin.append (fun i => (⟨a i, x i⟩ : Σ c, B c)) (fun j => ⟨b j, y j⟩) l).1 =
      Fin.append a b l := fun l => by
    induction l using Fin.addCases <;> simp
  refine ⟨fun l => h l ▸ (Fin.append (fun i => (⟨a i, x i⟩ : Σ c, B c))
    (fun j => ⟨b j, y j⟩) l).2, funext fun l => ?_⟩
  exact Sigma.ext (h l).symm (eqRec_heq ..)

variable {n k : ℕ} {P : PolarisedManifold n} {inA : Bool} {A : Set P.N} {K : ℕ}

/-- A monomial of order zero scales the coefficients. -/
theorem coeff_hbarMonomial_zero_mul (a : ℂ) (F : LaurentPolynomial ℂ) (e : ℤ) :
    (hbarMonomial a 0 * F).coeff e = a * F.coeff e := by
  rw [hbarMonomial, LaurentPolynomial.T_zero, mul_one, ← LaurentPolynomial.smul_eq_C_mul]
  rfl

variable {ι : Type} (W : ResidualSpace P)

/-- A field of one letter as a variable. -/
def letterVariable (hA : A ⊆ bif inA then P.aPart else P.aPartᶜ) (i : ι) {q : ℕ}
    (β : formsOn P A q) : (W.gaugeData.variables ι).Point :=
  ⟨Sum.inr (inA, ⟨[i], List.cons_ne_nil _ _⟩, q),
    (⟨β.1, β.2.1, fun y hy => β.2.2 y fun h => hy (hA h)⟩ :
      sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q)⟩

/-- A field of any word as a variable. -/
def entryVariable (x : Σ c : WordKind ι, Σ q : ℕ, KindForms n P.N P.aPart (c.inDegree q)) :
    (W.gaugeData.variables ι).Point :=
  ⟨Sum.inr (x.1.inDegree x.2.1), x.2.2⟩

/-- Residual variables from their coordinates. -/
theorem exists_residualList (R : List (W.gaugeData.variables ι).Point)
    (hR : ∀ u ∈ R, CompositeIndex.block? u.1 = none) :
    ∃ r : List ((Bool × ι × W.Res) × ℝ), R = r.map residualVariable := by
  induction R with
  | nil => exact ⟨[], rfl⟩
  | cons u R ih =>
    obtain ⟨r, rfl⟩ := ih fun v hv => hR v (List.mem_cons_of_mem _ hv)
    have hu := hR u List.mem_cons_self
    rcases u with ⟨x | y, v⟩
    · exact ⟨(x, v) :: r, rfl⟩
    · simp [CompositeIndex.block?] at hu

/-- Fields from their words and forms. -/
theorem exists_entryList (F : List (W.gaugeData.variables ι).Point)
    (hF : ∀ u ∈ F, (CompositeIndex.block? u.1).isSome) :
    ∃ (m : ℕ) (xF : Fin m → Σ c : WordKind ι, Σ q : ℕ, KindForms n P.N P.aPart (c.inDegree q)),
      F = List.ofFn (entryVariable W ∘ xF) := by
  have h : ∀ j : Fin F.length, ∃ x, entryVariable W x = F.get j := fun j => by
    have hj := hF _ (List.get_mem F j)
    rcases hv : F.get j with ⟨x | ⟨a, I, q⟩, v⟩
    · rw [hv] at hj
      simp [CompositeIndex.block?] at hj
    · exact ⟨⟨(a, I), q, v⟩, rfl⟩
  choose xF hxF using h
  refine ⟨F.length, xF, ?_⟩
  rw [show entryVariable W ∘ xF = F.get from funext hxF, List.ofFn_get]

/-- The exponent of the parameters of concatenated fields, the first of one letter. -/
theorem exists_parameterFieldExponent_append {m : ℕ} (c : Fin (k + m) → WordKind ι) (d : ℤ)
    (hc : ∀ a : Fin k,
      compositeDegree n (c (Fin.castAdd m a)).1 (c (Fin.castAdd m a)).2.1.length = d)
    (qF : Fin m → ℕ) :
    ∃ ex : ℕ → ℤ, ∀ (u : Fin k → ℕ) (q : Fin (k + m) → ℕ),
      (∀ a, q (Fin.castAdd m a) = u a) → (∀ j, q (Fin.natAdd k j) = qF j) →
      parameterFieldExponent (n := n) c 0 q = ex (∑ a, u a) +
        ∑ x, ∑ y ∈ Finset.univ.filter (fun y => x < y), (u x : ℤ) * (d - (u y : ℤ)) := by
  let cF : Fin m → ℤ :=
    fun j => compositeDegree n (c (Fin.natAdd k j)).1 (c (Fin.natAdd k j)).2.1.length
  refine ⟨fun s => (((k + m) * n + 0 : ℕ) : ℤ) * (((k : ℤ) * d - s) + ∑ j, (cF j - qF j)) +
    (s : ℤ) * (∑ j, (cF j - qF j)) +
    ∑ x, ∑ y, (if x < y then (qF x : ℤ) * (cF y - qF y) else 0), fun u q hu hq => ?_⟩
  have hlt : ∀ (a : Fin k) (j : Fin m), Fin.castAdd m a < Fin.natAdd k j :=
    fun a j => Fin.lt_def.2 (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
  have hlt' : ∀ (a : Fin k) (j : Fin m), ¬ Fin.natAdd k j < Fin.castAdd m a :=
    fun a j => not_lt.2 (hlt a j).le
  have h₁ : ∀ a b : Fin k, Fin.castAdd m a < Fin.castAdd m b ↔ a < b :=
    fun a b => Iff.rfl
  have h₂ : ∀ a b : Fin m, Fin.natAdd k a < Fin.natAdd k b ↔ a < b :=
    fun a b => Fin.lt_def.trans
      (by simp only [Fin.val_natAdd, Nat.add_lt_add_iff_left, Fin.val_fin_lt])
  rw [parameterFieldExponent_eq, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, hc, hu, hq, hlt, hlt', h₁, h₂, if_true, if_false,
    Finset.sum_const_zero, zero_add, Finset.sum_filter, cF]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul_sum]
  simp only [Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The first fields in front, the later ones among the factors. -/
theorem frontIntegrand_append {m : ℕ} {q : Fin (k + m) → ℕ} {u : Fin k → ℕ}
    (θ : ∀ a, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (q a)]→L[ℝ] ℝ)
    (θS : ∀ a, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (u a)]→L[ℝ] ℝ) (qF : Fin m → ℕ)
    (θF : ∀ j, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (qF j)]→L[ℝ] ℝ)
    (hS : ∀ a, (⟨q (Fin.castAdd m a), θ (Fin.castAdd m a)⟩ :
      Σ p : ℕ, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ) = ⟨u a, θS a⟩)
    (hF : ∀ j, (⟨q (Fin.natAdd k j), θ (Fin.natAdd k j)⟩ :
      Σ p : ℕ, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ) = ⟨qF j, θF j⟩)
    {O : (Fin K → P.M) → (Fin (k + m + 0) → P.N) → List (HomForm (ConfigurationVector n K (k + m)))}
    {G : GaugeData n P.M P.N} (S : List (PointFactor n K (k + m) P.M P.N))
    (hO : ∀ x y, O x y = factorForms G S x y) :
    frontIntegrand (m := 0) O θ = frontIntegrand
      (factorForms G
        ((List.ofFn fun j => PointFactor.boundary (Fin.natAdd k j) (qF j) (θF j)) ++ S))
      θS := by
  let hom : (b : Fin (k + m)) → (Σ p : ℕ, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ) →
      (Fin (k + m) → P.N) → HomForm (ConfigurationVector n K (k + m)) := fun b σ y =>
    ⟨σ.1, (show EuclideanSpace ℝ (Fin n) [⋀^Fin σ.1]→L[ℝ] ℝ from σ.2 (y b)).compContinuousLinearMap
      ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))⟩
  funext x y w
  simp only [frontIntegrand, hO, factorForms, List.map_append, List.map_ofFn]
  rw [← List.append_assoc, List.ofFn_add]
  refine congrArg (fun l : List (HomForm (ConfigurationVector n K (k + m))) =>
    ((wedgeValue (l ++ _) w : ℝ) : ℂ)) (congrArg₂ (· ++ ·) ?_ ?_)
  · exact congrArg List.ofFn (funext fun a => congrArg (hom _ · y) (hS a))
  · exact congrArg List.ofFn (funext fun j => congrArg (hom _ · y) (hF j))

/-- Forms of the wrong total degree integrate to zero. -/
theorem configurationIntegral_frontIntegrand_of_degree_ne {m : ℕ} {G : GaugeData n P.M P.N}
    (L : List (PointFactor n K (k + m) P.M P.N)) {u : Fin k → ℕ}
    (θ : ∀ a, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (u a)]→L[ℝ] ℝ)
    (h : (∑ a, u a) + (L.map PointFactor.degree).sum ≠ K * (n + 1) + (k + m) * n) :
    configurationIntegral P.orientation P.boundaryOrientation
      (frontIntegrand (factorForms G L) θ) = 0 := by
  rw [show frontIntegrand (factorForms G L) θ = fun _ _ _ => (0 : ℂ) * 0 from
    funext fun x => funext fun y => funext fun w => ?_, configurationIntegral_mul_left, zero_mul]
  rw [zero_mul]
  refine Complex.ofReal_eq_zero.2 (wedgeValue_of_degreeSum_ne ?_ _)
  rw [degreeSum_append, List.ofFn_eq_map, degreeSum_map_mk, ← List.ofFn_eq_map,
    List.sum_ofFn, factorForms, degreeSum_map_mk]
  exact h

variable (V : Interaction n P.M ι)

section Family

variable {r : List ((Bool × ι × W.Res) × ℝ)} {m : ℕ} (c : Fin (k + m) → WordKind ι)
  (hc : ∀ a : Fin k, compositeDegree n (c (Fin.castAdd m a)).1 (c (Fin.castAdd m a)).2.1.length =
    compositeDegree n inA 1)
  (q : (u : Fin k → ℕ) → (∀ a, formsOn P A (u a)) → Fin (k + m) → ℕ)
  (b : ∀ u β, ∀ a, KindForms n P.N P.aPart ((c a).inDegree (q u β a)))
  (hS : ∀ u β a, (⟨q u β (Fin.castAdd m a), (b u β (Fin.castAdd m a)).1⟩ :
    Σ p : ℕ, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ) = ⟨u a, (β a).1⟩)
  (qF : Fin m → ℕ) (θF : ∀ j, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (qF j)]→L[ℝ] ℝ)
  (hθF : ∀ j, Manifold.IsSmoothForm (𝓡 n) (θF j))
  (hF : ∀ u β j, (⟨q u β (Fin.natAdd k j), (b u β (Fin.natAdd k j)).1⟩ :
    Σ p : ℕ, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ) = ⟨qF j, θF j⟩)

include hc hS hθF hF in
/-- The term of one graph. -/
theorem exists_seamExpansion_term {τ : Fin K → V.Monomial}
    {q₀ : Fin (k + m) → ℕ} (b₀ : ∀ a, KindForms n P.N P.aPart ((c a).inDegree (q₀ a)))
    (Γ : HalfEdge V W.gaugeData τ (fieldList W.gaugeData r c q₀ b₀) →
      HalfEdge V W.gaugeData τ (fieldList W.gaugeData r c q₀ b₀) ⊕
        Fin (fieldList W.gaugeData r c q₀ b₀).length)
    (hΓ : IsGraph V W.gaugeData τ (fieldList W.gaugeData r c q₀ b₀) Γ) :
    ∃ (D : ℕ) (L : List (PointFactor n K (k + m) P.M P.N)) (z : ℂ), (∀ j ∈ L, j.IsRegular) ∧
      ∀ u, (∀ a, u a ≤ n) → ∀ β, (K.factorial : ℂ)⁻¹ * (graphConstant Γ *
        configurationIntegral P.orientation P.boundaryOrientation
          (graphIntegrand V W.gaugeData τ (fieldList W.gaugeData r c (q u β) (b u β))
            (fieldTransport (G := W.gaugeData) (r := r) b₀ (b u β) Γ))) =
        if (∑ a, u a) + D = k * n then z * degreePairSign n inA u *
          configurationIntegral P.orientation P.boundaryOrientation
            (frontIntegrand (factorForms W.gaugeData L) (q := u) fun a => (β a).1) else 0 := by
  obtain ⟨ζ, hζ⟩ := exists_configurationIntegral_graphTransport
    (G := W.gaugeData) (oM := P.orientation) (oN := P.boundaryOrientation) b₀ Γ hΓ 0
  obtain ⟨S, hreg, hSeq⟩ := exists_otherForms_eq (W := W) b₀ hΓ
  obtain ⟨ex, hex⟩ := exists_parameterFieldExponent_append (n := n) c _ hc qF
  obtain ⟨L, hL⟩ : ∃ L : List (PointFactor n K (k + m) P.M P.N),
      (List.ofFn fun j => PointFactor.boundary (Fin.natAdd k j) (qF j) (θF j)) ++ S = L := ⟨_, rfl⟩
  obtain ⟨deg, hdeg⟩ : ∃ d, (L.map PointFactor.degree).sum = d := ⟨_, rfl⟩
  obtain ⟨D, hD'⟩ : ∃ D, (if K * (n + 1) + m * n ≤ deg then deg - (K * (n + 1) + m * n)
      else k * n + 1) = D := ⟨_, rfl⟩
  refine ⟨D, L, (K.factorial : ℂ)⁻¹ * graphConstant Γ * ζ ((k * n - D) + ∑ j, qF j) *
    ((((ex (k * n - D)).negOnePow : ℤˣ) : ℤ) : ℂ), fun j hj => ?_, fun u hu β => ?_⟩
  · rw [← hL] at hj
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hj
      exact hθF j
    · exact hreg j hj
  have hqS : ∀ a, q u β (Fin.castAdd m a) = u a := fun a => congrArg Sigma.fst (hS u β a)
  have hqF : ∀ j, q u β (Fin.natAdd k j) = qF j := fun j => congrArg Sigma.fst (hF u β j)
  have hfront := frontIntegrand_append (G := W.gaugeData) (fun a => (b u β a).1)
    (fun a => (β a).1) qF θF (hS u β) (hF u β) S hSeq
  rw [hL] at hfront
  rw [hζ (q u β) (b u β)]
  erw [hfront]
  rw [Fin.sum_univ_add]
  simp only [hqS, hqF]
  split_ifs with hD
  · simp only [show k * n - D = ∑ a, u a by omega, hex u _ hqS hqF,
      degreePairSign, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
    ring
  · have hsum : ∑ a, u a ≤ k * n := (Finset.sum_le_sum fun a _ => hu a).trans (by simp)
    have h0 : configurationIntegral P.orientation P.boundaryOrientation
        (frontIntegrand (factorForms W.gaugeData L) (q := u) fun a => (β a).1) = 0 :=
      configurationIntegral_frontIntegrand_of_degree_ne L _ (by
        rw [hdeg, Nat.add_mul]
        split_ifs at hD' <;> omega)
    rw [h0]
    ring

include hc hS hθF hF in
open Classical in
/-- Seam fields in front of a fixed family of fields. -/
theorem hasSeamExpansion_markedState (mk : ℕ → PairMark) :
    HasSeamExpansionWith P W.gaugeData inA A K m fun u β e =>
      (PowerSeries.coeff K (markedState V W.gaugeData P.orientation P.boundaryOrientation
        (fieldList W.gaugeData r c (q u β) (b u β)) fun a => mk a)).coeff e := by
  let β₀ : ∀ a : Fin k, formsOn P A ((0 : Fin k → ℕ) a) := fun _ => 0
  suffices h : ∀ q₀ : Fin (k + m) → ℕ, (∀ a, KindForms n P.N P.aPart ((c a).inDegree (q₀ a))) →
      HasSeamExpansionWith P W.gaugeData inA A K m fun u β e =>
        (PowerSeries.coeff K (markedState V W.gaugeData P.orientation P.boundaryOrientation
          (fieldList W.gaugeData r c (q u β) (b u β)) fun a => mk a)).coeff e from
    h (q 0 β₀) (b 0 β₀)
  intro q₀ b₀
  let Idx := Σ τ : Fin K → V.Monomial, ↥(Finset.univ.filter fun Γ : HalfEdge V W.gaugeData τ
      (fieldList W.gaugeData r c q₀ b₀) → HalfEdge V W.gaugeData τ
        (fieldList W.gaugeData r c q₀ b₀) ⊕
          Fin (fieldList W.gaugeData r c q₀ b₀).length =>
    IsGraph V W.gaugeData τ (fieldList W.gaugeData r c q₀ b₀) Γ ∧
      RespectsMarks (fun a => mk a) Γ)
  choose D L z hL hterm using fun t : Idx =>
    exists_seamExpansion_term W V c hc q b hS qF θF hθF hF b₀ t.2.1
      (Finset.mem_filter.1 t.2.2).2.1
  let e' := Fintype.equivFin Idx
  refine ⟨Fintype.card Idx, fun t => graphExponent (e'.symm t).2.1,
    fun t => D (e'.symm t), fun t => L (e'.symm t), fun t => z (e'.symm t),
    fun t => hL (e'.symm t), fun u hu β e => ?_⟩
  dsimp only
  simp only [markedState, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_filter, Equiv.sum_comp e'.symm (fun t : Idx =>
    if graphExponent t.2.1 = e ∧ (∑ a, u a) + D t = k * n then z t * degreePairSign n inA u *
      configurationIntegral P.orientation P.boundaryOrientation
        (frontIntegrand (factorForms W.gaugeData (L t)) (q := u) fun a => (β a).1) else 0),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun τ _ => ?_
  symm
  refine Finset.sum_bij (fun Γ _ => fieldTransport (G := W.gaugeData) (r := r) b₀ (b u β) Γ.1)
    (fun Γ _ => ?_) ?_ (fun Γ' hΓ' => ?_) fun Γ _ => ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact ((Finset.mem_filter.1 Γ.2).2).imp
      (isGraph_fieldTransport (G := W.gaugeData) (r := r) b₀ (b u β) Γ.1).2
      (respectsMarks_graphTransport _ _ (fun _ => rfl) Γ.1).2
  · intro Γ _ Γ' _ h
    exact Subtype.ext ((Equiv.injective _) h)
  · obtain ⟨Γ, rfl⟩ := (fieldTransport (G := W.gaugeData) (r := r) b₀ (b u β)).surjective Γ'
    refine ⟨⟨Γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, Finset.mem_univ _, rfl⟩
    exact ((Finset.mem_filter.1 hΓ').2).imp
      (isGraph_fieldTransport (G := W.gaugeData) (r := r) b₀ (b u β) Γ).1
      (respectsMarks_graphTransport _ _ (fun _ => rfl) Γ).1
  · obtain ⟨hprod, hlen⟩ := prod_blockConstant_relabel (n := n) (G := W.gaugeData)
      (boundaryPositions_fieldList (G := W.gaugeData) (r := r) b₀ (b u β))
      (block_fieldList_eq (G := W.gaugeData) (r := r) b₀ (b u β))
    have h := hterm ⟨τ, Γ⟩ u hu β
    have hexp : graphExponent (fieldTransport (G := W.gaugeData) (r := r) b₀ (b u β) Γ.1) =
        graphExponent Γ.1 := by
      rw [graphExponent, graphExponent, edgeCount_graphTransport, hlen]
    have hconst : graphConstant (fieldTransport (G := W.gaugeData) (r := r) b₀ (b u β) Γ.1) =
        graphConstant Γ.1 := by
      rw [graphConstant, graphConstant, edgeCount_graphTransport, hprod]
    rw [graphWeight_eq, coeff_hbarMonomial_apply, hexp, hconst, ite_and, mul_ite, mul_zero]
    exact if_congr Iff.rfl h.symm rfl

end Family

/-- **Seam fields between residual variables and other fields.** -/
theorem hasSeamExpansion_sorted (hA : A ⊆ bif inA then P.aPart else P.aPartᶜ) (i : Fin k → ι)
    (R F : List ((W.gaugeData.variables ι).Point × PairMark))
    (hR : ∀ u ∈ R, CompositeIndex.block? u.1.1 = none)
    (hF : ∀ u ∈ F, (CompositeIndex.block? u.1.1).isSome) :
    HasSeamExpansionWith P W.gaugeData inA A K F.length fun _ β e =>
      (PowerSeries.coeff K (seamMarked P.orientation P.boundaryOrientation V
        (R ++ List.ofFn (fun r => (letterVariable W hA (i r) (β r), PairMark.free)) ++ F))).coeff
          e := by
  obtain ⟨r, hr⟩ := exists_residualList W (R.map Prod.fst) fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact hR u hu
  obtain ⟨m, xF, hxF⟩ := exists_entryList W (F.map Prod.fst) fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact hF u hu
  rw [show F.length = m by simpa using congrArg List.length hxF]
  let cS : Fin k → WordKind ι := fun a => (inA, ⟨[i a], List.cons_ne_nil _ _⟩)
  let c : Fin (k + m) → WordKind ι := Fin.append cS fun j => (xF j).1
  let field : (u : Fin k → ℕ) → (∀ a, formsOn P A (u a)) → ∀ a,
      Σ p : ℕ, KindForms n P.N P.aPart ((cS a).inDegree p) := fun u β a =>
    ⟨u a, ⟨(β a).1, (β a).2.1, fun y hy => (β a).2.2 y fun h => hy (hA h)⟩⟩
  choose x hx using fun u β =>
    exists_family_append
      (B := fun w : WordKind ι => Σ q : ℕ, KindForms n P.N P.aPart (w.inDegree q))
      cS (fun j => (xF j).1) (field u β) fun j => (xF j).2
  let q : (u : Fin k → ℕ) → (∀ a, formsOn P A (u a)) → Fin (k + m) → ℕ := fun u β a => (x u β a).1
  let b : ∀ u β, ∀ a, KindForms n P.N P.aPart ((c a).inDegree (q u β a)) :=
    fun u β a => (x u β a).2
  let qF : Fin m → ℕ := fun j => (xF j).2.1
  -- the components of the family
  have hfam : ∀ u β (a : Fin (k + m)), (⟨c a, x u β a⟩ :
      Σ w : WordKind ι, Σ p : ℕ, KindForms n P.N P.aPart (w.inDegree p)) =
        Fin.append (fun a => ⟨cS a, field u β a⟩) (fun j => ⟨(xF j).1, (xF j).2⟩) a :=
    fun u β a => congrFun (hx u β) a
  let form : (Σ w : WordKind ι, Σ p : ℕ, KindForms n P.N P.aPart (w.inDegree p)) →
      Σ p : ℕ, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ := fun s => ⟨s.2.1, s.2.2.1⟩
  have hformS : ∀ u β a, (⟨q u β (Fin.castAdd m a), (b u β (Fin.castAdd m a)).1⟩ :
      Σ p : ℕ, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ) = ⟨u a, (β a).1⟩ :=
    fun u β a => by
      refine (congrArg form ((hfam u β _).trans (Fin.append_left ..))).trans ?_
      rfl
  have hformF : ∀ u β j, (⟨q u β (Fin.natAdd k j), (b u β (Fin.natAdd k j)).1⟩ :
      Σ p : ℕ, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ) = ⟨qF j, (xF j).2.2.1⟩ :=
    fun u β j => by
      refine (congrArg form ((hfam u β _).trans (Fin.append_right ..))).trans ?_
      rfl
  -- the marks
  let ms : List PairMark := R.map Prod.snd ++ List.replicate k PairMark.free ++ F.map Prod.snd
  let mk : ℕ → PairMark := fun j => ms.getD j PairMark.free
  have hval : ∀ u β, seamMarked P.orientation P.boundaryOrientation V
      (R ++ List.ofFn (fun a => (letterVariable W hA (i a) (β a), PairMark.free)) ++ F) =
        markedState V W.gaugeData P.orientation P.boundaryOrientation
          (fieldList W.gaugeData r c (q u β) (b u β)) fun a => mk a := by
    intro u β
    set L := R ++ List.ofFn (fun a => (letterVariable W hA (i a) (β a), PairMark.free)) ++ F
    have h : L.map Prod.fst = fieldList W.gaugeData r c (q u β) (b u β) := by
      show L.map Prod.fst = r.map residualVariable ++
        List.ofFn (fun a => entryVariable W ⟨c a, x u β a⟩)
      simp only [hfam u β]
      rw [← Function.comp_def (entryVariable W), ← List.map_ofFn, List.ofFn_fin_append]
      simp only [L, List.map_append, List.map_ofFn, List.append_assoc, hxF, hr]
      rfl
    refine (markedState_congr h fun a => ?_).symm
    have hms : L.map Prod.snd = ms := by
      simp [L, ms, comp_def]
    show mk a = (L.get (Fin.cast _ a)).2
    simp only [mk, ← hms, List.get_eq_getElem, Fin.val_cast]
    rw [List.getD_eq_getElem _ _ (by simpa using a.isLt), List.getElem_map]
  simp only [hval]
  exact hasSeamExpansion_markedState W V c (fun a => by simp [c, cS]) q b hformS qF
    (fun j => (xF j).2.2.1) (fun j => (xF j).2.2.2.1) hformF mk

variable {V}

/-- **The expansion of a sum over marked graphs on seam fields**, with one more point for every
other field. -/
theorem hasSeamExpansionWith_markedSum (hA : A ⊆ bif inA then P.aPart else P.aPartᶜ) (i : Fin k → ι)
    (ys a : List (W.gaugeData.variables ι).Point) :
    HasSeamExpansionWith P W.gaugeData inA A K ((ys ++ a).countP isFieldVariable) fun _ β e =>
      (PowerSeries.coeff K (markedSum P.orientation P.boundaryOrientation V ys
        (List.ofFn (fun r => letterVariable W hA (i r) (β r)) ++ a))).coeff e := by
  set Y := ys.map fun y => (y, PairMark.single) with hY
  obtain ⟨R, F, s, hR, hF, hlen, hsort⟩ := exists_seamMarked_sort (V := V) (oM := P.orientation)
    (oN := P.boundaryOrientation) (G := W.gaugeData) W.deg_le
    (Y ++ a.map fun x => (x, PairMark.free))
  let dY := (W.gaugeData.variables ι).listDegree (Y.map Prod.fst)
  let dR := (W.gaugeData.variables ι).listDegree (R.map Prod.fst)
  let dS : ℕ → ℤ := fun t => (k : ℤ) * compositeDegree n inA 1 - t
  rw [show (ys ++ a).countP isFieldVariable = F.length by rw [hlen]; simp [hY, comp_def]]
  refine (hasSeamExpansion_sorted W V hA i R F hR hF).mul_degree
    (fun t => ((((dY * dS t + s + dS t * dR).negOnePow : ℤˣ) : ℤ) : ℂ)) fun u _ β e => ?_
  let Sl := List.ofFn fun r => (letterVariable W hA (i r) (β r), PairMark.free)
  have hdS : (W.gaugeData.variables ι).listDegree (Sl.map Prod.fst) = dS (∑ r, u r) := by
    simp only [Sl, GradedSpace.listDegree, List.map_ofFn, List.sum_ofFn, dS]
    show ∑ r, (compositeDegree n inA 1 - (u r : ℤ)) = _
    simp [Finset.sum_sub_distrib]
  have h : markedSum P.orientation P.boundaryOrientation V ys
      (List.ofFn (fun r => letterVariable W hA (i r) (β r)) ++ a) =
      koszulSign StateRing (dY * dS (∑ r, u r) + s + dS (∑ r, u r) * dR) 1 *
        seamMarked P.orientation P.boundaryOrientation V (R ++ Sl ++ F) := by
    rw [markedSum, List.map_append, List.map_ofFn]
    show seamMarked _ _ V (Y ++ (Sl ++ a.map fun x => (x, PairMark.free))) = _
    rw [← List.append_assoc, ← List.nil_append Y, seamMarked_move_block W.deg_le, hdS,
      List.nil_append, List.append_assoc, hsort, ← List.append_assoc, ← List.nil_append Sl,
      seamMarked_move_block W.deg_le, hdS, List.nil_append, ← mul_assoc, ← mul_assoc,
      koszulSign_mul_koszulSign, koszulSign_mul_koszulSign]
    simp [dY, dR]
  rw [h, coeff_koszulSign_mul, coeff_hbarMonomial_zero_mul, mul_one]

/-- **The expansion of a sum over marked graphs on seam fields.** -/
theorem hasSeamExpansion_markedSum (hA : A ⊆ bif inA then P.aPart else P.aPartᶜ) (i : Fin k → ι)
    (ys a : List (W.gaugeData.variables ι).Point) :
    HasSeamExpansion P W.gaugeData inA A K fun _ β e =>
      (PowerSeries.coeff K (markedSum P.orientation P.boundaryOrientation V ys
        (List.ofFn (fun r => letterVariable W hA (i r) (β r)) ++ a))).coeff e :=
  ⟨_, hasSeamExpansionWith_markedSum W hA i ys a⟩

variable {P₁ P₂ : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) (K)

/-- **Seam fields of the piece with the seam in its `B`-part.** -/
theorem hasSeamExpansion_seamB {gf₁ : GaugeFixing P₁} {c₁ : ResidualBases gf₁}
    {V₁ : Interaction n P₁.M ι} (i : Fin k → ι)
    (ys a : List (c₁.gaugeData.variables ι).Point) :
    HasSeamExpansion P₁ c₁.gaugeData false (Set.range G.seam₁) K fun _ β e =>
      (PowerSeries.coeff K (markedSum P₁.orientation P₁.boundaryOrientation V₁ ys
        (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a))).coeff e :=
  hasSeamExpansion_markedSum (ResidualSpace.ofBases c₁) (inA := false) (V := V₁)
    (fun _ h => G.seam₁_spec.2.2.2.2 h) i ys a

/-- **Seam fields of the piece with the seam in its `A`-part.** -/
theorem hasSeamExpansion_seamA {gf₂ : GaugeFixing P₂} {c₂ : ResidualBases gf₂}
    {V₂ : Interaction n P₂.M ι} (i : Fin k → ι)
    (ys a : List (c₂.gaugeData.variables ι).Point) :
    HasSeamExpansion P₂ c₂.gaugeData true (Set.range G.seam₂) K fun _ β e =>
      (PowerSeries.coeff K (markedSum P₂.orientation P₂.boundaryOrientation V₂ ys
        (List.ofFn (fun r => seamVariableA G (i r) (β r)) ++ a))).coeff e :=
  hasSeamExpansion_markedSum (ResidualSpace.ofBases c₂) (inA := true) (V := V₂)
    (fun _ h => G.seam₂_spec.2.2.2.2 h) i ys a

end QuantisationTheory.BVBFV

end
