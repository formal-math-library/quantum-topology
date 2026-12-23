/-
Poincaré duality for pointwise conditions, by Mayer-Vietoris.
-/
import Canon.Lemmas.LinearAlgebra.FunctionalRelation
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.LocalCohomology.CompactSupport
import Canon.Lemmas.Manifold.LocalCohomology.MayerVietoris
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# The engine of Poincaré duality

Let `P₁` and `P₂` be pointwise conditions on forms on a compact oriented manifold such that the
integral of `d(α ∧ β)` vanishes when `α` satisfies `P₁` and `β` satisfies `P₂`.  A compact set `K`
is duality determined when near `K` integration of the wedge product identifies the closed
`P₁`-forms modulo exact ones with the functionals on the compactly supported closed `P₂`-forms of
complementary degree modulo exact ones, after shrinking the neighbourhood.  This property passes
to a union of two compact sets from the two sets and their intersection.

## Main results

* `Manifold.LocalCohomology.pairing_extDeriv_left`: integration by parts.
* `Manifold.LocalCohomology.IsDualityDetermined.union`
* `Manifold.LocalCohomology.mem_coboundariesOn_of_pairing_eq_zero`
* `Manifold.LocalCohomology.exists_pairing_eq`
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

/-- The wedge product with an alternating map of no arguments is its product. -/
theorem wedgeAt_degree_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (a : E [⋀^Fin 0]→L[ℝ] ℝ) (b : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (0 + q) → E) :
    wedgeAt a b v = a ![] * b (v ∘ ⇑(finCongr (Nat.zero_add q).symm)) := by
  have hterm : ∀ u : Fin (0 + q) → E, a (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd 0) =
      (a ![] • b) (u ∘ ⇑(finCongr (Nat.zero_add q).symm)) := fun u => by
    show _ = a ![] * b _
    congr 2
    · exact Subsingleton.elim _ _
    · funext i
      exact congrArg u (Fin.ext (by simp))
  simp only [WedgeAlgebra.wedgeAt_apply, hterm]
  rw [← WedgeAlgebra.altSum_comp_equiv, WedgeAlgebra.altSum_map]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 q.factorial_ne_zero), one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {p q r : ℕ}

/-- The integral of the wedge product of two real forms. -/
def pairing (o : Orientation I M) (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) : ℝ :=
  integral I o (wedgeForms η θ)

variable {P₁ P₂ : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}
  (o : Orientation I M)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] in
/-- The wedge product with a form does not see the first factor where that form vanishes. -/
theorem wedgeForms_congr {η η' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (h : ∀ x, η x = η' x ∨ θ x = 0) :
    wedgeForms η θ = wedgeForms η' θ := by
  funext x
  rcases h x with hx | hx
  · show wedgeAt (E := E) (η x) (θ x) = wedgeAt (E := E) (η' x) (θ x)
    rw [hx]
  · show wedgeAt (E := E) (η x) (θ x) = wedgeAt (E := E) (η' x) (θ x)
    rw [hx]
    have hz : ∀ a : E [⋀^Fin p]→L[ℝ] ℝ, wedgeAt a (0 : E [⋀^Fin q]→L[ℝ] ℝ) = 0 := fun a => by
      rw [← zero_smul ℝ (0 : E [⋀^Fin q]→L[ℝ] ℝ), WedgeAlgebra.wedgeAt_smul_right, zero_smul]
    exact (hz _).trans (hz _).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] in
/-- The wedge product vanishes where the first factor does. -/
theorem wedgeForms_zero_left (θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms (0 : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) θ = 0 := by
  funext x
  show wedgeAt (0 : E [⋀^Fin p]→L[ℝ] ℝ) (show E [⋀^Fin q]→L[ℝ] ℝ from θ x) = 0
  rw [← zero_smul ℝ (0 : E [⋀^Fin p]→L[ℝ] ℝ), WedgeAlgebra.wedgeAt_smul_left, zero_smul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A form smooth on an open set agrees near a compact subset with a form smooth everywhere. -/
theorem exists_global_eqOn {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hη : η ∈ smoothFormsOn P₁ U p) :
    ∃ η' ∈ smoothFormsOn P₁ univ p, ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      ∀ x ∈ W, η' x = η x := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have := Manifold.metrizableSpace I M
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hU.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKU)
  refine ⟨fun x => if x ∈ U then f x • η x else 0,
    indicator_fun_smul_mem hU f.contMDiff hη fun x _ => ?_, interior {x | f x = 1} ∩ U,
    isOpen_interior.inter hU, subset_inter (subset_interior_iff_mem_nhdsSet.2 hf1) hKU,
    inter_subset_right, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact Or.inr hx
    · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hf0 hx)
  · have h1 : f x = 1 := interior_subset (s := {y | f y = 1}) hx.1
    show (if x ∈ U then f x • η x else 0) = η x
    rw [if_pos hx.2, h1, one_smul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The wedge product of a form smooth on an open set and a form with compact support in it is
continuous in charts. -/
theorem continuousInCharts_wedgeForms {U : Set M} (hU : IsOpen U)
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hη : η ∈ smoothFormsOn P₁ U p)
    {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hθ : θ ∈ compactFormsIn P₂ U q) :
    ContinuousInCharts I (wedgeForms η θ) := by
  obtain ⟨hθs, K, hK, hKU, h0⟩ := hθ
  obtain ⟨η', hη', W, -, hKW, -, heq⟩ := exists_global_eqOn hU hK hKU hη
  have h : wedgeForms η θ = wedgeForms η' θ := wedgeForms_congr fun x => by
    by_cases hx : x ∈ K
    · exact Or.inl (heq x (hKW hx)).symm
    · exact Or.inr (h0 x hx)
  rw [h]
  exact (WedgeAlgebra.isSmoothForm_wedgeForms
    (isSmoothForm_of_forall_contDiffWithinAt fun x => (hη' x (mem_univ x)).1)
    (isSmoothForm_of_forall_contDiffWithinAt fun x => (hθs x (mem_univ x)).1)).continuousInCharts

variable (hdim : p + q = finrank ℝ E)

include hdim in
/-- The pairing is additive in the second form. -/
theorem pairing_add_right {U : Set M} (hU : IsOpen U)
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hη : η ∈ smoothFormsOn P₁ U p)
    {θ θ' : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hθ : θ ∈ compactFormsIn P₂ U q)
    (hθ' : θ' ∈ compactFormsIn P₂ U q) :
    pairing o η (θ + θ') = pairing o η θ + pairing o η θ' := by
  have h : wedgeForms η (θ + θ') = fun x => wedgeForms η θ x + wedgeForms η θ' x :=
    funext fun x => WedgeAlgebra.wedgeAt_add_right _ _ _
  rw [pairing, h]
  exact integral_add_of_continuousInCharts I o (continuousInCharts_wedgeForms hU hη hθ)
    (continuousInCharts_wedgeForms hU hη hθ') hdim

include hdim in
/-- The pairing is homogeneous in the second form. -/
theorem pairing_smul_right (t : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    pairing o η (t • θ) = t • pairing o η θ := by
  have h : wedgeForms η (t • θ) = fun x => t • wedgeForms η θ x :=
    funext fun x => WedgeAlgebra.wedgeAt_smul_right _ _ _
  rw [pairing, pairing, h, integral, integral, dif_pos hdim, dif_pos hdim]
  exact chartSum_smul I o t (wedgeForms η θ) hdim (finBasis ℝ E) (finBasis ℝ E).addHaar
    (fun c => ⇑((chartPartition I M).1 c)) id

include hdim in
/-- The pairing is subtractive in the first form. -/
theorem pairing_sub_left {U : Set M} (hU : IsOpen U)
    {η η' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hη : η ∈ smoothFormsOn P₁ U p)
    (hη' : η' ∈ smoothFormsOn P₁ U p) {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : θ ∈ compactFormsIn P₂ U q) :
    pairing o (η - η') θ = pairing o η θ - pairing o η' θ := by
  have h : wedgeForms η θ = fun x => wedgeForms (η - η') θ x + wedgeForms η' θ x :=
    funext fun x => by
      refine Eq.trans ?_ (WedgeAlgebra.wedgeAt_add_left (E := E) _ _ _)
      show wedgeAt (E := E) (η x) (θ x) = wedgeAt (E := E) (η x - η' x + η' x) (θ x)
      rw [sub_add_cancel]
  refine eq_sub_of_add_eq ?_
  rw [pairing, pairing, pairing, h]
  exact (integral_add_of_continuousInCharts I o
    (continuousInCharts_wedgeForms hU (Submodule.sub_mem _ hη hη') hθ)
    (continuousInCharts_wedgeForms hU hη' hθ) hdim).symm

include hdim in
/-- The pairing is homogeneous in the first form. -/
theorem pairing_smul_left (t : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    pairing o (t • η) θ = t • pairing o η θ := by
  have h : wedgeForms (t • η) θ = fun x => t • wedgeForms η θ x :=
    funext fun x => WedgeAlgebra.wedgeAt_smul_left _ _ _
  rw [pairing, pairing, h, integral, integral, dif_pos hdim, dif_pos hdim]
  exact chartSum_smul I o t (wedgeForms η θ) hdim (finBasis ℝ E) (finBasis ℝ E).addHaar
    (fun c => ⇑((chartPartition I M).1 c)) id

include hdim in
/-- The pairing is additive in the first form. -/
theorem pairing_add_left {U : Set M} (hU : IsOpen U)
    {η η' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hη : η ∈ smoothFormsOn P₁ U p)
    (hη' : η' ∈ smoothFormsOn P₁ U p) {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : θ ∈ compactFormsIn P₂ U q) :
    pairing o (η + η') θ = pairing o η θ + pairing o η' θ := by
  have h := pairing_sub_left o hdim hU (Submodule.add_mem _ hη hη') hη' hθ
  rw [add_sub_cancel_right] at h
  linarith

include hdim in
/-- The pairing with a form smooth on an open set, as a functional on the forms with compact
support in it. -/
theorem exists_pairingMap {U : Set M} (hU : IsOpen U)
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hη : η ∈ smoothFormsOn P₁ U p) :
    ∃ B : compactFormsIn P₂ U q →ₗ[ℝ] ℝ, ∀ θ, B θ = pairing o η θ.1 :=
  ⟨{ toFun := fun θ => pairing o η θ.1
     map_add' := fun θ θ' => pairing_add_right o hdim hU hη θ.2 θ'.2
     map_smul' := fun t θ => pairing_smul_right o hdim t η θ.1 }, fun _ => rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] in
/-- The exterior derivative of a closed-support form vanishes off the support. -/
theorem extDeriv_eq_zero_of_forall {K : Set M} (hK : IsClosed K)
    {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (h0 : ∀ x ∉ K, θ x = 0) {x : M}
    (hx : x ∉ K) : Manifold.extDeriv I θ x = 0 := by
  rw [extDeriv_congr_of_eqOn hK.isOpen_compl
    (η' := (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)) h0 hx]
  exact extDeriv_zero_apply x

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] in
/-- The forms of degree above the dimension vanish. -/
theorem eq_zero_of_finrank_lt (h : finrank ℝ E < q) {x : M}
    (a : TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) : a = 0 := by
  refine ContinuousAlternatingMap.ext fun v => a.toAlternatingMap.map_linearDependent v
    fun hli => ?_
  have h1 := (show LinearIndependent ℝ (show Fin q → E from v) from hli).fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  omega

/-- The integral does not see a change of the names of the arguments of a form. -/
theorem integral_congr_finCongr {m k : ℕ} (e : m = k)
    {α : (x : M) → TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ x v, α x v = β x (v ∘ ⇑(finCongr e.symm))) : integral I o α = integral I o β := by
  subst e
  rw [show α = β from funext fun x => ContinuousAlternatingMap.ext fun v => by simpa using h x v]

/-- The wedge product with a form of degree zero integrates as its product. -/
theorem pairing_degree_zero {o : Orientation I M} (hq : 0 + q = finrank ℝ E) {t : ℝ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ}
    {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (h : ∀ x, η x ![] = t ∨ θ x = 0) :
    pairing o η θ = t * integral I o θ := by
  have hq' : q = finrank ℝ E := by omega
  have h1 : pairing o η θ = integral I o fun x => t • θ x := by
    refine integral_congr_finCongr o (Nat.zero_add q) fun x v => ?_
    refine (wedgeAt_degree_zero (E := E) (η x) (θ x) v).trans ?_
    show _ = t * θ x _
    rcases h x with hx | hx
    · exact congrArg (· * _) hx
    · rw [hx]
      show (η x) ![] * 0 = t * 0
      rw [mul_zero, mul_zero]
  rw [h1, integral, integral, dif_pos hq', dif_pos hq', ← smul_eq_mul]
  exact chartSum_smul I o t θ hq' (finBasis ℝ E) (finBasis ℝ E).addHaar
    (fun c => ⇑((chartPartition I M).1 c)) id

/-- The integral of `d (α ∧ β)` vanishes for forms with the two conditions. -/
def IsStokesPair (P₁ P₂ : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ))
    (o : Orientation I M) : Prop :=
  ∀ (p q : ℕ), p + q + 1 = finrank ℝ E → ∀ α ∈ smoothFormsOn P₁ univ p,
    ∀ β ∈ smoothFormsOn P₂ univ q, integral I o (Manifold.extDeriv I (wedgeForms α β)) = 0

variable {o} (hs : IsStokesPair P₁ P₂ o)

include hs in
/-- **Integration by parts.** -/
theorem pairing_extDeriv_left (hpq : p + q + 1 = finrank ℝ E) {U : Set M} (hU : IsOpen U)
    {α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hα : α ∈ smoothFormsOn P₁ U p)
    {β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hβ : β ∈ compactFormsIn P₂ U q) :
    pairing o (Manifold.extDeriv I α) β =
      -((-1 : ℝ) ^ p * pairing o α (Manifold.extDeriv I β)) := by
  obtain ⟨hβs, K, hK, hKU, h0⟩ := hβ
  obtain ⟨α', hα', W, hW, hKW, -, heq⟩ := exists_global_eqOn hU hK hKU hα
  have hd0 : ∀ x ∉ K, Manifold.extDeriv I β x = 0 := fun x hx =>
    extDeriv_eq_zero_of_forall hK.isClosed h0 hx
  have h1 : wedgeForms (Manifold.extDeriv I α) β = wedgeForms (Manifold.extDeriv I α') β :=
    wedgeForms_congr fun x => by
      by_cases hx : x ∈ K
      · exact Or.inl (extDeriv_congr_of_eqOn hW heq (hKW hx)).symm
      · exact Or.inr (h0 x hx)
  have h2 : wedgeForms α (Manifold.extDeriv I β) = wedgeForms α' (Manifold.extDeriv I β) :=
    wedgeForms_congr fun x => by
      by_cases hx : x ∈ K
      · exact Or.inl (heq x (hKW hx)).symm
      · exact Or.inr (hd0 x hx)
  rw [pairing, pairing, h1, h2]
  have hsα : IsSmoothForm I α' :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hα' x (mem_univ x)).1
  have hsβ : IsSmoothForm I β :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hβs x (mem_univ x)).1
  set Y : (x : M) → TangentSpace I x [⋀^Fin (p + (q + 1))]→L[ℝ] ℝ :=
    fun x => (-1 : ℝ) ^ p • wedgeForms α' (Manifold.extDeriv I β) x with hY
  have hYs : IsSmoothForm I Y :=
    (WedgeAlgebra.isSmoothForm_wedgeForms hsα hsβ.extDeriv).const_smul _
  set X : (x : M) → TangentSpace I x [⋀^Fin (p + (q + 1))]→L[ℝ] ℝ :=
    fun x => Manifold.extDeriv I (wedgeForms α' β) x + (-1 : ℝ) • Y x with hX
  have hXc : ContinuousInCharts I X :=
    ((WedgeAlgebra.isSmoothForm_wedgeForms hsα hsβ).extDeriv.add
      (hYs.const_smul (-1 : ℝ))).continuousInCharts
  have hYc : ContinuousInCharts I Y := hYs.continuousInCharts
  have hd : Manifold.extDeriv I (wedgeForms α' β) = fun x => X x + Y x := funext fun x =>
    ContinuousAlternatingMap.ext fun v => by
      show Manifold.extDeriv I (wedgeForms α' β) x v =
        Manifold.extDeriv I (wedgeForms α' β) x v + (-1 : ℝ) • Y x v + Y x v
      rw [neg_one_smul, neg_add_cancel_right]
  have h := hs p q hpq α' hα' β hβs
  rw [hd, integral_add_of_continuousInCharts I o hXc hYc hpq] at h
  have hXi : integral I o X = integral I o (wedgeForms (Manifold.extDeriv I α') β) :=
    integral_congr_finCongr o (Nat.add_right_comm p q 1) fun x v => by
      show Manifold.extDeriv I (wedgeForms α' β) x v + (-1 : ℝ) • Y x v = _
      rw [WedgeAlgebra.extDeriv_wedgeForms_apply hsα hsβ x v, neg_one_smul]
      exact add_neg_cancel_right _ _
  have hYi : integral I o Y =
      (-1 : ℝ) ^ p * integral I o (wedgeForms α' (Manifold.extDeriv I β)) := by
    rw [← smul_eq_mul, integral, integral, dif_pos (show p + (q + 1) = finrank ℝ E from hpq),
      dif_pos (show p + (q + 1) = finrank ℝ E from hpq)]
    exact chartSum_smul I o _ (wedgeForms α' (Manifold.extDeriv I β)) _ (finBasis ℝ E)
      (finBasis ℝ E).addHaar (fun c => ⇑((chartPartition I M).1 c)) id
  rw [hXi, hYi] at h
  linarith

include hs in
/-- A closed form pairs to zero with the exterior derivatives of forms with compact support. -/
theorem pairing_coboundary_eq_zero (hdim : p + q = finrank ℝ E) {U : Set M} (hU : IsOpen U)
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hη : η ∈ cocyclesOn P₁ U p)
    {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hθ : θ ∈ compactCoboundariesIn P₂ U q) :
    pairing o η θ = 0 := by
  cases q with
  | zero =>
    rw [show θ = 0 from hθ, ← zero_smul ℝ (0 : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ),
      pairing_smul_right o hdim, zero_smul]
  | succ m =>
    obtain ⟨β, hβ, hd⟩ := hθ
    rw [show θ = Manifold.extDeriv I β from (funext hd).symm]
    have h := pairing_extDeriv_left hs (show p + m + 1 = finrank ℝ E by omega) hU hη.1 hβ
    obtain ⟨K, -, hKU, h0⟩ := hβ.2
    have hz : wedgeForms (Manifold.extDeriv I η) β = wedgeForms
        (0 : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ) β := wedgeForms_congr fun x => by
      by_cases hx : x ∈ K
      · exact Or.inl (hη.2 x (hKU hx))
      · exact Or.inr (h0 x hx)
    have hzero : pairing o (Manifold.extDeriv I η) β = 0 := by
      have hd' : p + 1 + m = finrank ℝ E := by omega
      rw [pairing, hz, wedgeForms_zero_left, ← zero_smul ℝ
        (0 : (x : M) → TangentSpace I x [⋀^Fin (p + 1 + m)]→L[ℝ] ℝ), integral, dif_pos hd']
      refine (chartSum_smul I o (0 : ℝ) (0 : (x : M) → TangentSpace I x [⋀^Fin (p + 1 + m)]→L[ℝ] ℝ)
        hd' (finBasis ℝ E) (finBasis ℝ E).addHaar
        (fun c => ⇑((chartPartition I M).1 c)) id).trans ?_
      exact zero_smul _ _
    rw [hzero] at h
    simpa using h.symm

include hs in
/-- An exact form on an open set pairs to zero with the closed forms with compact support in it. -/
theorem pairing_eq_zero_of_mem_coboundariesOn (hdim : p + q = finrank ℝ E) {U : Set M}
    (hU : IsOpen U) {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (hη : η ∈ coboundariesOn P₁ U p) {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : θ ∈ compactCocyclesIn P₂ U q) : pairing o η θ = 0 := by
  obtain ⟨K, -, hKU, h0⟩ := hθ.1.2
  have hcongr : ∀ η' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ, (∀ x ∈ U, η' x = η x) →
      pairing o η θ = pairing o η' θ := fun η' h =>
    congrArg (integral I o) (wedgeForms_congr fun x => by
      by_cases hx : x ∈ K
      · exact Or.inl (h x (hKU hx)).symm
      · exact Or.inr (h0 x hx))
  cases p with
  | zero =>
    rw [hcongr 0 fun x hx => (hη x hx).symm,
      ← zero_smul ℝ (0 : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ),
      pairing_smul_left o hdim, zero_smul]
  | succ r =>
    obtain ⟨α, hα, hαd⟩ := hη
    rw [hcongr _ hαd, pairing_extDeriv_left hs (by omega) hU hα hθ.1,
      show Manifold.extDeriv I θ = 0 from funext fun x => hθ.2.2 x (mem_univ x),
      ← zero_smul ℝ (0 : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ),
      pairing_smul_right o (show r + (q + 1) = finrank ℝ E by omega), zero_smul, mul_zero, neg_zero]

variable (o) in
/-- Near `K`, after shrinking, the pairing identifies the closed `P₁`-forms modulo exact ones
with the functionals on compactly supported closed `P₂`-forms of complementary degree which
vanish on exact ones. -/
def IsDualityDetermined
    (P₁ P₂ : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ))
    (K : Set M) : Prop :=
  ∀ (p q : ℕ), p + q = finrank ℝ E → ∀ U, IsOpen U → K ⊆ U →
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      (∀ η ∈ cocyclesOn P₁ U p, (∀ θ ∈ compactCocyclesIn P₂ U q, pairing o η θ = 0) →
        η ∈ coboundariesOn P₁ V p) ∧
      ∀ lam : ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ℝ,
        (∀ θ ∈ compactCoboundariesIn P₂ U q, lam θ = 0) →
        ∃ η ∈ cocyclesOn P₁ V p, ∀ θ ∈ compactCocyclesIn P₂ V q, pairing o η θ = lam θ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] in
/-- Exact forms on an open set are exact on every smaller one. -/
theorem coboundariesOn_anti {U V : Set M} (h : V ⊆ U) :
    ∀ m, coboundariesOn P₁ U m ≤ coboundariesOn P₁ V m
  | 0 => fun _ hη x hx => hη x (h hx)
  | m + 1 => fun _ ⟨α, hα, hd⟩ => ⟨α, smoothFormsOn_anti h m hα, fun x hx => hd x (h hx)⟩

/-- A set with duality determined sets arbitrarily close above it is duality determined. -/
theorem isDualityDetermined_of_forall_exists_between {K : Set M}
    (h : ∀ U, IsOpen U → K ⊆ U →
      ∃ K', K ⊆ K' ∧ K' ⊆ U ∧ IsDualityDetermined o P₁ P₂ K') :
    IsDualityDetermined o P₁ P₂ K := fun p q hpq U hU hKU => by
  obtain ⟨K', hKK', hK'U, hK'⟩ := h U hU hKU
  obtain ⟨V, hV, hK'V, hVU, hI, hS⟩ := hK' p q hpq U hU hK'U
  exact ⟨V, hV, hKK'.trans hK'V, hVU, hI, hS⟩

/-- The empty set is duality determined. -/
theorem isDualityDetermined_empty : IsDualityDetermined o P₁ P₂ (∅ : Set M) := by
  intro p q hpq U _ _
  refine ⟨∅, isOpen_empty, subset_rfl, empty_subset _, fun η _ _ => ?_, fun lam _ => ?_⟩
  · cases p with
    | zero => exact fun x hx => hx.elim
    | succ p => exact ⟨0, Submodule.zero_mem _, fun x hx => hx.elim⟩
  · refine ⟨0, Submodule.zero_mem _, fun θ hθ => ?_⟩
    obtain ⟨⟨-, K, -, hK, h0⟩, -⟩ := hθ
    have : θ = 0 := funext fun x => h0 x fun hx => hK hx
    rw [this, map_zero, ← zero_smul ℝ (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ),
      pairing_smul_right o hpq, zero_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A form with compact support in a union of two open sets is the sum of two with compact
supports in them. -/
theorem exists_split [FiniteDimensional ℝ E] {V₁ V₂ : Set M} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : θ ∈ compactFormsIn P₂ (V₁ ∪ V₂) q) :
    ∃ θ₁ ∈ compactFormsIn P₂ V₁ q, θ - θ₁ ∈ compactFormsIn P₂ V₂ q := by
  obtain ⟨hθs, K, hK, hKV, h0⟩ := hθ
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have := Manifold.metrizableSpace I M
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    (hK.diff hV₁).isClosed (hK.diff hV₂).isClosed
    (disjoint_left.2 fun x hx hx' => (hKV hx.1).elim hx.2 hx'.2)
  set θ₁ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ := fun x => f x • θ x
  have hθ₁ : θ₁ ∈ smoothFormsOn P₂ univ q := fun_smul_mem_smoothFormsOn f.contMDiff hθs
  refine ⟨θ₁, ⟨hθ₁, K ∩ closure {x | f x ≠ 0}, hK.inter_right isClosed_closure,
    fun x hx => ?_, fun x hx => ?_⟩, Submodule.sub_mem _ hθs hθ₁,
    K ∩ closure {x | f x ≠ 1}, hK.inter_right isClosed_closure, fun x hx => ?_, fun x hx => ?_⟩
  · by_contra hxV
    have h := subset_interior_iff_mem_nhdsSet.2 hf0 (show x ∈ K \ V₁ from ⟨hx.1, hxV⟩)
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx.2 _ isOpen_interior h
    exact hy' (interior_subset (s := {z | f z = 0}) hy)
  · show f x • θ x = 0
    by_cases hxK : x ∈ K
    · have : f x = 0 := by
        by_contra hne
        exact hx ⟨hxK, subset_closure hne⟩
      rw [this, zero_smul]
    · rw [h0 x hxK, smul_zero]
  · by_contra hxV
    have h := subset_interior_iff_mem_nhdsSet.2 hf1 (show x ∈ K \ V₂ from ⟨hx.1, hxV⟩)
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx.2 _ isOpen_interior h
    exact hy' (interior_subset (s := {z | f z = 1}) hy)
  · show θ x - f x • θ x = 0
    by_cases hxK : x ∈ K
    · have : f x = 1 := by
        by_contra hne
        exact hx ⟨hxK, subset_closure hne⟩
      rw [this, one_smul, sub_self]
    · rw [h0 x hxK, smul_zero, sub_self]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompactSpace M] in
/-- The exterior derivatives of compactly supported forms are closed ones. -/
theorem extDeriv_mem_compactCocyclesIn (hd₂ : IsStableUnderExtDeriv P₂) {U : Set M}
    {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hθ : θ ∈ compactFormsIn P₂ U q) :
    Manifold.extDeriv I θ ∈ compactCocyclesIn P₂ U (q + 1) := by
  obtain ⟨hθs, K, hK, hKU, h0⟩ := hθ
  have hsm : Manifold.extDeriv I θ ∈ smoothFormsOn P₂ univ (q + 1) := fun x hx =>
    ⟨contDiffWithinAt_formInChart_extDeriv isOpen_univ (fun y hy => (hθs y hy).1) hx,
      hd₂ q univ isOpen_univ θ hθs x hx⟩
  exact ⟨⟨hsm, K, hK, hKU, fun x hx => extDeriv_eq_zero_of_forall hK.isClosed h0 hx⟩, hsm,
    fun x hx => extDeriv_extDeriv_apply isOpen_univ (fun y hy => (hθs y hy).1) hx⟩

include hs in
/-- **Injectivity near a union.** -/
theorem exists_injective_union (hd₁ : IsStableUnderExtDeriv P₁)
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (h₁ : IsDualityDetermined o P₁ P₂ K₁) (h₂ : IsDualityDetermined o P₁ P₂ K₂)
    (h₁₂ : IsDualityDetermined o P₁ P₂ (K₁ ∩ K₂)) (hdim : p + q = finrank ℝ E) {U : Set M}
    (hU : IsOpen U) (hKU : K₁ ∪ K₂ ⊆ U) :
    ∃ V, IsOpen V ∧ K₁ ∪ K₂ ⊆ V ∧ V ⊆ U ∧ ∀ η ∈ cocyclesOn P₁ U p,
      (∀ θ ∈ compactCocyclesIn P₂ U q, pairing o η θ = 0) → η ∈ coboundariesOn P₁ V p := by
  obtain ⟨V₁, hV₁, hKV₁, hV₁U, hI₁, -⟩ := h₁ p q hdim U hU (subset_union_left.trans hKU)
  obtain ⟨V₂, hV₂, hKV₂, hV₂U, hI₂, -⟩ := h₂ p q hdim U hU (subset_union_right.trans hKU)
  cases p with
  | zero =>
    exact ⟨V₁ ∪ V₂, hV₁.union hV₂, union_subset_union hKV₁ hKV₂, union_subset hV₁U hV₂U,
      fun η hη h0 x hx => hx.elim (hI₁ η hη h0 x) (hI₂ η hη h0 x)⟩
  | succ r =>
    have hdim' : r + (q + 1) = finrank ℝ E := by omega
    obtain ⟨V₁', hV₁', hKV₁', hV₁'V, -, hS₁⟩ := h₁ r (q + 1) hdim' V₁ hV₁ hKV₁
    obtain ⟨V₂', hV₂', hKV₂', hV₂'V, -, hS₂⟩ := h₂ r (q + 1) hdim' V₂ hV₂ hKV₂
    obtain ⟨W, hW, hKW, -, hI, -⟩ := h₁₂ r (q + 1) hdim' (V₁' ∩ V₂') (hV₁'.inter hV₂')
      (inter_subset_inter hKV₁' hKV₂')
    obtain ⟨f, hf, hf0, hf1, hfW⟩ := exists_cutoff (I := I) hK₁ hK₂ hW hKW
    refine ⟨V₁' ∩ (interior {x | f x = 0} ∪ W) ∪ V₂' ∩ (interior {x | f x = 1} ∪ W),
      (hV₁'.inter (isOpen_interior.union hW)).union (hV₂'.inter (isOpen_interior.union hW)),
      union_subset_union (fun x hx => ⟨hKV₁' hx, hf0 hx⟩) (fun x hx => ⟨hKV₂' hx, hf1 hx⟩),
      union_subset (inter_subset_left.trans (hV₁'V.trans hV₁U))
        (inter_subset_left.trans (hV₂'V.trans hV₂U)), fun η hη h0 => ?_⟩
    obtain ⟨α₁, hα₁, hα₁d⟩ := hI₁ η hη h0
    obtain ⟨α₂, hα₂, hα₂d⟩ := hI₂ η hη h0
    have hV₁₂ : IsOpen (V₁ ∩ V₂) := hV₁.inter hV₂
    have hδ : α₁ - α₂ ∈ smoothFormsOn P₁ (V₁ ∩ V₂) r := Submodule.sub_mem _
      (smoothFormsOn_anti inter_subset_left r hα₁) (smoothFormsOn_anti inter_subset_right r hα₂)
    -- the functional of the difference of the primitives extends to the two pieces
    set Z := compactCocyclesIn P₂ (V₁ ∩ V₂) (q + 1)
    set B₁ := compactCoboundariesIn P₂ V₁ (q + 1)
    set B₂ := compactCoboundariesIn P₂ V₂ (q + 1)
    obtain ⟨B, hB⟩ := exists_pairingMap (P₂ := P₂) o hdim' hV₁₂ hδ
    obtain ⟨g, hg⟩ := LinearMap.exists_comp_eq_of_ker_le
      ((B₁.mkQ.prod B₂.mkQ) ∘ₗ Z.subtype) (B ∘ₗ Submodule.inclusion inf_le_left) (fun θ hθ => by
        have hθ' : (B₁.mkQ θ.1, B₂.mkQ θ.1) = 0 := hθ
        obtain ⟨β₁, hβ₁, hβ₁d⟩ :=
          (Submodule.Quotient.mk_eq_zero B₁).1 (congrArg Prod.fst hθ')
        obtain ⟨β₂, hβ₂, hβ₂d⟩ :=
          (Submodule.Quotient.mk_eq_zero B₂).1 (congrArg Prod.snd hθ')
        show B ⟨θ.1, _⟩ = 0
        rw [hB, pairing_sub_left o hdim' hV₁₂ (smoothFormsOn_anti inter_subset_left r hα₁)
          (smoothFormsOn_anti inter_subset_right r hα₂) θ.2.1]
        have e : ∀ (V : Set M), IsOpen V → V ⊆ U → ∀ α β, α ∈ smoothFormsOn P₁ V r →
            (∀ x ∈ V, Manifold.extDeriv I α x = η x) → β ∈ compactFormsIn P₂ V q →
            pairing o η β = -((-1 : ℝ) ^ r * pairing o α (Manifold.extDeriv I β)) := by
          intro V hV _ α β hα hαd hβ
          rw [← pairing_extDeriv_left hs (by omega) hV hα hβ]
          obtain ⟨K, -, hKV, hβ0⟩ := hβ.2
          refine congrArg (integral I o) (wedgeForms_congr fun x => ?_)
          by_cases hx : x ∈ K
          · exact Or.inl (hαd x (hKV hx)).symm
          · exact Or.inr (hβ0 x hx)
        have e₁ := e V₁ hV₁ hV₁U α₁ β₁ hα₁ hα₁d hβ₁
        have e₂ := e V₂ hV₂ hV₂U α₂ β₂ hα₂ hα₂d hβ₂
        have hb₁ := compactFormsIn_mono hV₁U q hβ₁
        have hb₂ := compactFormsIn_mono hV₂U q hβ₂
        have hω : β₁ - β₂ ∈ compactCocyclesIn P₂ U q :=
          ⟨Submodule.sub_mem _ hb₁ hb₂, Submodule.sub_mem _ hβ₁.1 hβ₂.1, fun x hx => by
            rw [extDeriv_sub_apply hβ₁.1 hβ₂.1 hx, hβ₁d x, hβ₂d x, sub_self]⟩
        have h00 : pairing o η β₁ = pairing o η β₂ := by
          have h := pairing_add_right o (show r + 1 + q = finrank ℝ E by omega) hU hη.1
            (Submodule.sub_mem _ hb₁ hb₂) hb₂
          rwa [sub_add_cancel, h0 _ hω, zero_add] at h
        rw [show (θ : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ) = Manifold.extDeriv I β₁
          from (funext hβ₁d).symm] at *
        have e₃ : pairing o α₂ (Manifold.extDeriv I β₁) = pairing o α₂ (Manifold.extDeriv I β₂) :=
          congrArg (pairing o α₂) (funext fun x => (hβ₂d x).symm)
        rw [e₁, e₂, neg_inj] at h00
        rw [e₃, mul_left_cancel₀ (pow_ne_zero r (by norm_num)) h00, sub_self])
    obtain ⟨c₁, hc₁, hc₁v⟩ := hS₁ (g ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ B₁.mkQ) fun θ hθ => by
      simp [(Submodule.Quotient.mk_eq_zero B₁).2 hθ, Prod.mk_zero_zero]
    obtain ⟨c₂, hc₂, hc₂v⟩ := hS₂ (g ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ B₂.mkQ) fun θ hθ => by
      simp [(Submodule.Quotient.mk_eq_zero B₂).2 hθ, Prod.mk_zero_zero]
    -- the corrected difference is exact near the intersection
    set a₁ := α₁ - c₁
    set a₂ := α₂ + c₂
    have ha₁ : a₁ ∈ smoothFormsOn P₁ V₁' r :=
      Submodule.sub_mem _ (smoothFormsOn_anti hV₁'V r hα₁) hc₁.1
    have ha₂ : a₂ ∈ smoothFormsOn P₁ V₂' r :=
      Submodule.add_mem _ (smoothFormsOn_anti hV₂'V r hα₂) hc₂.1
    have ha₁d : ∀ x ∈ V₁', Manifold.extDeriv I a₁ x = η x := fun x hx => by
      rw [extDeriv_sub_apply (smoothFormsOn_anti hV₁'V r hα₁) hc₁.1 hx, hc₁.2 x hx,
        hα₁d x (hV₁'V hx), sub_zero]
    have ha₂d : ∀ x ∈ V₂', Manifold.extDeriv I a₂ x = η x := fun x hx => by
      rw [extDeriv_add_apply (differentiableWithinAt_of_mem (smoothFormsOn_anti hV₂'V r hα₂) hx)
        (differentiableWithinAt_of_mem hc₂.1 hx), hc₂.2 x hx, hα₂d x (hV₂'V hx), add_zero]
    have hs₁₂ : a₁ - a₂ ∈ cocyclesOn P₁ (V₁' ∩ V₂') r :=
      ⟨Submodule.sub_mem _ (smoothFormsOn_anti inter_subset_left r ha₁)
        (smoothFormsOn_anti inter_subset_right r ha₂), fun x hx => by
        rw [extDeriv_sub_apply (U := V₁' ∩ V₂') (smoothFormsOn_anti inter_subset_left r ha₁)
          (smoothFormsOn_anti inter_subset_right r ha₂) hx, ha₁d x hx.1, ha₂d x hx.2, sub_self]⟩
    have hex : a₁ - a₂ ∈ coboundariesOn P₁ W r := hI _ hs₁₂ fun θ hθ => by
      have hW' : IsOpen (V₁' ∩ V₂') := hV₁'.inter hV₂'
      have hsub : V₁' ∩ V₂' ⊆ V₁ ∩ V₂ := inter_subset_inter hV₁'V hV₂'V
      have hδ' := smoothFormsOn_anti hsub r hδ
      have hc₁' := smoothFormsOn_anti (inter_subset_left : V₁' ∩ V₂' ⊆ V₁') r hc₁.1
      have hc₂' := smoothFormsOn_anti (inter_subset_right : V₁' ∩ V₂' ⊆ V₂') r hc₂.1
      rw [show a₁ - a₂ = α₁ - α₂ - c₁ - c₂ by simp only [a₁, a₂]; abel,
        pairing_sub_left o hdim' hW' (Submodule.sub_mem _ hδ' hc₁') hc₂' hθ.1,
        pairing_sub_left o hdim' hW' hδ' hc₁' hθ.1,
        hc₁v θ (compactCocyclesIn_mono inter_subset_left _ hθ),
        hc₂v θ (compactCocyclesIn_mono inter_subset_right _ hθ)]
      have h := LinearMap.congr_fun hg ⟨θ, compactCocyclesIn_mono hsub _ hθ⟩
      simp only [LinearMap.coe_comp, Function.comp_apply, hB, Submodule.coe_subtype,
        LinearMap.prod_apply, Function.prod_apply] at h
      replace h : g (B₁.mkQ θ, B₂.mkQ θ) = pairing o (α₁ - α₂) θ := h
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
      rw [← h, sub_sub, ← map_add, Prod.mk_add_mk, add_zero, zero_add, sub_self]
    exact exists_glued_primitive hd₁ (hV₁'.inter (isOpen_interior.union hW))
      (hV₂'.inter (isOpen_interior.union hW)) hW hf inter_subset_right inter_subset_right
      (fun x hx => hfW ⟨hx.1.2, hx.2.2⟩) (smoothFormsOn_anti inter_subset_left r ha₁)
      (fun x hx => ha₁d x hx.1) (smoothFormsOn_anti inter_subset_left r ha₂)
      (fun x hx => ha₂d x hx.1) hex

open Classical in
include hs in
/-- **Closed forms near a union with given values on the compactly supported ones split.** -/
theorem exists_cocycle_eq_on_pieces (hd₁ : IsStableUnderExtDeriv P₁)
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (h₁ : IsDualityDetermined o P₁ P₂ K₁) (h₂ : IsDualityDetermined o P₁ P₂ K₂)
    (h₁₂ : IsDualityDetermined o P₁ P₂ (K₁ ∩ K₂)) (hdim : p + q = finrank ℝ E) {U : Set M}
    (hU : IsOpen U) (hKU : K₁ ∪ K₂ ⊆ U) :
    ∃ V₁ V₂, IsOpen V₁ ∧ IsOpen V₂ ∧ K₁ ⊆ V₁ ∧ K₂ ⊆ V₂ ∧ V₁ ∪ V₂ ⊆ U ∧
      ∀ lam : ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ℝ,
        (∀ θ ∈ compactCoboundariesIn P₂ U q, lam θ = 0) →
        ∃ η ∈ cocyclesOn P₁ (V₁ ∪ V₂) p,
          (∀ θ ∈ compactCocyclesIn P₂ V₁ q, pairing o η θ = lam θ) ∧
          ∀ θ ∈ compactCocyclesIn P₂ V₂ q, pairing o η θ = lam θ := by
  obtain ⟨V₁, hV₁, hKV₁, hV₁U, -, hS₁⟩ := h₁ p q hdim U hU (subset_union_left.trans hKU)
  obtain ⟨V₂, hV₂, hKV₂, hV₂U, -, hS₂⟩ := h₂ p q hdim U hU (subset_union_right.trans hKU)
  obtain ⟨W, hW, hKW, hWV, hI, -⟩ :=
    h₁₂ p q hdim (V₁ ∩ V₂) (hV₁.inter hV₂) (inter_subset_inter hKV₁ hKV₂)
  obtain ⟨f, hf, hf0, hf1, hfW⟩ := exists_cutoff (I := I) hK₁ hK₂ hW hKW
  set V₁' := V₁ ∩ (interior {x | f x = 0} ∪ W)
  set V₂' := V₂ ∩ (interior {x | f x = 1} ∪ W)
  have hV₁' : IsOpen V₁' := hV₁.inter (isOpen_interior.union hW)
  have hV₂' : IsOpen V₂' := hV₂.inter (isOpen_interior.union hW)
  refine ⟨V₁', V₂', hV₁', hV₂', fun x hx => ⟨hKV₁ hx, hf0 hx⟩, fun x hx => ⟨hKV₂ hx, hf1 hx⟩,
    union_subset (inter_subset_left.trans hV₁U) (inter_subset_left.trans hV₂U), fun lam hlam => ?_⟩
  obtain ⟨η₁, hη₁, hη₁v⟩ := hS₁ lam hlam
  obtain ⟨η₂, hη₂, hη₂v⟩ := hS₂ lam hlam
  have hex : η₁ - η₂ ∈ coboundariesOn P₁ W p := hI _
    (Submodule.sub_mem _ (cocyclesOn_anti inter_subset_left p hη₁)
      (cocyclesOn_anti inter_subset_right p hη₂)) fun θ hθ => by
      rw [pairing_sub_left o hdim (hV₁.inter hV₂) (smoothFormsOn_anti inter_subset_left p hη₁.1)
          (smoothFormsOn_anti inter_subset_right p hη₂.1) hθ.1,
        hη₁v θ (compactCocyclesIn_mono inter_subset_left q hθ),
        hη₂v θ (compactCocyclesIn_mono inter_subset_right q hθ), sub_self]
  obtain ⟨a, b, ha, had, hb, hbd, hae, hbe, hab⟩ := exists_agreeing hd₁ hV₁' hV₂' hW hf
    inter_subset_right inter_subset_right (fun x hx => hfW ⟨hx.1.2, hx.2.2⟩)
    (smoothFormsOn_anti inter_subset_left p hη₁.1) (smoothFormsOn_anti inter_subset_left p hη₂.1)
    hex
  set η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ :=
    fun x => if x ∈ V₁' then a x else b x with hηdef
  have hη₁' : ∀ x ∈ V₁', η x = a x := fun x hx => if_pos hx
  have hη₂' : ∀ x ∈ V₂', η x = b x := fun x hx => by
    rw [hηdef]
    by_cases h : x ∈ V₁'
    · simp only [if_pos h, hab x ⟨h, hx⟩]
    · simp only [if_neg h]
  have hηc : η ∈ cocyclesOn P₁ (V₁' ∪ V₂') p := by
    refine ⟨mem_smoothFormsOn_of_eventuallyEq fun x hx => ?_, fun x hx => ?_⟩
    · rcases hx with hx | hx
      · exact ⟨a, (ha x hx).1, (ha x hx).2, eventually_of_mem (hV₁'.mem_nhds hx) hη₁'⟩
      · exact ⟨b, (hb x hx).1, (hb x hx).2, eventually_of_mem (hV₂'.mem_nhds hx) hη₂'⟩
    · rcases hx with hx | hx
      · rw [extDeriv_congr_of_eqOn hV₁' hη₁' hx, had x hx, hη₁.2 x hx.1]
      · rw [extDeriv_congr_of_eqOn hV₂' hη₂' hx, hbd x hx, hη₂.2 x hx.1]
  -- a form agreeing up to an exact one with a representative represents
  have key : ∀ (V V' : Set M) (e η' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ),
      IsOpen V → V ⊆ V' → (∀ x ∈ V, η x = e x) → e ∈ smoothFormsOn P₁ V p →
      η' ∈ cocyclesOn P₁ V' p → e - η' ∈ coboundariesOn P₁ V p →
      (∀ θ ∈ compactCocyclesIn P₂ V' q, pairing o η' θ = lam θ) →
      ∀ θ ∈ compactCocyclesIn P₂ V q, pairing o η θ = lam θ := by
    intro V V' e η' hV hVV' heq he hη' hcob hv θ hθ
    obtain ⟨K, hK, hKV, h0⟩ := hθ.1.2
    have h1 : pairing o η θ = pairing o e θ :=
      congrArg (integral I o) (wedgeForms_congr fun x => by
        by_cases hx : x ∈ K
        · exact Or.inl (heq x (hKV hx))
        · exact Or.inr (h0 x hx))
    have h2 : pairing o (e - η') θ = 0 := by
      cases p with
      | zero =>
        have h : wedgeForms (e - η') θ =
            wedgeForms (0 : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ) θ :=
          wedgeForms_congr fun x => by
            by_cases hx : x ∈ K
            · exact Or.inl (hcob x (hKV hx))
            · exact Or.inr (h0 x hx)
        rw [pairing, h, wedgeForms_zero_left, ← wedgeForms_zero_left (p := 0) (0 : _), ← pairing,
          ← zero_smul ℝ (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ),
          pairing_smul_right o hdim, zero_smul]
      | succ m =>
        obtain ⟨γ, hγ, hγd⟩ := hcob
        have h3 := pairing_extDeriv_left hs (show m + q + 1 = finrank ℝ E by omega) hV hγ hθ.1
        have h4 : pairing o γ (Manifold.extDeriv I θ) = 0 := by
          rw [show Manifold.extDeriv I θ =
            (0 : ℝ) • Manifold.extDeriv I θ from funext fun x => by
              simp [hθ.2.2 x (mem_univ x)], pairing_smul_right o (by omega), zero_smul]
        rw [h4, mul_zero, neg_zero] at h3
        refine Eq.trans (congrArg (integral I o) (wedgeForms_congr fun x => ?_)) h3
        by_cases hx : x ∈ K
        · exact Or.inl (hγd x (hKV hx)).symm
        · exact Or.inr (h0 x hx)
    rw [pairing_sub_left o hdim hV he (smoothFormsOn_anti hVV' p hη'.1) hθ.1] at h2
    rw [h1, sub_eq_zero.1 h2, hv θ (compactCocyclesIn_mono hVV' q hθ)]
  exact ⟨η, hηc, key V₁' V₁ a η₁ hV₁' inter_subset_left hη₁' ha hη₁ hae hη₁v,
    key V₂' V₂ b η₂ hV₂' inter_subset_left hη₂' hb hη₂ hbe hη₂v⟩

open Classical in
include hs in
/-- **Surjectivity near a union.** -/
theorem exists_surjective_union (hd₁ : IsStableUnderExtDeriv P₁) (hd₂ : IsStableUnderExtDeriv P₂)
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (h₁ : IsDualityDetermined o P₁ P₂ K₁) (h₂ : IsDualityDetermined o P₁ P₂ K₂)
    (h₁₂ : IsDualityDetermined o P₁ P₂ (K₁ ∩ K₂)) (hdim : p + q = finrank ℝ E) {U : Set M}
    (hU : IsOpen U) (hKU : K₁ ∪ K₂ ⊆ U) :
    ∃ V, IsOpen V ∧ K₁ ∪ K₂ ⊆ V ∧ V ⊆ U ∧
      ∀ lam : ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ℝ,
        (∀ θ ∈ compactCoboundariesIn P₂ U q, lam θ = 0) →
        ∃ η ∈ cocyclesOn P₁ V p, ∀ θ ∈ compactCocyclesIn P₂ V q, pairing o η θ = lam θ := by
  obtain ⟨V₁, V₂, hV₁, hV₂, hKV₁, hKV₂, hVU, hrep⟩ :=
    exists_cocycle_eq_on_pieces hs hd₁ hK₁ hK₂ h₁ h₂ h₁₂ hdim hU hKU
  set V := V₁ ∪ V₂
  have hV : IsOpen V := hV₁.union hV₂
  -- the remaining functional is one of the boundary of the first part of a form
  have hμ : ∀ (lam : ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) η,
      η ∈ cocyclesOn P₁ V p → (∀ θ ∈ compactCoboundariesIn P₂ U q, lam θ = 0) →
      (∀ θ ∈ compactCocyclesIn P₂ V₁ q, pairing o η θ = lam θ) →
      (∀ θ ∈ compactCocyclesIn P₂ V₂ q, pairing o η θ = lam θ) →
      ∃ ψ : ((x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ) →ₗ[ℝ] ℝ,
        (∀ z ∈ compactCoboundariesIn P₂ (V₁ ∩ V₂) (q + 1), ψ z = 0) ∧
        ∀ θ ∈ compactCocyclesIn P₂ V q, ∀ θ₁ ∈ compactFormsIn P₂ V₁ q,
          θ - θ₁ ∈ compactFormsIn P₂ V₂ q →
          ψ (Manifold.extDeriv I θ₁) = lam θ - pairing o η θ := by
    intro lam η hη hlam hv₁ hv₂
    set G : Submodule ℝ ((compactCocyclesIn P₂ V q) × (compactFormsIn P₂ V₁ q)) :=
      (compactFormsIn P₂ V₂ q).comap
        ((compactCocyclesIn P₂ V q).subtype ∘ₗ LinearMap.fst ℝ _ _ -
          (compactFormsIn P₂ V₁ q).subtype ∘ₗ LinearMap.snd ℝ _ _) with hG
    set B := compactCoboundariesIn P₂ (V₁ ∩ V₂) (q + 1)
    obtain ⟨Pη, hPη⟩ := exists_pairingMap (P₂ := P₂) o hdim hV hη.1
    let D : compactFormsIn P₂ V₁ q →ₗ[ℝ] (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
      { toFun := fun a => Manifold.extDeriv I a.1
        map_add' := fun a b => funext fun x => extDeriv_add_apply
          (differentiableWithinAt_of_mem a.2.1 (mem_univ x))
          (differentiableWithinAt_of_mem b.2.1 (mem_univ x))
        map_smul' := fun t a => funext fun x => extDeriv_smul_apply t a.1 x }
    set fst' : G →ₗ[ℝ] compactCocyclesIn P₂ V q := LinearMap.fst ℝ _ _ ∘ₗ G.subtype
    set h : G →ₗ[ℝ] _ := B.mkQ ∘ₗ D ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ G.subtype
    obtain ⟨g, hg⟩ := LinearMap.exists_comp_eq_of_ker_le h
      (lam ∘ₗ (compactCocyclesIn P₂ V q).subtype ∘ₗ fst' -
        Pη ∘ₗ Submodule.inclusion inf_le_left ∘ₗ fst') (by
      rintro ⟨⟨θ, θ₁⟩, hθθ₁⟩ hker
      obtain ⟨β, hβ, hβd⟩ := (Submodule.Quotient.mk_eq_zero B).1 hker
      have hθ₂ : θ.1 - θ₁.1 ∈ compactFormsIn P₂ V₂ q := hθθ₁
      show lam θ.1 - Pη ⟨θ.1, _⟩ = 0
      rw [hPη]
      have hb₁ : θ₁.1 - β ∈ compactCocyclesIn P₂ V₁ q :=
        ⟨Submodule.sub_mem _ θ₁.2 (compactFormsIn_mono inter_subset_left q hβ),
          Submodule.sub_mem _ θ₁.2.1 hβ.1, fun x hx => by
          rw [extDeriv_sub_apply θ₁.2.1 hβ.1 hx, hβd x]
          exact sub_self _⟩
      have hb₂ : θ.1 - θ₁.1 + β ∈ compactCocyclesIn P₂ V₂ q :=
        ⟨Submodule.add_mem _ hθ₂ (compactFormsIn_mono inter_subset_right q hβ),
          Submodule.add_mem _ hθ₂.1 hβ.1, fun x hx => by
          rw [extDeriv_add_apply (differentiableWithinAt_of_mem hθ₂.1 hx)
            (differentiableWithinAt_of_mem hβ.1 hx), extDeriv_sub_apply θ.2.1.1 θ₁.2.1 hx,
            θ.2.2.2 x hx, hβd x]
          show (0 : TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ) - Manifold.extDeriv I θ₁.1 x +
            Manifold.extDeriv I θ₁.1 x = 0
          rw [zero_sub, neg_add_cancel]⟩
      have hsum : θ.1 = (θ₁.1 - β) + (θ.1 - θ₁.1 + β) := by abel
      rw [hsum, map_add, ← hv₁ _ hb₁, ← hv₂ _ hb₂,
        pairing_add_right o hdim hV hη.1 (compactFormsIn_mono subset_union_left q hb₁.1)
          (compactFormsIn_mono subset_union_right q hb₂.1), sub_self])
    refine ⟨g ∘ₗ B.mkQ, fun z hz => ?_, fun θ hθ θ₁ hθ₁ hθ₂ => ?_⟩
    · simp [(Submodule.Quotient.mk_eq_zero B).2 hz]
    · have h' := LinearMap.congr_fun hg ⟨⟨⟨θ, hθ⟩, ⟨θ₁, hθ₁⟩⟩, hθ₂⟩
      simp only [h, D, fst', LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, hPη]
        at h'
      exact h'
  cases p with
  | zero =>
    refine ⟨V, hV, union_subset_union hKV₁ hKV₂, hVU, fun lam hlam => ?_⟩
    obtain ⟨η, hη, hv₁, hv₂⟩ := hrep lam hlam
    obtain ⟨ψ, -, hψ⟩ := hμ lam η hη hlam hv₁ hv₂
    refine ⟨η, hη, fun θ hθ => ?_⟩
    obtain ⟨θ₁, hθ₁, hθ₂⟩ := exists_split hV₁ hV₂ hθ.1
    have h := hψ θ hθ θ₁ hθ₁ hθ₂
    rw [show Manifold.extDeriv I θ₁ = 0 from
      funext fun x => eq_zero_of_finrank_lt (by omega) _, map_zero] at h
    linarith
  | succ r =>
    have hdim' : r + (q + 1) = finrank ℝ E := by omega
    obtain ⟨W, hW, hKW, hWV, -, hS⟩ :=
      h₁₂ r (q + 1) hdim' (V₁ ∩ V₂) (hV₁.inter hV₂) (inter_subset_inter hKV₁ hKV₂)
    obtain ⟨f, hf, hf0, hf1, hfW⟩ := exists_cutoff (I := I) hK₁ hK₂ hW hKW
    set V₁' := V₁ ∩ (interior {x | f x = 0} ∪ W)
    set V₂' := V₂ ∩ (interior {x | f x = 1} ∪ W)
    have hV₁' : IsOpen V₁' := hV₁.inter (isOpen_interior.union hW)
    have hV₂' : IsOpen V₂' := hV₂.inter (isOpen_interior.union hW)
    have hV'V : V₁' ∪ V₂' ⊆ V := union_subset_union inter_subset_left inter_subset_left
    have hW12 : V₁' ∩ V₂' ⊆ W := fun x hx => hfW ⟨hx.1.2, hx.2.2⟩
    refine ⟨V₁' ∪ V₂', hV₁'.union hV₂', union_subset_union (fun x hx => ⟨hKV₁ hx, hf0 hx⟩)
      (fun x hx => ⟨hKV₂ hx, hf1 hx⟩), hV'V.trans hVU, fun lam hlam => ?_⟩
    obtain ⟨η, hη, hv₁, hv₂⟩ := hrep lam hlam
    obtain ⟨ψ, hψ0, hψ⟩ := hμ lam η hη hlam hv₁ hv₂
    obtain ⟨ξ, hξ, hξv⟩ := hS ψ hψ0
    -- the coboundary of the class on the intersection
    set γ₁ : (x : M) → TangentSpace I x [⋀^Fin r]→L[ℝ] ℝ :=
      fun x => if x ∈ W then f x • ξ x else 0 with hγ₁def
    set γ₂ : (x : M) → TangentSpace I x [⋀^Fin r]→L[ℝ] ℝ :=
      fun x => if x ∈ W then (f x - 1) • ξ x else 0 with hγ₂def
    have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => f x - 1 := hf.sub contMDiff_const
    have hγ₁ : γ₁ ∈ smoothFormsOn P₁ V₁' r :=
      indicator_fun_smul_mem hW hf hξ.1 inter_subset_right
    have hγ₂ : γ₂ ∈ smoothFormsOn P₁ V₂' r := indicator_fun_smul_mem hW hg hξ.1 <| by
      simp only [sub_eq_zero]
      exact inter_subset_right
    set e : (x : M) → TangentSpace I x [⋀^Fin (r + 1)]→L[ℝ] ℝ :=
      fun x => if x ∈ V₁' then Manifold.extDeriv I γ₁ x else Manifold.extDeriv I γ₂ x with hedef
    have he₁ : ∀ x ∈ V₁', e x = Manifold.extDeriv I γ₁ x := fun x hx => if_pos hx
    have hγξ : ∀ x ∈ W, γ₁ x - γ₂ x = ξ x := fun x hx => by
      rw [hγ₁def, hγ₂def]
      simp only [if_pos hx]
      rw [← sub_smul, sub_sub_cancel, one_smul]
    have he₂ : ∀ x ∈ V₂', e x = Manifold.extDeriv I γ₂ x := fun x hx => by
      rw [hedef]
      by_cases h : x ∈ V₁'
      · simp only [if_pos h]
        rw [← sub_eq_zero, ← extDeriv_sub_apply (U := V₁' ∩ V₂')
          (smoothFormsOn_anti inter_subset_left r hγ₁)
          (smoothFormsOn_anti inter_subset_right r hγ₂) ⟨h, hx⟩,
          extDeriv_congr_of_eqOn hW (η := γ₁ - γ₂) (η' := ξ) hγξ (hW12 ⟨h, hx⟩),
          hξ.2 x (hW12 ⟨h, hx⟩)]
      · simp only [if_neg h]
    have hde : ∀ (V : Set M), IsOpen V → ∀ γ, γ ∈ smoothFormsOn P₁ V r →
        Manifold.extDeriv I γ ∈ cocyclesOn P₁ V (r + 1) := fun V hV γ hγ =>
      ⟨fun x hx => ⟨contDiffWithinAt_formInChart_extDeriv hV (fun y hy => (hγ y hy).1) hx,
        hd₁ r V hV γ hγ x hx⟩,
        fun x hx => extDeriv_extDeriv_apply hV (fun y hy => (hγ y hy).1) hx⟩
    have hec : e ∈ cocyclesOn P₁ (V₁' ∪ V₂') (r + 1) := by
      refine ⟨mem_smoothFormsOn_of_eventuallyEq fun x hx => ?_, fun x hx => ?_⟩
      · rcases hx with hx | hx
        · exact ⟨_, ((hde _ hV₁' _ hγ₁).1 x hx).1, ((hde _ hV₁' _ hγ₁).1 x hx).2,
            eventually_of_mem (hV₁'.mem_nhds hx) he₁⟩
        · exact ⟨_, ((hde _ hV₂' _ hγ₂).1 x hx).1, ((hde _ hV₂' _ hγ₂).1 x hx).2,
            eventually_of_mem (hV₂'.mem_nhds hx) he₂⟩
      · rcases hx with hx | hx
        · rw [extDeriv_congr_of_eqOn hV₁' he₁ hx, (hde _ hV₁' _ hγ₁).2 x hx]
        · rw [extDeriv_congr_of_eqOn hV₂' he₂ hx, (hde _ hV₂' _ hγ₂).2 x hx]
    set s : ℝ := -((-1 : ℝ) ^ r) with hs_def
    have hss : s * s = 1 := by rw [hs_def, neg_mul_neg, ← mul_pow]; simp
    refine ⟨η - (-s) • e, Submodule.sub_mem _ (cocyclesOn_anti hV'V _ hη)
      (Submodule.smul_mem _ _ hec), fun θ hθ => ?_⟩
    obtain ⟨θ₁, hθ₁, hθ₂⟩ := exists_split hV₁' hV₂' hθ.1
    have hθV := compactCocyclesIn_mono hV'V q hθ
    have hψθ := hψ θ hθV θ₁ (compactFormsIn_mono inter_subset_left q hθ₁)
      (compactFormsIn_mono inter_subset_left q hθ₂)
    have hdθ : Manifold.extDeriv I (θ - θ₁) = -Manifold.extDeriv I θ₁ := funext fun x => by
      rw [extDeriv_sub_apply hθ.1.1 hθ₁.1 (mem_univ x), hθ.2.2 x (mem_univ x)]
      exact zero_sub _
    have hdθ₁ : Manifold.extDeriv I θ₁ ∈ compactCocyclesIn P₂ (V₁' ∩ V₂') (q + 1) := by
      have h := extDeriv_mem_compactCocyclesIn hd₂ hθ₁
      obtain ⟨K₁', hK₁', hK₁V, h01⟩ := h.1.2
      obtain ⟨K₂', hK₂', hK₂V, h02⟩ := (extDeriv_mem_compactCocyclesIn hd₂ hθ₂).1.2
      refine ⟨⟨h.1.1, K₁' ∩ K₂', hK₁'.inter hK₂', inter_subset_inter hK₁V hK₂V, fun x hx => ?_⟩,
        h.2⟩
      by_cases hx1 : x ∈ K₁'
      · have h3 := h02 x fun h2 => hx ⟨hx1, h2⟩
        rw [hdθ] at h3
        exact neg_eq_zero.1 h3
      · exact h01 x hx1
    have hγ12 : pairing o γ₁ (Manifold.extDeriv I θ₁) - pairing o γ₂ (Manifold.extDeriv I θ₁) =
        pairing o ξ (Manifold.extDeriv I θ₁) := by
      rw [← pairing_sub_left o hdim' (hV₁'.inter hV₂')
        (smoothFormsOn_anti inter_subset_left r hγ₁) (smoothFormsOn_anti inter_subset_right r hγ₂)
        hdθ₁.1]
      obtain ⟨K, -, hKV, h0⟩ := hdθ₁.1.2
      refine congrArg (integral I o) (wedgeForms_congr fun x => ?_)
      by_cases hx : x ∈ K
      · exact Or.inl (hγξ x (hW12 (hKV hx)))
      · exact Or.inr (h0 x hx)
    have hpair : ∀ (V : Set M) (γ : (x : M) → TangentSpace I x [⋀^Fin r]→L[ℝ] ℝ) τ,
        IsOpen V → γ ∈ smoothFormsOn P₁ V r → (∀ x ∈ V, e x = Manifold.extDeriv I γ x) →
        τ ∈ compactFormsIn P₂ V q → pairing o e τ = s * pairing o γ (Manifold.extDeriv I τ) := by
      intro V γ τ hVo hγ heq hτ
      rw [hs_def, neg_mul, ← pairing_extDeriv_left hs (by omega) hVo hγ hτ]
      obtain ⟨K, -, hKV, h0⟩ := hτ.2
      refine congrArg (integral I o) (wedgeForms_congr fun x => ?_)
      by_cases hx : x ∈ K
      · exact Or.inl (heq x (hKV hx))
      · exact Or.inr (h0 x hx)
    have he : pairing o e θ = s * pairing o ξ (Manifold.extDeriv I θ₁) := by
      have hneg : pairing o γ₂ (-Manifold.extDeriv I θ₁) =
          -pairing o γ₂ (Manifold.extDeriv I θ₁) := by
        rw [← neg_one_smul ℝ (Manifold.extDeriv I θ₁), pairing_smul_right o hdim']
        simp
      rw [← hγ12, show θ = θ₁ + (θ - θ₁) by abel,
        pairing_add_right o hdim (hV₁'.union hV₂') hec.1
          (compactFormsIn_mono subset_union_left q hθ₁)
          (compactFormsIn_mono subset_union_right q hθ₂),
        hpair _ γ₁ θ₁ hV₁' hγ₁ he₁ hθ₁, hpair _ γ₂ (θ - θ₁) hV₂' hγ₂ he₂ hθ₂, hdθ, hneg]
      ring
    have hlin : pairing o ((-s) • e) θ = (-s) • pairing o e θ :=
      pairing_smul_left o hdim (-s) e θ
    rw [pairing_sub_left o hdim (hV₁'.union hV₂') (cocyclesOn_anti hV'V _ hη).1
        (Submodule.smul_mem _ _ hec.1) hθ.1, hlin, he,
      hξv _ (compactCocyclesIn_mono hW12 _ hdθ₁), hψθ, smul_eq_mul, ← mul_assoc, neg_mul, hss]
    ring

include hs in
/-- **Mayer-Vietoris for duality.**  The union of two compact duality determined sets with duality
determined intersection is duality determined. -/
theorem IsDualityDetermined.union (hd₁ : IsStableUnderExtDeriv P₁)
    (hd₂ : IsStableUnderExtDeriv P₂) {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (h₁ : IsDualityDetermined o P₁ P₂ K₁) (h₂ : IsDualityDetermined o P₁ P₂ K₂)
    (h₁₂ : IsDualityDetermined o P₁ P₂ (K₁ ∩ K₂)) :
    IsDualityDetermined o P₁ P₂ (K₁ ∪ K₂) := by
  intro p q hdim U hU hKU
  obtain ⟨V, hV, hKV, hVU, hI⟩ :=
    exists_injective_union hs hd₁ hK₁ hK₂ h₁ h₂ h₁₂ hdim hU hKU
  obtain ⟨V', hV', hKV', hV'U, hS⟩ :=
    exists_surjective_union hs hd₁ hd₂ hK₁ hK₂ h₁ h₂ h₁₂ hdim hU hKU
  refine ⟨V ∩ V', hV.inter hV', subset_inter hKV hKV', inter_subset_left.trans hVU,
    fun η hη h0 => coboundariesOn_anti inter_subset_left p (hI η hη h0), fun lam hlam => ?_⟩
  obtain ⟨η, hη, hv⟩ := hS lam hlam
  exact ⟨η, cocyclesOn_anti inter_subset_right p hη, fun θ hθ =>
    hv θ (compactCocyclesIn_mono inter_subset_right q hθ)⟩

include hs in
/-- A finite union of members of a class of compact duality determined sets which is closed under
intersections is duality determined. -/
theorem isDualityDetermined_biUnion (hd₁ : IsStableUnderExtDeriv P₁)
    (hd₂ : IsStableUnderExtDeriv P₂) (𝒞 : Set (Set M)) (hc : ∀ C ∈ 𝒞, IsCompact C)
    (hi : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ∩ D ∈ 𝒞) (hdd : ∀ C ∈ 𝒞, IsDualityDetermined o P₁ P₂ C)
    {ι : Type*} (s : Finset ι) (C : ι → Set M) (hC : ∀ i ∈ s, C i ∈ 𝒞) :
    IsDualityDetermined o P₁ P₂ (⋃ i ∈ s, C i) :=
  biUnion_induction isDualityDetermined_empty
    (fun _ _ h₁ h₂ a b c => IsDualityDetermined.union hs hd₁ hd₂ h₁ h₂ a b c) 𝒞 hc hi hdd s C hC

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] in
/-- On a compact manifold every closed form has compact support in the whole manifold. -/
theorem mem_compactCocyclesIn_univ {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : θ ∈ cocyclesOn P₂ univ q) : θ ∈ compactCocyclesIn P₂ univ q :=
  ⟨⟨hθ.1, univ, isCompact_univ, subset_rfl, fun x hx => absurd (mem_univ x) hx⟩, hθ⟩

/-- **Duality, injectivity.**  If the manifold is duality determined, a closed form which pairs
to zero with all closed forms of complementary degree is exact. -/
theorem mem_coboundariesOn_of_pairing_eq_zero (h : IsDualityDetermined o P₁ P₂ univ)
    (hdim : p + q = finrank ℝ E) {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn P₁ univ p) (h0 : ∀ θ ∈ cocyclesOn P₂ univ q, pairing o η θ = 0) :
    η ∈ coboundariesOn P₁ univ p := by
  obtain ⟨V, -, hV, -, hI, -⟩ := h p q hdim univ isOpen_univ subset_rfl
  rw [univ_subset_iff] at hV
  subst hV
  exact hI η hη fun θ hθ => h0 θ hθ.2

/-- **Duality, surjectivity.**  If the manifold is duality determined, every functional on forms
which vanishes on exact ones is on closed forms the pairing with a closed form. -/
theorem exists_pairing_eq (h : IsDualityDetermined o P₁ P₂ univ) (hdim : p + q = finrank ℝ E)
    (lam : ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (hlam : ∀ θ ∈ compactCoboundariesIn P₂ univ q, lam θ = 0) :
    ∃ η ∈ cocyclesOn P₁ univ p, ∀ θ ∈ cocyclesOn P₂ univ q, pairing o η θ = lam θ := by
  obtain ⟨V, -, hV, -, -, hS⟩ := h p q hdim univ isOpen_univ subset_rfl
  rw [univ_subset_iff] at hV
  subst hV
  obtain ⟨η, hη, hv⟩ := hS lam hlam
  exact ⟨η, hη, fun θ hθ => hv θ (mem_compactCocyclesIn_univ hθ)⟩

end Manifold.LocalCohomology
