import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartTorsor

/-!
# Torsors on a curve from expansions at a point

Let a torsor on a curve without one point be given by the expansions of its functions at the point,
with a connection.  On two charts that contain the point it extends across the point, and these
extensions are a family of torsors with connections on the curve.  The family is trivial at the
point, and its sections are the combinations without pole of sections on the curve without the
point.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsTorsorExpansion`: the expansion of a torsor with connection.
* `SatakeTheory.CoarseFunctor.valueAtPoint`: values of series without pole.

## Main results

* `SatakeTheory.CoarseFunctor.forall_colCoord_mem_chartFunctions`: the sections on a chart.
* `SatakeTheory.CoarseFunctor.exists_isEquivariant_value`: the torsor is trivial at the point.
* `SatakeTheory.CoarseFunctor.exists_twoChartTorsor`: the torsor on the curve.
-/

noncomputable section

universe u

open HopfAlgebra LaurentSeries Matrix RightComodule TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

section Sections

variable {k H : Type u} {K S S₁ : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K]
  [Algebra k K] [CommRing S] [Algebra k S] [Algebra S K] [IsScalarTower k S K] [CommRing S₁]
  [Algebra k S₁] [Algebra S₁ K] [IsScalarTower k S₁ K] {n : ℕ}
  {c : Fin n → Fin n → H} {μ : H →ₗ[k] k}

/-- **Sections on a smaller chart** are combinations of sections. -/
theorem latticeOf_eq_span (hμ : IsNormalizedIntegral μ) (hc : FDComod.IsComatrix (k := k) c)
    {T : Subalgebra S (K ⊗[k] H)} (hT : IsTorsorOrder T) {T₁ : Subalgebra S₁ (K ⊗[k] H)}
    (hT₁ : IsTorsorOrder T₁) (h : ∀ z ∈ T, z ∈ T₁) :
    latticeOf k c T₁ = Submodule.span S₁ (latticeOf k c T : Set (Fin n → K)) := by
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 fun v hv i => h _ (hv i))
  obtain ⟨-, m, w, φ, hw, hφ, hres⟩ := hT.isFrameLattice hμ hc
  have hs (a) : ∃ s, algebraMap S₁ K s = φ a ⬝ᵥ v := hT₁.mem_range _ <| by
    rw [← rowCoord_dotProduct_colCoord hc]
    exact sum_mem fun j _ => mul_mem (h _ (hφ a j)) (hv j)
  choose s hs using hs
  have hv' : v = ∑ a, s a • w a := by
    conv_lhs => rw [← Matrix.one_mulVec v, ← hres, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun a _ => by
      rw [vecMulVec_mulVec, op_smul_eq_smul, ← hs, algebraMap_smul]
  rw [hv']
  exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (hw a))

end Sections

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {B : Subalgebra k k⸨X⸩} {n : ℕ} {c : Fin n → Fin n → H} {μ : H →ₗ[k] k}

/-- **Sections on a chart that contains the point** are the combinations without pole of sections
on the curve without the point. -/
theorem forall_colCoord_mem_chartFunctions (hμ : IsNormalizedIntegral μ)
    (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {S : Subalgebra k k⸨X⸩} (hBS : B ≤ S)
    {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)} (hT : IsTorsorOrder T) {m : ℕ}
    {c' : Fin m → Fin m → H} (hc' : FDComod.IsComatrix (k := k) c') {v : Fin m → R⸨X⸩} :
    (∀ i, colCoord k c' v i ∈ chartFunctions S (T : Set (R⸨X⸩ ⊗[k] H))) ↔
      (∀ i, v i ∈ regularSeries k R) ∧
        v ∈ Submodule.span (functionsOver R S) (latticeOf k c' T : Set (Fin m → R⸨X⸩)) := by
  let : Algebra (functionsOver R B) (functionsOver R S) :=
    (Subalgebra.inclusion (Algebra.adjoin_mono (Set.image_mono hBS))).toRingHom.toAlgebra
  have : IsScalarTower (functionsOver R B) (functionsOver R S) R⸨X⸩ :=
    .of_algebraMap_eq fun _ => rfl
  rw [← latticeOf_eq_span hμ hc' hT (isTorsorOrder_adjoin (S₁ := functionsOver R S) hμ hc hgen hT)
    fun z hz => Algebra.subset_adjoin hz]
  have hcol (i) : colCoord k c' v i = ∑ j, v j ⊗ₜ antipode k (c' i j) := by
    simp [colCoord, mulVec, dotProduct, groupMatrixInv]
  refine ⟨fun hv => ⟨fun i => ?_, fun i => (hv i).1⟩, fun hv i => ⟨hv.2 i, ?_⟩⟩
  · have hi : v i = legContract (Coalgebra.counit (R := k)) (colCoord k c' v i) := by
      simp [hcol, hc'.2]
    obtain ⟨y, hy⟩ := (hv i).2
    rw [hi, ← hy]
    clear hy
    induction y with
    | zero => simp
    | tmul x h => exact (regularSeries k R).smul_mem x.2 _
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  · rw [hcol]
    exact sum_mem fun j _ => ⟨⟨_, hv.1 j⟩ ⊗ₜ _, rfl⟩

section Value

variable (k R) in
/-- The value at the point of a series without pole. -/
def valueAtPoint : regularSeries k R →ₐ[k] R where
  toFun x := (x : R⸨X⸩).coeff 0
  map_one' := HahnSeries.coeff_single_same ..
  map_mul' x y := (coeff_mul_of_lt x.2 y.2).2
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := HahnSeries.coeff_single_same ..

variable {A : Type*} [CommRing A] [Algebra k A] {P : RightComodule k H A} {ε : A →ₐ[k] R⸨X⸩ ⊗[k] H}

/-- **Values at the point** are equivariant. -/
theorem exists_isEquivariant_value (hε : P.IsEquivariant (cofree k H R⸨X⸩) ε.toLinearMap)
    (hreg : ∀ a, ε a ∈ (Algebra.TensorProduct.map (regularSeries k R).val (AlgHom.id k H)).range) :
    ∃ s : A →ₐ[k] R ⊗[k] H, P.IsEquivariant (cofree k H R) s.toLinearMap ∧
      ∀ a, s a = (HahnSeries.coeff.linearMap 0 : R⸨X⸩ →ₗ[k] R).rTensor H (ε a) := by
  let j := Algebra.TensorProduct.map (regularSeries k R).val (AlgHom.id k H)
  have hj : Function.Injective j.toLinearMap :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := H) (regularSeries k R).val.toLinearMap
      Subtype.val_injective
  obtain ⟨l, hl⟩ : ∃ l : A →ₐ[k] regularSeries k R ⊗[k] H, ∀ a, j (l a) = ε a :=
    ⟨(AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (ε.codRestrict j.range hreg), fun a =>
      congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply ⟨ε a, hreg a⟩)⟩
  have hl' : P.IsEquivariant (cofree k H (regularSeries k R)) l.toLinearMap := by
    refine .of_comp_injective (isEquivariant_map (regularSeries k R).val) ?_ hj
    have : j.toLinearMap ∘ₗ l.toLinearMap = ε.toLinearMap := LinearMap.ext hl
    exact this ▸ hε
  refine ⟨(Algebra.TensorProduct.map (valueAtPoint k R) (AlgHom.id k H)).comp l,
    ((isEquivariant_map (H := H) (valueAtPoint k R)).comp hl').congr fun _ => rfl, fun a => ?_⟩
  rw [← hl, AlgHom.comp_apply]
  have key : ∀ z : regularSeries k R ⊗[k] H,
      Algebra.TensorProduct.map (valueAtPoint k R) (AlgHom.id k H) z =
        (HahnSeries.coeff.linearMap 0 : R⸨X⸩ →ₗ[k] R).rTensor H (j z) := fun z => by
    induction z with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul x h => rfl
  exact key _

end Value

/-- **The expansion of a torsor with connection** on a chart at a point where it is trivial; the
field of the chart is `h` times the derivative of series. -/
structure IsTorsorExpansion {A : Type u} [CommRing A] [Algebra k A] (e : A →ₐ[k] k⸨X⸩) (h : k⸨X⸩)
    {P : AffineTorsor k H (R ⊗[k] A)} (δ : Derivation k P.A P.A) (ε : P.A →ₐ[k] R⸨X⸩ ⊗[k] H) :
    Prop where
  injective : Function.Injective ε
  isEquivariant : P.coaction.IsEquivariant (cofree k H R⸨X⸩) ε.toLinearMap
  map_algebraMap : ∀ s, ε (algebraMap (R ⊗[k] A) P.A s) = expandOver R e s ⊗ₜ 1
  map_derivation : ∀ a, ε (δ a) = ((seriesField (mapSeries (Algebra.ofId k R) h)).restrictScalars
    k : R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H (ε a)

/-- Expansions of restrictions. -/
theorem expandOver_map {A A' : Type*} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    (e : A' →ₐ[k] k⸨X⸩) (i : A →ₐ[k] A') (z : R ⊗[k] A) :
    expandOver R e (Algebra.TensorProduct.map (AlgHom.id R R) i z) = expandOver R (e.comp i) z := by
  induction z with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add]
  | tmul r a =>
    rw [Algebra.TensorProduct.map_tmul, expandOver_tmul, expandOver_tmul]
    rfl

/-- **The torsor on a curve**: `T` is a torsor on the curve without the point, kept by the fields
`θ`; on two charts that contain the point it is the torsor of combinations without pole. -/
theorem exists_twoChartTorsor [CharZero k] {C : TwoChartCurve k} {F : C.CoordinateFields}
    {y₀ : C.A₀} {y₁ : C.A₁} (hy₀ : IsUnit (F.D₀ y₀)) (hy₁ : IsUnit (F.D₁ y₁))
    {e : C.A →ₐ[k] k⸨X⸩} {h₀ h : k⸨X⸩} {S₀ S₁ S : Subalgebra k k⸨X⸩}
    (hC₀ : IsPuncturedChart (B : Set k⸨X⸩) (e.comp C.i₀) F.D₀ h₀ S₀)
    (hC₁ : IsPuncturedChart (B : Set k⸨X⸩) (e.comp C.i₁) F.D₁ h S₁)
    (hC : IsPuncturedChart (B : Set k⸨X⸩) e F.D h S) (hS₀ : S₀ ≤ S) (hS₁ : S₁ ≤ S)
    (hh : h = e F.g * h₀) (hμ : IsNormalizedIntegral μ) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)} (hT : IsTorsorOrder T) {ι : Type*}
    [Fintype ι] {θ f : ι → k⸨X⸩} (hf : ∀ i, f i ∈ B) (hθf : ∑ i, θ i * derivative k (f i) = 1)
    (hθT : ∀ i, ∀ z ∈ T, ((seriesField (mapSeries (Algebra.ofId k R) (θ i))).restrictScalars k :
      R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T) :
    ∃ (P : TwoChartTorsor H C R) (ε : P.P.A →ₐ[k] R⸨X⸩ ⊗[k] H) (ε₀ : P.P₀.A →ₐ[k] R⸨X⸩ ⊗[k] H)
      (ε₁ : P.P₁.A →ₐ[k] R⸨X⸩ ⊗[k] H) (δ₀ : Derivation k P.P₀.A P.P₀.A)
      (δ₁ : Derivation k P.P₁.A P.P₁.A) (δ : Derivation k P.P.A P.P.A),
      (∀ a, ε (P.ι₀.toAlgHom a) = ε₀ a) ∧ (∀ a, ε (P.ι₁.toAlgHom a) = ε₁ a) ∧
      P.P.coaction.IsEquivariant (cofree k H R⸨X⸩) ε.toLinearMap ∧
      (∀ a, ε a ∈ (Algebra.TensorProduct.map (regularSeries k R).val (AlgHom.id k H)).range) ∧
      IsTorsorExpansion (e.comp C.i₀) h₀ δ₀ ε₀ ∧ IsTorsorExpansion (e.comp C.i₁) h δ₁ ε₁ ∧
      Set.range ε₀ = chartFunctions S₀ T ∧ Set.range ε₁ = chartFunctions S₁ T ∧
      P.P₀.IsConnectionOver (baseDerivation R F.D₀) δ₀ ∧
      P.P₁.IsConnectionOver (baseDerivation R F.D₁) δ₁ ∧
      P.ι₀.IsRestriction ((1 : R) ⊗ₜ[k] (F.g : C.A)) δ₀ δ ∧ P.ι₁.IsRestriction 1 δ₁ δ := by
  let : Algebra (R ⊗[k] C.A₀) R⸨X⸩ := expansionAlgebra R (e.comp C.i₀)
  let : Algebra (R ⊗[k] C.A₁) R⸨X⸩ := expansionAlgebra R (e.comp C.i₁)
  let : Algebra (R ⊗[k] C.A) R⸨X⸩ := expansionAlgebra R e
  have : FaithfulSMul (R ⊗[k] C.A₀) R⸨X⸩ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (injective_expandOver _ hC₀.injective)
  have : FaithfulSMul (R ⊗[k] C.A₁) R⸨X⸩ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (injective_expandOver _ hC₁.injective)
  have : FaithfulSMul (R ⊗[k] C.A) R⸨X⸩ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (injective_expandOver _ hC.injective)
  obtain ⟨T₀, hT₀, hT₀', hDT₀⟩ := hC₀.exists_isTorsorOrder hy₀ hμ hc hgen hT hf hθf hθT
  obtain ⟨T₁, hT₁, hT₁', hDT₁⟩ := hC₁.exists_isTorsorOrder hy₁ hμ hc hgen hT hf hθf hθT
  obtain ⟨T₂, hT₂, hT₂', hDT₂⟩ := hC.exists_isTorsorOrder (y := C.i₁ y₁)
    (F.map₁ y₁ ▸ hy₁.map C.i₁) hμ hc hgen hT hf hθf hθT
  have hle₀ (x) (hx : x ∈ T₀) : x ∈ T₂ :=
    hT₂'.ge (chartFunctions_mono hS₀ _ (hT₀'.le hx))
  have hle₁ (x) (hx : x ∈ T₁) : x ∈ T₂ :=
    hT₂'.ge (chartFunctions_mono hS₁ _ (hT₁'.le hx))
  have hD (x : R⸨X⸩) : seriesField (mapSeries (Algebra.ofId k R) h) x =
      algebraMap (R ⊗[k] C.A) R⸨X⸩ (1 ⊗ₜ (F.g : C.A)) *
        seriesField (mapSeries (Algebra.ofId k R) h₀) x := by
    change _ = expandOver R e (1 ⊗ₜ (F.g : C.A)) * _
    rw [expandOver_tmul, one_smul, hh, map_mul]
    exact mul_assoc ..
  obtain ⟨δ₀, δ₁, δ, c₀, c₁, r₀, r₁, e₀, e₁⟩ :=
    exists_connections_twoChartTorsorOfOrders hμ (expandOver_map e C.i₀) (expandOver_map e C.i₁) hT₀
      hT₁ hT₂ hle₀ hle₁ F
      (D₀ := (seriesField (mapSeries (Algebra.ofId k R) h₀)).restrictScalars k)
      (D := (seriesField (mapSeries (Algebra.ofId k R) h)).restrictScalars k)
      hC.seriesField_expandOver hD hDT₀ hDT₁ hDT₂
  refine ⟨_, T₂.val.restrictScalars k, T₀.val.restrictScalars k, T₁.val.restrictScalars k, δ₀, δ₁,
    δ, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, c₀, c₁, r₀, r₁⟩
  · exact LinearMap.ext hT₂.map_action_coact
  · exact fun a => (hT₂'.le a.2).2
  · exact ⟨Subtype.val_injective, LinearMap.ext hT₀.map_action_coact, fun _ => rfl, e₀⟩
  · exact ⟨Subtype.val_injective, LinearMap.ext hT₁.map_action_coact, fun _ => rfl, e₁⟩
  · exact Subtype.range_coe.trans hT₀'
  · exact Subtype.range_coe.trans hT₁'

end SatakeTheory.CoarseFunctor
