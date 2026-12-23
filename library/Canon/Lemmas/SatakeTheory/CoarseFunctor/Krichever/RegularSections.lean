import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.BundleSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PureFamilies

/-!
# Taylor coefficients of sections over a chart

On a chart that contains a point the sections of the bundle of a representation are given by their
Taylor coefficients at the point.  This remains true after the tensor product with any module over
the ring of coefficients, because the bundle has finite frames.

## Main definitions

* `SatakeTheory.CoarseFunctor.taylorCoeff`: the coefficients of vectors of series.
* `SatakeTheory.CoarseFunctor.regularSections`: the sections over a chart.

## Main results

* `SatakeTheory.CoarseFunctor.IsTorsorExpansion.exists_frame`: frames over a chart.
* `SatakeTheory.CoarseFunctor.IsTorsorExpansion.injective_tensorFamily`: sections are pure.
-/

noncomputable section

universe u

open HopfAlgebra LaurentSeries Matrix RightComodule TensorProduct

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

/-- The coefficients of vectors of series without pole. -/
def taylorCoeff (R : Type*) [CommRing R] (d : ℕ) : (Fin d → R⸨X⸩) →ₗ[R] Fin d × ℕ → R where
  toFun v q := (v q.1).coeff q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Sections

variable {k H R : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {B : Subalgebra k k⸨X⸩} {d : ℕ}

/-- The sections of the bundle of a representation over a chart that contains the point: the
combinations without pole of sections on the curve without the point; `S` are the functions on the
chart without the point. -/
def regularSections (S : Subalgebra k k⸨X⸩) (c : Fin d → Fin d → H)
    (T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)) : Submodule R (Fin d → R⸨X⸩) where
  carrier := {v | (∀ i, ∀ m < 0, (v i).coeff m = 0) ∧
    v ∈ Submodule.span (functionsOver R S) (latticeOf k c T : Set (Fin d → R⸨X⸩))}
  add_mem' := fun ⟨h, h'⟩ ⟨g, g'⟩ => ⟨fun i m hm => by simp [h i m hm, g i m hm], add_mem h' g'⟩
  zero_mem' := ⟨fun _ _ _ => HahnSeries.coeff_zero, zero_mem _⟩
  smul_mem' := fun r v ⟨h, h'⟩ => ⟨fun i m hm => by simp [h i m hm],
    algebraMap_smul (functionsOver R S) r v ▸ Submodule.smul_mem _ _ h'⟩

theorem injective_taylorCoeff {S : Subalgebra k k⸨X⸩} {c : Fin d → Fin d → H}
    {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)} :
    Function.Injective (taylorCoeff R d ∘ₗ (regularSections S c T).subtype) := fun v w h =>
  Subtype.ext (funext fun i => HahnSeries.ext (funext fun m => by
    rcases lt_or_ge m 0 with hm | hm
    · rw [v.2.1 i m hm, w.2.1 i m hm]
    · lift m to ℕ using hm
      exact congrFun h (i, m)))

end Sections

section Frames

variable {k H R A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] {e : A →ₐ[k] k⸨X⸩} {h : k⸨X⸩} {P : AffineTorsor k H (R ⊗[k] A)}
  {δ : Derivation k P.A P.A} {ε : P.A →ₐ[k] R⸨X⸩ ⊗[k] H}

/-- Functions on a chart are determined by their expansions. -/
theorem IsTorsorExpansion.injective_expandOver (hP : IsTorsorExpansion e h δ ε) :
    Function.Injective (expandOver R e) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  have := P.isTorsor.faithfullyFlat
  refine FaithfulSMul.algebraMap_injective (R ⊗[k] A) P.A (hP.injective ?_)
  rw [hP.map_algebraMap, hs, zero_tmul, map_zero, map_zero]

/-- Functions on the torsor that are constant on the group are functions on the chart. -/
theorem IsTorsorExpansion.mem_range_of_tmul_one (hP : IsTorsorExpansion e h δ ε) {x : R⸨X⸩}
    (hx : x ⊗ₜ (1 : H) ∈ Set.range ε) : x ∈ (expandOver R e).range := by
  obtain ⟨a, ha⟩ := hx
  have hinj : Function.Injective (ε.toLinearMap.rTensor H) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hP.injective
  obtain ⟨s, rfl⟩ := P.isTorsor.mem_range_algebraMap (a := a) (mem_invariants.2 (hinj (by
    rw [hP.isEquivariant.apply]
    change (cofree k H R⸨X⸩).coact (ε a) = ε a ⊗ₜ 1
    rw [ha, cofree_coact_tmul_one])))
  rw [hP.map_algebraMap] at ha
  exact ⟨s, by simpa using congrArg (legContract (Coalgebra.counit (R := k))) ha⟩

/-- Sections of the bundles of a representation and its dual pair to functions on the chart. -/
theorem IsTorsorExpansion.dotProduct_mem_range (hP : IsTorsorExpansion e h δ ε) {d : ℕ}
    {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c) {φ w : Fin d → R⸨X⸩}
    (hφ : ∀ i, rowCoord k c φ i ∈ Set.range ε) (hw : ∀ i, colCoord k c w i ∈ Set.range ε) :
    φ ⬝ᵥ w ∈ (expandOver R e).range := by
  refine hP.mem_range_of_tmul_one (rowCoord_dotProduct_colCoord hc φ w ▸ ?_)
  exact (sum_mem fun i _ => mul_mem (hφ i) (hw i) : _ ∈ ε.range)

/-- **Frames** of the bundle of a representation over a chart. -/
theorem IsTorsorExpansion.exists_frame (hP : IsTorsorExpansion e h δ ε) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {d : ℕ} {c : Fin d → Fin d → H}
    (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (m : ℕ) (v φ : Fin m → Fin d → R⸨X⸩), (∀ a i, colCoord k c (v a) i ∈ Set.range ε) ∧
      (∀ a i, rowCoord k c (φ a) i ∈ Set.range ε) ∧ ∑ a, vecMulVec (v a) (φ a) = 1 := by
  let : Algebra (R ⊗[k] A) R⸨X⸩ := expansionAlgebra R e
  have : IsScalarTower k (R ⊗[k] A) R⸨X⸩ :=
    .of_algebraMap_eq fun c => ((expandOver R e).commutes c).symm
  have : FaithfulSMul (R ⊗[k] A) R⸨X⸩ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hP.injective_expandOver
  let s : P.A →ₐ[k] R⸨X⸩ := (Algebra.TensorProduct.lift (AlgHom.id k R⸨X⸩)
    ((Algebra.ofId k R⸨X⸩).comp (Bialgebra.counitAlgHom k H)) fun _ _ => .all _ _).comp ε
  have hs (a) : s a = legContract (Coalgebra.counit (R := k)) (ε a) := by
    simp only [s, AlgHom.comp_apply]
    generalize ε a = y
    induction y with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x h =>
      rw [Algebra.TensorProduct.lift_tmul, legContract_tmul, Algebra.smul_def, mul_comm]
      rfl
  have hs' (r : R ⊗[k] A) : s (algebraMap (R ⊗[k] A) P.A r) = algebraMap (R ⊗[k] A) R⸨X⸩ r := by
    rw [hs, hP.map_algebraMap, legContract_tmul, Bialgebra.counit_one, one_smul]
    rfl
  have hT := P.isTorsor.isTorsorOrder_pointOrder s hs'
  have hmem (z) : z ∈ P.isAlgebraCoaction.pointOrder s hs' P.isTorsor.isInvariantOver ↔
      z ∈ Set.range ε := by
    refine (P.isAlgebraCoaction.mem_pointOrder s hs' _).trans (exists_congr fun a => ?_)
    rw [P.isAlgebraCoaction.pointEmbedding_apply, ← rTensor_legContract_coact (ε a)]
    refine Eq.congr ?_ rfl
    have h₁ : s.toLinearMap = legContract (Coalgebra.counit (R := k)) ∘ₗ ε.toLinearMap :=
      LinearMap.ext hs
    change s.toLinearMap.rTensor H (P.coaction.coact a) = _
    rw [h₁, LinearMap.rTensor_comp, LinearMap.comp_apply, hP.isEquivariant.apply]
    rfl
  obtain ⟨-, m, v, φ, hv, hφ, h1⟩ := hT.isFrameLattice hμ hc
  exact ⟨m, v, φ, fun a i => (hmem _).1 (hv a i), fun a i => (hmem _).1 (hφ a i), h1⟩

/-- Expansions are linear over the coefficients. -/
theorem expandOver_smul (r : R) (z : R ⊗[k] A) :
    expandOver R e (r • z) = r • expandOver R e z := by
  induction z with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | tmul s a => rw [smul_tmul', expandOver_tmul, expandOver_tmul, smul_eq_mul, mul_smul]

/-- The sections over a chart in terms of the functions on the torsor. -/
theorem mem_regularSections_iff {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {B S : Subalgebra k k⸨X⸩} (hBS : B ≤ S)
    {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)} (hT : IsTorsorOrder T)
    (hε : Set.range ε = chartFunctions S T) {d : ℕ} {c' : Fin d → Fin d → H}
    (hc' : FDComod.IsComatrix (k := k) c') {v : Fin d → R⸨X⸩} :
    v ∈ regularSections S c' T ↔ ∀ i, colCoord k c' v i ∈ Set.range ε := by
  rw [hε, forall_colCoord_mem_chartFunctions hμ hc hgen hBS hT hc']
  rfl

/-- **Sections over a chart are pure**: they are given by their coefficients even after the tensor
product with a module. -/
theorem IsTorsorExpansion.injective_tensorFamily (hP : IsTorsorExpansion e h δ ε) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {d : ℕ} {c : Fin d → Fin d → H}
    (hc : FDComod.IsComatrix (k := k) c) {G : Submodule R (Fin d → R⸨X⸩)}
    (hG : ∀ v, v ∈ G ↔ ∀ i, colCoord k c v i ∈ Set.range ε)
    (hG' : ∀ v ∈ G, ∀ i, ∀ m < 0, (v i).coeff m = 0) (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Injective (tensorFamily M (taylorCoeff R d ∘ₗ G.subtype)) := by
  cases subsingleton_or_nontrivial R with
  | inl _ =>
    have := Module.subsingleton R (G ⊗[R] M)
    exact Function.injective_of_subsingleton _
  | inr _ =>
  obtain ⟨m, v, φ, hv, hφ, h1⟩ := hP.exists_frame hμ hc
  have hinj := hP.injective_expandOver
  have he : Function.Injective e := fun a b hab =>
    Algebra.TensorProduct.includeRight_injective (algebraMap k R).injective (hinj (by simp [hab]))
  let j : R ⊗[k] A →ₗ[R] R⸨X⸩ :=
    { toFun := expandOver R e, map_add' := map_add _, map_smul' := expandOver_smul }
  let E := LinearEquiv.ofInjective j hinj
  let Φ (a : Fin m) : G →ₗ[R] R ⊗[k] A := E.symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (⟨⟨fun w => φ a ⬝ᵥ (w : Fin d → R⸨X⸩), fun _ _ => dotProduct_add _ _ _⟩,
      fun r w => dotProduct_smul r (φ a) w⟩ : G →ₗ[R] R⸨X⸩) fun g =>
      hP.dotProduct_mem_range hc (hφ a) ((hG _).1 g.2)
  have hΦ (a g) : expandOver R e (Φ a g) = φ a ⬝ᵥ g :=
    congrArg Subtype.val (E.apply_symm_apply _)
  have hcol (v : Fin d → R⸨X⸩) (i) : colCoord k c v i = ∑ j, v j ⊗ₜ antipode k (c i j) := by
    simp [colCoord, mulVec, dotProduct, groupMatrixInv]
  let Ψ (a : Fin m) : R ⊗[k] A →ₗ[R] G :=
    ((LinearMap.toSpanSingleton R⸨X⸩ _ (v a)).restrictScalars R ∘ₗ j).codRestrict G fun f =>
      (hG _).2 fun i => by
        obtain ⟨y, hy⟩ := hv a i
        refine ⟨algebraMap (R ⊗[k] A) P.A f * y, ?_⟩
        rw [map_mul, hy, hP.map_algebraMap, hcol, hcol, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by simp [j]
  have hβ : Function.Injective (tensorFamily M (LinearMap.pi fun n : ℤ =>
      (HahnSeries.coeff.linearMap n : R⸨X⸩ →ₗ[R] R) ∘ₗ j)) :=
    injective_tensorFamily_baseChange (e := LinearMap.pi fun n : ℤ =>
      (HahnSeries.coeff.linearMap n : k⸨X⸩ →ₗ[k] k) ∘ₗ e.toLinearMap)
      (fun a b hab => he (HahnSeries.ext hab)) fun r a q => by
        change (expandOver R e (r ⊗ₜ a)).coeff q = (e a).coeff q • r
        rw [expandOver_tmul, HahnSeries.coeff_smul, coeff_mapSeries, smul_eq_mul, mul_comm,
          Algebra.smul_def]
        rfl
  refine injective_tensorFamily_of_sum_eq_id hβ (φ := Φ) (ψ := Ψ) ?_ (r := fun a n =>
    ∑ i, ∑ l ∈ Finset.Icc 0 (n - (φ a i).order),
      Finsupp.single (i, l.toNat) ((φ a i).coeff (n - l))) fun a g => ?_
  · refine LinearMap.ext fun g => Subtype.ext ?_
    have : (g : Fin d → R⸨X⸩) = ∑ a, (φ a ⬝ᵥ (g : Fin d → R⸨X⸩)) • v a := by
      conv_lhs => rw [← Matrix.one_mulVec (g : Fin d → R⸨X⸩), ← h1, Matrix.sum_mulVec]
      exact Finset.sum_congr rfl fun a _ => by rw [vecMulVec_mulVec, op_smul_eq_smul]
    refine Eq.trans ?_ this.symm
    rw [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun a _ => congrArg (· • v a) (hΦ a g)
  · funext n
    change (expandOver R e (Φ a g)).coeff n = Finsupp.linearCombination R _ _
    rw [hΦ, map_sum]
    simp only [map_sum, Finsupp.linearCombination_single, dotProduct, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, coeff_mul_of_bounds (hG' g g.2 i) fun l hl =>
      HahnSeries.coeff_eq_zero_of_lt_order hl]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [mul_comm, smul_eq_mul]
    refine congrArg (_ * ·) ?_
    change _ = ((g : Fin d → R⸨X⸩) i).coeff (l.toNat : ℤ)
    rw [Int.toNat_of_nonneg (Finset.mem_Icc.1 hl).1]

end Frames

end SatakeTheory.CoarseFunctor
