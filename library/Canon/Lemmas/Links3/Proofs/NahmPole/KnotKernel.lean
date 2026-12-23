/-
The linearised equations at a model knot solution in a weight basis.
-/
import Canon.Lemmas.Links3.Proofs.NahmPole.KnotPotential
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.ModelKernel
import Canon.Published3.Gauge.HalfSpaceLinearization
import Mathlib.Algebra.Lie.OfAssociative

/-!
# The linearised equations at a model knot solution

The proofs write the model solution of a knot in a basis of joint eigenvectors of the Cartan
subalgebra.  There the potential is diagonal, and the linearised equations for fields that do not
depend on the coordinate along the knot become four complex equations.  Their data are those of the
official potential, and their solutions are those of the official linearised equations.

## Main results

* `Published3.Links.KnotKernel.exists_modelData`
* `Published3.Links.KnotKernel.isLinearizedSolution_iff`
-/

open KapustinWitten KapustinWitten.KnotEstimate KapustinWitten.KnotKernel Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

universe u

namespace Published3.Links.KnotKernel

attribute [local instance 100] LieRing.ofAssociativeRing

section Algebra

variable {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸]

/-- The linearised equations hold if the six components of the two-form and the two scalars
vanish. -/
theorem jetLinearization_eq_zero_iff (A φ : Fin 4 → 𝔸) (j : OneJet 𝔸 × OneJet 𝔸) :
    jetLinearization 1 0 A φ j = 0 ↔
      ((jetLinearization 1 0 A φ j).2.1 = 0 ∧ (jetLinearization 1 0 A φ j).1 0 3 = 0) ∧
      ((jetLinearization 1 0 A φ j).1 0 2 = 0 ∧ (jetLinearization 1 0 A φ j).1 1 0 = 0) ∧
      ((jetLinearization 1 0 A φ j).1 1 3 = 0 ∧ (jetLinearization 1 0 A φ j).1 3 2 = 0) ∧
      (jetLinearization 1 0 A φ j).2.2 = 0 ∧ (jetLinearization 1 0 A φ j).1 1 2 = 0 := by
  have hk : ∀ μ ν, (jetLinearization 1 0 A φ j).1 ν μ = -(jetLinearization 1 0 A φ j).1 μ ν :=
    fun μ ν => by
      simp only [jetLinearization]
      rw [starTwo_one_swap _ μ ν]
      abel
  refine ⟨fun h => by simp [h], fun ⟨⟨h1, h03⟩, ⟨h02, h10⟩, ⟨h13, h32⟩, h2, h12⟩ =>
    Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext h1 h2)⟩
  have h0 : ∀ μ, (jetLinearization 1 0 A φ j).1 μ μ = 0 := fun μ => by
    have h2 : (2 : ℝ) • (jetLinearization 1 0 A φ j).1 μ μ = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hk μ μ)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hn : ∀ {μ ν}, (jetLinearization 1 0 A φ j).1 μ ν = 0 →
      (jetLinearization 1 0 A φ j).1 ν μ = 0 := fun {μ ν} h => by rw [hk μ ν, h, neg_zero]
  fin_cases μ <;> fin_cases ν
  exacts [h0 0, hn h10, h02, h03, h10, h0 1, h12, h13, hn h02, hn h12, h0 2, hn h32, hn h03, hn h13,
    h32, h0 3]

/-- The components of the linearised equations at fields of the ansatz, for fields that do not
change along the knot. -/
theorem jetLinearization_values (A₁ A₂ Φ₀ Φ₁ Φ₂ : 𝔸) (a p : Fin 4 → 𝔸) {da dp : Fin 4 → Fin 4 → 𝔸}
    (ha : ∀ ν, da 0 ν = 0) (hp : ∀ ν, dp 0 ν = 0) :
    let E := jetLinearization 1 0 ![0, A₁, A₂, 0] ![Φ₀, Φ₁, Φ₂, 0] ((a, da), (p, dp))
    (E.2.1 = dp 1 1 + dp 2 2 + dp 3 3 + ⁅A₁, p 1⁆ + ⁅A₂, p 2⁆ - ⁅Φ₀, a 0⁆ - ⁅Φ₁, a 1⁆ - ⁅Φ₂, a 2⁆ ∧
      E.1 0 3 = -da 3 0 - ⁅Φ₀, p 3⁆ + dp 1 2 - dp 2 1 + ⁅A₁, p 2⁆ - ⁅A₂, p 1⁆ + ⁅Φ₁, a 2⁆ -
        ⁅Φ₂, a 1⁆) ∧
    (E.1 0 2 = -da 2 0 - ⁅A₂, a 0⁆ - ⁅Φ₀, p 2⁆ + ⁅Φ₂, p 0⁆ - dp 1 3 + dp 3 1 - ⁅A₁, p 3⁆ -
        ⁅Φ₁, a 3⁆ ∧
      E.1 1 0 = da 1 0 + ⁅A₁, a 0⁆ + ⁅Φ₀, p 1⁆ - ⁅Φ₁, p 0⁆ - dp 2 3 + dp 3 2 - ⁅A₂, p 3⁆ -
        ⁅Φ₂, a 3⁆) ∧
    (E.1 1 3 = da 1 3 - da 3 1 + ⁅A₁, a 3⁆ - ⁅Φ₁, p 3⁆ + dp 2 0 + ⁅A₂, p 0⁆ - ⁅Φ₀, a 2⁆ +
        ⁅Φ₂, a 0⁆ ∧
      E.1 3 2 = -da 2 3 + da 3 2 - ⁅A₂, a 3⁆ + ⁅Φ₂, p 3⁆ + dp 1 0 + ⁅A₁, p 0⁆ + ⁅Φ₁, a 0⁆ -
        ⁅Φ₀, a 1⁆) ∧
    E.2.2 = -(da 1 1 + da 2 2 + da 3 3 + ⁅A₁, a 1⁆ + ⁅A₂, a 2⁆ + ⁅Φ₀, p 0⁆ + ⁅Φ₁, p 1⁆ +
        ⁅Φ₂, p 2⁆) ∧
      E.1 1 2 = da 1 2 - da 2 1 + ⁅A₁, a 2⁆ - ⁅A₂, a 1⁆ - ⁅Φ₁, p 2⁆ + ⁅Φ₂, p 1⁆ - dp 3 0 +
        ⁅Φ₀, a 3⁆ := by
  intro E
  set A : Fin 4 → 𝔸 := ![0, A₁, A₂, 0] with hA
  set Φ : Fin 4 → 𝔸 := ![Φ₀, Φ₁, Φ₂, 0] with hΦ
  set w : Fin 4 → Fin 4 → 𝔸 := fun κ l => dp κ l - dp l κ + (A κ * p l - p l * A κ) -
    (A l * p κ - p κ * A l) + ((a κ * Φ l - Φ l * a κ) - (a l * Φ κ - Φ κ * a l)) with hw
  obtain ⟨s03, s13, s23, s12, s20, s01⟩ :=
    starTwo_one_values fun κ l => show w l κ = -w κ l by simp only [hw]; abel
  have s02 : starTwo 1 w 0 2 = -w 1 3 := by rw [starTwo_one_swap w 2 0, s20]
  have s10 : starTwo 1 w 1 0 = -w 2 3 := by rw [starTwo_one_swap w 0 1, s01]
  have s32 : starTwo 1 w 3 2 = -w 0 1 := by rw [starTwo_one_swap w 2 3, s23]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [E, jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply, hp, Ring.lie_def]
    abel
  · change _ + starTwo 1 w 0 3 = _
    rw [s03]
    simp [hw, hA, hΦ, ha, Ring.lie_def]
    abel
  · change _ + starTwo 1 w 0 2 = _
    rw [s02]
    simp [hw, hA, hΦ, ha, Ring.lie_def]
    abel
  · change _ + starTwo 1 w 1 0 = _
    rw [s10]
    simp [hw, hA, hΦ, ha, Ring.lie_def]
    abel
  · change _ + starTwo 1 w 1 3 = _
    rw [s13]
    simp [hw, hA, hΦ, hp, Ring.lie_def]
    abel
  · change _ + starTwo 1 w 3 2 = _
    rw [s32]
    simp [hw, hA, hΦ, hp, Ring.lie_def]
    abel
  · simp [E, jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply, ha, Ring.lie_def]
    abel
  · change _ + starTwo 1 w 1 2 = _
    rw [s12]
    simp [hw, hA, hΦ, hp, Ring.lie_def]
    abel

/-- The components lie in each real subspace that is closed under commutators and contains the
fields with their derivatives. -/
theorem jetLinearization_mem {S : Submodule ℝ 𝔸} (hS : ∀ X ∈ S, ∀ Y ∈ S, X * Y - Y * X ∈ S)
    {A φ : Fin 4 → 𝔸} {a p : OneJet 𝔸} (hA : ∀ μ, A μ ∈ S) (hφ : ∀ μ, φ μ ∈ S)
    (ha : (∀ μ, a.1 μ ∈ S) ∧ ∀ μ ν, a.2 μ ν ∈ S) (hp : (∀ μ, p.1 μ ∈ S) ∧ ∀ μ ν, p.2 μ ν ∈ S) :
    (∀ μ ν, (jetLinearization 1 0 A φ (a, p)).1 μ ν ∈ S) ∧
      (jetLinearization 1 0 A φ (a, p)).2.1 ∈ S ∧ (jetLinearization 1 0 A φ (a, p)).2.2 ∈ S := by
  have hd : ∀ {j : OneJet 𝔸}, (∀ μ, j.1 μ ∈ S) ∧ (∀ μ ν, j.2 μ ν ∈ S) →
      divergence 1⁻¹ 0 A j ∈ S := fun hj =>
    add_mem (sum_mem fun ν _ => S.smul_mem _ (hj.1 ν)) (sum_mem fun μ _ => sum_mem fun ν _ =>
      S.smul_mem _ (add_mem (hj.2 μ ν) (hS _ (hA μ) _ (hj.1 ν))))
  refine ⟨fun μ ν => add_mem (sub_mem (sub_mem (add_mem (sub_mem (ha.2 μ ν) (ha.2 ν μ))
    (hS _ (hA μ) _ (ha.1 ν))) (hS _ (hA ν) _ (ha.1 μ))) (sub_mem (hS _ (hφ μ) _ (hp.1 ν))
      (hS _ (hφ ν) _ (hp.1 μ)))) (S.smul_mem _ (sum_mem fun γ _ => sum_mem fun δ _ =>
        sum_mem fun κ _ => sum_mem fun l _ => S.smul_mem _ (add_mem (sub_mem (add_mem
          (sub_mem (hp.2 κ l) (hp.2 l κ)) (hS _ (hA κ) _ (hp.1 l))) (hS _ (hA l) _ (hp.1 κ)))
            (sub_mem (hS _ (ha.1 κ) _ (hφ l)) (hS _ (ha.1 l) _ (hφ κ)))))),
    add_mem (hd hp) (sum_mem fun μ _ => sum_mem fun ν _ => S.smul_mem _ (hS _ (ha.1 μ) _ (hφ ν))),
    neg_mem (add_mem (hd ha) (sum_mem fun μ _ => sum_mem fun ν _ =>
      S.smul_mem _ (hS _ (hφ μ) _ (hp.1 ν))))⟩

end Algebra

variable {n ι : Type u} [Fintype n] [DecidableEq n] [Fintype ι] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {e : ι → Matrix n n ℂ}
  {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {h : ι → Matrix n n ℂ} {Q : Coord → Matrix n n ℂ}

/-- **The data of a model** are those of the official potential in a weight basis: the logarithms
are the eigenvalues of `-Q`, and the raising matrix is that of `t₁ - i t₂`. -/
theorem exists_modelData (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) (D : RootData G t H e Λ m h)
    (P : IsKnotPotential G t H Λ e m Q) (W : WeightBasis G t H) :
    ∃ Mo : ModelData (Fin W.card), Mo.k = W.deg ∧ Mo.m = W.charge ∧
      (∀ i z, Mo.p i z = -W.eval i (Q z)) ∧ Mo.E = W.adMatrix (t 1 - Complex.I • t 2) := by
  obtain ⟨q, P'⟩ := KnotPotential.exists_isModelPotential hG ht hH D P
  exact ⟨P'.modelData hG ht hH W, rfl, rfl, fun _ _ => rfl, rfl⟩

/-- Two elements `X` and `Y` of the Lie algebra vanish if the coordinates of `X - i Y` do. -/
theorem coord_eq_zero_iff (hG : Gauge.IsCompactSimpleUnitaryGroup G) (W : WeightBasis G t H)
    {X Y : Matrix n n ℂ} (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hY : Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    X = 0 ∧ Y = 0 ↔ ∀ i, W.coord X i - Complex.I * W.coord Y i = 0 := by
  refine ⟨fun ⟨h1, h2⟩ i => by simp [h1, h2], fun h0 => ?_⟩
  have hs := fun Z (hZ : Z ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) =>
    Submodule.span_le_restrictScalars ℝ ℂ _ hZ
  have hXY : X - Complex.I • Y = 0 := by
    rw [← W.complete _ (sub_mem (hs X hX) (Submodule.smul_mem _ _ (hs Y hY)))]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← WeightBasis.coord_apply, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0,
      zero_smul]
  obtain ⟨e1, e2⟩ := parts_sub (conjTranspose_eq_neg_of_mem_span hG hX)
    (conjTranspose_eq_neg_of_mem_span hG hY)
  rw [hXY, map_zero] at e1 e2
  exact ⟨e1.symm, e2.symm⟩

/-- The partial derivatives of the coordinates of a complex combination. -/
theorem pd_coord (W : WeightBasis G t H) {f g : Coord → Matrix n n ℂ} {z : Coord}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (c : ℂ) (i : Fin W.card)
    (μ : Fin 4) :
    pd (fun u => W.coord (f u + c • g u) i) μ z =
      W.coord (fderiv ℝ f z (Pi.single μ 1)) i + c * W.coord (fderiv ℝ g z (Pi.single μ 1)) i := by
  let L : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.proj i ∘ₗ W.coord).restrictScalars ℝ)
  have h1 : HasFDerivAt (fun u => W.coord (f u + c • g u) i)
      (L.comp (fderiv ℝ f z + c • fderiv ℝ g z)) z :=
    L.hasFDerivAt.comp z (hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul c))
  rw [pd, h1.fderiv]
  show W.coord (fderiv ℝ f z _ + c • fderiv ℝ g z _) i = _
  rw [map_add, map_smul]
  rfl

/-- **The linearised equations at a model** in a weight basis: with `α₀ = a₁ + i a₂`,
`α₁ = ϕ₁ - i ϕ₂`, `α₂ = a₃ - i ϕ₀` and `γ = ϕ₃ + i a₀` the four complex equations are the official
equations at the fields of the potential, for fields with values in the Lie algebra that do not
change along the knot. -/
theorem isLinearizedSolution_iff (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) (D : RootData G t H e Λ m h)
    (P : IsKnotPotential G t H Λ e m Q) (W : WeightBasis G t H) {Mo : ModelData (Fin W.card)}
    (hm : Mo.m = W.charge) (hp : ∀ i z, Mo.p i z = -W.eval i (Q z))
    (hE : Mo.E = W.adMatrix (t 1 - Complex.I • t 2)) {a ϕ : Coord → Fin 4 → Matrix n n ℂ}
    (ha : ContDiffOn ℝ 1 a {z | 0 < z 3}) (hϕ : ContDiffOn ℝ 1 ϕ {z | 0 < z 3})
    (hmem : ∀ z : Coord, 0 < z 3 → ∀ μ, a z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      ϕ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hinv : ∀ z : Coord, 0 < z 3 → ∀ r, a (Function.update z 0 r) = a z ∧
      ϕ (Function.update z 0 r) = ϕ z) :
    KapustinWitten.IsLinearizedSolution (knotConnection Q) (knotHiggs (knotRootField Λ e m Q) Q)
        a ϕ ↔
      Mo.IsKernel ![fun z => W.coord (a z 1 + Complex.I • a z 2),
          fun z => W.coord (ϕ z 1 - Complex.I • ϕ z 2),
          fun z => W.coord (a z 3 - Complex.I • ϕ z 0)]
        fun z => W.coord (ϕ z 3 + Complex.I • a z 0) := by
  obtain ⟨q, P'⟩ := KnotPotential.exists_isModelPotential hG ht hH D P
  simp only [sub_eq_add_neg, ← neg_smul]
  rw [KapustinWitten.IsLinearizedSolution, and_iff_right ha, and_iff_right hϕ,
    ← KnotHiggs.knotHiggs_eq]
  refine forall₂_congr fun z hz => ?_
  have hpw : Mo.p = IsModelPotential.weightLog W Q := funext₂ hp
  have hR : Mo.raise z = W.adMatrix (rootField e Λ m Q z) := by
    rw [ModelData.raise, hm, hE, hpw, P'.raiseMatrix_eq hG hH W hz]
  have hz' : {z : Coord | 0 < z 3} ∈ 𝓝 z := KapustinWitten.isOpen_upper.mem_nhds hz
  have hda := differentiableAt_pi.1 ((ha.contDiffAt hz').differentiableAt one_ne_zero)
  have hdϕ := differentiableAt_pi.1 ((hϕ.contDiffAt hz').differentiableAt one_ne_zero)
  have hl : ∀ s : ℝ, z + s • (Pi.single 0 1 : Coord) = Function.update z 0 (z 0 + s) := fun s => by
    funext μ; by_cases hμ : μ = 0 <;> simp [hμ]
  have h0a : ∀ ν, fderiv ℝ (fun w => a w ν) z (Pi.single 0 1) = 0 := fun ν =>
    fderiv_eq_of_hasDerivAt_coordLine (hda ν) ((hasDerivAt_const (0 : ℝ) (a z ν)
      ).congr_of_eventuallyEq (Eventually.of_forall fun s =>
        congrFun ((congrArg a (hl s)).trans (hinv z hz _).1) ν))
  have h0ϕ : ∀ ν, fderiv ℝ (fun w => ϕ w ν) z (Pi.single 0 1) = 0 := fun ν =>
    fderiv_eq_of_hasDerivAt_coordLine (hdϕ ν) ((hasDerivAt_const (0 : ℝ) (ϕ z ν)
      ).congr_of_eventuallyEq (Eventually.of_forall fun s =>
        congrFun ((congrArg ϕ (hl s)).trans (hinv z hz _).2) ν))
  -- everything lies in the Lie algebra
  set S := Submodule.span ℝ (Gauge.lieAlgebra G)
  have hbr : ∀ X ∈ S, ∀ Y ∈ S, X * Y - Y * X ∈ S := fun X hX Y hY => Submodule.subset_span
    (Gauge.commutator_mem_lieAlgebra hG.isClosed ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX)
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hY))
  have hq : ∀ μ, fderiv ℝ Q z (Pi.single μ 1) ∈ knotTorus G t := fun μ => P'.fderiv_mem hz _
  have hqS := fun μ => (mem_knotTorus.1 (hq μ)).1
  obtain ⟨hs, hc⟩ := P'.parts_mem_span hG z
  have hv := jetLinearization_values (fderiv ℝ Q z (Pi.single 2 1)) (-fderiv ℝ Q z (Pi.single 1 1))
    (fderiv ℝ Q z (Pi.single 3 1)) (skewPart n (rootField e Λ m Q z))
    (crossPart n (rootField e Λ m Q z)) (a z) (ϕ z)
    (da := fun μ ν => fderiv ℝ (fun w => a w ν) z (Pi.single μ 1))
    (dp := fun μ ν => fderiv ℝ (fun w => ϕ w ν) z (Pi.single μ 1)) h0a h0ϕ
  have hdaS : ∀ μ ν, fderiv ℝ (fun w => a w ν) z (Pi.single μ 1) ∈ S := fun μ ν =>
    KnotPotential.fderiv_mem_of_mem (fun w hw => (hmem w hw ν).1) hz (hda ν) _
  have hdϕS : ∀ μ ν, fderiv ℝ (fun w => ϕ w ν) z (Pi.single μ 1) ∈ S := fun μ ν =>
    KnotPotential.fderiv_mem_of_mem (fun w hw => (hmem w hw ν).2) hz (hdϕ ν) _
  -- the operators in the basis
  set s := skewPart n (rootField e Λ m Q z)
  set c := crossPart n (rootField e Λ m Q z)
  have hadd : ∀ X Y (k : ℂ) i, W.coord (X + k • Y) i = W.coord X i + k * W.coord Y i :=
    fun X Y k i => by rw [map_add, map_smul]; rfl
  have hraise : ∀ Y ∈ S, ∀ Y' ∈ S, ∀ (k : ℂ) i, (Mo.raise z *ᵥ W.coord (Y + k • Y')) i =
      W.coord ⁅s, Y⁆ i + k * W.coord ⁅s, Y'⁆ i -
        Complex.I * (W.coord ⁅c, Y⁆ i + k * W.coord ⁅c, Y'⁆ i) := fun Y hY Y' hY' k i => by
    rw [hR, W.adMatrix_mulVec _ (add_mem (Submodule.span_le_restrictScalars ℝ ℂ _ hY)
      (Submodule.smul_mem _ _ (Submodule.span_le_restrictScalars ℝ ℂ _ hY'))), ← Ring.lie_def,
      ← skewPart_sub_crossPart (rootField e Λ m Q z), sub_lie, smul_lie, lie_add, lie_add, lie_smul,
      lie_smul, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hadd, hadd, smul_eq_mul]
  have hlower : ∀ Y ∈ S, ∀ Y' ∈ S, ∀ (k : ℂ) i, (Mo.lower z *ᵥ W.coord (Y + k • Y')) i =
      -(W.coord ⁅s, Y⁆ i + k * W.coord ⁅s, Y'⁆ i) -
        Complex.I * (W.coord ⁅c, Y⁆ i + k * W.coord ⁅c, Y'⁆ i) := fun Y hY Y' hY' k i => by
    rw [ModelData.lower, hR, W.adMatrix_conjTranspose, W.adMatrix_mulVec _ (add_mem
      (Submodule.span_le_restrictScalars ℝ ℂ _ hY) (Submodule.smul_mem _ _
        (Submodule.span_le_restrictScalars ℝ ℂ _ hY'))), ← Ring.lie_def,
      ← skewPart_sub_crossPart (rootField e Λ m Q z), conjTranspose_sub, conjTranspose_smul,
      conjTranspose_eq_neg_of_mem_span hG hs, conjTranspose_eq_neg_of_mem_span hG hc,
      Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg, sub_lie, neg_lie, smul_lie,
      lie_add, lie_add, lie_smul, lie_smul, map_sub, map_neg, map_smul, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, hadd, hadd, smul_eq_mul]
  have htor : ∀ μ i Y, W.coord ⁅fderiv ℝ Q z (Pi.single μ 1), Y⁆ i =
      -((pd (Mo.p i) μ z : ℝ) : ℂ) * Complex.I * W.coord Y i := fun μ i Y => by
    rw [Ring.lie_def, W.coord_commutator hG (hq μ), hpw, P'.pd_weightLog W hz]
    push_cast
    ring
  have p0 : ∀ μ i, pd (fun u => W.coord (a u 1 + Complex.I • a u 2) i) μ z = _ :=
    fun μ i => pd_coord W (hda 1) (hda 2) _ i μ
  have p1 : ∀ μ i, pd (fun u => W.coord (ϕ u 1 + -Complex.I • ϕ u 2) i) μ z = _ :=
    fun μ i => pd_coord W (hdϕ 1) (hdϕ 2) _ i μ
  have p2 : ∀ μ i, pd (fun u => W.coord (a u 3 + -Complex.I • ϕ u 0) i) μ z = _ :=
    fun μ i => pd_coord W (hda 3) (hdϕ 0) _ i μ
  have pg : ∀ μ i, pd (fun u => W.coord (ϕ u 3 + Complex.I • a u 0) i) μ z = _ :=
    fun μ i => pd_coord W (hdϕ 3) (hda 0) _ i μ
  have hES := jetLinearization_mem (S := S) (A := knotConnection Q z)
    (φ := KapustinWitten.knotHiggs e Λ m Q z) (a := jet a z) (p := jet ϕ z) hbr
    (fun μ => by
      fin_cases μ
      exacts [zero_mem _, hqS 2, neg_mem (hqS 1), zero_mem _])
    (fun μ => by
      fin_cases μ
      exacts [hqS 3, hs, hc, zero_mem _])
    ⟨fun μ => (hmem z hz μ).1, hdaS⟩ ⟨fun μ => (hmem z hz μ).2, hdϕS⟩
  refine (jetLinearization_eq_zero_iff _ _ _).trans ?_
  rw [coord_eq_zero_iff hG W hES.2.1 (hES.1 _ _), coord_eq_zero_iff hG W (hES.1 _ _) (hES.1 _ _),
    coord_eq_zero_iff hG W (hES.1 _ _) (hES.1 _ _), coord_eq_zero_iff hG W hES.2.2 (hES.1 _ _)]
  simp only [← forall_and]
  refine forall_congr' fun i => ?_
  obtain ⟨⟨v1, v03⟩, ⟨v02, v10⟩, ⟨v13, v32⟩, v2, v12⟩ := hv
  have hev : ∀ {X X' Y Y'}, X = X' → Y = Y' → (W.coord X i - Complex.I * W.coord Y i = 0 ↔
      W.coord X' i - Complex.I * W.coord Y' i = 0) := fun h h' => by rw [h, h']
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine (hev v1 v03).trans ?_
    simp only [ModelData.op₁, ModelData.op₃', ModelData.dbar, Matrix.cons_val_zero,
      Matrix.cons_val_one, p1, pg, hraise _ (hmem z hz 1).1 _ (hmem z hz 2).1]
    simp only [hadd, map_add, map_sub, map_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_lie,
      htor]
    constructor <;> intro h0 <;>
      linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring_nf)) h0
  · refine (hev v02 v10).trans ?_
    simp only [ModelData.op₁', ModelData.op₃, ModelData.del, Matrix.cons_val, Matrix.cons_val_one,
      p1, pg, hraise _ (hmem z hz 3).1 _ (hmem z hz 0).2]
    simp only [hadd, map_add, map_sub, map_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_lie,
      htor]
    constructor <;> intro h0 <;>
      linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring_nf)) -h0
  · refine (hev v13 v32).trans ?_
    simp only [ModelData.op₁, ModelData.op₃, ModelData.dbar, Matrix.cons_val, Matrix.cons_val_zero,
      p0, p2, hlower _ (hmem z hz 3).2 _ (hmem z hz 0).1]
    simp only [hadd, map_add, map_sub, map_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_lie,
      htor]
    constructor <;> intro h0 <;>
      linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring_nf)) -h0
  · refine (hev v2 v12).trans ?_
    simp only [ModelData.op₁', ModelData.op₃', ModelData.del, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, p0, p2, hlower _ (hmem z hz 1).2 _ (hmem z hz 2).2]
    simp only [hadd, map_add, map_sub, map_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_lie,
      htor]
    constructor <;> intro h0 <;>
      linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring_nf)) h0

end Published3.Links.KnotKernel
