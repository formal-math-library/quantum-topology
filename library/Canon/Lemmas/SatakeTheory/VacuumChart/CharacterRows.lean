import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Rescale
import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterBundle
import Canon.Lemmas.SatakeTheory.VacuumChart.IsolatedWeight
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusAction
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightComponents

/-!
# Rows of a weight and the line bundle of the character

Let a family of torsors on a curve be induced from a family of torsors of a split torus. The rows of
a weight of a representation are sections of sums of the line bundle of the weight. So they are Čech
differences if the line bundle has no first cohomology. Conversely, if the weight is isolated for a
cocharacter, then the bundle of the representation projects to the line bundle. This is still true
after a twist by exponentials of derivations of weights that vanish at the cocharacter.

## Main results

* `SatakeTheory.CoarseFunctor.apply_expWord_rows`: maps that kill derivatives are invariant.
* `SatakeTheory.CoarseFunctor.mem_range_cech_of_surjective`: **rows of a weight**.
* `SatakeTheory.CoarseFunctor.surjective_cech_characterBundle`: **the line bundle of an isolated
  weight**.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve (Bundle)
open LanglandsSpectral (FamilyAlong HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

section Word

variable {k H B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] {P : AffineTorsor k H B} {n : ℕ} {c : Fin n → Fin n → H} {M : Type*}
  [AddCommGroup M] [Module k M] {f : (Fin n → P) →ₗ[k] M} {w : Fin n → P}

/-- A linear map that kills the derivatives of rows is invariant under the exponential. -/
theorem apply_expHom_rows {η : nilpotentDerivations P}
    (hf : ∀ w ∈ P.rows c, f (fun i ↦ η.1 (w i)) = 0) (hw : w ∈ P.rows c) :
    f (fun i ↦ (expHom η).toAlgHom (w i)) = f w := by
  choose m hm using fun i ↦ η.2.2 (w i)
  have hrows (l : ℕ) : (fun i ↦ (η.1 ^ l) (w i)) ∈ P.rows c := by
    induction l with
    | zero => exact hw
    | succ l ih =>
      simp only [pow_succ']
      exact η.2.1.comp_mem_rows ih
  have h : (fun i ↦ (expHom η).toAlgHom (w i)) = ∑ l ∈ Finset.range (Finset.univ.sup m + 1),
      (l.factorial : k)⁻¹ • fun i ↦ (η.1 ^ l) (w i) := by
    funext i
    rw [Finset.sum_apply]
    refine (Module.End.locExp_apply_eq_truncExp η.2.2 (hm i)
      ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _))).trans ?_
    rw [Module.End.truncExp_apply]
    rfl
  rw [h, map_sum, Finset.sum_range_succ', Finset.sum_eq_zero fun l _ ↦ ?_, zero_add]
  · simp
  · simp only [map_smul, pow_succ']
    exact (congrArg _ (hf _ (hrows l))).trans (smul_zero _)

/-- A linear map that kills the derivatives of rows is invariant under words of exponentials. -/
theorem apply_expWord_rows {L : List (B × nilpotentDerivations P)}
    (hf : ∀ p ∈ L, ∀ w ∈ P.rows c, f (fun i ↦ algebraMap B P p.1 * p.2.1 (w i)) = 0)
    (hw : w ∈ P.rows c) : f (fun i ↦ (expWord L).toAlgHom (w i)) = f w := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    exact (apply_expHom_rows (η := scale p.1 p.2) (hf p List.mem_cons_self)
      ((expWord L).comp_mem_rows hw)).trans (ih fun q hq ↦ hf q (List.mem_cons_of_mem _ hq))

end Word

section Isolated

variable {k H Λ B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [AddCommGroup Λ] [CommRing B] [Algebra k B] {π : H →ₐc[k] AddMonoidAlgebra k Λ}
  {T : AffineTorsor k H B} {U : AffineTorsor k (AddMonoidAlgebra k Λ) B}
  (r : HomAlong π (AlgHom.id k B) T U) {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The projection to an isolated weight kills the derivatives of rows along weights that vanish at
the cocharacter. -/
theorem IsIsolatedWeight.sum_apply_eq_zero {l : Λ →+ ℤ} {N : ℕ} {c : Fin N → Fin N → H} {ψ : Λ}
    {ε f : Fin N → k} (h : IsIsolatedWeight π l c ψ ε f) {χ : Λ} (hχ : χ ≠ 0) (hl : l χ = 0)
    {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r _ χ)
    (w : T.rows fun i j ↦ antipode k (c j i)) :
    ∑ i, f i • r.toAlgHom ((adjointDerivation T hd v).1 ((w : Fin N → T) i)) = 0 := by
  have hw : w ∈ ⨆ ω, weightRows r (fun i j ↦ antipode k (c j i)) ω := by
    rw [iSup_weightRows r h.isComatrix.transpose_antipode]; trivial
  induction hw using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Submodule.coe_add, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib, hx, hy,
      add_zero]
  | mem ω w hw =>
    by_cases hω : ω + χ = -ψ
    · have h₀ : w = 0 := by
        refine (r.bijective_mapRows h.isComatrix.transpose_antipode).1 ?_
        refine Subtype.ext (funext fun j ↦ ?_)
        rw [map_zero]
        refine (weightPart_eq_self (hw j)).symm.trans ((reynolds_apply _ _ _).trans ?_)
        rw [IsWeightLine.coact_toAlgHom r w j, map_sum, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h₁ := h.coefficient_eq_zero (-ω) (fun hs ↦ hχ (by
          rw [← hs] at hω; simpa using hω)) (by
          have := congrArg l hω
          simp only [map_add, map_neg, hl, add_zero] at this ⊢
          omega) j i
        rw [← characterCoefficient_antipode, neg_neg] at h₁
        rw [LinearMap.lTensor_tmul, h₁, tmul_zero, map_zero]
      simp [h₀]
    · have h₁ := mapRows_mem_weightRows r hd hv hw
      refine (weightPart_eq_self (h.sum_mem_torusWeight r
        ((adjointDerivation T hd v).2.mapRows w))).symm.trans (weightPart_eq_zero hω ?_)
      exact Submodule.sum_mem _ fun i _ ↦ by
        rw [← algebraMap_smul B]
        exact Submodule.smul_mem _ _ (h₁ i)

end Isolated

section Rows

variable {k H Λ R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [CommRing R]
  [Algebra k R] {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ}
  {T : TwoChartTorsor H C R} {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C R} (r : FamilyAlong π T U)

/-- **Rows of a weight** are Čech differences if the line bundle of the weight has no first
cohomology. -/
theorem mem_range_cech_of_surjective {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {χ : Λ}
    (h : Function.Surjective (characterBundle U χ).cech) {v : T.P.rows c}
    (hv : v ∈ weightRows r.hom c χ) : v ∈ LinearMap.range (T.cech c 0) := by
  rw [eq_sum_inducedRow r.hom hc hv]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨⟨a, b⟩, hab⟩ := h ⟨r.hom.toAlgHom ((v : Fin n → T.P) i), hv i⟩
  refine ⟨(inducedRow r.hom₀ hc χ i a, -inducedRow r.hom₁ hc χ i b), ?_⟩
  have h₀ := inducedRow_apply hc r.comm₀ χ i a
  have h₁ := inducedRow_apply hc r.comm₁ χ i b
  rw [← hab]
  show T.ι₀.mapRows _ - (↑(C.coord R ^ (0 : ℤ)) : R ⊗[k] C.A) • T.ι₁.mapRows (-_) =
    inducedRow r.hom hc χ i (mapWeight U.ι₀ χ a + mapWeight U.ι₁ χ b)
  rw [zpow_zero, Units.val_one, one_smul, map_neg, sub_neg_eq_add, ← h₀, ← h₁, map_add]
  rfl

/-- **The line bundle of an isolated weight** has no first cohomology, after a twist, if this holds
for the bundle of the representation of a family twisted by exponentials along weights that vanish
at the cocharacter. -/
theorem surjective_cech_characterBundle {K : Type u} [Field K] [Algebra k K] [CharZero k]
    [Algebra.FiniteType k H] [IsAddTorsionFree Λ] {T : TwoChartTorsor H C K}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C K} (r : FamilyAlong π T U)
    {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
    (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {s : ℕ} {χ : Fin s → Λ}
    (hχ : ∀ i, χ i ≠ 0) {v : Fin s → T.P.rows fun i j ↦ antipode k (d j i)}
    (hv : ∀ i, v i ∈ weightRows r.hom _ (χ i)) {l : Λ →+ ℤ} {x : Fin s → K}
    (hx : ∀ i, l (χ i) ≠ 0 → x i = 0) {N : ℕ} {c : Fin N → Fin N → H} {ψ : Λ} {ε f : Fin N → k}
    (hψ : IsIsolatedWeight π l c ψ ε f) {m : ℤ}
    (hT : Function.Surjective ((T.twist (paramWord (List.ofFn fun i ↦
      (x i, weightDerivation r hd (hχ i) (hv i))))).cech (fun i j ↦ antipode k (c j i)) m)) :
    Function.Surjective ((characterBundle U (-ψ)).rescale 1 (C.coord K ^ m)).cech := by
  set θ := paramWord (List.ofFn fun i ↦ (x i, weightDerivation r hd (hχ i) (hv i)))
  let F : (Fin N → T.P) →ₗ[k] U.P :=
    ∑ i, f i • r.hom.toAlgHom.toLinearMap ∘ₗ LinearMap.proj i
  have hF (w : Fin N → T.P) : F w = ∑ i, f i • r.hom.toAlgHom (w i) := by
    simp [F]
  have hmul (a : K ⊗[k] C.A) (w : Fin N → T.P) : F (a • w) = a • F w := by
    rw [hF, hF, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, Algebra.smul_def a, map_mul, r.hom.map_algebraMap, AlgHom.id_apply,
      ← Algebra.smul_def, smul_comm]
  have key (w : Fin N → T.P) (hw : w ∈ T.P.rows fun i j ↦ antipode k (c j i)) :
      F (fun i ↦ θ.toAlgHom (w i)) = F w := by
    refine apply_expWord_rows (fun p hp w hw ↦ ?_) hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    simp only [← Algebra.smul_def]
    refine (hmul _ _).trans ?_
    by_cases hl : l (χ i) = 0
    · have h₀ := hψ.sum_apply_eq_zero r.hom hd (hχ i) hl (hv i) ⟨w, hw⟩
      exact (congrArg _ ((hF _).trans h₀)).trans (smul_zero _)
    · rw [hx i hl, zero_tmul, zero_smul]
  intro (u : torusWeight U.P (-ψ))
  obtain ⟨w, -, hw⟩ := hψ.exists_weightRows r.hom hψ.isComatrix u.2
  obtain ⟨⟨p, q⟩, h⟩ := hT w
  refine ⟨(⟨_, hψ.sum_mem_torusWeight r.hom₀ p⟩, -⟨_, hψ.sum_mem_torusWeight r.hom₁ q⟩), ?_⟩
  have h₀ : F (fun i ↦ T.ι₀.toAlgHom (p.1 i)) =
      U.ι₀.toAlgHom (∑ i, f i • r.hom₀.toAlgHom (p.1 i)) := by
    rw [hF, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (congrArg _ (DFunLike.congr_fun r.comm₀ _)).trans
      (map_smul U.ι₀.toAlgHom _ _).symm
  have h₁ : F (fun i ↦ T.ι₁.toAlgHom (q.1 i)) =
      U.ι₁.toAlgHom (∑ i, f i • r.hom₁.toAlgHom (q.1 i)) := by
    rw [hF, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (congrArg _ (DFunLike.congr_fun r.comm₁ _)).trans
      (map_smul U.ι₁.toAlgHom _ _).symm
  have hu : F w = u := by
    rw [hF]
    simp only [hw, smul_smul]
    rw [← Finset.sum_smul, hψ.sum_mul, one_smul]
  have h₂ := congrArg₂ (· - (↑(C.coord K ^ m) : K ⊗[k] C.A) • ·) h₀
    ((key _ (T.ι₁.comp_mem_rows q.2)).trans h₁)
  refine Subtype.ext (Eq.trans ?_ (((map_sub F _ _).trans ((congrArg _ (hmul _ _)).trans
    h₂)).symm.trans ((congrArg (F ·.1) h).trans hu)))
  exact (congrArg₂ (· + ·) (one_smul _ _) ((congrArg _ (map_neg U.ι₁.toAlgHom _)).trans
    (smul_neg _ _))).trans (sub_eq_add_neg _ _).symm

end Rows

end SatakeTheory.CoarseFunctor
