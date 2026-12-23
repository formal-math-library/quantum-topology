import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.MainEquivalence.PrincipalSteps.JetFrames
import Canon.Lemmas.MainEquivalence.Reduced.Evaluation

/-!
# Sections of an induced bundle near a point

Over an algebraically closed field every torsor under a smooth group on a curve has a section near a
point. If a torsor has a reduction, then in sections near the point the matrix of a point of the
group carries the sections of the bundles of the reduction to those of the bundles of the torsor.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.nonempty_jetFrame_of_isAlgClosed`
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_range_values_eq`
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra PositiveGradedBialgebra LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCurve)

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] {C : TwoChartCurve k} [IsLocalRing (C.Jets 1)]

/-- Over an algebraically closed field torsors have sections near a point. -/
theorem nonempty_jetFrame_of_isAlgClosed [Algebra.Smooth k H] (T : TwoChartTorsor H C k) (e : ℕ) :
    Nonempty (T.JetFrame e) := by
  obtain ⟨R, _, _, φ, hφ, hs, h⟩ := T.exists_jetFrame e
  obtain ⟨T', ⟨h'⟩⟩ := T.exists_hom φ
  obtain ⟨f⟩ := h T' h'
  have : Algebra.Smooth k R := RingHom.smooth_algebraMap.1
    ((RingHom.ext φ.commutes : φ.toRingHom = algebraMap k R) ▸ hφ)
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨(hs ⊥).choose⟩
  obtain ⟨y⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := k) (B := R)
  refine ⟨⟨(Algebra.TensorProduct.map y (AlgHom.id k _)).comp (f.eval.comp h'.map₁), fun b ↦ ?_⟩⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, h'.map_algebraMap₁, f.eval_algebraMap,
    ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
    ← Algebra.TensorProduct.map_comp]
  congr 2
  exact Subsingleton.elim _ _

/-- **Sections of an induced bundle near a point**, in terms of a reduction. -/
theorem exists_range_values_eq [CharZero k] [Algebra.FiniteType k H] {π : H →ₐc[k] L}
    (hπ : Function.Surjective π) {T : TwoChartTorsor H C k} {F : TwoChartTorsor L C k}
    (r : FamilyAlong π T F) {e : ℕ} (f : T.JetFrame e) :
    ∃ (σ : F.JetFrame e) (g : Points k H (C.Jets e)), ∀ {n : ℕ} {c : Fin n → Fin n → H},
      FDComod.IsComatrix (k := k) c → ∀ m : ℤ,
        (Function.Injective (σ.values (fun i j ↦ π (c i j)) m) →
          Function.Injective (f.values c m)) ∧
        LinearMap.range (f.values c m) = (LinearMap.range (σ.values (fun i j ↦ π (c i j)) m)).map
          ((Matrix.of fun i j ↦ pointHom g (c i j)).vecMulLinear.restrictScalars k) := by
  have : Algebra.FiniteType k L := .of_surjective (π : H →ₐ[k] L) hπ
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k L
  obtain ⟨σ⟩ := F.nonempty_jetFrame_of_isAlgClosed e
  let x : T.P₁ →ₐ[k] C.Jets e := (Algebra.TensorProduct.lid k _).toAlgHom.comp
    (σ.eval.comp r.hom₁.toAlgHom)
  let y : T.P₁ →ₐ[k] C.Jets e := (Algebra.TensorProduct.lid k _).toAlgHom.comp f.eval
  have hxy (b : k ⊗[k] C.A₁) : x (algebraMap _ T.P₁ b) = y (algebraMap _ T.P₁ b) :=
    congrArg (TensorProduct.lid k _) (((congrArg σ.eval (r.hom₁.map_algebraMap b)).trans
      (σ.eval_algebraMap b)).trans (f.eval_algebraMap b).symm)
  let g := Points.ofAlgHom k H (T.P₁.isTorsor.translation x y hxy).ofConv
  have hg : T.P₁.act x g = y := T.P₁.isTorsor.act_translation x y hxy
  refine ⟨σ, g, fun {n c} hc m ↦ ?_⟩
  have hmem (q) : r.mapPair q ∈ F.sections (fun i j ↦ π (c i j)) m ↔ q ∈ T.sections c m := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, r.cech_mapPair,
      map_eq_zero_iff _ (r.hom.bijective_mapRows hc).1]
  have h (q) (hq : q ∈ T.sections c m) : f.values c m ⟨q, hq⟩ = Matrix.vecMul
      (σ.values (fun i j ↦ π (c i j)) m ⟨r.mapPair q, (hmem q).2 hq⟩)
        (Matrix.of fun i j ↦ pointHom g (c i j)) := by
    refine .trans ?_ (T.P₁.act_comp_row x g q.2)
    rw [hg]
    rfl
  refine ⟨fun hσ ↦ (injective_iff_map_eq_zero _).2 fun ⟨q, hq⟩ h1 ↦ Subtype.ext ?_,
    le_antisymm ?_ ?_⟩
  · have h2 : Matrix.vecMul (σ.values _ m ⟨r.mapPair q, (hmem q).2 hq⟩)
        (CellDatum.pointMatrix c g) = 0 := (h q hq).symm.trans h1
    have h3 := congrArg (Matrix.vecMul · (CellDatum.pointMatrix c g⁻¹)) h2
    simp only [Matrix.vecMul_vecMul, ← CellDatum.pointMatrix_mul hc, mul_inv_cancel,
      CellDatum.pointMatrix_one hc, Matrix.vecMul_one, Matrix.zero_vecMul] at h3
    have h4 := congrArg Subtype.val (hσ (h3.trans (map_zero _).symm))
    exact (r.bijective_mapPair hc).1
      (h4.trans (Prod.ext (map_zero r.hom₀.mapRows).symm (map_zero r.hom₁.mapRows).symm))
  · rintro _ ⟨⟨q, hq⟩, rfl⟩
    exact ⟨_, ⟨⟨r.mapPair q, (hmem q).2 hq⟩, rfl⟩, (h q hq).symm⟩
  · rintro _ ⟨_, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
    obtain ⟨q, rfl⟩ := (r.bijective_mapPair hc).2 q
    exact ⟨⟨q, (hmem q).1 hq⟩, h q _⟩

end ClassicalLanglands.BunG.TwoChartTorsor

end
