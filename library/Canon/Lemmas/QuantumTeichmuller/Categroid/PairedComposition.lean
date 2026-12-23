/-
Composition along given pairs of faces, and gluings of one piece.
-/
import Canon.Lemmas.QuantumTeichmuller.Categroid.Composition
import Canon.Lemmas.QuantumTeichmuller.Categroid.SeamPairs
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Uniqueness

/-!
# Partition functions of two glued pieces and of a piece glued to itself

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing.isComposite_of_disjointUnion`
* `QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing.isComposite_identity`
-/

noncomputable section

open MeasureTheory TemperateDistribution
open scoped SchwartzMap

namespace QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing

variable {X Y : OrderedTriangulation} {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}
  {h : α.IsGluing β e} {b : ℂ} {Q : ℝ} {d : ℕ} {ρ : Measure (Fin d → ℝ)} [ρ.IsAddHaarMeasure]
  {A : (Fin d → ℝ) →L[ℝ] Y.Face → ℝ} {S : (h.Seam → ℝ) →L[ℝ] X.Face → ℝ}
  {T : ((Y.Face → ℝ) → ℂ) →ₗ[ℂ] ℂ} {m : Type} [Fintype m] {M : (m → ℝ) →L[ℝ] h.Seam → ℝ}

/-- The partition function of what is glued, in terms of the differences at given pairs. -/
theorem IsSeamChart.partitionFunction_eq_integral_seamMap (hc : h.IsSeamChart b ρ A S T)
    (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (hM : MeasurePreserving M)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) : α.partitionFunction b φ =
      ∫ q, α.integrand b (seamMap A S M q) * φ (X.boundaryValues (seamMap A S M q))
        ∂volume.prod ρ := by
  have h1 : MeasurePreserving (fun q : (m → ℝ) × (Fin d → ℝ) => (q.2, M q.1)) (volume.prod ρ)
      (ρ.prod volume) := Measure.measurePreserving_swap.comp (hM.prod (MeasurePreserving.id ρ))
  have h2 : Continuous fun q : (Fin d → ℝ) × (h.Seam → ℝ) =>
      α.integrand b (h.diagonal (A q.1) + S q.2) *
        φ (X.boundaryValues (h.diagonal (A q.1) + S q.2)) := by
    have h3 : Continuous fun q : (Fin d → ℝ) × (h.Seam → ℝ) => h.diagonal (A q.1) + S q.2 := by
      fun_prop
    exact ((α.continuous_integrand hQ hb).comp h3).mul
      (φ.continuous.comp (continuous_boundaryValues.comp h3))
  rw [hc.partitionFunction_eq, ← h1.map_eq, integral_map h1.aemeasurable h2.aestronglyMeasurable]
  rfl

omit [ρ.IsAddHaarMeasure] in
/-- The values at the two faces of a pair differ by the variable of the pair. -/
theorem IsSeamChart.exists_seamMap (hc : h.IsSeamChart b ρ A S T) {p q : m → X.BoundaryFace}
    (hpq : h.IsSeamPairing p q) : ∃ M : (m → ℝ) →L[ℝ] h.Seam → ℝ, MeasurePreserving M ∧
      ∀ v i, X.boundaryValues (seamMap A S M v) (p i) - X.boundaryValues (seamMap A S M v) (q i) =
        v.1 i := by
  obtain ⟨M, hM, hM'⟩ := hpq.exists_measurePreserving
  refine ⟨M, hM, fun v => hM' _ v.1 fun s => ?_⟩
  have h1 : ∀ s, X.boundaryValues (seamMap A S M v) s =
      X.boundaryValues (h.diagonal (A v.2)) s + X.boundaryValues (S (M v.1)) s := fun _ => rfl
  rw [h1, h1, ← hc.sub_eq (M v.1) s, h.diagonal_apply, h.boundaryValues_seamSource,
    h.boundaryValues_seamTarget, Pi.zero_apply]
  ring

omit [Fintype m] in
/-- The values at the two faces of a pair agree on the diagonal. -/
theorem IsSeamPairing.boundaryValues_diagonal {p q : m → X.BoundaryFace}
    (hpq : h.IsSeamPairing p q) (y : Y.Face → ℝ) (i : m) :
    X.boundaryValues (h.diagonal y) (q i) = X.boundaryValues (h.diagonal y) (p i) := by
  obtain ⟨d, ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩⟩ := hpq.exists_seam i <;>
    rw [← h1, ← h2, h.diagonal_apply, h.boundaryValues_seamSource, h.boundaryValues_seamTarget,
      Pi.zero_apply, add_zero]

variable {X₁ X₂ : OrderedTriangulation} {α₁ : X₁.Shape} {α₂ : X₂.Shape}
  {e' : (X₁.disjointUnion X₂).Tet ≃ Y.Tet} {n l : Type} [Fintype n] [Fintype l]

/-- **Two glued pieces**: the partition function is the composite of those of the pieces. -/
theorem isComposite_of_disjointUnion (h : (α₁.disjointUnion α₂).IsGluing β e') (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) (hX₁ : X₁.IsNondegenerate) (hX₂ : X₂.IsNondegenerate)
    (hY : Y.IsNondegenerate) (E₁ : n ⊕ m ≃ X₁.BoundaryFace) (E₂ : m ⊕ l ≃ X₂.BoundaryFace)
    (E : n ⊕ l ≃ Y.BoundaryFace)
    (hE : ∀ i, h.boundaryFace (E i) =
      boundaryFaceSum X₁ X₂ (Sum.map (fun i => E₁ (.inl i)) (fun k => E₂ (.inr k)) i))
    (hm : ∀ i, h.mate (boundaryFaceSum X₁ X₂ (.inl (E₁ (.inr i)))).1 =
      (boundaryFaceSum X₁ X₂ (.inr (E₂ (.inl i)))).1)
    (c₁ c₂ : ℂ) {A' : 𝓢(X₁.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ} {B' : 𝓢(X₂.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}
    {C' : 𝓢(Y.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ} (hA : ∀ φ, A' φ = c₁ * α₁.partitionFunction b φ)
    (hB : ∀ φ, B' φ = c₂ * α₂.partitionFunction b φ)
    (hC : ∀ φ, C' φ = c₁ * c₂ * β.partitionFunction b φ) :
    IsComposite (reindex E₁ A') (reindex E₂ B') (reindex E C') := by
  set J := boundaryFaceSum X₁ X₂ with hJ
  let p : m → (X₁.disjointUnion X₂).BoundaryFace := fun i => J (.inl (E₁ (.inr i)))
  let q : m → (X₁.disjointUnion X₂).BoundaryFace := fun i => J (.inr (E₂ (.inl i)))
  have hpq : h.IsSeamPairing p q := by
    refine ⟨hm, fun i j hij => ?_, fun i j hij => ?_, fun s => ?_⟩
    · exact Sum.inr_injective (E₁.injective (Sum.inl_injective (J.injective hij)))
    · exact absurd (J.injective hij) Sum.inl_ne_inr
    · obtain ⟨s | s, rfl⟩ := J.surjective s
      · obtain ⟨i | i, rfl⟩ := E₁.surjective s
        · exact .inl ⟨E (.inl i), hE _⟩
        · exact .inr (.inl ⟨i, rfl⟩)
      · obtain ⟨i | i, rfl⟩ := E₂.surjective s
        · exact .inr (.inr ⟨i, rfl⟩)
        · exact .inl ⟨E (.inr i), hE _⟩
  obtain ⟨d, ρ, A, S, T, hρ, hc⟩ := h.exists_isSeamChart hQ hb (hX₁.disjointUnion hX₂) hY
  obtain ⟨M, hM, hM'⟩ := hc.exists_seamMap hpq
  let j : n ⊕ m ⊕ l → (X₁.disjointUnion X₂).BoundaryFace :=
    Sum.elim (fun i => J (.inl (E₁ (.inl i)))) (Sum.elim p fun k => J (.inr (E₂ (.inr k))))
  refine hc.isComposite hQ hb (j := j) (E := E) ?_ ?_ M (c₁ * c₂) ?_ ?_
  · rintro (i | k)
    exacts [(hE (.inl i)).symm, (hE (.inr k)).symm]
  · refine fun y hy => funext fun s => ?_
    obtain ⟨s | s, rfl⟩ := J.surjective s
    · obtain ⟨i | i, rfl⟩ := E₁.surjective s
      exacts [hy (.inl i), hy (.inr (.inl i))]
    · obtain ⟨i | i, rfl⟩ := E₂.surjective s
      exacts [(hpq.boundaryValues_diagonal y i).trans (hy (.inr (.inl i))), hy (.inr (.inr i))]
  · intro φ ψ
    obtain ⟨φ', hφ', h1⟩ := reindex_apply E₁ A' φ
    obtain ⟨ψ', hψ', h2⟩ := reindex_apply E₂ B' ψ
    obtain ⟨χ, hχ⟩ := exists_unionTest X₁ X₂ φ' ψ'
    rw [h1, h2, hA, hB, mul_mul_mul_comm, ← Shape.partitionFunction_disjointUnion_of_isNondegenerate
      hQ hb hX₁ hX₂ α₁ α₂ φ' ψ' χ hχ, hc.partitionFunction_eq_integral_seamMap hQ hb hM]
    refine congrArg (c₁ * c₂ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
    refine congrArg (Shape.integrand _ b (seamMap A S M v) * ·) ?_
    rw [hχ, hφ', hψ']
    refine congrArg₂ (φ · * ψ ·) (funext ?_) (funext ?_)
    · rintro (i | i) <;> rfl
    · rintro (i | i)
      exacts [(sub_eq_iff_eq_add.2 (eq_add_of_sub_eq' (hM' v i))).symm, rfl]
  · intro φ χ hχ
    obtain ⟨χ', hχ', h1⟩ := reindex_apply E C' φ
    rw [h1, hC, show χ' = χ from DFunLike.ext _ _ fun y => (hχ' y).trans (hχ y).symm]

/-- Two values of each variable, in terms of their differences and of further coordinates. -/
theorem measurePreserving_sub_left_right {m R : Type} [Fintype m] [MeasurableSpace R]
    (ρ : Measure R) [SFinite ρ] {u : (m → ℝ) × R → m → ℝ} (hu : Measurable u) :
    MeasurePreserving (fun q : (m ⊕ m → ℝ) × R =>
      (((fun i => q.1 (.inl i) - q.1 (.inr i)), q.2),
        u ((fun i => q.1 (.inl i) - q.1 (.inr i)), q.2) - fun i => q.1 (.inl i)))
      (volume.prod ρ) ((volume.prod ρ).prod volume) := by
  have h1 := volume_measurePreserving_sumPiEquivProdPi fun _ : m ⊕ m => ℝ
  have h2 : MeasurePreserving (fun q : (m → ℝ) × (m → ℝ) => (q.1, q.1 - q.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun q t => q - t)
      (measurable_fst.sub measurable_snd)
      (Filter.Eventually.of_forall fun q => (Measure.measurePreserving_sub_left volume q).map_eq)
  have h3 : MeasurePreserving (fun q : ((m → ℝ) × (m → ℝ)) × R => ((q.1.2, q.2), q.1.1))
      ((volume.prod volume).prod ρ) ((volume.prod ρ).prod volume) :=
    Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc volume volume ρ)
  have h4 : MeasurePreserving (fun q : ((m → ℝ) × R) × (m → ℝ) => (q.1, u q.1 - q.2))
      ((volume.prod ρ).prod volume) ((volume.prod ρ).prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun q t => u q - t)
      ((hu.comp measurable_fst).sub measurable_snd)
      (Filter.Eventually.of_forall fun q =>
        (Measure.measurePreserving_sub_left volume (u q)).map_eq)
  exact h4.comp (h3.comp ((h2.comp h1).prod (MeasurePreserving.id ρ)))

/-- **A piece glued to itself**: the partition function is the composite of that of the piece and
the identity of the glued faces, as a morphism from two copies of them to the empty set. -/
theorem isComposite_identity (h : α.IsGluing β e) (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : X.IsNondegenerate) (hY : Y.IsNondegenerate) (E₁ : n ⊕ m ⊕ m ≃ X.BoundaryFace)
    (E : n ≃ Y.BoundaryFace) (hE : ∀ i, h.boundaryFace (E i) = E₁ (.inl i))
    (hm : ∀ i, h.mate (E₁ (.inr (.inl i))).1 = (E₁ (.inr (.inr i))).1) (c : ℂ)
    {A' : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ} {C' : 𝓢(Y.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}
    (hA : ∀ φ, A' φ = c * α.partitionFunction b φ)
    (hC : ∀ φ, C' φ = c * β.partitionFunction b φ) :
    IsComposite (reindex E₁ A') (reindex (Equiv.sumEmpty (m ⊕ m) Empty) (identity m))
      (reindex ((Equiv.sumEmpty n Empty).trans E) C') := by
  let p : m → X.BoundaryFace := fun i => E₁ (.inr (.inl i))
  let q : m → X.BoundaryFace := fun i => E₁ (.inr (.inr i))
  have hpq : h.IsSeamPairing p q := by
    refine ⟨hm, fun i j hij => ?_, fun i j hij => ?_, fun s => ?_⟩
    · exact Sum.inl_injective (Sum.inr_injective (E₁.injective hij))
    · exact absurd (Sum.inr_injective (E₁.injective hij)) Sum.inl_ne_inr
    · obtain ⟨i | i | i, rfl⟩ := E₁.surjective s
      exacts [.inl ⟨E i, hE i⟩, .inr (.inl ⟨i, rfl⟩), .inr (.inr ⟨i, rfl⟩)]
  obtain ⟨d, ρ, A, S, T, hρ, hc⟩ := h.exists_isSeamChart hQ hb hX hY
  obtain ⟨M, hM, hM'⟩ := hc.exists_seamMap hpq
  let δ : (m ⊕ m → ℝ) →L[ℝ] m → ℝ := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (.inl i) - ContinuousLinearMap.proj (R := ℝ) (.inr i)
  let j : n ⊕ (m ⊕ m) ⊕ Empty → X.BoundaryFace :=
    Sum.elim (fun i => E₁ (.inl i)) (Sum.elim (fun i => E₁ (.inr i)) Empty.elim)
  refine hc.isComposite hQ hb (j := j) (E := (Equiv.sumEmpty n Empty).trans E) ?_ ?_ (M.comp δ) c
    ?_ ?_
  · rintro (i | i)
    exacts [(hE i).symm, i.elim]
  · refine fun y hy => funext fun s => ?_
    obtain ⟨i | i, rfl⟩ := E₁.surjective s
    exacts [hy (.inl i), hy (.inr (.inl i))]
  · intro φ ψ
    obtain ⟨φ', hφ', h1⟩ := reindex_apply E₁ A' φ
    obtain ⟨ψ', hψ', h2⟩ := reindex_apply (Equiv.sumEmpty (m ⊕ m) Empty) (identity m) ψ
    let u : (m → ℝ) × (Fin d → ℝ) → m → ℝ := fun v i => X.boundaryValues (seamMap A S M v) (p i)
    let F : (m → ℝ) × (Fin d → ℝ) → ℂ := fun v =>
      α.integrand b (seamMap A S M v) * φ' (X.boundaryValues (seamMap A S M v))
    have hs := (seamMap A S M).continuous
    have hu : Continuous u := continuous_pi fun i =>
      (continuous_apply (p i)).comp (continuous_boundaryValues.comp hs)
    have hF : Continuous F := ((α.continuous_integrand hQ hb).comp hs).mul
      (φ'.continuous.comp (continuous_boundaryValues.comp hs))
    have hg : Continuous fun y : m → ℝ => ψ' (double m y) :=
      ψ'.continuous.comp (double m).continuous
    have h3 := measurePreserving_sub_left_right ρ hu.measurable
    have h4 : Continuous fun z : ((m → ℝ) × (Fin d → ℝ)) × (m → ℝ) => F z.1 * ψ' (double m z.2) :=
      (hF.comp continuous_fst).mul (hg.comp continuous_snd)
    have h5 := integral_map h3.aemeasurable h4.aestronglyMeasurable
    rw [h3.map_eq] at h5
    rw [h1, h2, hA, hc.partitionFunction_eq_integral_seamMap hQ hb hM, identity_apply, mul_assoc,
      (integral_prod_mul F fun y : m → ℝ => ψ' (double m y)).symm.trans h5]
    refine congrArg (c * ·) (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
    change α.integrand b (seamMap A S M (δ v.1, v.2)) * φ' _ * ψ' _ =
      α.integrand b (seamMap A S M (δ v.1, v.2)) * _
    rw [mul_assoc, hφ', hψ']
    refine congrArg (α.integrand b (seamMap A S M (δ v.1, v.2)) * ·)
      (congrArg₂ (φ · * ψ ·) (funext ?_) (funext ?_))
    · rintro (i | i) <;> rfl
    · rintro ((i | i) | i)
      · rfl
      · have h6 : X.boundaryValues (seamMap A S M (δ v.1, v.2)) (p i) -
            X.boundaryValues (seamMap A S M (δ v.1, v.2)) (q i) = v.1 (.inl i) - v.1 (.inr i) :=
          hM' (δ v.1, v.2) i
        change X.boundaryValues (seamMap A S M (δ v.1, v.2)) (p i) - v.1 (.inl i) =
          X.boundaryValues (seamMap A S M (δ v.1, v.2)) (q i) - v.1 (.inr i)
        linarith
      · exact i.elim
  · intro φ χ hχ
    obtain ⟨χ', hχ', h1⟩ := reindex_apply ((Equiv.sumEmpty n Empty).trans E) C' φ
    rw [h1, hC, show χ' = χ from DFunLike.ext _ _ fun y => (hχ' y).trans (hχ y).symm]

end QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing

end
