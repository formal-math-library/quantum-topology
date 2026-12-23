/-
Pairs of an ideal and a subspace above its multiples of `x`.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Orbit.Pieces
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.PairSubspace
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.PreimageMaps
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceBundle

/-!
# Pairs over a framed piece

On a piece of ideals `W` with a fixed pair and a rational frame, the subspaces between `x W` and
`W` are those of `ℂ ^ n` through the frame, so a set of pairs given by a set of subspaces of
`ℂ ^ n` has the product of the two Euler characteristics.

## Main results

* `SkeinStructure.PlaneCurve.IdealFrame.inf_comap_eq`,
  `SkeinStructure.PlaneCurve.IdealFrame.comap_inf_comap`.
* `SkeinStructure.PlaneCurve.isConstructible_and_chi_framedPairs`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {l : ℕ}
  {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)}
  {g : Matrix (Fin (l + 1) × Fin f.natDegree) (Fin f.natDegree) ℂ}
  {φ : Matrix (Fin f.natDegree) (Fin (l + 1) × Fin f.natDegree) ℂ}
  {a : End ℂ (Fin f.natDegree → ℂ)} {η : Dual ℂ (Fin f.natDegree → ℂ)}

/-- A subspace between `x W` and `W` is the preimage of what it cuts on the frame. -/
theorem IdealFrame.inf_comap_eq (h : IdealFrame f l W g φ a η)
    {J : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)}
    (hJ : W.map (mulX (l + 1) f.natDegree) ≤ J) (hJW : J ≤ W) :
    W ⊓ (J.comap g.toLin').comap φ.toLin' = J := by
  ext v
  simp only [Submodule.mem_inf, Submodule.mem_comap, Matrix.toLin'_apply]
  have key : v ∈ W → v - g *ᵥ (φ *ᵥ v) ∈ J := fun hv => hJ <|
    (h.map_eq_zero_iff _ (W.sub_mem hv (h.mem _))).1 (by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec _ φ g, h.leftInverse, Matrix.one_mulVec,
        sub_self])
  refine ⟨fun ⟨hv, hv'⟩ => ?_, fun hv => ⟨hJW hv, ?_⟩⟩
  · simpa using J.add_mem (key hv) hv'
  · simpa using J.sub_mem hv (key (hJW hv))

/-- The preimage of a subspace of the frame lies between `x W` and `W` and cuts it out again. -/
theorem IdealFrame.comap_inf_comap (h : IdealFrame f l W g φ a η) (hW : W ∈ idealSubspaces f l)
    (U : Submodule ℂ (Fin f.natDegree → ℂ)) :
    W.map (mulX (l + 1) f.natDegree) ≤ W ⊓ U.comap φ.toLin' ∧
      (W ⊓ U.comap φ.toLin').comap g.toLin' = U := by
  refine ⟨fun v hv => ⟨Submodule.map_le_iff_le_comap.2 hW.1 hv, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply,
      (h.map_eq_zero_iff v (Submodule.map_le_iff_le_comap.2 hW.1 hv)).2 hv]
    exact U.zero_mem
  · ext z
    simp only [Submodule.mem_comap, Submodule.mem_inf, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      h.leftInverse, Matrix.one_mulVec, h.mem z, true_and]

/-- The image of a subspace between `x W` and `W` in the frame. -/
theorem IdealFrame.map_eq_comap (h : IdealFrame f l W g φ a η)
    {J : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)}
    (hJ : W.map (mulX (l + 1) f.natDegree) ≤ J) (hJW : J ≤ W) :
    J.map φ.toLin' = J.comap g.toLin' := by
  refine le_antisymm ?_ fun z hz => ⟨g *ᵥ z, hz, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    have := (h.inf_comap_eq hJ hJW).ge hv
    simpa using this.2
  · rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h.leftInverse, Matrix.one_mulVec]

/-- The dimension of what a subspace between `x W` and `W` cuts on the frame. -/
theorem IdealFrame.finrank_comap (h : IdealFrame f l W g φ a η) (hf : f.Monic)
    (hW : W ∈ idealSubspaces f l) {J : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)}
    (hJ : W.map (mulX (l + 1) f.natDegree) ≤ J) (hJW : J ≤ W) :
    finrank ℂ (J.comap g.toLin') + finrank ℂ W = finrank ℂ J + f.natDegree := by
  have hker : J ⊓ LinearMap.ker φ.toLin' = W.map (mulX (l + 1) f.natDegree) :=
    le_antisymm (fun v hv => (h.map_eq_zero_iff v (hJW hv.1)).1 hv.2)
      fun v hv => ⟨hJ hv, (h.map_eq_zero_iff v (hJW (hJ hv))).2 hv⟩
  have h₁ := (φ.toLin'.domRestrict J).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, h.map_eq_comap hJ hJW, LinearMap.ker_domRestrict] at h₁
  have h₂ := (Submodule.comapSubtypeEquivOfLe
    (inf_le_left : J ⊓ LinearMap.ker φ.toLin' ≤ J)).finrank_eq
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq, hker] at h₂
  have h₃ := finrank_map_mulX_add hf hW
  omega

/-- The projectors of a pair are the diagonal blocks of the projector of the product. -/
theorem toMatrix_subspaceCoord_pairSubspace {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (W : Submodule ℂ (ι → ℂ)) (U : Submodule ℂ (κ → ℂ)) :
    toMatrix (subspaceCoord (pairSubspace W U) ∘ fun t : ι × ι × Bool =>
        ((Sum.inl t.1 : ι ⊕ κ), (Sum.inl t.2.1 : ι ⊕ κ), t.2.2)) = toMatrix (subspaceCoord W) ∧
      toMatrix (subspaceCoord (pairSubspace W U) ∘ fun t : κ × κ × Bool =>
        ((Sum.inr t.1 : ι ⊕ κ), (Sum.inr t.2.1 : ι ⊕ κ), t.2.2)) = toMatrix (subspaceCoord U) := by
  rw [subspaceCoord_pairSubspace]
  constructor <;> rfl

/-- **Pairs over a piece.** If `g` and `φ` give for each `W` of the piece inverse bijections
between the subspaces of `ℂ ^ κ` and those between `X W` and `W`, the pairs of `W` and a subspace
that `g` cuts in a member of `C` have the product of the two Euler characteristics. -/
theorem isConstructible_and_chi_fibredPairs {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (X : End ℂ (ι → ℂ)) {P : Set (Submodule ℂ (ι → ℂ))}
    (hPc : IsConstructible (subspaceCoord '' P))
    {g : (ι × ι × Bool → ℝ) → Matrix ι κ ℂ} {φ : (ι × ι × Bool → ℝ) → Matrix κ ι ℂ}
    (hg : ∀ i j, IsRationalOn (fun x => g x i j) (subspaceCoord '' P))
    (hφ : ∀ i j, IsRationalOn (fun x => φ x i j) (subspaceCoord '' P))
    {C : Set (Submodule ℂ (κ → ℂ))} (hC : IsConstructible (subspaceCoord '' C)) {m d c : ℕ}
    (hdim : ∀ W ∈ P, finrank ℂ W = m)
    (hcut : ∀ W ∈ P, ∀ U : Submodule ℂ (κ → ℂ),
      W.map X ≤ W ⊓ U.comap (φ (subspaceCoord W)).toLin' ∧
        (W ⊓ U.comap (φ (subspaceCoord W)).toLin').comap (g (subspaceCoord W)).toLin' = U)
    (hinv : ∀ W ∈ P, ∀ J, W.map X ≤ J → J ≤ W →
      W ⊓ (J.comap (g (subspaceCoord W)).toLin').comap (φ (subspaceCoord W)).toLin' = J)
    (hU : ∀ W ∈ P, ∀ U ∈ C,
      finrank ℂ (W ⊓ U.comap (φ (subspaceCoord W)).toLin' : Submodule ℂ (ι → ℂ)) = d)
    (hJc : ∀ W ∈ P, ∀ J, W.map X ≤ J → J ≤ W → finrank ℂ J = d →
      finrank ℂ (J.comap (g (subspaceCoord W)).toLin') = c) :
    IsConstructible (subspaceCoord '' {Q | ∃ W J, W ∈ P ∧ W.map X ≤ J ∧ J ≤ W ∧
        J.comap (g (subspaceCoord W)).toLin' ∈ C ∧ Q = pairSubspace W J}) ∧
      subspaceChi {Q | ∃ W J, W ∈ P ∧ W.map X ≤ J ∧ J ≤ W ∧
        J.comap (g (subspaceCoord W)).toLin' ∈ C ∧ Q = pairSubspace W J} =
        subspaceChi P * subspaceChi C := by
  -- the product of the piece and `C`
  set S : Set (Submodule ℂ (ι ⊕ κ → ℂ)) :=
    {Q | ∃ W ∈ P, ∃ U ∈ C, Q = pairSubspace W U}
  have hS' : S = {Q | ∃ W ∈ P, ∃ U ∈ C, Q = pairSubspace W
      (U.map (LinearEquiv.refl ℂ (κ → ℂ)).toLinearMap)} := by
    simp [S]
  obtain ⟨hSc, hSchi⟩ := isConstructible_and_chi_bundle hPc hC (fun _ => LinearEquiv.refl ℂ _)
    fun i j => ⟨fun _ => _, IsRationalOn.const _ _, fun W _ => rfl⟩
  rw [← hS'] at hSc hSchi
  -- the ambient pairs
  obtain ⟨hT₁, -⟩ := isConstructible_and_chi_bundle hPc
    (S₀ := {J : Submodule ℂ (ι → ℂ) | finrank ℂ J = d})
    (isAlgebraic_image_setOf_finrank_eq d).isConstructible (fun _ => LinearEquiv.refl ℂ _)
    fun i j => ⟨fun _ => _, IsRationalOn.const _ _, fun W _ => rfl⟩
  let shift : (ι ⊕ ι → ℂ) →ₗ[ℂ] ι ⊕ ι → ℂ := LinearMap.pi fun p => Sum.elim
    (fun i => LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)
    (fun i => LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i ∘ₗ X ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl) p
  have hshift : ∀ W J : Submodule ℂ (ι → ℂ),
      (pairSubspace W J).map shift ≤ pairSubspace W J ↔ J ≤ W ∧ W.map X ≤ J := by
    intro W J
    rw [Submodule.map_le_iff_le_comap]
    constructor
    · intro h
      refine ⟨fun v hv => ?_, Submodule.map_le_iff_le_comap.2 fun v hv => ?_⟩
      · exact (h (show Sum.elim (0 : ι → ℂ) v ∈ pairSubspace W J from
          ⟨W.zero_mem, hv⟩)).1
      · exact (h (show Sum.elim v (0 : ι → ℂ) ∈ pairSubspace W J from
          ⟨hv, J.zero_mem⟩)).2
    · rintro ⟨h₁, h₂⟩ v ⟨hv₁, hv₂⟩
      exact ⟨h₁ hv₂, h₂ ⟨_, hv₁, rfl⟩⟩
  set T₀ : Set (Submodule ℂ (ι ⊕ ι → ℂ)) := {Q | ∃ W J, W ∈ P ∧
    W.map X ≤ J ∧ J ≤ W ∧ finrank ℂ J = d ∧ Q = pairSubspace W J}
  have hT₀ : IsConstructible (subspaceCoord '' T₀) := by
    convert hT₁.inter (isConstructible_setOf_map_le shift
      (m + d)) using 1
    rw [← image_inter subspaceCoord_injective]
    congr 1
    ext Q
    constructor
    · rintro ⟨W, J, hW, hXJ, hJW, hJd, rfl⟩
      refine ⟨⟨W, hW, J, hJd, by simp⟩, (hshift W J).2 ⟨hJW, hXJ⟩, ?_⟩
      rw [finrank_pairSubspace, hJd, hdim W hW]
    · rintro ⟨⟨W, hW, J, hJd, rfl⟩, hQ, -⟩
      simp only [LinearEquiv.refl_toLinearMap, Submodule.map_id] at hQ ⊢
      exact ⟨W, J, hW, ((hshift W J).1 hQ).2, ((hshift W J).1 hQ).1, hJd, rfl⟩
  -- the two regular maps
  let sW : ι × ι × Bool → (ι ⊕ κ) × (ι ⊕ κ) × Bool :=
    fun t => (.inl t.1, .inl t.2.1, t.2.2)
  let sU : κ × κ × Bool →
      (ι ⊕ κ) × (ι ⊕ κ) × Bool :=
    fun t => (.inr t.1, .inr t.2.1, t.2.2)
  let tW : ι × ι × Bool → (ι ⊕ ι) × (ι ⊕ ι) × Bool := fun t => (.inl t.1, .inl t.2.1, t.2.2)
  let tJ : ι × ι × Bool → (ι ⊕ ι) × (ι ⊕ ι) × Bool := fun t => (.inr t.1, .inr t.2.1, t.2.2)
  let M := fun y : (ι ⊕ κ) × (ι ⊕ κ) × Bool → ℝ =>
    fromRows (fromCols (1 - toMatrix (y ∘ sW)) (0 : Matrix ι ι ℂ))
      (fromRows (fromCols (0 : Matrix ι ι ℂ) (1 - toMatrix (y ∘ sW)))
        (fromCols (0 : Matrix (κ) ι ℂ) ((1 - toMatrix (y ∘ sU)) * φ (y ∘ sW))))
  let N := fun y : (ι ⊕ ι) × (ι ⊕ ι) × Bool → ℝ =>
    fromRows (fromCols (1 - toMatrix (y ∘ tW)) (0 : Matrix ι (κ) ℂ))
      (fromCols (0 : Matrix ι ι ℂ) ((1 - toMatrix (y ∘ tJ)) * g (y ∘ tW)))
  have hmem : ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (U : Submodule ℂ (μ → ℂ)) (v : μ → ℂ),
      (1 - toMatrix (subspaceCoord U)) *ᵥ v = 0 ↔ v ∈ U := fun U v => by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm,
      toMatrix_subspaceCoord_mulVec_eq_self_iff]
  have hMker : ∀ W U, LinearMap.ker (M (subspaceCoord (pairSubspace W U))).toLin' =
      pairSubspace W (W ⊓ U.comap (φ (subspaceCoord W)).toLin') := fun W U => by
    obtain ⟨h₁, h₂⟩ := toMatrix_subspaceCoord_pairSubspace W U
    have h₁' : subspaceCoord (pairSubspace W U) ∘ sW = subspaceCoord W := by
      rw [← matrixCoord_toMatrix (subspaceCoord (pairSubspace W U) ∘ sW), ← matrixCoord_toMatrix
        (subspaceCoord W)]
      exact congrArg matrixCoord h₁
    ext v
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, mem_pairSubspace_iff, Submodule.mem_inf,
      Submodule.mem_comap, Matrix.toLin'_apply, ← hmem W, ← hmem W, ← hmem U]
    simp only [M, fromRows_mulVec, fromCols_mulVec, zero_mulVec, add_zero, zero_add, h₁',
      show toMatrix (subspaceCoord (pairSubspace W U) ∘ sU) = toMatrix (subspaceCoord U) from h₂,
      Matrix.mulVec_mulVec, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  have hNker : ∀ W J, LinearMap.ker (N (subspaceCoord (pairSubspace W J))).toLin' =
      pairSubspace W (J.comap (g (subspaceCoord W)).toLin') := fun W J => by
    obtain ⟨h₁, h₂⟩ := toMatrix_subspaceCoord_pairSubspace W J
    have h₁' : subspaceCoord (pairSubspace W J) ∘ tW = subspaceCoord W := by
      rw [← matrixCoord_toMatrix (subspaceCoord (pairSubspace W J) ∘ tW), ← matrixCoord_toMatrix
        (subspaceCoord W)]
      exact congrArg matrixCoord h₁
    ext v
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, mem_pairSubspace_iff,
      Submodule.mem_comap, Matrix.toLin'_apply, ← hmem W, ← hmem J]
    simp only [N, fromRows_mulVec, fromCols_mulVec, zero_mulVec, add_zero, zero_add, h₁',
      show toMatrix (subspaceCoord (pairSubspace W J) ∘ tJ) = toMatrix (subspaceCoord J) from h₂,
      Matrix.mulVec_mulVec, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  have hMrat : ∀ p q, IsRationalOn (fun y => M y p q) (subspaceCoord '' S) := by
    have hmaps : MapsTo (fun y : _ → ℝ => y ∘ sW) (subspaceCoord '' S) (subspaceCoord '' P) := by
      rintro _ ⟨_, ⟨W, hW, U, -, rfl⟩, rfl⟩
      refine ⟨W, hW, ?_⟩
      rw [← matrixCoord_toMatrix (subspaceCoord W), ← (toMatrix_subspaceCoord_pairSubspace W U).1]
      exact matrixCoord_toMatrix _
    have hW1 : ∀ i k, IsRationalOn (fun y => (1 - toMatrix (y ∘ sW)) i k) (subspaceCoord '' S) :=
      fun i k => (IsRationalOn.const ((1 : Matrix ι ι ℂ) i k) _).sub
        (isRationalOn_toMatrix sW _ i k)
    have hU1 : ∀ i k, IsRationalOn (fun y => (((1 : Matrix (κ) (κ) ℂ) -
        toMatrix (y ∘ sU)) * φ (y ∘ sW)) i k)
        (subspaceCoord '' S) := fun i k =>
      IsRationalOn.matrix_mul (A := fun y => 1 - toMatrix (y ∘ sU)) (B := fun y => φ (y ∘ sW))
        (fun a b => (IsRationalOn.const
          ((1 : Matrix (κ) (κ) ℂ) a b) _).sub
          (isRationalOn_toMatrix sU _ a b))
        (fun a b => (hφ a b).comp_coordMap sW hmaps) i k
    rintro (p | p | p) (q | q) <;>
      simp only [M, fromRows_apply_inl, fromRows_apply_inr, fromCols_apply_inl,
        fromCols_apply_inr, Matrix.zero_apply] <;>
      first | exact IsRationalOn.const _ _ | exact hW1 _ _ | exact hU1 _ _
  have hNrat : ∀ p q, IsRationalOn (fun y => N y p q) (subspaceCoord '' T₀) := by
    have hmaps : MapsTo (fun y : _ → ℝ => y ∘ tW) (subspaceCoord '' T₀) (subspaceCoord '' P) := by
      rintro _ ⟨_, ⟨W, J, hW, -, -, -, rfl⟩, rfl⟩
      refine ⟨W, hW, ?_⟩
      rw [← matrixCoord_toMatrix (subspaceCoord W), ← (toMatrix_subspaceCoord_pairSubspace W J).1]
      exact matrixCoord_toMatrix _
    have hW1 : ∀ i k, IsRationalOn (fun y => (1 - toMatrix (y ∘ tW)) i k) (subspaceCoord '' T₀) :=
      fun i k => (IsRationalOn.const ((1 : Matrix ι ι ℂ) i k) _).sub
        (isRationalOn_toMatrix tW _ i k)
    have hJ1 : ∀ i k, IsRationalOn (fun y => (((1 : Matrix ι ι ℂ) -
        toMatrix (y ∘ tJ)) * g (y ∘ tW)) i k)
        (subspaceCoord '' T₀) := fun i k =>
      IsRationalOn.matrix_mul (A := fun y => 1 - toMatrix (y ∘ tJ)) (B := fun y => g (y ∘ tW))
        (fun a b => (IsRationalOn.const ((1 : Matrix ι ι ℂ) a b) _).sub
          (isRationalOn_toMatrix tJ _ a b))
        (fun a b => (hg a b).comp_coordMap tW hmaps) i k
    rintro (p | p) (q | q) <;>
      simp only [N, fromRows_apply_inl, fromRows_apply_inr, fromCols_apply_inl,
        fromCols_apply_inr, Matrix.zero_apply] <;>
      first | exact IsRationalOn.const _ _ | exact hW1 _ _ | exact hJ1 _ _
  obtain ⟨F, hF, hFval⟩ := exists_isRegularOn_of_ker M hMrat
    (d := m + d) (by
      rintro _ ⟨_, ⟨W, hW, U, hUC, rfl⟩, rfl⟩
      rw [hMker, finrank_pairSubspace, hU W hW U hUC, hdim W hW])
  obtain ⟨G, hG, hGval⟩ := exists_isRegularOn_of_ker N hNrat
    (d := m + c) (by
      rintro _ ⟨_, ⟨W, J, hW, hXJ, hJW, hJd, rfl⟩, rfl⟩
      rw [hNker, finrank_pairSubspace, hdim W hW, hJc W hW J hXJ hJW hJd])
  set T : Set (Submodule ℂ (ι ⊕ ι → ℂ)) := {Q | ∃ W J, W ∈ P ∧ W.map X ≤ J ∧ J ≤ W ∧
    J.comap (g (subspaceCoord W)).toLin' ∈ C ∧ Q = pairSubspace W J}
  have hTT₀ : T ⊆ T₀ := by
    rintro _ ⟨W, J, hW, hXJ, hJW, hJC, rfl⟩
    refine ⟨W, J, hW, hXJ, hJW, ?_, rfl⟩
    rw [← hinv W hW J hXJ hJW]
    exact hU W hW _ hJC
  have hT : IsConstructible (subspaceCoord '' T) := by
    convert hG.isConstructible_preimage hT₀ hSc using 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨W, J, hW, hXJ, hJW, hJC, rfl⟩, rfl⟩
      refine ⟨mem_image_of_mem _ (hTT₀ ⟨W, J, hW, hXJ, hJW, hJC, rfl⟩), ?_⟩
      rw [mem_preimage, hGval, hNker]
      exact mem_image_of_mem _ ⟨W, hW, _, hJC, rfl⟩
    · rintro _ ⟨⟨_, ⟨W, J, hW, hXJ, hJW, -, rfl⟩, rfl⟩, _, ⟨W', hW', U, hUC, rfl⟩, hy⟩
      rw [hGval, hNker] at hy
      obtain ⟨rfl, rfl⟩ := pairSubspace_inj.1 (subspaceCoord_injective hy)
      exact mem_image_of_mem _ ⟨_, J, hW, hXJ, hJW, hUC, rfl⟩
  refine ⟨hT, ?_⟩
  rw [show subspaceChi P * subspaceChi C = subspaceChi S from hSchi.symm]
  refine (chi_subspaceCoord_eq_of_bijOn (fun Q => F (subspaceCoord Q)) hSc hT
    ⟨?_, ?_, ?_⟩ ⟨F, hF, fun _ _ => rfl⟩
    ⟨G, hG.mono (image_mono hTT₀), ?_⟩).symm
  · rintro _ ⟨W, hW, U, hUC, rfl⟩
    obtain ⟨h₁, h₂⟩ := hcut W hW U
    refine ⟨_, ⟨W, _, hW, h₁, inf_le_left, ?_, rfl⟩, ?_⟩
    · rw [h₂]
      exact hUC
    · show _ = F (subspaceCoord _)
      rw [hFval, hMker]
  · rintro _ ⟨W, hW, U, hUC, rfl⟩ _ ⟨W', hW', U', hUC', rfl⟩ h
    simp only [hFval, hMker] at h
    obtain ⟨rfl, h'⟩ := pairSubspace_inj.1 (subspaceCoord_injective h)
    rw [← (hcut W hW U).2, h',
      (hcut W hW U').2]
  · rintro _ ⟨_, ⟨W, J, hW, hXJ, hJW, hJC, rfl⟩, rfl⟩
    refine ⟨_, ⟨W, hW, _, hJC, rfl⟩, ?_⟩
    simp only [hFval, hMker, hinv W hW J hXJ hJW]
  · rintro _ ⟨W, hW, U, hUC, rfl⟩
    simp only [hFval, hMker, hGval, hNker, (hcut W hW U).2]

/-- **Pairs over a framed piece.** The pairs of an ideal of the piece and a subspace between its
multiples of `x` and itself that cuts a member of `C` on the frame. -/
theorem isConstructible_and_chi_framedPairs (hf : f.Monic)
    {P : Set (Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ))} (hP : P ⊆ idealSubspaces f l)
    (hPc : IsConstructible (subspaceCoord '' P))
    {g : ((Fin (l + 1) × Fin f.natDegree) × (Fin (l + 1) × Fin f.natDegree) × Bool → ℝ) →
      Matrix (Fin (l + 1) × Fin f.natDegree) (Fin f.natDegree) ℂ}
    {φ : ((Fin (l + 1) × Fin f.natDegree) × (Fin (l + 1) × Fin f.natDegree) × Bool → ℝ) →
      Matrix (Fin f.natDegree) (Fin (l + 1) × Fin f.natDegree) ℂ}
    (hg : ∀ i j, IsRationalOn (fun x => g x i j) (subspaceCoord '' P))
    (hφ : ∀ i j, IsRationalOn (fun x => φ x i j) (subspaceCoord '' P))
    (hframe : ∀ W ∈ P, IdealFrame f l W (g (subspaceCoord W)) (φ (subspaceCoord W)) a η)
    {C : Set (Submodule ℂ (Fin f.natDegree → ℂ))} (hC : IsConstructible (subspaceCoord '' C))
    {c : ℕ} (hc : ∀ U ∈ C, finrank ℂ U = c) :
    IsConstructible (subspaceCoord '' {Q | ∃ W J, W ∈ P ∧
        W.map (mulX (l + 1) f.natDegree) ≤ J ∧ J ≤ W ∧
        J.comap (g (subspaceCoord W)).toLin' ∈ C ∧ Q = pairSubspace W J}) ∧
      subspaceChi {Q | ∃ W J, W ∈ P ∧ W.map (mulX (l + 1) f.natDegree) ≤ J ∧ J ≤ W ∧
        J.comap (g (subspaceCoord W)).toLin' ∈ C ∧ Q = pairSubspace W J} =
        subspaceChi P * subspaceChi C :=
  isConstructible_and_chi_fibredPairs (mulX (l + 1) f.natDegree) hPc hg hφ hC
    (m := (l + 1) * f.natDegree - l) (d := (l + 1) * f.natDegree - l + c - f.natDegree) (c := c)
    (fun W hW => Nat.eq_sub_of_add_eq (hP hW).2.2)
    (fun W hW U => (hframe W hW).comap_inf_comap (hP hW) U)
    (fun W hW _ => (hframe W hW).inf_comap_eq)
    (fun W hW U hU => by
      obtain ⟨h₁, h₂⟩ := (hframe W hW).comap_inf_comap (hP hW) U
      have h₃ := (hframe W hW).finrank_comap hf (hP hW) h₁ inf_le_left
      rw [h₂, hc U hU] at h₃
      have := (hP hW).2.2
      omega)
    (fun W hW J hJ hJW hJd => by
      have := (hframe W hW).finrank_comap hf (hP hW) hJ hJW
      have := (hP hW).2.2
      have := finrank_map_mulX_add hf (hP hW)
      omega)

end SkeinStructure.PlaneCurve

end
