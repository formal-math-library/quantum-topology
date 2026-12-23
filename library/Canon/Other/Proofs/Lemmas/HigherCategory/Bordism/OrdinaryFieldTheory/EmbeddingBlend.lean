import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ThickeningFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductEnded
import Canon.Other.Proofs.Lemmas.Manifold.ImmersionDifferential

/-!
# Blending families of embeddings of a closed manifold

Two families of embeddings of a closed manifold over a simplex are interpolated linearly, a
multiple of a fixed embedding being written into fresh coordinates: where that multiple is not zero
the blend is an embedding whatever the two families are.

## Main definitions

* `Canon.Bordism.blendCoords`: the blend of two points.

## Main results

* `Canon.Bordism.IsEmbeddingFamily.of_isSmoothEmbedding`: a single embedding is a family.
* `Canon.Bordism.IsEmbeddingFamily.blend`: the blend of two families is a family.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Bordism

variable {d l : ℕ} {M : ClosedManifold d}

/-- The coordinates of the extension by zero of a smooth map are smooth. -/
theorem contMDiff_extendByZero {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {N : ℕ} {F : X → Fin N → ℝ} (hF : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ F) (j : ℕ) :
    ContMDiff I 𝓘(ℝ) ∞ fun z ↦ extendByZero (F z) j := by
  by_cases hj : j < N
  · exact (contMDiff_pi_space.1 hF ⟨j, hj⟩).congr fun z ↦ by simp [extendByZero, hj]
  · exact contMDiff_const.congr fun z ↦ by simp [extendByZero, hj]; rfl

namespace IsEmbeddingFamily

variable {f g : TopologicalSimplex l → M.carrier → ℕ → ℝ} {e : M.carrier → ℕ → ℝ}

/-- The parameters may be taken in any finite-dimensional space. -/
theorem of_smooth {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {R : ℕ} (F : Q × M.carrier → Fin R → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Q).prod (𝓡 d)) 𝓘(ℝ, Fin R → ℝ) ∞ F)
    (φ : TopologicalSimplex l → Q) (hφ : Continuous φ)
    (hf : ∀ s x, f s x = extendByZero (F (φ s, x))) (hinj : ∀ s, Injective fun x ↦ F (φ s, x))
    (hd : ∀ s x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin R → ℝ) (fun x ↦ F (φ s, x)) x)) :
    IsEmbeddingFamily f := by
  let A : Q ≃L[ℝ] (Fin (Module.finrank ℝ Q) → ℝ) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp)).toContinuousLinearEquiv
  refine ⟨Module.finrank ℝ Q, R, fun z ↦ F (A.symm z.1, z.2), A ∘ φ,
    hF.comp ((A.symm.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    A.continuous.comp hφ, fun s x ↦ ?_, fun s ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · simpa using hf s x
  · simpa using hinj s
  · show Injective (mfderiv (𝓡 d) _ (fun x ↦ F (A.symm (A (φ s)), x)) x)
    rw [A.symm_apply_apply]
    exact hd s x

/-- A smooth embedding in some `ℝ^N`, at every point of the simplex. -/
theorem of_isSmoothEmbedding
    (h : ∃ N : ℕ, (∀ x j, N ≤ j → e x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ fun x (j : Fin N) ↦ e x j) :
    IsEmbeddingFamily fun _ : TopologicalSimplex l ↦ e := by
  obtain ⟨N, hN, he⟩ := h
  refine ⟨0, N, fun z j ↦ e z.2 j, fun _ ↦ 0, he.contMDiff.comp contMDiff_snd, continuous_const,
    fun s x ↦ funext fun j ↦ ?_, fun s ↦ ⟨he.isEmbedding.injective, fun x ↦
      Canon.Manifold.injective_mfderiv_of_isImmersionAt (he.isImmersion.isImmersionAt x)
        (by simp)⟩⟩
  by_cases hj : j < N
  · simp [extendByZero, hj]
  · simp [extendByZero, hj, hN x j (not_lt.1 hj)]

/-- The members are injective. -/
theorem injective (hf : IsEmbeddingFamily f) (s : TopologicalSimplex l) : Injective (f s) := by
  obtain ⟨q, R, F, φ, -, -, hval, hemb⟩ := hf
  intro x y hxy
  rw [hval, hval] at hxy
  exact (hemb s).1 (extendByZero_injective hxy)

/-- A family whose values lie in `ℝ^R` is one into `ℝ^R`. -/
theorem exists_smooth_le (hf : IsEmbeddingFamily f) {R : ℕ}
    (hR : ∀ s x j, R ≤ j → f s x j = 0) :
    ∃ (q : ℕ) (F : (Fin q → ℝ) × M.carrier → Fin R → ℝ) (φ : TopologicalSimplex l → Fin q → ℝ),
      ContMDiff (𝓘(ℝ, Fin q → ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin R → ℝ) ∞ F ∧ Continuous φ ∧
        (∀ s x, f s x = extendByZero (F (φ s, x))) ∧
        ∀ s x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin R → ℝ) (fun x ↦ F (φ s, x)) x) := by
  obtain ⟨q, R₀, F, φ, hF, hφ, heq, hemb⟩ := hf
  let G : (Fin q → ℝ) × M.carrier → Fin R → ℝ := fun z j ↦ extendByZero (F z) j
  have hG : ContMDiff (𝓘(ℝ, Fin q → ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin R → ℝ) ∞ G :=
    contMDiff_pi_space.2 fun j ↦ contMDiff_extendByZero hF j
  have hval : ∀ s x, f s x = extendByZero (G (φ s, x)) := fun s x ↦ funext fun j ↦ by
    by_cases hj : j < R
    · simp [G, heq, extendByZero, hj]
    · rw [hR s x j (not_lt.1 hj)]
      simp [extendByZero, hj]
  refine ⟨q, G, φ, hG, hφ, hval, fun s x ↦ injective_mfderiv_of_comp
    (((hG.comp (contMDiff_const.prodMk contMDiff_id)) x).mdifferentiableAt (by simp))
    (φ := fun (y : Fin R → ℝ) (i : Fin R₀) ↦ if h : (i : ℕ) < R then y ⟨i, h⟩ else 0)
    (differentiableAt_pi.2 fun i ↦ by split_ifs <;> fun_prop)
    (Eventually.of_forall fun y ↦ funext fun i ↦ ?_) ((hemb s).2 x)⟩
  have h₁ : f s y i = F (φ s, y) i := by simp [heq, extendByZero]
  have h₂ := congrFun (hval s y) (i : ℕ)
  rw [h₁] at h₂
  exact h₂.symm

end IsEmbeddingFamily

/-- The point a proportion `a` of the way from `u` to `v` in the first `R` coordinates, followed by
`w` times `J`. -/
def blendCoords (R : ℕ) (a w : ℝ) (u v J : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < R then u j + a * (v j - u j) else w * J (j - R)

/-- A blend of weight zero at the first position, or of equal positions, is the first position. -/
theorem blendCoords_left {R : ℕ} {a w : ℝ} {u v : ℕ → ℝ} (J : ℕ → ℝ) (hw : w = 0)
    (hu : ∀ j, R ≤ j → u j = 0) (h : a = 0 ∨ u = v) : blendCoords R a w u v J = u := by
  funext j
  by_cases hj : j < R
  · rcases h with rfl | rfl <;> simp [blendCoords, hj]
  · simp [blendCoords, hj, hw, hu j (not_lt.1 hj)]

/-- A blend of weight zero at the second position is the second position. -/
theorem blendCoords_right {R : ℕ} {a w : ℝ} {u v : ℕ → ℝ} (J : ℕ → ℝ) (hw : w = 0)
    (hv : ∀ j, R ≤ j → v j = 0) (h : a = 1) : blendCoords R a w u v J = v := by
  funext j
  by_cases hj : j < R
  · simp [blendCoords, hj, h]
  · simp [blendCoords, hj, hw, hv j (not_lt.1 hj)]

/-- The blend of two families, with a multiple of a fixed embedding in fresh coordinates, is a
family if, where the multiple vanishes, it is one of the two. -/
theorem IsEmbeddingFamily.blend {f g : TopologicalSimplex l → M.carrier → ℕ → ℝ}
    {e : M.carrier → ℕ → ℝ} (hf : IsEmbeddingFamily f) (hg : IsEmbeddingFamily g)
    (he : IsEmbeddingFamily fun _ : TopologicalSimplex l ↦ e) {a w : TopologicalSimplex l → ℝ}
    (ha : Continuous a) (hwc : Continuous w) (h : ∀ s, w s = 0 → a s = 0 ∨ a s = 1 ∨ f s = g s)
    {R : ℕ} (hzf : ∀ s x j, R ≤ j → f s x j = 0) (hzg : ∀ s x j, R ≤ j → g s x j = 0) :
    IsEmbeddingFamily fun s x ↦ blendCoords R (a s) (w s) (f s x) (g s x) (e x) := by
  have hif := hf.injective
  have hig := hg.injective
  have hie := he.injective
  obtain ⟨qe, K, Fe, φe, hFe, hφe, heqe, hemb⟩ := he
  obtain ⟨qf, Ff, φf, hFf, hφf, heqf, hdf⟩ := hf.exists_smooth_le hzf
  obtain ⟨qg, Fg, φg, hFg, hφg, heqg, hdg⟩ := hg.exists_smooth_le hzg
  let G : (((Fin qf → ℝ) × (Fin qg → ℝ) × (Fin qe → ℝ)) × ℝ × ℝ) × M.carrier →
      Fin (R + K) → ℝ := fun z j ↦
    blendCoords R z.1.2.1 z.1.2.2 (extendByZero (Ff (z.1.1.1, z.2)))
      (extendByZero (Fg (z.1.1.2.1, z.2))) (extendByZero (Fe (z.1.1.2.2, z.2))) j
  let ψ : TopologicalSimplex l → ((Fin qf → ℝ) × (Fin qg → ℝ) × (Fin qe → ℝ)) × ℝ × ℝ :=
    fun s ↦ ((φf s, φg s, φe s), a s, w s)
  have hG : ContMDiff (𝓘(ℝ, ((Fin qf → ℝ) × (Fin qg → ℝ) × (Fin qe → ℝ)) × ℝ × ℝ).prod (𝓡 d))
      𝓘(ℝ, Fin (R + K) → ℝ) ∞ G := by
    have hcoord := fun {q N : ℕ} {F : (Fin q → ℝ) × M.carrier → Fin N → ℝ}
      (hF : ContMDiff (𝓘(ℝ, Fin q → ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin N → ℝ) ∞ F) (j : ℕ) ↦
        contMDiff_extendByZero hF j
    have hproj : ∀ {q : ℕ} (L : ((Fin qf → ℝ) × (Fin qg → ℝ) × (Fin qe → ℝ)) × ℝ × ℝ →L[ℝ]
        (Fin q → ℝ)), ContMDiff
        (𝓘(ℝ, ((Fin qf → ℝ) × (Fin qg → ℝ) × (Fin qe → ℝ)) × ℝ × ℝ).prod (𝓡 d))
        (𝓘(ℝ, Fin q → ℝ).prod (𝓡 d)) ∞
        fun z : (((Fin qf → ℝ) × (Fin qg → ℝ) × (Fin qe → ℝ)) × ℝ × ℝ) × M.carrier ↦
          (L z.1, z.2) :=
      fun L ↦ (L.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    let P := ContinuousLinearMap.fst ℝ ((Fin qf → ℝ) × (Fin qg → ℝ) × (Fin qe → ℝ)) (ℝ × ℝ)
    have hu := fun j ↦ (hcoord hFf j).comp (hproj ((ContinuousLinearMap.fst ℝ _ _).comp P))
    have hv := fun j ↦ (hcoord hFg j).comp (hproj (((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _)).comp P))
    have hJ := fun j ↦ (hcoord hFe j).comp (hproj (((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _)).comp P))
    have hA := (contDiff_fst.comp contDiff_snd :
      ContDiff ℝ ∞ fun z : ((Fin qf → ℝ) × (Fin qg → ℝ) × (Fin qe → ℝ)) × ℝ × ℝ ↦ z.2.1)
      |>.contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, _)) (J := 𝓡 d) (N := M.carrier))
    have hB := (contDiff_snd.comp contDiff_snd :
      ContDiff ℝ ∞ fun z : ((Fin qf → ℝ) × (Fin qg → ℝ) × (Fin qe → ℝ)) × ℝ × ℝ ↦ z.2.2)
      |>.contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, _)) (J := 𝓡 d) (N := M.carrier))
    refine contMDiff_pi_space.2 fun j ↦ ?_
    by_cases hj : (j : ℕ) < R
    · refine ((hu j).add (hA.smul
        ((contDiff_fst.sub contDiff_snd : ContDiff ℝ ∞ fun y : ℝ × ℝ ↦ y.1 - y.2).contMDiff.comp
          ((hv j).prodMk_space (hu j))))).congr fun z ↦ ?_
      simp only [G, blendCoords, hj, if_true]
      rfl
    · refine (hB.smul (hJ (j - R))).congr fun z ↦ ?_
      simp only [G, blendCoords, hj, if_false]
      rfl
  have hval : ∀ s x, blendCoords R (a s) (w s) (f s x) (g s x) (e x) =
      extendByZero (G (ψ s, x)) := fun s x ↦ funext fun j ↦ by
    by_cases hj : j < R + K
    · simp only [extendByZero, hj, dif_pos]
      simp only [G, ψ, heqf, heqg, (heqe s x : e x = _)]
    · have hjK : ¬ (j - R < K) := by omega
      simp [extendByZero, hj, blendCoords, show ¬ j < R by omega, heqe s, hjK]
  refine of_smooth G hG ψ ((hφf.prodMk (hφg.prodMk hφe)).prodMk (ha.prodMk hwc)) hval
    (fun s x y hxy ↦ ?_) fun s x ↦ ?_
  · replace hxy : blendCoords R (a s) (w s) (f s x) (g s x) (e x) =
        blendCoords R (a s) (w s) (f s y) (g s y) (e y) := by
      rw [hval, hval]; exact congrArg extendByZero hxy
    by_cases hw : w s = 0
    · rcases h s hw with ha | ha | ha
      · rw [blendCoords_left _ hw (hzf s x) (.inl ha),
          blendCoords_left _ hw (hzf s y) (.inl ha)] at hxy
        exact hif s hxy
      · rw [blendCoords_right _ hw (hzg s x) ha, blendCoords_right _ hw (hzg s y) ha] at hxy
        exact hig s hxy
      · rw [blendCoords_left _ hw (hzf s x) (.inr (congrFun ha x)),
          blendCoords_left _ hw (hzf s y) (.inr (congrFun ha y))] at hxy
        exact hif s hxy
    · refine hie s (funext fun i ↦ mul_left_cancel₀ hw ?_)
      simpa [blendCoords] using congrFun hxy (R + i)
  · have hm := (hG.comp (contMDiff_const (c := ψ s) |>.prodMk contMDiff_id) x).mdifferentiableAt
      (by simp)
    by_cases hw : w s = 0
    · rcases h s hw with ha | ha | ha
      · refine injective_mfderiv_of_comp hm (g := fun x ↦ Ff (φf s, x))
          (φ := fun y i ↦ y (Fin.castAdd K i)) (by fun_prop) (Eventually.of_forall fun y ↦
            funext fun i ↦ ?_) (hdf s x)
        simp [G, ψ, blendCoords, ha, extendByZero]
      · refine injective_mfderiv_of_comp hm (g := fun x ↦ Fg (φg s, x))
          (φ := fun y i ↦ y (Fin.castAdd K i)) (by fun_prop) (Eventually.of_forall fun y ↦
            funext fun i ↦ ?_) (hdg s x)
        simp [G, ψ, blendCoords, ha, extendByZero]
      · refine injective_mfderiv_of_comp hm (g := fun x ↦ Ff (φf s, x))
          (φ := fun y i ↦ y (Fin.castAdd K i)) (by fun_prop) (Eventually.of_forall fun y ↦
            funext fun i ↦ ?_) (hdf s x)
        have : extendByZero (Ff (φf s, y)) = extendByZero (Fg (φg s, y)) :=
          (heqf s y).symm.trans ((congrFun ha y).trans (heqg s y))
        have hi : Ff (φf s, y) i = Fg (φg s, y) i := congrFun (extendByZero_injective this) i
        simp [G, ψ, blendCoords, hi, extendByZero]
    · refine injective_mfderiv_of_comp hm (g := fun x ↦ Fe (φe s, x))
        (φ := fun y i ↦ (w s)⁻¹ * y (Fin.natAdd R i)) (by fun_prop) (Eventually.of_forall fun y ↦
          funext fun i ↦ ?_) ((hemb s).2 x)
      simp [G, ψ, blendCoords, hw, extendByZero]

end Canon.Bordism
