/-
First-order deformations as common tangents of the framed Lagrangians.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.CleanIntersection
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.FramedTangents
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# Clean intersections and first-order deformations

A first-order deformation of a representation of the space gives a vector tangent to both framed
Lagrangians at the tuple of the representation.  So where the intersection is clean every
first-order deformation is tangent to the representation variety.  The group of the three-sphere is
trivial, so the two Lagrangians of its splitting of genus one meet in one point, transversally.

## Main results

* `FarTopology.SkeinFloer.IsCleanAt.tangentConeAt_inter`: tangents of a clean intersection.
* `FarTopology.SkeinFloer.mem_tangentConeAt_of_deformation`: deformations are common tangents.
* `FarTopology.SkeinFloer.mem_tangentConeAt_inter_of_isCleanAt`: clean points are regular.
* `FarTopology.SkeinFloer.transversal_framedPair_of_subsingleton`
* `FarTopology.SkeinFloer.transversal_framedPair_clifford`
-/

open Matrix CharacterVariety Filter Topology Set TrivSqZeroExt Manifold3

open scoped MatrixGroups DualNumber

noncomputable section

namespace FarTopology.SkeinFloer

/-- At a clean point the tangents of the intersection are the common tangents. -/
theorem IsCleanAt.tangentConeAt_inter {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : PairData V} {k : ℕ} {x : V} (hc : IsCleanAt L k x) :
    tangentConeAt ℂ (L.fst ∩ L.snd) x = tangentConeAt ℂ L.fst x ∩ tangentConeAt ℂ L.snd x := by
  refine Subset.antisymm (fun u hu => ⟨tangentConeAt_mono inter_subset_left hu,
    tangentConeAt_mono inter_subset_right hu⟩) fun u hu => ?_
  obtain ⟨-, φ, hφ, hφ0, -, hmem, htan⟩ := hc
  obtain ⟨s, rfl⟩ := htan u hu
  have hline : HasDerivAt (fun t : ℂ => t • s) s 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const s
  have h := mem_tangentConeAt_of_curve
    (((zero_smul ℂ s).symm ▸ hφ.differentiableAt.hasFDerivAt :
      HasFDerivAt φ (fderiv ℂ φ 0) ((0 : ℂ) • s)).comp_hasDerivAt (0 : ℂ) hline)
    (hline.continuousAt.tendsto.eventually ((zero_smul ℂ s).symm ▸ hmem))
  simpa [hφ0] using h

variable {g : ℕ}

open scoped Matrix.Norms.Operator in
/-- The values of the words at dual number points are tangent to the values of the words. -/
theorem mem_tangentConeAt_wordImage_of_dual (v : Fin g ⊕ Fin g → FreeGroup (Fin g))
    (Z : Fin g → SL(2, ℂ[ε])) {x δ : SurfaceTuple g}
    (hx : ∀ s, matrixAt x s = (FreeGroup.lift Z (v s)).1.map fst)
    (hδ : ∀ s, matrixAt δ s = (FreeGroup.lift Z (v s)).1.map snd) :
    δ ∈ tangentConeAt ℂ (wordImage v) x := by
  let y : Fin g → Fin 2 → Fin 2 → ℂ := fun j => Matrix.of.symm ((Z j).1.map fst)
  let a : Fin g → Fin 2 → Fin 2 → ℂ := fun j => Matrix.of.symm ((Z j).1.map snd)
  have hZ : ∀ j, (Z j).1 = (Matrix.of (y j)).map inl + (Matrix.of (a j)).map inr := fun j => by
    ext r c <;> simp [y, a]
  have hdet := fun j => (det_deformation (Matrix.of (y j)) (Matrix.of (a j))).symm.trans
    ((congrArg Matrix.det (hZ j)).symm.trans (Z j).2)
  have hy : ∀ j, (Matrix.of (y j)).det = 1 := fun j => by simpa using congrArg fst (hdet j)
  have ha : ∀ j, ((Matrix.of (y j)).adjugate * Matrix.of (a j)).trace = 0 := fun j => by
    simpa using congrArg snd (hdet j)
  choose D hD hDv using fun s =>
    exists_hasStrictFDerivAt_evalWord (v s).toWord fun j => Matrix.of (y j)
  have hval : ∀ s, (FreeGroup.lift Z (v s)).1 =
      (evalWord (v s).toWord fun j => Matrix.of (y j)).map inl +
        (D s fun j => Matrix.of (a j)).map inr := fun s => by
    rw [← hDv, ← funext hZ, evalWord_coe, FreeGroup.mk_toWord]
  let M : (Fin g → Fin 2 → Fin 2 → ℂ) ≃L[ℂ] (Fin g → Matrix (Fin 2) (Fin 2) ℂ) :=
    (LinearEquiv.piCongrRight fun _ : Fin g =>
      (Matrix.ofLinearEquiv ℂ : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℂ] _)).toContinuousLinearEquiv
  let N : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Fin 2 → Fin 2 → ℂ :=
    (Matrix.ofLinearEquiv ℂ).symm.toLinearMap.toContinuousLinearMap
  have hW : HasFDerivAt (wordMap v)
      (ContinuousLinearMap.pi fun s => N.comp ((D s).comp M.toContinuousLinearMap)) y :=
    hasFDerivAt_pi.2 fun s => by
      change HasFDerivAt (fun z => N (evalWord (v s).toWord (M z))) _ y
      exact N.hasFDerivAt.comp y
        (HasFDerivAt.comp (g := evalWord (v s).toWord) y (hD s).hasFDerivAt M.hasFDerivAt)
  have hline : HasDerivAt (fun t : ℂ => t • leftCoord y a) (leftCoord y a) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (leftCoord y a)
  have hcurve : HasDerivAt (fun t : ℂ => translate y (t • leftCoord y a)) a 0 := by
    have h := ((zero_smul ℂ (leftCoord y a)).symm ▸ hasFDerivAt_translate y :
      HasFDerivAt (translate y) (leftTangent y) ((0 : ℂ) • leftCoord y a)).comp_hasDerivAt
        (0 : ℂ) hline
    rwa [leftTangent_leftCoord hy ha] at h
  have hxy : x = wordMap v y := funext fun s => Matrix.of.injective <| (hx s).trans <| by
    rw [hval]
    ext r c
    simp [wordMap]
  have hδa : δ = fun s => N (D s (M a)) := funext fun s => Matrix.of.injective <| (hδ s).trans <| by
    rw [hval]
    ext r c
    simp [N, M]
    rfl
  have h := mem_tangentConeAt_of_curve (S := wordImage v)
    (hW.comp_hasDerivAt_of_eq (0 : ℂ) hcurve (by simp))
    ((eventually_det_translate (y := fun _ : ℂ => y) (a := fun t : ℂ => t • leftCoord y a)
      hline.continuousAt (zero_smul ℂ _) (Eventually.of_forall fun _ => hy)).mono
        fun t ht => mem_image_of_mem _ ht)
  rw [Function.comp_apply, zero_smul, translate_zero, ← hxy] at h
  rw [hδa]
  exact h

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}
  (μ : SplittingMarking g U₀ U₁)

omit [T2Space Y] in
/-- **A first-order deformation of a representation is tangent to both Lagrangians.** -/
theorem mem_tangentConeAt_of_deformation (σ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ[ε]))
    {x δ : SurfaceTuple g} (hx : ∀ s, matrixAt x s = (σ (μ.spaceGenerator s)).1.map fst)
    (hδ : ∀ s, matrixAt δ s = (σ (μ.spaceGenerator s)).1.map snd) :
    δ ∈ tangentConeAt ℂ μ.framedPair.fst x ∩ tangentConeAt ℂ μ.framedPair.snd x := by
  let ψ₀ : FreeGroup (Fin g) →* SL(2, ℂ[ε]) :=
    (σ.comp (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U₀, Y))
      ⟨μ.base.1, μ.base.2.1⟩)).comp μ.fstIso.symm.toMonoidHom
  let ψ₁ : FreeGroup (Fin g) →* SL(2, ℂ[ε]) :=
    (σ.comp (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U₁, Y))
      ⟨μ.base.1, μ.base.2.2⟩)).comp μ.sndIso.symm.toMonoidHom
  have h₀ : ∀ s, FreeGroup.lift (fun j => ψ₀ (FreeGroup.of j)) (μ.fstImage s) =
      σ (μ.spaceGenerator s) := fun s => by
    rw [show FreeGroup.lift (fun j => ψ₀ (FreeGroup.of j)) = ψ₀ from
      FreeGroup.ext_hom _ _ fun j => by simp]
    simp only [ψ₀, SplittingMarking.fstImage, SplittingMarking.spaceGenerator,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact congrArg σ (Splitting.map_surfaceToFst μ.base _)
  have h₁ : ∀ s, FreeGroup.lift (fun j => ψ₁ (FreeGroup.of j)) (μ.sndImage s) =
      σ (μ.spaceGenerator s) := fun s => by
    rw [show FreeGroup.lift (fun j => ψ₁ (FreeGroup.of j)) = ψ₁ from
      FreeGroup.ext_hom _ _ fun j => by simp]
    simp only [ψ₁, SplittingMarking.sndImage, SplittingMarking.spaceGenerator,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact congrArg σ (Splitting.map_surfaceToSnd μ.base _)
  rw [μ.fst_eq_wordImage, μ.snd_eq_wordImage]
  exact ⟨mem_tangentConeAt_wordImage_of_dual _ _ (fun s => by rw [hx, h₀])
      (fun s => by rw [hδ, h₀]),
    mem_tangentConeAt_wordImage_of_dual _ _ (fun s => by rw [hx, h₁])
      (fun s => by rw [hδ, h₁])⟩

omit [T2Space Y] in
/-- **A clean point is regular**: every first-order deformation of its representation is tangent
to the intersection, which is the representation variety. -/
theorem mem_tangentConeAt_inter_of_isCleanAt {k : ℕ}
    {x δ : SurfaceTuple g} (hc : IsCleanAt μ.framedPair k x)
    (σ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ[ε]))
    (hx : ∀ s, matrixAt x s = (σ (μ.spaceGenerator s)).1.map fst)
    (hδ : ∀ s, matrixAt δ s = (σ (μ.spaceGenerator s)).1.map snd) :
    δ ∈ tangentConeAt ℂ (μ.framedPair.fst ∩ μ.framedPair.snd) x :=
  hc.tangentConeAt_inter ▸ mem_tangentConeAt_of_deformation μ σ hx hδ

/-- **When the group of the space is trivial the Lagrangians meet in one point, transversally.** -/
theorem transversal_framedPair_of_subsingleton (h : IsHeegaardSplitting g U₀ U₁)
    [Subsingleton (FundamentalGroup Y μ.base.1)] :
    μ.framedPair.fst ∩ μ.framedPair.snd = {fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)} ∧
      tangentConeAt ℂ μ.framedPair.fst (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∩
        tangentConeAt ℂ μ.framedPair.snd (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = {0} ∧
      IsCleanAt μ.framedPair 0 fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  set x₀ : SurfaceTuple g := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)
  set η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ) := 1
  have hx : ∀ s, matrixAt x₀ s = (η (μ.spaceGenerator s)).1 := fun _ => rfl
  have hrig : ∀ σ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ[ε]),
      (∀ γ, (σ γ).1.map fst = (η γ).1) →
        ∃ A : Matrix (Fin 2) (Fin 2) ℂ, ∀ γ, (σ γ).1.map snd = A * (η γ).1 - (η γ).1 * A :=
    fun σ _ => ⟨0, fun γ => by
      rw [Subsingleton.elim γ 1, map_one]
      ext r c
      simp [Matrix.one_apply, apply_ite snd]⟩
  refine ⟨Subset.antisymm (fun z hz => ?_)
    (singleton_subset_iff.2 (mem_inter_of_rep h μ η hx)), ?_, ?_⟩
  · let _ := repTopology (FundamentalGroup Y μ.base.1)
    obtain ⟨-, e, he⟩ := exists_homeomorph_intersection μ h
    obtain ⟨ρ, hρ⟩ := e.surjective ⟨z, hz⟩
    refine funext fun s => Matrix.of.injective ?_
    refine ((congrArg (fun w : μ.framedPair.intersection => matrixAt w.1 s) hρ).symm.trans
      (he ρ s)).trans ?_
    rw [Subsingleton.elim (Splitting.surfaceToSpace U₀ U₁ μ.base _) 1, map_one]
    rfl
  · refine Subset.antisymm (fun δ hδ => ?_) (singleton_subset_iff.2
      (mem_tangentConeAt_of_deformation μ 1 (fun s => ?_) fun s => ?_))
    · obtain ⟨A, hA⟩ := exists_commutator_eq_of_mem_tangentCones h μ η hrig hx hδ.1 hδ.2
      refine funext fun s => Matrix.of.injective ((hA s).trans ?_)
      rw [hx]
      simp [η]
    · rw [MonoidHom.one_apply]
      ext r c
      show (1 : Matrix (Fin 2) (Fin 2) ℂ) r c = _
      simp [Matrix.one_apply, apply_ite fst]
    · rw [MonoidHom.one_apply]
      ext r c
      show (0 : ℂ) = _
      simp [Matrix.one_apply, apply_ite snd]
  · have h0 : Module.finrank ℂ (LinearMap.range (commutatorMap η)) = 0 := by
      rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      exact LinearMap.ext fun A => funext fun γ => by simp [commutatorMap_apply, η]
    exact h0 ▸ isCleanAt_framedPair h μ η hrig hx

/-- **The Lagrangians of the three-sphere meet transversally in one point**, for every marking of
its splitting of genus one. -/
theorem transversal_framedPair_clifford (μ : SplittingMarking 1
    {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
    {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) :
    μ.framedPair.fst ∩ μ.framedPair.snd = {fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)} ∧
      tangentConeAt ℂ μ.framedPair.fst (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∩
        tangentConeAt ℂ μ.framedPair.snd (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = {0} ∧
      IsCleanAt μ.framedPair 0 fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨f, -⟩ := exists_homeomorph_sphere_complexSphere
  have := f.symm.toHomotopyEquiv.simplyConnectedSpace
  exact transversal_framedPair_of_subsingleton μ isHeegaardSplitting_clifford

end FarTopology.SkeinFloer
