import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Composition
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementPaths
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.TriangleClass
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalHomotopy

/-!
# Elements of composite bordisms

Two straight embeddings glued give an element over every grid whose intervals lie in the product
ends or about the middle time, where the time moves along the seam. On a grid which ends shortly
after the middle time it is the element of the first embedding, on one which begins shortly before
it that of the second: so over three intervals it is a triangle on the elements of the two parts,
its long side being an element of the composite.

## Main results

* `Canon.Bordism.IsStraight.isElementData_comp`.
* `Canon.Bordism.elementFamily_compEmbedding_eq_left`,
  `Canon.Bordism.elementFamily_compEmbedding_eq_right`.
* `Canon.Bordism.IsStraight.imageEdge_comp`: the class of an element of the composite is the
  composite of the classes of elements of the parts.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold (halfLineCoord halfLineMk)

variable {d l : ℕ} {k : Fin 1 → ℕ} {M N P : ClosedManifold d} {W : UnorientedBordism M N}
  {V : UnorientedBordism N P} {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ}
  {e₂ : P.carrier → ℕ → ℝ} {c₀ c₁ c₂ η η' : ℝ} {ι : W.carrier → (ℕ → ℝ) × ℝ}
  {κ : V.carrier → (ℕ → ℝ) × ℝ}

namespace IsStraight

variable (hι : IsStraight W e₀ e₁ c₀ c₁ η ι) (hκ : IsStraight V e₁ e₂ c₁ c₂ η' κ)

/-- A point of the composite with time near the middle lies on the seam. -/
theorem exists_seam_eq (z : (W.gluing V).Space)
    (h : |(compEmbedding hι.toIsProductEnded hκ.toIsProductEnded z).2 - c₁| < min η η') :
    ∃ y t, (W.gluing V).seam (y, t) = z ∧ |t| < min η η' := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  rcases (W.gluing V).exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨v, rfl⟩
  · rw [compEmbedding_inl] at h₁ h₂
    obtain ⟨y, hy⟩ := hι.slice_out w (by linarith [min_le_left η η'])
    have hle := (hι.time_mem w).2
    have hw : w = W.outCollar (y, halfLineMk (c₁ - (ι w).2)) := hι.injective (by
      rw [hι.straight_out _ (by simp [hle]; linarith [min_le_left η η'])]
      simp [hle, hy])
    refine ⟨y, (ι w).2 - c₁, ?_, abs_lt.2 ⟨h₁, h₂⟩⟩
    rw [(W.gluing V).seam_of_nonpos (by simpa using hle), neg_sub]
    exact congrArg _ hw.symm
  · rw [compEmbedding_inr] at h₁ h₂
    obtain ⟨y, hy⟩ := hκ.slice_in v (by linarith [min_le_right η η'])
    have hle := (hκ.time_mem v).1
    have hv : v = V.inCollar (y, halfLineMk ((κ v).2 - c₁)) := hκ.injective (by
      rw [hκ.straight_in _ (by simp [hle]; linarith [min_le_right η η'])]
      simp [hle, hy])
    refine ⟨y, (κ v).2 - c₁, ?_, abs_lt.2 ⟨h₁, h₂⟩⟩
    rw [(W.gluing V).seam_of_nonneg (by simpa using hle)]
    exact congrArg _ hv.symm

/-- Near the middle time the time has nonzero differential. -/
theorem mfderiv_time_compEmbedding_ne_zero (z : (W.comp V).carrier)
    (h : |(compEmbedding hι.toIsProductEnded hκ.toIsProductEnded z).2 - c₁| < min η η') :
    mfderiv (collarModel d) 𝓘(ℝ, ℝ)
      (fun v ↦ (compEmbedding hι.toIsProductEnded hκ.toIsProductEnded v).2) z ≠ 0 := by
  obtain ⟨R, hR⟩ := (hι.comp hκ).exists_immersed
  obtain ⟨y, t, rfl, ht⟩ := hι.exists_seam_eq hκ z h
  set T : (W.gluing V).Space → ℝ :=
    fun v ↦ (compEmbedding hι.toIsProductEnded hκ.toIsProductEnded v).2
  have hT : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ T :=
    ((contMDiff_prod_module_iff _).1 hR.contMDiff).2
  have hev : T ∘ (W.gluing V).seam =ᶠ[𝓝 (y, t)] fun p ↦ c₁ + p.2 := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
      (show |((y, t) : N.carrier × ℝ).2| < min η η' from ht)] with p hp
    exact congrArg Prod.snd (hι.compEmbedding_seam hκ p.1 hp)
  have hd : HasMFDerivAt ((𝓡 d).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : N.carrier × ℝ ↦ c₁ + p.2) (y, t)
      ((ContinuousLinearMap.id ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) :=
    (((hasFDerivAt_id t).const_add c₁).hasMFDerivAt).comp (y, t) (hasMFDerivAt_snd (y, t))
  intro h0
  have hcomp := mfderiv_comp (y, t) ((hT _).mdifferentiableAt (by simp))
    (((W.gluing V).isLocalDiffeomorph_seam (y, t)).mdifferentiableAt (I := (𝓡 d).prod 𝓘(ℝ, ℝ))
      (by simp))
  rw [hev.mfderiv_eq, hd.mfderiv, show mfderiv (collarModel d) 𝓘(ℝ, ℝ) T
    ((W.gluing V).seam (y, t)) = 0 from h0, ContinuousLinearMap.zero_comp] at hcomp
  exact one_ne_zero (α := ℝ) (DFunLike.congr_fun hcomp ((0, 1) : EuclideanSpace ℝ (Fin d) × ℝ))

/-- The composite is an element over every grid whose intervals lie in its product ends or about
its middle time. -/
theorem isElementData_comp {I : IntervalGrid k l} {δ : ℝ} (hδ : δ = min η η')
    (hI : ∀ s j, (I 0).hi j s < c₀ + δ ∨ (c₁ - δ < (I 0).lo j s ∧ (I 0).hi j s < c₁ + δ) ∨
      c₂ - δ < (I 0).lo j s) :
    IsElementData (W.comp V) I (fun _ ↦ e₀) (fun _ ↦ e₂) (fun _ ↦ c₀) (fun _ ↦ c₂) δ
      (fun _ ↦ compEmbedding hι.toIsProductEnded hκ.toIsProductEnded) := by
  subst hδ
  obtain ⟨R, hR⟩ := (hι.comp hκ).exists_immersed
  refine ⟨isSimplexFamily_const hR, continuous_const, continuous_const,
    fun _ ↦ (hι.comp hκ).toIsProductEnded, fun s w j hj ha hb ↦ ?_⟩
  refine hι.mfderiv_time_compEmbedding_ne_zero hκ w ?_
  rw [abs_lt]
  rcases hI s j with h | ⟨h, h'⟩ | h
  · linarith [hj.2]
  · exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  · linarith [hj.1]

end IsStraight

variable (hι : IsProductEnded W e₀ e₁ c₀ c₁ η ι) (hκ : IsProductEnded V e₁ e₂ c₁ c₂ η' κ)
  {I : IntervalGrid k l} {δ : ℝ}

/-- On a grid ending before the middle product ends, the composite's element is the first one's. -/
theorem elementFamily_compEmbedding_eq_left
    (h : IsElementData (W.comp V) I (fun _ ↦ e₀) (fun _ ↦ e₂) (fun _ ↦ c₀) (fun _ ↦ c₂) δ
      (fun _ ↦ compEmbedding hι hκ))
    (h' : IsElementData W I (fun _ ↦ e₀) (fun _ ↦ e₁) (fun _ ↦ c₀) (fun _ ↦ c₁) η (fun _ ↦ ι))
    (hI : ∀ s, (I 0).hi (Fin.last (k 0)) s ≤ c₁ + η') :
    elementFamily h = elementFamily h' := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ and_congr_right fun hp ↦ ?_)
  have ht : p.1.2 0 < c₁ + η' := (hp 0).2.trans_le (hI p.2)
  exact ⟨fun hq ↦ ((extendedImage_compEmbedding_inter_lt hι hκ).le ⟨hq, ht⟩).1,
    fun hq ↦ ((extendedImage_compEmbedding_inter_lt hι hκ).ge ⟨hq, ht⟩).1⟩

/-- On a grid starting after the middle product begins, the composite's element is the second
one's. -/
theorem elementFamily_compEmbedding_eq_right
    (h : IsElementData (W.comp V) I (fun _ ↦ e₀) (fun _ ↦ e₂) (fun _ ↦ c₀) (fun _ ↦ c₂) δ
      (fun _ ↦ compEmbedding hι hκ))
    (h' : IsElementData V I (fun _ ↦ e₁) (fun _ ↦ e₂) (fun _ ↦ c₁) (fun _ ↦ c₂) η' (fun _ ↦ κ))
    (hI : ∀ s, c₁ - η ≤ (I 0).lo 0 s) :
    elementFamily h = elementFamily h' := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ and_congr_right fun hp ↦ ?_)
  have ht : c₁ - η < p.1.2 0 := (hI p.2).trans_lt (hp 0).1
  exact ⟨fun hq ↦ ((extendedImage_compEmbedding_inter_gt hι hκ).le ⟨hq, ht⟩).1,
    fun hq ↦ ((extendedImage_compEmbedding_inter_gt hι hκ).ge ⟨hq, ht⟩).1⟩

/-- Over three intervals, the first in the first product end, the second about the middle time and
the third in the last product end, the composite gives a triangle: in the homotopy category the
class of its long side is the composite of the classes of the elements of the two parts. -/
theorem IsStraight.imageEdge_comp {Y : SimplicialSpace} {hY : Y.IsSegalSpace}
    (F : (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1) ⟶ Y)
    (hι : IsStraight W e₀ e₁ c₀ c₁ η ι) (hκ : IsStraight V e₁ e₂ c₁ c₂ η' κ)
    {I : IntervalGrid _ 0}
    (hI : ∀ s, (I 0).hi 0 s < c₀ + min η η' ∧ c₁ - min η η' < (I 0).lo 1 s ∧
      (I 0).hi 1 s < c₁ + min η η' ∧ c₂ - min η η' < (I 0).lo 2 s)
    (h₂ : IsElementData W (I.reindex (stepMap (SimplexCategory.δ (2 : Fin 3))) (𝟙 ⦋0⦌))
      (fun _ ↦ e₀) (fun _ ↦ e₁) (fun _ ↦ c₀) (fun _ ↦ c₁) η (fun _ ↦ ι))
    (h₀ : IsElementData V (I.reindex (stepMap (SimplexCategory.δ (0 : Fin 3))) (𝟙 ⦋0⦌))
      (fun _ ↦ e₁) (fun _ ↦ e₂) (fun _ ↦ c₁) (fun _ ↦ c₂) η' (fun _ ↦ κ))
    (h₁ : IsElementData (W.comp V)
      (I.reindex (stepMap (SimplexCategory.δ (1 : Fin 3))) (𝟙 ⦋0⦌)) (fun _ ↦ e₀) (fun _ ↦ e₂)
      (fun _ ↦ c₀) (fun _ ↦ c₂) (min η η')
      (fun _ ↦ compEmbedding hι.toIsProductEnded hκ.toIsProductEnded)) :
    let P := (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)
    ∃ e e' e'',
      SimplicialSpace.HomotopyCategory.imageEdge hY F (show (P _⦋1⦌) _⦋0⦌ from elementFamily h₂) ≫
        eqToHom e ≫ SimplicialSpace.HomotopyCategory.imageEdge hY F
          (show (P _⦋1⦌) _⦋0⦌ from elementFamily h₀) =
      eqToHom e' ≫ SimplicialSpace.HomotopyCategory.imageEdge hY F
          (show (P _⦋1⦌) _⦋0⦌ from elementFamily h₁) ≫ eqToHom e'' := by
  intro P
  have h : IsElementData (W.comp V) I (fun _ ↦ e₀) (fun _ ↦ e₂) (fun _ ↦ c₀) (fun _ ↦ c₂)
      (min η η') (fun _ ↦ compEmbedding hι.toIsProductEnded hκ.toIsProductEnded) :=
    hι.isElementData_comp hκ rfl fun s ↦ show ∀ j : Fin 3, _ from
      Fin.forall_fin_succ.2 ⟨.inl (hI s).1, Fin.forall_fin_two.2
        ⟨.inr (.inl ⟨(hI s).2.1, (hI s).2.2.1⟩), .inr (.inr (hI s).2.2.2)⟩⟩
  have key : ∀ (T₂ T₀ T₁ : (P _⦋1⦌) _⦋0⦌) (τ : (P _⦋2⦌) _⦋0⦌),
      (P.map (SimplexCategory.δ (2 : Fin 3)).op).app _ τ = T₂ →
      (P.map (SimplexCategory.δ (0 : Fin 3)).op).app _ τ = T₀ →
      (P.map (SimplexCategory.δ (1 : Fin 3)).op).app _ τ = T₁ → ∃ e e' e'',
      SimplicialSpace.HomotopyCategory.imageEdge hY F T₂ ≫ eqToHom e ≫
          SimplicialSpace.HomotopyCategory.imageEdge hY F T₀ =
        eqToHom e' ≫ SimplicialSpace.HomotopyCategory.imageEdge hY F T₁ ≫ eqToHom e'' := by
    rintro _ _ _ τ rfl rfl rfl
    have hv : ∀ (θ θ' : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) (i j : Fin 2),
        θ.toOrderHom i = θ'.toOrderHom j →
        (⟨(F.app (op ⦋0⦌)).app (op ⦋0⦌)
            ((P.vertexMap ⦋1⦌ i).app _ ((P.map θ.op).app _ τ))⟩ :
          SimplicialSpace.HomotopyCategory Y hY) =
        ⟨(F.app (op ⦋0⦌)).app (op ⦋0⦌) ((P.vertexMap ⦋1⦌ j).app _ ((P.map θ'.op).app _ τ))⟩ :=
      fun θ θ' i j hij ↦ congrArg (fun x ↦ (⟨(F.app (op ⦋0⦌)).app (op ⦋0⦌) x⟩ :
        SimplicialSpace.HomotopyCategory Y hY))
        ((SimplicialSpace.vertexFibre.const_map_apply θ i (op ⦋0⦌) τ).trans
          ((congrArg (fun x ↦ (P.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ x).op).app (op ⦋0⦌) τ)
            hij).trans
            (SimplicialSpace.vertexFibre.const_map_apply θ' j (op ⦋0⦌) τ).symm))
    exact ⟨_, _, _, SimplicialSpace.HomotopyCategory.imageEdge_triangle F τ
      (hv _ _ 1 0 rfl) (hv _ _ 0 0 rfl) (hv _ _ 1 1 rfl)⟩
  refine key _ _ _ (show (P _⦋2⦌) _⦋0⦌ from elementFamily h) ?_ ?_ ?_
  · refine (elementFamily_reindex h _ (𝟙 _)).trans
      (elementFamily_compEmbedding_eq_left hι.toIsProductEnded hκ.toIsProductEnded _ h₂ fun s ↦ ?_)
    exact (hI _).2.2.1.le.trans (by linarith [min_le_right η η'])
  · refine (elementFamily_reindex h _ (𝟙 _)).trans
      (elementFamily_compEmbedding_eq_right hι.toIsProductEnded hκ.toIsProductEnded _ h₀ fun s ↦ ?_)
    exact le_trans (by linarith [min_le_left η η']) (hI _).2.1.le
  · exact elementFamily_reindex h _ (𝟙 _)

end Canon.Bordism
