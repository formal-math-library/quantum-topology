import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementClasses
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.NormalClass
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Triangle
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Cylinder
import Canon.Other.Proofs.TQFT.UnorientedBordismCategory

/-!
# The class of a bordism between chosen thickenings

An embedding of a bordism with product ends and two intervals within the products give a class
between the chosen thickenings of its ends. It depends neither on the intervals, nor on the
embedding, its ends and its times, nor on the bordism within its equivalence class; it is an
identity for cylinders and composes along gluing.

## Main definitions

* `Canon.Bordism.productEndedClass`.

## Main results

* `Canon.Bordism.productEndedClass_eq`: independence of all choices.
* `Canon.Bordism.productEndedClass_of_isEquivalent`.
* `Canon.Bordism.productEndedClass_cylinder`, `Canon.Bordism.productEndedClass_comp`.
-/

open CategoryTheory Simplicial Opposite Set Function

noncomputable section

namespace Canon.Bordism

open scoped _root_.Manifold ContDiff

attribute [local instance] kanComplex_segalSpaces_pBordOfDim

variable {d : ℕ} (hP : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace)
  {M N L : ClosedManifold d} {W : UnorientedBordism M N}
  {a a' : M.carrier → ℕ → ℝ} {b b' : N.carrier → ℕ → ℝ} {u v η u' v' η' : ℝ}
  {f f' : W.carrier → (ℕ → ℝ) × ℝ}
  {I J : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len}

/-- The class, between chosen thickenings, of an embedding with product ends and a grid within
the products. -/
def productEndedClass (h : IsProductEnded W a b u v η f) (hI : IsInEnds u v η I) :
    (⟨chosenThickening M⟩ : SimplicialSpace.HomotopyCategory (segalSpaceOne d)
      (hP.isSegalSpace_segalSpaces (SegalGamma.mk 1))) ⟶ ⟨chosenThickening N⟩ :=
  normalClass hP (isThickening_vertexMap_zero (h.isElementData hI.mem_zone) fun s ↦ (hI s).1.le)
    (isThickening_vertexMap_one (h.isElementData hI.mem_zone) fun s ↦ (hI s).2.le)

/-- The class does not depend on the embedding, its ends, its times or the intervals. -/
theorem productEndedClass_eq (h : IsProductEnded W a b u v η f)
    (h' : IsProductEnded W a' b' u' v' η' f') (hI : IsInEnds u v η I)
    (hJ : IsInEnds u' v' η' J) : productEndedClass hP h hI = productEndedClass hP h' hJ :=
  normalClass_eq_of_comm hP _ _ _ _ (h.imageEdge_comp_thickeningImageIso _ _ h' hI hJ)

/-- An embedding with product ends of a bordism, carried to an equivalent one, is one. -/
theorem IsProductEnded.comp_diffeomorph {W' : UnorientedBordism M N}
    {g : W'.carrier → (ℕ → ℝ) × ℝ} (h : IsProductEnded W' a b u v η g)
    (φ : W.carrier ≃ₘ^∞⟮collarModel d, collarModel d⟯ W'.carrier)
    (hin : ∀ x, φ (W.inCollar (x, 0)) = W'.inCollar (x, 0))
    (hout : ∀ y, φ (W.outCollar (y, 0)) = W'.outCollar (y, 0)) :
    IsProductEnded W a b u v η (g ∘ φ) where
  exists_immersed := by
    obtain ⟨R, hR⟩ := h.exists_immersed
    refine ⟨R, fun w ↦ hR.eq_zero _, hR.contMDiff.comp φ.contMDiff, fun w ↦ ?_⟩
    rw [show truncate R ∘ g ∘ φ = (truncate R ∘ g) ∘ φ from rfl,
      mfderiv_comp w (hR.contMDiff.mdifferentiableAt (by simp))
        (φ.contMDiff.mdifferentiableAt (by simp))]
    exact (hR.injective_mfderiv _).comp (φ.mfderivToContinuousLinearEquiv (by simp) w).injective
  injective := h.injective.comp φ.injective
  pos := h.pos
  separated := h.separated
  apply_in x := by rw [comp_apply, hin, h.apply_in]
  apply_out y := by rw [comp_apply, hout, h.apply_out]
  time_mem _ := h.time_mem _
  product_in x t ht := by rw [EquivLike.range_comp]; exact h.product_in x t ht
  product_out y t ht := by rw [EquivLike.range_comp]; exact h.product_out y t ht
  slice_in _ := h.slice_in _
  slice_out _ := h.slice_out _

/-- Equivalent bordisms have one class. -/
theorem productEndedClass_of_isEquivalent {W' : UnorientedBordism M N}
    {g : W'.carrier → (ℕ → ℝ) × ℝ} (h : IsProductEnded W a b u v η f)
    (h' : IsProductEnded W' a' b' u' v' η' g) (hI : IsInEnds u v η I) (hJ : IsInEnds u' v' η' J)
    (hW : UnorientedBordism.IsEquivalent W W') :
    productEndedClass hP h hI = productEndedClass hP h' hJ := by
  obtain ⟨φ, hin, hout⟩ := hW
  have hg := h'.comp_diffeomorph φ (fun x ↦ (hin x).self_of_nhds) fun y ↦ (hout y).self_of_nhds
  refine (productEndedClass_eq hP h hg hI hJ).trans (normalClass_congr hP ?_ _ _ _ _)
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ ?_)
  simp only [elementFamily_part, extendedImage, EquivLike.range_comp]

/-- Cylinders have identity classes. -/
theorem productEndedClass_cylinder {a b : M.carrier → ℕ → ℝ}
    {g : (UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) M.carrier ∞)).carrier →
      (ℕ → ℝ) × ℝ}
    (h : IsProductEnded (UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) M.carrier ∞))
      a b u v η g) (hI : IsInEnds u v η I) :
    productEndedClass hP h hI = 𝟙 _ := by
  obtain ⟨R, h0, he⟩ := (isThickening_vertexMap_zero (h.isElementData hI.mem_zone)
    fun s ↦ (hI s).1.le).1
  have hcyl := isProductEnded_cylinderEmbedding (c₀ := 0) (c₁ := 2) h0 he (η := 1 / 2)
    (by norm_num) (by norm_num)
  have hc : Monotone ![(0 : ℝ), 2] := Fin.monotone_iff_le_succ.2 fun i ↦ by
    fin_cases i; simp
  let O := centredGrid ⦋1⦌ ![0, 2] hc (by norm_num : (0 : ℝ) < 1 / 4) (SimplexCategory.mk 0).len
  let O₀ := centredGrid ⦋1⦌ (fun _ ↦ 0) monotone_const (by norm_num : (0 : ℝ) < 1 / 4)
    (SimplexCategory.mk 0).len
  have hO : IsInEnds (0 : ℝ) 2 (1 / 2) O := fun s ↦
    ⟨show (0 : ℝ) + 1 / 4 < _ by norm_num, show _ < (2 : ℝ) - 1 / 4 by norm_num⟩
  rw [productEndedClass_eq hP h hcyl hI hO]
  have hea := IsEmbeddingFamily.of_isSmoothEmbedding (l := (SimplexCategory.mk 1).len) ⟨R, h0, he⟩
  have he₀ := IsEmbeddingFamily.of_isSmoothEmbedding (l := (SimplexCategory.mk 0).len) ⟨R, h0, he⟩
  let w : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌ :=
    thickeningFamily (centredGrid ⦋0⦌ (fun _ ↦ 0) monotone_const (by norm_num : (0 : ℝ) < 1 / 4)
      (SimplexCategory.mk 0).len) he₀
  let σd := ((segalSpaceOne d).map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) w
  have hσd : σd = thickeningFamily O₀ he₀ := by
    refine (thickeningFamily_reindex _ he₀ _ (𝟙 ⦋0⦌)).trans
      (thickeningFamily_congr (centredGrid_reindex _ _ _ _ _) fun s ↦ rfl)
  have hσ : elementFamily (hcyl.isElementData hO.mem_zone) = thickeningFamily O he₀ := by
    refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ and_congr_right fun _ ↦ ?_)
    simp only [extendedImage, range_cylinderEmbedding (show (0 : ℝ) < 2 by norm_num), mem_union,
      mem_prod, mem_Icc, mem_Iic, mem_Ici]
    constructor
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
    · intro h
      rcases le_total (p.1.2 0) 0 with h₀ | h₀
      · exact .inl (.inr ⟨h, h₀⟩)
      · rcases le_total (p.1.2 0) 2 with h₂ | h₂
        · exact .inl (.inl ⟨h, h₀, h₂⟩)
        · exact .inr ⟨h, h₂⟩
  let r : SSet.Edge (X := (segalSpaceOne d) _⦋1⦌) (elementFamily (hcyl.isElementData hO.mem_zone))
      σd :=
    SSet.Edge.mk (thickeningFamily (gridPath O O₀) hea)
      ((thickeningFamily_reindex _ hea _ _).trans ((thickeningFamily_congr
        ((gridPath_reindex O O₀ 1).trans (if_pos rfl)) fun _ ↦ rfl).trans hσ.symm))
      ((thickeningFamily_reindex _ hea _ _).trans ((thickeningFamily_congr
        ((gridPath_reindex O O₀ 0).trans (if_neg (by decide))) fun _ ↦ rfl).trans hσd.symm))
  have t : ∀ i, IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ i).app (op ⦋0⦌) σd) M a := fun i ↦ by
    have e := thickeningFamily_reindex O₀ he₀ (stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) (𝟙 ⦋0⦌)
    rw [hσd]
    exact (e ▸ isThickening_thickeningFamily _ _ (stdSimplex.vertex 0) ⟨R, h0, he⟩ :)
  exact (normalClass_eq_of_path hP r _ _ (t 0) (t 1)
    ⟨_, _, _, thickeningFamily_reindex _ hea _ (𝟙 ⦋1⦌), rfl, rfl⟩
    ⟨_, _, _, thickeningFamily_reindex _ hea _ (𝟙 ⦋1⦌), rfl, rfl⟩).trans
    (normalClass_degenerate hP _ _)

/-- Classes compose along the gluing of straight embeddings. -/
theorem productEndedClass_comp {V : UnorientedBordism N L} {c : L.carrier → ℕ → ℝ}
    {g : V.carrier → (ℕ → ℝ) × ℝ} (hι : IsStraight W a b u v η f)
    (hκ : IsStraight V b c v v' η' g) {K : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len}
    (hI : IsInEnds u v η I) (hJ : IsInEnds v v' η' J) (hK : IsInEnds u v' (min η η') K) :
    productEndedClass hP hι.toIsProductEnded hI ≫ productEndedClass hP hκ.toIsProductEnded hJ =
      productEndedClass hP (hι.comp hκ).toIsProductEnded hK := by
  have hδ : 0 < min η η' := lt_min hι.pos hκ.pos
  have hu : u < v := by linarith [hι.separated, hι.pos]
  have hv : v < v' := by linarith [hκ.separated, hκ.pos]
  have hc : Monotone ![u, v, v'] := Fin.monotone_iff_le_succ.2 fun i ↦ by
    fin_cases i <;> simp [hu.le, hv.le]
  let T := centredGrid ⦋2⦌ ![u, v, v'] hc (half_pos hδ) (SimplexCategory.mk 0).len
  let T' := fun j : Fin 3 ↦ T.reindex (stepMap (SimplexCategory.δ j : ⦋1⦌ ⟶ ⦋2⦌)) (𝟙 ⦋0⦌)
  have hη := min_le_left η η'
  have hη' := min_le_right η η'
  have h₂ : IsInEnds u v η (T' 2) := fun s ↦
    ⟨show u + min η η' / 2 < _ by linarith, show _ < v - min η η' / 2 by linarith⟩
  have h₀ : IsInEnds v v' η' (T' 0) := fun s ↦
    ⟨show v + min η η' / 2 < _ by linarith, show _ < v' - min η η' / 2 by linarith⟩
  have h₁ : IsInEnds u v' (min η η') (T' 1) := fun s ↦
    ⟨show u + min η η' / 2 < _ by linarith, show _ < v' - min η η' / 2 by linarith⟩
  rw [productEndedClass_eq hP hι.toIsProductEnded hι.toIsProductEnded hI h₂,
    productEndedClass_eq hP hκ.toIsProductEnded hκ.toIsProductEnded hJ h₀,
    productEndedClass_eq hP (hι.comp hκ).toIsProductEnded (hι.comp hκ).toIsProductEnded hK h₁]
  exact normalClass_comp hP _ _ _ _ _ _
    (IsStraight.imageEdge_comp (hY := hP.isSegalSpace_segalSpaces (SegalGamma.mk 1))
      (segalSpaceOneId d) hι hκ (I := T) (fun s ↦
        ⟨show u + min η η' / 2 < _ by linarith, show _ < v - min η η' / 2 by linarith,
          show v + min η η' / 2 < _ by linarith, show _ < v' - min η η' / 2 by linarith⟩)
      (hι.toIsProductEnded.isElementData h₂.mem_zone)
      (hκ.toIsProductEnded.isElementData h₀.mem_zone)
      ((hι.comp hκ).toIsProductEnded.isElementData h₁.mem_zone))

end Canon.Bordism
