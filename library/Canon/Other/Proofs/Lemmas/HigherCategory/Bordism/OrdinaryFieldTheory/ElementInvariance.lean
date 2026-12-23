import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementClasses
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ThickeningPath

/-!
# The class of an element up to the canonical isomorphisms of thickenings

Any two product-ended embeddings of one bordism, with any ends, times and intervals within the
products, give elements whose classes differ by the canonical isomorphisms of the thickenings at
their ends: intervals are moved outside the times, where the embeddings are joined along paths of
their ends.

## Main definitions

* `Canon.Bordism.thickeningImageIso`: the image of the canonical isomorphism of two thickenings.

## Main results

* `Canon.Bordism.exists_isEndPath`: two embeddings of a closed manifold are joined by an end path.
* `Canon.Bordism.IsProductEnded.imageEdge_comp_thickeningImageIso`: invariance of the class.
-/

open CategoryTheory Simplicial Opposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open SimplicialSpace (HomotopyCategory)
open SimplicialSpace.HomotopyCategory (ofPaths pathHom imageEdge)

variable {d : ℕ} {M N : ClosedManifold d}

/-- Any two embeddings of a closed manifold are joined by a smooth path of embeddings. -/
theorem exists_isEndPath {a a' : M.carrier → ℕ → ℝ}
    (ha : IsEmbeddingFamily fun _ : TopologicalSimplex 0 ↦ a)
    (ha' : IsEmbeddingFamily fun _ : TopologicalSimplex 0 ↦ a') :
    ∃ A : ℝ → M.carrier → ℕ → ℝ, IsEndPath A ∧ A 0 = a ∧ A 1 = a' := by
  obtain ⟨R₁, hR₁⟩ := ha.exists_bound
  obtain ⟨R₂, hR₂⟩ := ha'.exists_bound
  set R := max R₁ R₂
  have hz : ∀ s x j, R ≤ j → (fun _ : TopologicalSimplex 0 ↦ a) s x j = 0 := fun s x j hj ↦
    hR₁ s x j ((le_max_left _ _).trans hj)
  have hz' : ∀ s x j, R ≤ j → (fun _ : TopologicalSimplex 0 ↦ a') s x j = 0 := fun s x j hj ↦
    hR₂ s x j ((le_max_right _ _).trans hj)
  set ρ := Real.smoothTransition
  set A : ℝ → M.carrier → ℕ → ℝ := fun t x ↦
    blendCoords R (ρ t) (ρ t * (1 - ρ t)) (a x) (a' x) (a x)
  have hs : ∀ t, IsEmbeddingFamily fun _ : TopologicalSimplex 0 ↦ A t := fun t ↦
    ha.blend ha' ha (a := fun _ ↦ ρ t) (w := fun _ ↦ ρ t * (1 - ρ t)) continuous_const
      continuous_const (fun s h ↦ by
        rcases mul_eq_zero.1 h with h | h
        · exact .inl h
        · exact .inr (.inl (sub_eq_zero.1 h).symm)) hz hz'
  have hzA : ∀ t x j, R + R ≤ j → A t x j = 0 := fun t x j hj ↦ by
    simp [A, blendCoords, show ¬ j < R by omega,
      show a x (j - R) = 0 from hz (stdSimplex.vertex 0) x _ (by omega)]
  have hcoord : ∀ {c : M.carrier → ℕ → ℝ}, IsEmbeddingFamily (fun _ : TopologicalSimplex 0 ↦ c) →
      ∀ j, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ fun x ↦ c x j := by
    intro c hc j
    obtain ⟨q, K, G, φ, hG, -, hval, -⟩ := hc
    exact (contMDiff_extendByZero (hG.comp (contMDiff_const.prodMk contMDiff_id)) j).congr
      fun x ↦ congrFun (hval (stdSimplex.vertex 0) x) j
  refine ⟨A, ⟨R + R, hzA, contMDiff_pi_space.2 fun j ↦ ?_,
    fun t _ ↦ ⟨(hs t).injective (stdSimplex.vertex 0),
    fun x ↦ ?_⟩⟩, funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · have hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ fun p : ℝ × M.carrier ↦ ρ p.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    by_cases hj : (j : ℕ) < R
    · simp only [A, blendCoords, hj, if_true]
      exact ((hcoord ha j).comp contMDiff_snd).add
        (hρ.smul (((hcoord ha' j).comp contMDiff_snd).sub ((hcoord ha j).comp contMDiff_snd)))
    · simp only [A, blendCoords, hj, if_false]
      exact (hρ.smul ((contMDiff_const (c := (1 : ℝ))).sub hρ)).smul
        ((hcoord ha (j - R)).comp contMDiff_snd)
  · obtain ⟨q, G, φ, -, -, hval, hd⟩ := (hs t).exists_smooth_le (fun _ ↦ hzA t)
    have hfun : (fun y (j : Fin (R + R)) ↦ A t y j) = fun y ↦ G (φ (stdSimplex.vertex 0), y) :=
      funext fun y ↦ funext fun j ↦
        (congrFun (hval (stdSimplex.vertex 0) y) j).trans (by simp [extendByZero])
    rw [hfun]
    exact hd (stdSimplex.vertex 0) x
  · exact blendCoords_left _ (by simp [ρ]) (hz (stdSimplex.vertex 0) x) (.inl (by simp [ρ]))
  · exact blendCoords_right _ (by simp [ρ]) (hz' (stdSimplex.vertex 0) x) (by simp [ρ])

/-- The spaces of the bordisms in one direction are Kan complexes. -/
theorem kanComplex_segalSpaces_pBordOfDim (a : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).obj a) :=
  kanComplex_pBordOfDim _ _

attribute [local instance] kanComplex_segalSpaces_pBordOfDim

variable {Y : SimplicialSpace} [∀ a, SSet.KanComplex (Y.obj a)] (hY : Y.IsSegalSpace)
  (F : (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1) ⟶ Y)

/-- The image of the canonical isomorphism between two thickenings of one manifold. -/
def thickeningImageIso
    {x y : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌}
    {e e' : M.carrier → ℕ → ℝ} (hx : IsThickening x M e) (hy : IsThickening y M e') :
    (HomotopyCategory.mk ((F.app (op ⦋0⦌)).app _ x) : HomotopyCategory Y hY) ≅
      HomotopyCategory.mk ((F.app (op ⦋0⦌)).app _ y) :=
  (ofPaths hY).mapIso ((PathGroupoid.map (F.app (op ⦋0⦌))).mapIso (thickeningIso hx hy))

section

variable {x y z : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌}
  {e e' e'' : M.carrier → ℕ → ℝ}

/-- The class of a path of thickenings maps to the isomorphism of their images. -/
theorem pathHom_map_eq_thickeningImageIso_hom {γ : SSet.Edge x y} (hx : IsThickening x M e)
    (hy : IsThickening y M e') (h : IsThickeningPath e e' γ) :
    pathHom (hX := hY) (γ.map (F.app (op ⦋0⦌))) = (thickeningImageIso hY F hx hy).hom :=
  congrArg (fun c ↦ (ofPaths hY).map ((PathGroupoid.map (F.app (op ⦋0⦌))).map c))
    (h.cls_eq_thickeningHom hx hy)

/-- The isomorphisms of images of thickenings compose. -/
theorem thickeningImageIso_trans (hx : IsThickening x M e) (hy : IsThickening y M e')
    (hz : IsThickening z M e'') :
    thickeningImageIso hY F hx hy ≪≫ thickeningImageIso hY F hy hz =
      thickeningImageIso hY F hx hz := by
  refine Iso.ext (Eq.trans ?_ (congrArg
    (fun c ↦ (ofPaths hY).map ((PathGroupoid.map (F.app (op ⦋0⦌))).map c))
    (thickeningHom_comp hx hy hz)))
  exact (((ofPaths hY).congr_map ((PathGroupoid.map (F.app (op ⦋0⦌))).map_comp
    (thickeningHom hx hy) (thickeningHom hy hz))).trans ((ofPaths hY).map_comp _ _)).symm

end

/-- A path of edges whose vertices run through thickenings of two manifolds. -/
theorem imageEdge_comp_thickeningImageIso_of_edge
    {σ τ : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌}
    (r : SSet.Edge σ τ) {a a' : M.carrier → ℕ → ℝ} {b b' : N.carrier → ℕ → ℝ}
    (ha : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.obj
      (SegalGamma.mk 1)).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) M a)
    (ha' : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.obj
      (SegalGamma.mk 1)).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) τ) M a')
    (hb : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.obj
      (SegalGamma.mk 1)).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) N b)
    (hb' : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.obj
      (SegalGamma.mk 1)).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) τ) N b')
    (h₀ : IsThickeningPath a a' (r.map (((PBordOfDim (d + 1) 1).segalSpaces.obj
      (SegalGamma.mk 1)).vertexMap ⦋1⦌ 0)))
    (h₁ : IsThickeningPath b b' (r.map (((PBordOfDim (d + 1) 1).segalSpaces.obj
      (SegalGamma.mk 1)).vertexMap ⦋1⦌ 1))) :
    imageEdge hY F σ ≫ (thickeningImageIso hY F hb hb').hom =
      (thickeningImageIso hY F ha ha').hom ≫ imageEdge hY F τ := by
  rw [← pathHom_map_eq_thickeningImageIso_hom hY F ha ha' h₀,
    ← pathHom_map_eq_thickeningImageIso_hom hY F hb hb' h₁]
  exact SimplicialSpace.HomotopyCategory.imageEdge_comp_pathHom hY F r

variable {W : UnorientedBordism M N} {a₀ a₁ : M.carrier → ℕ → ℝ} {b₀ b₁ : N.carrier → ℕ → ℝ}
  {p₀ p₁ q₀ q₁ η₀ η₁ : ℝ} {f g : W.carrier → (ℕ → ℝ) × ℝ}
  {I J : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len}

/-- Moving intervals within the products conjugates the class by canonical isomorphisms. -/
theorem IsProductEnded.imageEdge_comp_thickeningImageIso_of_grids
    (h : IsProductEnded W a₀ b₀ p₀ q₀ η₀ f) (hI : IsInEnds p₀ q₀ η₀ I)
    (hJ : IsInEnds p₀ q₀ η₀ J) :
    imageEdge hY F (elementFamily (h.isElementData hI.mem_zone)) ≫
        (thickeningImageIso hY F
          (isThickening_vertexMap_one (h.isElementData hI.mem_zone) fun s ↦ (hI s).2.le)
          (isThickening_vertexMap_one (h.isElementData hJ.mem_zone) fun s ↦ (hJ s).2.le)).hom =
      (thickeningImageIso hY F
          (isThickening_vertexMap_zero (h.isElementData hI.mem_zone) fun s ↦ (hI s).1.le)
          (isThickening_vertexMap_zero (h.isElementData hJ.mem_zone) fun s ↦ (hJ s).1.le)).hom ≫
        imageEdge hY F (elementFamily (h.isElementData hJ.mem_zone)) := by
  obtain ⟨r, hr₀, hr₁⟩ := exists_edge_of_grids h hI hJ
  exact imageEdge_comp_thickeningImageIso_of_edge hY F r _ _ _ _ ⟨_, _, _, hr₀, rfl, rfl⟩
    ⟨_, _, _, hr₁, rfl, rfl⟩

/-- Two product-ended embeddings of one bordism with any ends, times and intervals within the
products give classes which differ by the canonical isomorphisms of their thickenings. -/
theorem IsProductEnded.imageEdge_comp_thickeningImageIso
    (h : IsProductEnded W a₀ b₀ p₀ q₀ η₀ f) (h' : IsProductEnded W a₁ b₁ p₁ q₁ η₁ g)
    (hI : IsInEnds p₀ q₀ η₀ I) (hJ : IsInEnds p₁ q₁ η₁ J) :
    imageEdge hY F (elementFamily (h.isElementData hI.mem_zone)) ≫
        (thickeningImageIso hY F
          (isThickening_vertexMap_one (h.isElementData hI.mem_zone) fun s ↦ (hI s).2.le)
          (isThickening_vertexMap_one (h'.isElementData hJ.mem_zone) fun s ↦ (hJ s).2.le)).hom =
      (thickeningImageIso hY F
          (isThickening_vertexMap_zero (h.isElementData hI.mem_zone) fun s ↦ (hI s).1.le)
          (isThickening_vertexMap_zero (h'.isElementData hJ.mem_zone) fun s ↦ (hJ s).1.le)).hom ≫
        imageEdge hY F (elementFamily (h'.isElementData hJ.mem_zone)) := by
  -- intervals outside the times of both embeddings
  let U := min p₀ p₁
  let V := max q₀ q₁
  have hUV : U ≤ V := by
    have := h.separated; have := h.pos
    have := min_le_left p₀ p₁; have := le_max_left q₀ q₁
    linarith
  let K : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len := farGrid U V hUV
  have hK₀ : IsInEnds p₀ q₀ η₀ K :=
    isInEnds_farGrid hUV (min_le_left _ _) (le_max_left _ _) h.pos
  have hK₁ : IsInEnds p₁ q₁ η₁ K :=
    isInEnds_farGrid hUV (min_le_right _ _) (le_max_right _ _) h'.pos
  -- there the embeddings are joined along paths of their ends
  obtain ⟨A, hA, hA₀, hA₁⟩ := exists_isEndPath (h.isElementData hI.mem_zone).isEmbeddingFamily_in
    (h'.isElementData hJ.mem_zone).isEmbeddingFamily_in
  obtain ⟨B, hB, hB₀, hB₁⟩ := exists_isEndPath (h.isElementData hI.mem_zone).isEmbeddingFamily_out
    (h'.isElementData hJ.mem_zone).isEmbeddingFamily_out
  obtain ⟨G, ε, hG, hG₀, hG₁, hGp⟩ := h.exists_family h' hA hB hA₀ hA₁ hB₀ hB₁
  let φ : TopologicalSimplex (SimplexCategory.mk 1).len → Fin 1 → ℝ := fun s _ ↦ segmentTime s
  have hφ : Continuous φ := continuous_pi fun _ ↦
    continuous_subtype_val.comp segmentTime.continuous
  let τ : TopologicalSimplex (SimplexCategory.mk 1).len → ℝ := fun s ↦ flatStep (φ s 0)
  have hτc : Continuous τ := contDiff_flatStep.continuous.comp ((continuous_apply 0).comp hφ)
  have hGs : ∀ s, IsProductEnded W (A (τ s)) (B (τ s)) ((1 - τ s) * p₀ + τ s * p₁)
      ((1 - τ s) * q₀ + τ s * q₁) ε (G (φ s)) := fun s ↦ hGp _ (segmentTime s).2
  have hε := (hGs (stdSimplex.vertex 0)).pos
  let K' : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 1).len := farGrid U V hUV
  have hK' : ∀ s, IsInEnds (l := (SimplexCategory.mk 1).len) ((1 - τ s) * p₀ + τ s * p₁)
      ((1 - τ s) * q₀ + τ s * q₁) ε K' := fun s ↦ by
    obtain ⟨h0, h1⟩ := flatStep_mem (φ s 0)
    exact isInEnds_farGrid hUV
      (convex_Ici U (min_le_left p₀ p₁) (min_le_right p₀ p₁) (sub_nonneg.2 h1) h0
        (sub_add_cancel 1 _))
      (convex_Iic V (le_max_left q₀ q₁) (le_max_right q₀ q₁) (sub_nonneg.2 h1) h0
        (sub_add_cancel 1 _)) hε
  let D : IsElementData W K' (fun s ↦ A (τ s)) (fun s ↦ B (τ s))
      (fun s ↦ (1 - τ s) * p₀ + τ s * p₁) (fun s ↦ (1 - τ s) * q₀ + τ s * q₁) ε (G ∘ φ) :=
    IsElementData.of_intervals ⟨1, G, φ, hG, hφ, fun _ ↦ rfl⟩ (by fun_prop) (by fun_prop) hGs
      fun s ↦ (hK' s).mem_zone s
  have hat : ∀ i : Fin 2, ∀ s,
      φ (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) 0 =
        if i = 1 then 0 else 1 := fun i s ↦ segmentTime_map_δ i s
  have hat' : ∀ i : Fin 2, ∀ s,
      τ (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) =
        if i = 1 then 0 else 1 := fun i s ↦ by
    simp only [τ, hat]
    fin_cases i
    · exact (flatStep_of_ge (by norm_num)).trans (by simp)
    · exact (flatStep_of_le (by norm_num)).trans (by simp)
  have hv : ∀ i : Fin 2, τ (stdSimplex.vertex i) = (i : ℕ) := fun i ↦ by
    fin_cases i
    · simpa [τ, φ, segmentTime, stdSimplex.vertex] using flatStep_of_le (t := 0) (by norm_num)
    · simpa [τ, φ, segmentTime, stdSimplex.vertex] using flatStep_of_ge (t := 1) (by norm_num)
  let r := (elementEdge D).ofEq
    (elementFamily_congr _ (h.isElementData hK₀.mem_zone) rfl
      (funext fun s ↦ by simp [hat', hA₀]) (funext fun s ↦ by simp [hat', hB₀])
      (funext fun s ↦ by simp [hat']) (funext fun s ↦ by simp [hat'])
      (funext fun s ↦ hG₀ _ (by simp [hat])))
    (elementFamily_congr _ (h'.isElementData hK₁.mem_zone) rfl
      (funext fun s ↦ by simp [hat', hA₁]) (funext fun s ↦ by simp [hat', hB₁])
      (funext fun s ↦ by simp [hat']) (funext fun s ↦ by simp [hat'])
      (funext fun s ↦ hG₁ _ (by simp [hat])))
  have key₁ := h.imageEdge_comp_thickeningImageIso_of_grids hY F hI hK₀
  have key₂ := imageEdge_comp_thickeningImageIso_of_edge hY F r
    (a := a₀) (a' := a₁) (b := b₀) (b' := b₁)
    (isThickening_vertexMap_zero (h.isElementData hK₀.mem_zone) fun s ↦ (hK₀ s).1.le)
    (isThickening_vertexMap_zero (h'.isElementData hK₁.mem_zone) fun s ↦ (hK₁ s).1.le)
    (isThickening_vertexMap_one (h.isElementData hK₀.mem_zone) fun s ↦ (hK₀ s).2.le)
    (isThickening_vertexMap_one (h'.isElementData hK₁.mem_zone) fun s ↦ (hK₁ s).2.le)
    ⟨_, _, _, vertexMap_elementFamily_zero (L := ⦋1⦌) D fun s ↦ (hK' s s).1.le,
      by simp [hv, hA₀], by simp [hv, hA₁]⟩
    ⟨_, _, _, vertexMap_elementFamily_one (L := ⦋1⦌) D fun s ↦ (hK' s s).2.le,
      by simp [hv, hB₀], by simp [hv, hB₁]⟩
  have key₃ := h'.imageEdge_comp_thickeningImageIso_of_grids hY F hK₁ hJ
  rw [← thickeningImageIso_trans hY F _
      (isThickening_vertexMap_one (h.isElementData hK₀.mem_zone) fun s ↦ (hK₀ s).2.le) _,
    ← thickeningImageIso_trans hY F
      (isThickening_vertexMap_one (h.isElementData hK₀.mem_zone) fun s ↦ (hK₀ s).2.le)
      (isThickening_vertexMap_one (h'.isElementData hK₁.mem_zone) fun s ↦ (hK₁ s).2.le) _,
    ← thickeningImageIso_trans hY F _
      (isThickening_vertexMap_zero (h.isElementData hK₀.mem_zone) fun s ↦ (hK₀ s).1.le) _,
    ← thickeningImageIso_trans hY F
      (isThickening_vertexMap_zero (h.isElementData hK₀.mem_zone) fun s ↦ (hK₀ s).1.le)
      (isThickening_vertexMap_zero (h'.isElementData hK₁.mem_zone) fun s ↦ (hK₁ s).1.le) _]
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% key₁, reassoc_of% key₂, key₃]

end Canon.Bordism
