import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.GridRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ProductEndedClass

/-!
# Elements in which bordisms are embedded

When the ends of an element are thickenings and a bordism is embedded in it, the embedding has
product ends and the element is joined, by shrinking its intervals around the two third points, to
the element of this embedding. So its class between chosen thickenings is that of the bordism.

## Main results

* `Canon.Bordism.exists_isProductEnded_of_isEmbeddedBordism`.
* `Canon.Bordism.exists_normalClass_eq_productEndedClass`.
-/

open CategoryTheory Simplicial Opposite Set Function

noncomputable section

namespace Canon.Bordism

open scoped _root_.Manifold ContDiff

attribute [local instance] kanComplex_segalSpaces_pBordOfDim

variable {d : ℕ} {M N : ClosedManifold d} {W : UnorientedBordism M N}
  {a₀ : M.carrier → ℕ → ℝ} {a₁ : N.carrier → ℕ → ℝ}
  {σ : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len}

/-- The lower third point of the first interval of an element. -/
def lowerThird (σ : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len) :
    ℝ :=
  (2 * (σ.intervals 0).lo 0 (stdSimplex.vertex 0) + (σ.intervals 0).hi 0 (stdSimplex.vertex 0)) / 3

/-- The upper third point of the last interval of an element. -/
def upperThird (σ : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len) :
    ℝ :=
  ((σ.intervals 0).lo (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0) +
    2 * (σ.intervals 0).hi (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0)) / 3

/-- The point is the only point of the simplex of dimension zero. -/
theorem eq_vertex_zero (s : TopologicalSimplex (SimplexCategory.mk 0).len) :
    s = stdSimplex.vertex 0 :=
  Subtype.ext (funext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact (Fin.sum_univ_one _).symm.trans (s.2.2.trans
      ((stdSimplex.vertex (S := ℝ) (0 : Fin 1)).2.2.symm.trans (Fin.sum_univ_one _))))

/-- At times within the `i`-th interval an element with thickened `i`-th vertex is a product. -/
theorem mem_part_iff_of_isThickening {i : Fin 2} {X : ClosedManifold d} {a : X.carrier → ℕ → ℝ}
    (t : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ i).app (op ⦋0⦌) σ) X a)
    {p : Point 1 (SimplexCategory.mk 0).len}
    (hp : p.1.2 0 ∈ Ioo ((σ.intervals 0).lo i (stdSimplex.vertex 0))
      ((σ.intervals 0).hi i (stdSimplex.vertex 0))) :
    p ∈ σ.part 0 ↔ p.1.1 ∈ range a := by
  refine BordismFamilyOfDim.IsProductOver.mem_part_iff_of_reindex
    (g := stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) (A := range a)
    (fun β ↦ by rw [Subsingleton.elim β 0]; exact t.2) ?_
  rwa [eq_vertex_zero p.2]

/-- A bordism embedded in an element with thickened ends has product ends there, up to a third of
either interval. -/
theorem exists_isProductEnded_of_isEmbeddedBordism
    (t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) M a₀)
    (t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) N a₁)
    (hW : IsEmbeddedBordism σ W a₀ a₁) :
    ∃ (η : ℝ) (ι : W.carrier → (ℕ → ℝ) × ℝ),
      IsProductEnded W a₀ a₁ (lowerThird σ) (upperThird σ) η ι ∧
      η ≤ ((σ.intervals 0).hi 0 (stdSimplex.vertex 0) -
        (σ.intervals 0).lo 0 (stdSimplex.vertex 0)) / 3 ∧
      η ≤ ((σ.intervals 0).hi (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0) -
        (σ.intervals 0).lo (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0)) / 3 ∧
      range ι = {q | q.2 ∈ Icc (lowerThird σ) (upperThird σ) ∧
        ∃ p ∈ σ.part 0, p.1.1 = q.1 ∧ p.1.2 0 = q.2} := by
  obtain ⟨ι, ⟨R, hR0, hR⟩, hrange', hin', hout'⟩ := hW
  have hrange : range ι = {q | q.2 ∈ Icc (lowerThird σ) (upperThird σ) ∧
      ∃ p ∈ σ.part 0, p.1.1 = q.1 ∧ p.1.2 0 = q.2} := hrange'
  have hin : ∀ x, ι (W.inCollar (x, 0)) = (a₀ x, lowerThird σ) := hin'
  have hout : ∀ y, ι (W.outCollar (y, 0)) = (a₁ y, upperThird σ) := hout'
  have hc₀ : lowerThird σ = (2 * (σ.intervals 0).lo 0 (stdSimplex.vertex 0) +
      (σ.intervals 0).hi 0 (stdSimplex.vertex 0)) / 3 := rfl
  have hc₁ : upperThird σ = ((σ.intervals 0).lo (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0) +
      2 * (σ.intervals 0).hi (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0)) / 3 := rfl
  set c₀ := lowerThird σ
  set c₁ := upperThird σ
  set l₀ := (σ.intervals 0).lo 0 (stdSimplex.vertex 0)
  set h₀ := (σ.intervals 0).hi 0 (stdSimplex.vertex 0)
  set l₁ := (σ.intervals 0).lo (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0)
  set h₁ := (σ.intervals 0).hi (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0)
  have hll : l₀ ≤ l₁ := (σ.intervals 0).monotone_lo _ (Fin.zero_le _)
  have hhh : h₀ ≤ h₁ := (σ.intervals 0).monotone_hi _ (Fin.zero_le _)
  have hl₀ : l₀ < h₀ := (σ.intervals 0).lo_lt_hi 0 _
  have hl₁ : l₁ < h₁ := (σ.intervals 0).lo_lt_hi _ _
  let η := min (min ((h₀ - l₀) / 3) ((h₁ - l₁) / 3)) ((c₁ - c₀) / 2)
  have hη₀ : η ≤ (h₀ - l₀) / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₁ : η ≤ (h₁ - l₁) / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hη₂ : η ≤ (c₁ - c₀) / 2 := min_le_right _ _
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have htime : ∀ w, (ι w).2 ∈ Icc c₀ c₁ := fun w ↦ (hrange.le ⟨w, rfl⟩).1
  have hslice : ∀ (i : Fin 2) {X : ClosedManifold d} {a : X.carrier → ℕ → ℝ},
      IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ i).app (op ⦋0⦌) σ) X a → ∀ w,
      (ι w).2 ∈ Ioo ((σ.intervals 0).lo i (stdSimplex.vertex 0))
        ((σ.intervals 0).hi i (stdSimplex.vertex 0)) → (ι w).1 ∈ range a := fun i X a t w hw ↦ by
    obtain ⟨-, p, hp, hp₁, hp₂⟩ := hrange.le ⟨w, rfl⟩
    exact hp₁ ▸ (mem_part_iff_of_isThickening t (hp₂ ▸ hw)).1 hp
  have hprod : ∀ (i : Fin 2) {X : ClosedManifold d} {a : X.carrier → ℕ → ℝ},
      IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ i).app (op ⦋0⦌) σ) X a → ∀ x t,
      t ∈ Ioo ((σ.intervals 0).lo i (stdSimplex.vertex 0))
        ((σ.intervals 0).hi i (stdSimplex.vertex 0)) → t ∈ Icc c₀ c₁ →
      (a x, t) ∈ range ι := fun i X a th x t ht hc ↦
    hrange.ge ⟨hc, ((a x, fun _ ↦ t), stdSimplex.vertex 0),
      (mem_part_iff_of_isThickening th ht).2 ⟨x, rfl⟩, rfl, rfl⟩
  have hprod₀ : ∀ x t, t ∈ Ioo l₀ h₀ → t ∈ Icc c₀ c₁ → (a₀ x, t) ∈ range ι := hprod 0 t₀
  have hprod₁ : ∀ y t, t ∈ Ioo l₁ h₁ → t ∈ Icc c₀ c₁ → (a₁ y, t) ∈ range ι := hprod 1 t₁
  have hslice₀ : ∀ w, (ι w).2 ∈ Ioo l₀ h₀ → (ι w).1 ∈ range a₀ := hslice 0 t₀
  have hslice₁ : ∀ w, (ι w).2 ∈ Ioo l₁ h₁ → (ι w).1 ∈ range a₁ := hslice 1 t₁
  refine ⟨η, ι, ⟨⟨R, hR0, hR.contMDiff, fun w ↦
    Manifold.injective_mfderiv_of_isImmersionAt (hR.isImmersion.isImmersionAt w) (by simp)⟩,
    Injective.of_comp (f := truncate R) hR.isEmbedding.injective, hη, by linarith, hin, hout, htime,
    fun x t ht ↦ hprod₀ x t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨ht.1, by linarith [ht.2]⟩,
    fun y t ht ↦ hprod₁ y t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [ht.1], ht.2⟩,
    fun w hw ↦ hslice₀ w ⟨by linarith [(htime w).1], by linarith⟩,
    fun w hw ↦ hslice₁ w ⟨by linarith, by linarith [(htime w).2]⟩⟩,
    hη₀, hη₁, hrange⟩

variable (hP : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace)

/-- The class of an element in which a bordism is embedded is that of the bordism. -/
theorem exists_normalClass_eq_productEndedClass
    (t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) M a₀)
    (t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) N a₁)
    (hW : IsEmbeddedBordism σ W a₀ a₁) :
    ∃ (u v η : ℝ) (ι : W.carrier → (ℕ → ℝ) × ℝ) (h : IsProductEnded W a₀ a₁ u v η ι)
      (J : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len) (hJ : IsInEnds u v η J),
      normalClass hP t₀ t₁ = productEndedClass hP h hJ := by
  obtain ⟨η, ι, h, hη₀, hη₁, hrange⟩ := exists_isProductEnded_of_isEmbeddedBordism t₀ t₁ hW
  set c₀ := lowerThird σ with hc₀
  set c₁ := upperThird σ with hc₁
  simp only [lowerThird] at hc₀
  simp only [upperThird] at hc₁
  have hηp := h.pos
  have hc : Monotone ![c₀, c₁] := Fin.monotone_iff_le_succ.2 fun i ↦ by
    fin_cases i
    show c₀ ≤ c₁
    linarith [h.separated]
  let J := centredGrid ⦋1⦌ ![c₀, c₁] hc (half_pos hηp) (SimplexCategory.mk 0).len
  have hJ : IsInEnds c₀ c₁ η J := fun s ↦
    ⟨show c₀ + η / 2 < _ by linarith, show _ < c₁ - η / 2 by linarith⟩
  have hl₀ : (σ.intervals 0).lo 0 (stdSimplex.vertex 0) ≤ c₀ - η / 2 := by linarith
  have hh₀ : c₀ + η / 2 ≤ (σ.intervals 0).hi 0 (stdSimplex.vertex 0) := by linarith
  have hl₁ : (σ.intervals 0).lo (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0) ≤
      c₁ - η / 2 := by
    linarith
  have hh₁ : c₁ + η / 2 ≤
      (σ.intervals 0).hi (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0) := by
    linarith
  have hJσ : J.Within σ.intervals := fun i j s ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [eq_vertex_zero s]
    revert j
    exact show ∀ j : Fin 2, _ from Fin.forall_fin_two.2 ⟨⟨hl₀, hh₀⟩, ⟨hl₁, hh₁⟩⟩
  refine ⟨c₀, c₁, η, ι, h, J, hJ, ?_⟩
  -- the element cut to the small intervals is that of the embedding
  have hcut : σ.restrict (.id _) J hJσ.refines =
      elementFamily (h.isElementData hJ.mem_zone) := by
    refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
    obtain rfl : β = 0 := Subsingleton.elim _ _
    refine and_congr_right fun hp ↦ ?_
    have hp₀ : c₀ - η / 2 < p.1.2 0 ∧ p.1.2 0 < c₁ + η / 2 := hp 0
    have hps := eq_vertex_zero p.2
    simp only [extendedImage, mem_union, hrange, mem_ofPred_eq, mem_prod, mem_Iic, mem_Ici]
    have hin₀ : p.1.2 0 ≤ c₀ → p.1.2 0 ∈ Ioo ((σ.intervals 0).lo 0 (stdSimplex.vertex 0))
        ((σ.intervals 0).hi 0 (stdSimplex.vertex 0)) := fun h ↦ ⟨by linarith, by linarith⟩
    have hin₁ : c₁ ≤ p.1.2 0 →
        p.1.2 0 ∈ Ioo ((σ.intervals 0).lo (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0))
          ((σ.intervals 0).hi (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0)) := fun h ↦
      ⟨by linarith, by linarith⟩
    constructor
    · intro hm
      rcases lt_or_ge (p.1.2 0) c₀ with hlt | hge
      · exact .inl (.inr ⟨(mem_part_iff_of_isThickening t₀ (hin₀ hlt.le)).1 hm, hlt.le⟩)
      · rcases lt_or_ge c₁ (p.1.2 0) with hgt | hle
        · exact .inr ⟨(mem_part_iff_of_isThickening t₁ (hin₁ hgt.le)).1 hm, hgt.le⟩
        · exact .inl (.inl ⟨⟨hge, hle⟩, p, hm, rfl, rfl⟩)
    · rintro ((⟨-, q, hq, hq₁, hq₂⟩ | ⟨ha, hle⟩) | ⟨ha, hge⟩)
      · have : q = p := Prod.ext (Prod.ext hq₁ (funext fun i ↦ by
          obtain rfl : i = 0 := Subsingleton.elim _ _
          exact hq₂)) ((eq_vertex_zero q.2).trans hps.symm)
        exact this ▸ hq
      · exact (mem_part_iff_of_isThickening t₀ (hin₀ hle)).2 ha
      · exact (mem_part_iff_of_isThickening t₁ (hin₁ hge)).2 ha
  -- shrinking the intervals is a path whose ends are thickenings
  let π : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.σ (0 : Fin 1)
  let K := gridPath σ.intervals J
  have hK : K.Within (σ.intervals.reindex (fun _ ↦ OrderHom.id) π) := fun i j s ↦ by
    obtain ⟨hl, hh⟩ := hJσ i j (TopologicalSimplex.map π s)
    obtain ⟨h₀, h₁⟩ := (segmentTime s).2
    constructor
    · show (σ.intervals i).lo j (TopologicalSimplex.map π s) ≤ (1 - (segmentTime s : ℝ)) *
        (σ.intervals i).lo j (TopologicalSimplex.map π s) +
          segmentTime s * (J i).lo j (TopologicalSimplex.map π s)
      nlinarith
    · show (1 - (segmentTime s : ℝ)) * (σ.intervals i).hi j (TopologicalSimplex.map π s) +
          segmentTime s * (J i).hi j (TopologicalSimplex.map π s) ≤
        (σ.intervals i).hi j (TopologicalSimplex.map π s)
      nlinarith
  have hface : ∀ i : Fin 2,
      (σ.reindex some (fun _ ↦ OrderHom.id) π).reindex some (fun _ ↦ OrderHom.id)
        (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) = σ := fun i ↦ by
    rw [BordismFamilyOfDim.reindex_reindex, Subsingleton.elim (SimplexCategory.δ i ≫ π) (𝟙 ⦋0⦌)]
    exact BordismFamilyOfDim.reindex_id σ
  let r : SSet.Edge (X := (segalSpaceOne d) _⦋1⦌) σ (elementFamily (h.isElementData hJ.mem_zone)) :=
    SSet.Edge.mk ((σ.reindex some (fun _ ↦ OrderHom.id) π).restrict (.id _) K hK.refines)
      ((BordismFamilyOfDim.restrict_id_reindex _ hK _ _ _).trans
        ((BordismFamilyOfDim.restrict_id_congr (hface 1) (hK.reindex _ _)
          (IntervalGrid.within_refl _) ((gridPath_reindex _ _ 1).trans (if_pos rfl))).trans
          σ.restrict_id_self))
      ((BordismFamilyOfDim.restrict_id_reindex _ hK _ _ _).trans
        ((BordismFamilyOfDim.restrict_id_congr (hface 0) (hK.reindex _ _) hJσ
          ((gridPath_reindex _ _ 0).trans (if_neg (by decide)))).trans hcut))
  -- the vertices run through thickenings
  have hend : ∀ (i : Fin 2) {X : ClosedManifold d} {a : X.carrier → ℕ → ℝ}
      (t : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ i).app (op ⦋0⦌) σ) X a),
      IsThickeningPath a a (r.map ((segalSpaceOne d).vertexMap ⦋1⦌ i)) := by
    intro i X a t
    let g := stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
    have he := IsEmbeddingFamily.of_isSmoothEmbedding (l := (SimplexCategory.mk 1).len) t.1
    have he₀ := IsEmbeddingFamily.of_isSmoothEmbedding (l := (SimplexCategory.mk 0).len) t.1
    have hconst : (σ.reindex some (fun _ ↦ OrderHom.id) π).reindex some g (𝟙 ⦋1⦌) =
        thickeningFamily ((σ.intervals.reindex (fun _ ↦ OrderHom.id) π).reindex g (𝟙 ⦋1⦌)) he := by
      rw [BordismFamilyOfDim.reindex_reindex]
      have h₁ : σ.reindex some g (𝟙 ⦋0⦌) = thickeningFamily (σ.intervals.reindex g (𝟙 ⦋0⦌)) he₀ :=
        t.eq_thickeningFamily
      have h₂ := (congrArg (fun τ ↦ τ.reindex some (fun _ ↦ OrderHom.id) π) h₁).trans
        (thickeningFamily_reindex _ he₀ (fun _ ↦ OrderHom.id) π)
      simp only [BordismFamilyOfDim.reindex_reindex, IntervalGrid.reindex_reindex,
        Category.comp_id] at h₂
      simp only [IntervalGrid.reindex_reindex, Category.id_comp]
      exact h₂
    refine ⟨K.reindex g (𝟙 ⦋1⦌), fun _ ↦ a, he, ?_, rfl, rfl⟩
    exact (BordismFamilyOfDim.restrict_id_reindex _ hK some g (𝟙 ⦋1⦌)).trans
      ((BordismFamilyOfDim.restrict_id_congr hconst (hK.reindex g _) (hK.reindex g _) rfl).trans
        (thickeningFamily_restrict _ _ (hK.reindex g _)))
  exact normalClass_eq_of_path hP r t₀ t₁ _ _ (hend 0 t₀) (hend 1 t₁)

end Canon.Bordism
