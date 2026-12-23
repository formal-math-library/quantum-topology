import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.EmbeddingBlend
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Kan
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphEmbedding
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EdgeClass

/-!
# Paths between thickenings of one closed manifold

Any two thickenings of a closed manifold, over any intervals and by any embeddings, are joined by
the thickening of a family of embeddings over the edge, and any two such paths are homotopic
relative to their ends: two families with the same ends are blended over the square, a multiple of
an embedding being written into fresh coordinates away from the ends. The thickenings of one
manifold are therefore canonically isomorphic in the path groupoid of the objects.

## Main definitions

* `Canon.Bordism.IsThickeningPath`: paths which are thickened families of embeddings.
* `Canon.Bordism.thickeningHom`, `Canon.Bordism.thickeningIso`: the canonical class of such paths.
* `Canon.Bordism.thickeningObjIso`: its isomorphism in the homotopy category of the bordisms in
  one direction.

## Main results

* `Canon.Bordism.exists_isThickeningPath`, `Canon.Bordism.IsThickeningPath.cls_eq`.
* `Canon.Bordism.thickeningHom_refl`, `Canon.Bordism.thickeningHom_comp`.
* `Canon.Bordism.pathHom_eq_thickeningObjIso_hom`.
-/

open CategoryTheory Simplicial Opposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open PathGroupoid

attribute [local instance] kanComplex_pBordOfDim

variable {d : ℕ} {M : ClosedManifold d} {b c : SimplexCategory}

/-! ### Coordinates on the simplices -/

/-- A constant map of simplices takes every point to the vertex. -/
theorem map_const_eq_vertex {n : ℕ} (i : Fin (n + 1)) (s : TopologicalSimplex b.len) :
    TopologicalSimplex.map (SimplexCategory.const b ⦋n⦌ i) s = stdSimplex.vertex i := by
  refine Subtype.ext (funext fun a ↦ ?_)
  show FunOnFinite.linearMap ℝ ℝ (fun _ ↦ i) s.1 a = _
  rw [FunOnFinite.linearMap_apply_apply]
  rcases eq_or_ne a i with rfl | h
  · simpa using s.2.2
  · simp [h, h.symm]

/-- Points of the edge with last coordinate `0` or `1` are vertices. -/
theorem eq_vertex_of_apply_one {s : TopologicalSimplex 1} (h : s.1 1 = 0 ∨ s.1 1 = 1) :
    s = stdSimplex.vertex 0 ∨ s = stdSimplex.vertex 1 := by
  have hsum : s.1 0 + s.1 1 = 1 := (Fin.sum_univ_two _).symm.trans s.2.2
  rcases h with h | h
  · refine .inl (Subtype.ext (funext fun a ↦ ?_))
    fin_cases a <;> simp_all
  · refine .inr (Subtype.ext (funext fun a ↦ ?_))
    fin_cases a <;> simp_all

/-- A coordinate of the image of a point under a map of simplices, as a point of the unit
interval. -/
def simplexCoord {n : ℕ} (ρ : b ⟶ ⦋n⦌) (i : Fin (n + 1)) :
    C(TopologicalSimplex b.len, unitInterval) where
  toFun s := ⟨(TopologicalSimplex.map ρ s).1 i,
    (TopologicalSimplex.map ρ s).2.1 i,
    (Finset.single_le_sum (fun j _ ↦ (TopologicalSimplex.map ρ s).2.1 j)
      (Finset.mem_univ i)).trans_eq
      (TopologicalSimplex.map ρ s).2.2⟩
  continuous_toFun := (((continuous_apply i).comp continuous_subtype_val).comp
    (TopologicalSimplex.map ρ).continuous).subtype_mk _

/-- At a vertex a coordinate is `1` or `0`. -/
theorem simplexCoord_const {n : ℕ} (i j : Fin (n + 1)) (s : TopologicalSimplex b.len) :
    (simplexCoord (SimplexCategory.const b ⦋n⦌ i) j s : ℝ) = if j = i then 1 else 0 := by
  simp [simplexCoord, map_const_eq_vertex, stdSimplex.vertex, Pi.single_apply]

/-- Coordinates of points of simplices compose with maps of simplices. -/
theorem simplexCoord_comp {n : ℕ} (θ : b ⟶ c) (ρ : c ⟶ ⦋n⦌) (i : Fin (n + 1)) :
    simplexCoord (θ ≫ ρ) i = (simplexCoord ρ i).comp (TopologicalSimplex.map θ) := by
  refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
  simp [simplexCoord]

/-! ### Grids -/

variable {k : Fin 1 → ℕ}

/-- Blending two grids commutes with reindexing along a map of simplices. -/
theorem IntervalGrid.reindex_combine (I J : IntervalGrid k c.len)
    (u : C(TopologicalSimplex c.len, unitInterval)) (θ : b ⟶ c) :
    (I.combine J u).reindex (fun _ ↦ OrderHom.id) θ =
      (I.reindex (fun _ ↦ OrderHom.id) θ).combine (J.reindex (fun _ ↦ OrderHom.id) θ)
        (u.comp (TopologicalSimplex.map θ)) := by
  funext i
  ext t s <;> simp [IntervalGrid.combine, IntervalFamily.combine, IntervalGrid.reindex,
    IntervalFamily.reindex]

/-- A blend of two grids with weight `0` is the first. -/
theorem IntervalGrid.combine_of_zero {l : ℕ} (I J : IntervalGrid k l)
    {u : C(TopologicalSimplex l, unitInterval)} (hu : ∀ s, (u s : ℝ) = 0) : I.combine J u = I := by
  funext i
  ext t s <;> simp [IntervalGrid.combine, IntervalFamily.combine, hu]

/-- A blend of two grids with weight `1` is the second. -/
theorem IntervalGrid.combine_of_one {l : ℕ} (I J : IntervalGrid k l)
    {u : C(TopologicalSimplex l, unitInterval)} (hu : ∀ s, (u s : ℝ) = 1) : I.combine J u = J := by
  funext i
  ext t s <;> simp [IntervalGrid.combine, IntervalFamily.combine, hu]

/-- A grid blended with itself is itself. -/
theorem IntervalGrid.combine_self {l : ℕ} (I : IntervalGrid k l)
    (u : C(TopologicalSimplex l, unitInterval)) : I.combine I u = I := by
  funext i
  ext t s <;> simp [IntervalGrid.combine, IntervalFamily.combine] <;> ring

/-- Thickenings of equal families on equal grids are equal. -/
theorem thickeningFamily_congr {l : ℕ} {f g : TopologicalSimplex l → M.carrier → ℕ → ℝ}
    {I J : IntervalGrid k l} {hf : IsEmbeddingFamily f} {hg : IsEmbeddingFamily g} (hI : I = J)
    (h : ∀ s, f s = g s) : thickeningFamily I hf = thickeningFamily J hg := by
  obtain rfl : f = g := funext h
  subst hI
  rfl

/-- The thickened family pulled back to the member at a vertex. -/
theorem thickeningFamily_reindex_const {n : ℕ} {f : TopologicalSimplex n → M.carrier → ℕ → ℝ}
    (I : IntervalGrid k n) (hf : IsEmbeddingFamily f) (i : Fin (n + 1)) :
    (thickeningFamily I hf).reindex some (fun _ ↦ OrderHom.id)
        (SimplexCategory.const b ⦋n⦌ i) =
      thickeningFamily (I.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.const b ⦋n⦌ i))
        (hf.comp (continuous_const (y := stdSimplex.vertex i))) :=
  (thickeningFamily_reindex I hf _ _).trans
    (thickeningFamily_congr rfl fun s ↦ congrArg f (map_const_eq_vertex i s))

/-! ### Paths -/

variable {L : (MultiSimplex 1)ᵒᵖ}

variable {u v w : ((PBordOfDim (d + 1) 1).obj (SegalGamma.mk 1, L)) _⦋0⦌}
  {e e' e'' : M.carrier → ℕ → ℝ}

/-- A thickening is the thickened constant family. -/
theorem IsThickening.eq_thickeningFamily (h : IsThickening v M e) :
    v = thickeningFamily v.intervals (IsEmbeddingFamily.of_isSmoothEmbedding (l := 0) h.1) := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ ?_)
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact h.2

/-- A path of objects which is the thickening of a family of embeddings from `e` to `e'`, over any
intervals. -/
def IsThickeningPath (e e' : M.carrier → ℕ → ℝ) (γ : SSet.Edge v w) : Prop :=
  ∃ (I : IntervalGrid (fun i ↦ (L.unop i).len) 1)
    (f : TopologicalSimplex 1 → M.carrier → ℕ → ℝ) (hf : IsEmbeddingFamily f),
    γ.edge = thickeningFamily I hf ∧ f (stdSimplex.vertex 0) = e ∧ f (stdSimplex.vertex 1) = e'

section Square

variable {I J : IntervalGrid k 1} {f g : TopologicalSimplex 1 → M.carrier → ℕ → ℝ}
  (hf : IsEmbeddingFamily f) (hg : IsEmbeddingFamily g)
  (h₀ : f (stdSimplex.vertex 0) = g (stdSimplex.vertex 0))
  (h₁ : f (stdSimplex.vertex 1) = g (stdSimplex.vertex 1))
  {R : ℕ} (hzf : ∀ s x j, R ≤ j → f s x j = 0) (hzg : ∀ s x j, R ≤ j → g s x j = 0)

/-- The weight of the fresh coordinates over the square: it vanishes on the boundary only. -/
def squareWeight (τ ρ : b ⟶ ⦋1⦌) (s : TopologicalSimplex b.len) : ℝ :=
  (simplexCoord ρ 1 s : ℝ) * (1 - simplexCoord ρ 1 s) *
    ((simplexCoord τ 1 s : ℝ) * (1 - simplexCoord τ 1 s))

include hf hg h₀ h₁ hzf hzg in
/-- Two families with the same ends blended over the square are a family. -/
theorem isEmbeddingFamily_square (τ ρ : b ⟶ ⦋1⦌) :
    IsEmbeddingFamily fun s x ↦ blendCoords R (simplexCoord ρ 1 s : ℝ) (squareWeight τ ρ s)
      (f (TopologicalSimplex.map τ s) x) (g (TopologicalSimplex.map τ s) x)
      (f (stdSimplex.vertex 0) x) := by
  have hc : ∀ σ : b ⟶ ⦋1⦌, Continuous fun s ↦ (simplexCoord σ 1 s : ℝ) := fun σ ↦
    continuous_subtype_val.comp (simplexCoord σ 1).continuous
  refine (hf.comp_map τ).blend (hg.comp_map τ) (hf.comp continuous_const) (hc ρ)
    (((hc ρ).mul (continuous_const.sub (hc ρ))).mul ((hc τ).mul (continuous_const.sub (hc τ))))
    (fun s hw ↦ ?_) (fun s ↦ hzf _) fun s ↦ hzg _
  replace hw : (simplexCoord ρ 1 s : ℝ) * (1 - simplexCoord ρ 1 s) *
      ((simplexCoord τ 1 s : ℝ) * (1 - simplexCoord τ 1 s)) = 0 := hw
  simp only [mul_eq_zero, sub_eq_zero] at hw
  rcases hw with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h.symm)
  · refine .inr (.inr ?_)
    rcases eq_vertex_of_apply_one (s := TopologicalSimplex.map τ s) (h.imp id Eq.symm) with h' | h'
    · simpa [h'] using h₀
    · simpa [h'] using h₁

/-- The thickening over the square of the blend of two families with the same ends. -/
def thickeningSquare (τ ρ : b ⟶ ⦋1⦌) (I J : IntervalGrid k 1) :
    BordismFamilyOfDim (d + 1) 1 1 k b.len :=
  thickeningFamily ((I.reindex (fun _ ↦ OrderHom.id) τ).combine
      (J.reindex (fun _ ↦ OrderHom.id) τ) (simplexCoord ρ 1))
    (isEmbeddingFamily_square hf hg h₀ h₁ hzf hzg τ ρ)

/-- Reindexing a square of thickenings composes the two maps to the interval. -/
theorem thickeningSquare_reindex (τ ρ : c ⟶ ⦋1⦌) (θ : b ⟶ c) :
    (thickeningSquare hf hg h₀ h₁ hzf hzg τ ρ I J).reindex some (fun _ ↦ OrderHom.id) θ =
      thickeningSquare hf hg h₀ h₁ hzf hzg (θ ≫ τ) (θ ≫ ρ) I J := by
  refine (thickeningFamily_reindex _ _ _ _).trans (thickeningFamily_congr ?_ fun s ↦ ?_)
  · rw [IntervalGrid.reindex_combine, IntervalGrid.reindex_reindex, IntervalGrid.reindex_reindex,
      simplexCoord_comp]
    rfl
  · simp [squareWeight, simplexCoord_comp]

/-- A square of thickenings with the blend at `0` is the thickening on the first grid. -/
theorem thickeningSquare_left (τ ρ : b ⟶ ⦋1⦌) (hρ : ρ = SimplexCategory.const b ⦋1⦌ 0) :
    thickeningSquare hf hg h₀ h₁ hzf hzg τ ρ I J =
      (thickeningFamily I hf).reindex some (fun _ ↦ OrderHom.id) τ := by
  subst hρ
  rw [thickeningFamily_reindex]
  refine thickeningFamily_congr (IntervalGrid.combine_of_zero _ _ fun s ↦ by
    simp [simplexCoord_const]) fun s ↦ funext fun x ↦ ?_
  exact blendCoords_left _ (by simp [squareWeight, simplexCoord_const]) (hzf _ x)
    (.inl (by simp [simplexCoord_const]))

/-- A square of thickenings with the blend at `1` is the thickening on the second grid. -/
theorem thickeningSquare_right (τ ρ : b ⟶ ⦋1⦌) (hρ : ρ = SimplexCategory.const b ⦋1⦌ 1) :
    thickeningSquare hf hg h₀ h₁ hzf hzg τ ρ I J =
      (thickeningFamily J hg).reindex some (fun _ ↦ OrderHom.id) τ := by
  subst hρ
  rw [thickeningFamily_reindex]
  refine thickeningFamily_congr (IntervalGrid.combine_of_one _ _ fun s ↦ by
    simp [simplexCoord_const]) fun s ↦ funext fun x ↦ ?_
  exact blendCoords_right _ (by simp [squareWeight, simplexCoord_const]) (hzg _ x)
    (by simp [simplexCoord_const])

/-- Where the two grids agree, a square of thickenings is the thickening on either. -/
theorem thickeningSquare_end (τ ρ : b ⟶ ⦋1⦌) (i : Fin 2) (hτ : τ = SimplexCategory.const b ⦋1⦌ i)
    (hI : I.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) =
      J.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) :
    thickeningSquare hf hg h₀ h₁ hzf hzg τ ρ I J =
      (thickeningFamily I hf).reindex some (fun _ ↦ OrderHom.id) τ := by
  subst hτ
  have hI' : I.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.const b ⦋1⦌ i) =
      J.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.const b ⦋1⦌ i) := by
    have := congrArg (fun K ↦ IntervalGrid.reindex K (fun _ ↦ OrderHom.id)
      (SimplexCategory.const b ⦋0⦌ 0)) hI
    simpa [IntervalGrid.reindex_reindex] using this
  rw [thickeningFamily_reindex]
  refine thickeningFamily_congr (by rw [← hI', IntervalGrid.combine_self]) fun s ↦
    funext fun x ↦ ?_
  refine blendCoords_left _ ?_ (hzf _ x) (.inr ?_)
  · fin_cases i <;> simp [squareWeight, simplexCoord_const]
  · fin_cases i <;> simp [map_const_eq_vertex, h₀, h₁]

end Square

/-- Two thickened families with the same ends give homotopic paths. -/
theorem IsThickeningPath.cls_eq {γ γ' : SSet.Edge v w} (h : IsThickeningPath e e' γ)
    (h' : IsThickeningPath e e' γ') : cls γ = cls γ' := by
  obtain ⟨I, f, hf, hγ, hf0, hf1⟩ := h
  obtain ⟨J, g, hg, hγ', hg0, hg1⟩ := h'
  obtain ⟨R₁, hR₁⟩ := hf.exists_bound
  obtain ⟨R₂, hR₂⟩ := hg.exists_bound
  have h₀ := hf0.trans hg0.symm
  have h₁ := hf1.trans hg1.symm
  have hzf : ∀ s x j, max R₁ R₂ ≤ j → f s x j = 0 := fun s x j hj ↦
    hR₁ s x j ((le_max_left _ _).trans hj)
  have hzg : ∀ s x j, max R₁ R₂ ≤ j → g s x j = 0 := fun s x j hj ↦
    hR₂ s x j ((le_max_right _ _).trans hj)
  let X := (PBordOfDim (d + 1) 1).obj (SegalGamma.mk 1, L)
  have hI : ∀ i : Fin 2, I.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) =
      J.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) := by
    have hs : X.δ 1 γ.edge = X.δ 1 γ'.edge := γ.src_eq.trans γ'.src_eq.symm
    have ht : X.δ 0 γ.edge = X.δ 0 γ'.edge := γ.tgt_eq.trans γ'.tgt_eq.symm
    rw [hγ, hγ'] at hs ht
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [← SimplexCategory.δ_one_eq_const]
      exact congrArg BordismFamilyOfDim.intervals hs
    · rw [← SimplexCategory.δ_zero_eq_const]
      exact congrArg BordismFamilyOfDim.intervals ht
  let S {b : SimplexCategory} (τ ρ : b ⟶ ⦋1⦌) : X.obj (op b) :=
    thickeningSquare hf hg h₀ h₁ hzf hzg τ ρ I J
  have hS : ∀ {b c : SimplexCategory} (θ : b ⟶ c) (τ ρ : c ⟶ ⦋1⦌) {τ' ρ' : b ⟶ ⦋1⦌},
      θ ≫ τ = τ' → θ ≫ ρ = ρ' → X.map θ.op (S τ ρ) = S τ' ρ' :=
    fun θ τ ρ _ _ hτ hρ ↦ (thickeningSquare_reindex hf hg h₀ h₁ hzf hzg τ ρ θ).trans
      (by subst hτ hρ; rfl)
  have hend : ∀ {b : SimplexCategory} (ρ : b ⟶ ⦋1⦌) (i : Fin 2),
      S (SimplexCategory.const b ⦋1⦌ i) ρ = X.map (SimplexCategory.const b ⦋1⦌ i).op γ.edge :=
    fun ρ i ↦ (thickeningSquare_end hf hg h₀ h₁ hzf hzg _ ρ i rfl (hI i)).trans (by rw [hγ]; rfl)
  have hl : S (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) = γ.edge :=
    (thickeningSquare_left hf hg h₀ h₁ hzf hzg _ _ rfl).trans
      ((BordismFamilyOfDim.reindex_id _).trans hγ.symm)
  have hr : S (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) = γ'.edge :=
    (thickeningSquare_right hf hg h₀ h₁ hzf hzg _ _ rfl).trans
      ((BordismFamilyOfDim.reindex_id _).trans hγ'.symm)
  have hsrc : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op γ.edge = v := by
    rw [← SimplexCategory.δ_one_eq_const]; exact γ.src_eq
  have htgt : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op γ.edge = w := by
    rw [← SimplexCategory.δ_zero_eq_const]; exact γ.tgt_eq
  have hdeg : ∀ (i : Fin 2) {x : X _⦋0⦌}, X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op γ.edge = x →
      X.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ i).op γ.edge = (SSet.Edge.id x).edge := by
    rintro i x rfl
    rw [SSet.Edge.id_edge, SimplicialObject.σ_def, ← Functor.map_comp_apply, ← op_comp]
    congr 4
  let D : SSet.Edge (X := X) v w := SSet.Edge.mk (S (𝟙 _) (𝟙 _))
    ((hS (SimplexCategory.δ 1) _ _ (Category.comp_id _) (Category.comp_id _)).trans (by
      rw [SimplexCategory.δ_one_eq_const, hend, hsrc]))
    ((hS (SimplexCategory.δ 0) _ _ (Category.comp_id _) (Category.comp_id _)).trans (by
      rw [SimplexCategory.δ_zero_eq_const, hend, htgt]))
  have c₁ : cls γ ≫ cls (SSet.Edge.id w) = cls D := cls_comp <|
    SSet.Edge.CompStruct.mk (S (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.σ (0 : Fin 2)))
      ((hS (SimplexCategory.δ 2) _ _ (by decide) (by decide)).trans hl)
      ((hS (SimplexCategory.δ 0) _ _ (τ' := SimplexCategory.const _ _ 1) (ρ' := 𝟙 _)
        (by decide) (by decide)).trans ((hend _ 1).trans (hdeg 1 htgt)))
      (hS (SimplexCategory.δ 1) _ _ (by decide) (by decide))
  have c₂ : cls (SSet.Edge.id v) ≫ cls γ' = cls D := cls_comp <|
    SSet.Edge.CompStruct.mk (S (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.σ (1 : Fin 2)))
      ((hS (SimplexCategory.δ 2) _ _ (τ' := SimplexCategory.const _ _ 0) (ρ' := 𝟙 _)
        (by decide) (by decide)).trans ((hend _ 0).trans (hdeg 0 hsrc)))
      ((hS (SimplexCategory.δ 0) _ _ (by decide) (by decide)).trans hr)
      (hS (SimplexCategory.δ 1) _ _ (by decide) (by decide))
  rw [cls_id, Category.comp_id] at c₁
  rw [cls_id, Category.id_comp] at c₂
  exact c₁.trans c₂.symm

/-- A constant path at a thickening is a thickened family. -/
theorem IsThickening.isThickeningPath_id (h : IsThickening v M e) :
    IsThickeningPath e e (SSet.Edge.id v) := by
  refine ⟨IntervalGrid.reindex (b := ⦋0⦌) (a := ⦋1⦌) v.intervals (fun _ ↦ OrderHom.id)
      (SimplexCategory.σ (0 : Fin 1)), fun _ ↦ e,
    IsEmbeddingFamily.of_isSmoothEmbedding h.1, ?_, rfl, rfl⟩
  conv_lhs => rw [SSet.Edge.id_edge, h.eq_thickeningFamily]
  exact thickeningFamily_reindex (a := ⦋1⦌) (b := ⦋0⦌) _ _ _ _

/-- A thickened family over the edge between thickenings, as a path. -/
theorem exists_isThickeningPath_of_family (hv : IsThickening v M e) (hw : IsThickening w M e')
    {I : IntervalGrid (fun i ↦ (L.unop i).len) 1}
    {f : TopologicalSimplex 1 → M.carrier → ℕ → ℝ} (hf : IsEmbeddingFamily f)
    (h₀ : f (stdSimplex.vertex 0) = e) (h₁ : f (stdSimplex.vertex 1) = e')
    (hI₀ : IntervalGrid.reindex (b := ⦋1⦌) (a := ⦋0⦌) I (fun _ ↦ OrderHom.id)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = v.intervals)
    (hI₁ : IntervalGrid.reindex (b := ⦋1⦌) (a := ⦋0⦌) I (fun _ ↦ OrderHom.id)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = w.intervals) :
    ∃ γ : SSet.Edge v w, IsThickeningPath e e' γ ∧ γ.edge = thickeningFamily I hf := by
  refine ⟨SSet.Edge.mk (thickeningFamily I hf) ?_ ?_, ⟨I, f, hf, rfl, h₀, h₁⟩, rfl⟩
  · rw [hv.eq_thickeningFamily, SimplicialObject.δ_def, SimplexCategory.δ_one_eq_const]
    exact (thickeningFamily_reindex_const (b := ⦋0⦌) I hf 0).trans
      (thickeningFamily_congr hI₀ fun _ ↦ h₀)
  · rw [hw.eq_thickeningFamily, SimplicialObject.δ_def, SimplexCategory.δ_zero_eq_const]
    exact (thickeningFamily_reindex_const (b := ⦋0⦌) I hf 1).trans
      (thickeningFamily_congr hI₁ fun _ ↦ h₁)

/-- A grid over a point, constantly over a simplex. -/
theorem IntervalGrid.reindex_to_point (I : IntervalGrid k 0) (θ : (⦋0⦌ : SimplexCategory) ⟶ b)
    (π : b ⟶ ⦋0⦌) :
    (IntervalGrid.reindex (b := ⦋0⦌) I (fun _ ↦ OrderHom.id) π).reindex (fun _ ↦ OrderHom.id) θ =
      I := by
  rw [IntervalGrid.reindex_reindex, SimplexCategory.hom_zero_zero (θ ≫ π)]
  exact IntervalGrid.reindex_id (a := ⦋0⦌) I

/-- Two embeddings blended over the edge. -/
theorem exists_isEmbeddingFamily_blend {n : ℕ} {f g : TopologicalSimplex n → M.carrier → ℕ → ℝ}
    (hf : IsEmbeddingFamily f) (hg : IsEmbeddingFamily g)
    (he : IsEmbeddingFamily fun _ : TopologicalSimplex n ↦ e) {a : TopologicalSimplex n → ℝ}
    (ha : Continuous a) :
    ∃ F, IsEmbeddingFamily F ∧ (∀ s, a s = 0 → F s = f s) ∧ ∀ s, a s = 1 → F s = g s := by
  obtain ⟨R₁, hR₁⟩ := hf.exists_bound
  obtain ⟨R₂, hR₂⟩ := hg.exists_bound
  refine ⟨_, hf.blend hg he (w := fun s ↦ a s * (1 - a s)) ha
      (ha.mul (continuous_const.sub ha)) (fun s hs ↦ ?_) (R := max R₁ R₂)
      (fun s x j hj ↦ hR₁ s x j ((le_max_left _ _).trans hj))
      (fun s x j hj ↦ hR₂ s x j ((le_max_right _ _).trans hj)),
    fun s hs ↦ funext fun x ↦ ?_, fun s hs ↦ funext fun x ↦ ?_⟩
  · rcases mul_eq_zero.1 hs with h | h
    · exact .inl h
    · exact .inr (.inl (sub_eq_zero.1 h).symm)
  · exact blendCoords_left _ (by simp [hs])
      (fun j hj ↦ hR₁ s x j ((le_max_left _ _).trans hj)) (.inl hs)
  · exact blendCoords_right _ (by simp [hs])
      (fun j hj ↦ hR₂ s x j ((le_max_right _ _).trans hj)) hs

/-- Any two thickenings of a closed manifold are joined by a thickened family of embeddings. -/
theorem exists_isThickeningPath (hv : IsThickening v M e) (hw : IsThickening w M e') :
    ∃ γ : SSet.Edge v w, IsThickeningPath e e' γ := by
  let u := simplexCoord (b := ⦋1⦌) (𝟙 ⦋1⦌) 1
  obtain ⟨F, hF, hF0, hF1⟩ := exists_isEmbeddingFamily_blend
    (IsEmbeddingFamily.of_isSmoothEmbedding (l := 1) hv.1)
    (IsEmbeddingFamily.of_isSmoothEmbedding (l := 1) hw.1)
    (IsEmbeddingFamily.of_isSmoothEmbedding (l := 1) hv.1)
    (a := fun s ↦ (u s : ℝ)) (continuous_subtype_val.comp u.continuous)
  let π : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.σ 0
  obtain ⟨γ, hγ, -⟩ := exists_isThickeningPath_of_family hv hw
    (I := (IntervalGrid.reindex (b := ⦋0⦌) v.intervals (fun _ ↦ OrderHom.id) π).combine
      (IntervalGrid.reindex (b := ⦋0⦌) w.intervals (fun _ ↦ OrderHom.id) π) u)
    hF (hF0 _ (by simp [u, simplexCoord, stdSimplex.vertex]))
    (hF1 _ (by simp [u, simplexCoord, stdSimplex.vertex]))
    (by rw [IntervalGrid.reindex_combine, IntervalGrid.combine_of_zero _ _ fun s ↦ by
      simp [u, simplexCoord, map_const_eq_vertex, stdSimplex.vertex]]
        exact IntervalGrid.reindex_to_point v.intervals _ π)
    (by rw [IntervalGrid.reindex_combine, IntervalGrid.combine_of_one _ _ fun s ↦ by
      simp [u, simplexCoord, map_const_eq_vertex, stdSimplex.vertex]]
        exact IntervalGrid.reindex_to_point w.intervals _ π)
  exact ⟨γ, hγ⟩

/-- Paths of thickenings are the sides of a triangle. -/
theorem exists_isThickeningPath_comp (hu : IsThickening u M e) (hv : IsThickening v M e')
    (hw : IsThickening w M e'') :
    ∃ (α : SSet.Edge u v) (β : SSet.Edge v w) (γ : SSet.Edge u w), IsThickeningPath e e' α ∧
      IsThickeningPath e' e'' β ∧ IsThickeningPath e e'' γ ∧ cls α ≫ cls β = cls γ := by
  let a := fun i : Fin 3 ↦ simplexCoord (b := ⦋2⦌) (𝟙 ⦋2⦌) i
  have hc := fun i : Fin 3 ↦ continuous_subtype_val.comp (a i).continuous
  have ha : ∀ i j : Fin 3, (a i (stdSimplex.vertex j) : ℝ) = if i = j then 1 else 0 := fun i j ↦ by
    simp [a, simplexCoord, stdSimplex.vertex, Pi.single_apply]
  have heu := IsEmbeddingFamily.of_isSmoothEmbedding (l := 2) hu.1
  obtain ⟨F₁, hF₁, hF₁0, hF₁1⟩ := exists_isEmbeddingFamily_blend heu
    (IsEmbeddingFamily.of_isSmoothEmbedding (l := 2) hv.1) heu (hc 1)
  obtain ⟨F, hF, hF0, hF1⟩ := exists_isEmbeddingFamily_blend hF₁
    (IsEmbeddingFamily.of_isSmoothEmbedding (l := 2) hw.1) heu (hc 2)
  let π : (⦋2⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  let P (K : IntervalGrid (fun i ↦ (L.unop i).len) 0) :=
    IntervalGrid.reindex (b := ⦋0⦌) K (fun _ ↦ OrderHom.id) π
  let G := ((P u.intervals).combine (P v.intervals) (a 1)).combine (P w.intervals) (a 2)
  have hG : ∀ {θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋2⦌} (i : Fin 3),
      θ = SimplexCategory.const _ _ i → IntervalGrid.reindex (b := ⦋2⦌) G (fun _ ↦ OrderHom.id) θ =
        ![u.intervals, v.intervals, w.intervals] i := by
    intro θ i hθ
    have hcoord : ∀ j s, ((a j).comp (TopologicalSimplex.map θ) s : ℝ) = if j = i then 1 else 0 :=
      fun j s ↦ by simp [hθ, map_const_eq_vertex, ha]
    simp only [G, IntervalGrid.reindex_combine, P, IntervalGrid.reindex_to_point]
    fin_cases i
    · rw [IntervalGrid.combine_of_zero _ _ fun s ↦ (hcoord 2 s).trans (by simp),
        IntervalGrid.combine_of_zero _ _ fun s ↦ (hcoord 1 s).trans (by simp)]
      rfl
    · rw [IntervalGrid.combine_of_zero _ _ fun s ↦ (hcoord 2 s).trans (by simp),
        IntervalGrid.combine_of_one _ _ fun s ↦ (hcoord 1 s).trans (by simp)]
      rfl
    · rw [IntervalGrid.combine_of_one _ _ fun s ↦ (hcoord 2 s).trans (by simp)]
      rfl
  have hval : ∀ i : Fin 3, F (stdSimplex.vertex i) = ![e, e', e''] i := by
    intro i
    fin_cases i
    · exact (hF0 _ (by simp [ha])).trans (hF₁0 _ (by simp [ha]))
    · exact (hF0 _ (by simp [ha])).trans (hF₁1 _ (by simp [ha]))
    · exact hF1 _ (by simp [ha])
  have hside : ∀ {x y : ((PBordOfDim (d + 1) 1).obj (SegalGamma.mk 1, L)) _⦋0⦌}
      {p q : M.carrier → ℕ → ℝ}, IsThickening x M p → IsThickening y M q →
      ∀ (j : Fin 3) (i₀ i₁ : Fin 3), (SimplexCategory.δ j).toOrderHom 0 = i₀ →
      (SimplexCategory.δ j).toOrderHom 1 = i₁ →
      ![u.intervals, v.intervals, w.intervals] i₀ = x.intervals →
      ![u.intervals, v.intervals, w.intervals] i₁ = y.intervals →
      ![e, e', e''] i₀ = p → ![e, e', e''] i₁ = q →
      ∃ α : SSet.Edge x y, IsThickeningPath p q α ∧
        α.edge = thickeningFamily (IntervalGrid.reindex (b := ⦋2⦌) G (fun _ ↦ OrderHom.id)
          (SimplexCategory.δ j)) (hF.comp_map (SimplexCategory.δ j)) := by
    intro x y p q hx hy j i₀ i₁ h0 h1 hx' hy' hp hq
    subst h0 h1
    refine exists_isThickeningPath_of_family hx hy _
      ((congrArg F (stdSimplex.map_vertex (S := ℝ) _ 0)).trans ((hval _).trans hp))
      ((congrArg F (stdSimplex.map_vertex (S := ℝ) _ 1)).trans ((hval _).trans hq))
      ((IntervalGrid.reindex_reindex _ _ _ _ _).trans ((hG _ ?_).trans hx'))
      ((IntervalGrid.reindex_reindex _ _ _ _ _).trans ((hG _ ?_).trans hy'))
    all_goals exact SimplexCategory.const_comp _ _ _
  obtain ⟨α, hα, hαe⟩ := hside hu hv 2 0 1 (by decide) (by decide) rfl rfl rfl rfl
  obtain ⟨β, hβ, hβe⟩ := hside hv hw 0 1 2 (by decide) (by decide) rfl rfl rfl rfl
  obtain ⟨γ, hγ, hγe⟩ := hside hu hw 1 0 2 (by decide) (by decide) rfl rfl rfl rfl
  refine ⟨α, β, γ, hα, hβ, hγ, cls_comp (SSet.Edge.CompStruct.mk (thickeningFamily G hF) ?_ ?_ ?_)⟩
  · exact (thickeningFamily_reindex (b := ⦋2⦌) (a := ⦋1⦌) G hF _ _).trans hαe.symm
  · exact (thickeningFamily_reindex (b := ⦋2⦌) (a := ⦋1⦌) G hF _ _).trans hβe.symm
  · exact (thickeningFamily_reindex (b := ⦋2⦌) (a := ⦋1⦌) G hF _ _).trans hγe.symm

/-! ### The canonical isomorphism -/

/-- The class of the paths between two thickenings of one manifold by families of embeddings. -/
def thickeningHom (hv : IsThickening v M e) (hw : IsThickening w M e') : vertex v ⟶ vertex w :=
  cls (exists_isThickeningPath hv hw).choose

/-- Every thickened family of embeddings between two thickenings is in the canonical class. -/
theorem IsThickeningPath.cls_eq_thickeningHom {γ : SSet.Edge v w} (hv : IsThickening v M e)
    (hw : IsThickening w M e') (h : IsThickeningPath e e' γ) : cls γ = thickeningHom hv hw :=
  h.cls_eq (exists_isThickeningPath hv hw).choose_spec

/-- The canonical class from a thickening to itself is the identity. -/
theorem thickeningHom_refl (hv : IsThickening v M e) : thickeningHom hv hv = 𝟙 (vertex v) :=
  (hv.isThickeningPath_id.cls_eq_thickeningHom hv hv).symm.trans (cls_id v)

/-- Canonical classes between thickenings compose. -/
theorem thickeningHom_comp (hu : IsThickening u M e) (hv : IsThickening v M e')
    (hw : IsThickening w M e'') :
    thickeningHom hu hv ≫ thickeningHom hv hw = thickeningHom hu hw := by
  obtain ⟨α, β, γ, hα, hβ, hγ, h⟩ := exists_isThickeningPath_comp hu hv hw
  rwa [hα.cls_eq_thickeningHom hu hv, hβ.cls_eq_thickeningHom hv hw,
    hγ.cls_eq_thickeningHom hu hw] at h

/-- The canonical isomorphism between two thickenings of one manifold. -/
@[simps]
def thickeningIso (hv : IsThickening v M e) (hw : IsThickening w M e') : vertex v ≅ vertex w where
  hom := thickeningHom hv hw
  inv := thickeningHom hw hv
  hom_inv_id := (thickeningHom_comp hv hw hv).trans (thickeningHom_refl hv)
  inv_hom_id := (thickeningHom_comp hw hv hw).trans (thickeningHom_refl hw)

/-! ### Change of the parametrising manifold -/

variable {N : ClosedManifold d}

/-- A thickening of a manifold is one of each diffeomorphic manifold. -/
theorem IsThickening.comp_diffeomorph (h : IsThickening v M e)
    (φ : Diffeomorph (𝓡 d) (𝓡 d) N.carrier M.carrier ∞) : IsThickening v N (e ∘ φ) := by
  obtain ⟨⟨R, hR, he⟩, hp⟩ := h
  refine ⟨⟨R, fun x j hj ↦ hR (φ x) j hj, ?_⟩, hp.trans ?_⟩
  · exact Canon.isSmoothEmbedding_comp_diffeomorph he φ
  · rw [show range (e ∘ φ) = range e from φ.toEquiv.surjective.range_comp e]

/-- A family of embeddings precomposed with a diffeomorphism is one. -/
theorem IsEmbeddingFamily.comp_diffeomorph {l : ℕ}
    {f : TopologicalSimplex l → M.carrier → ℕ → ℝ} (hf : IsEmbeddingFamily f)
    (φ : Diffeomorph (𝓡 d) (𝓡 d) N.carrier M.carrier ∞) :
    IsEmbeddingFamily fun s ↦ f s ∘ φ := by
  obtain ⟨q, R, G, ψ, hG, hψ, hval, hemb⟩ := hf
  refine ⟨q, R, fun z ↦ G (z.1, φ z.2), ψ, hG.comp (contMDiff_fst.prodMk
    (φ.contMDiff.comp contMDiff_snd)), hψ, fun s x ↦ hval s (φ x),
    fun s ↦ ⟨(hemb s).1.comp φ.injective, fun x ↦ ?_⟩⟩
  show Injective (mfderiv (𝓡 d) _ ((fun y ↦ G (ψ s, y)) ∘ φ) x)
  have hd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, Fin R → ℝ) (fun y ↦ G (ψ s, y)) (φ x) :=
    (hG.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  rw [mfderiv_comp x hd (φ.contMDiff.mdifferentiableAt (by simp))]
  exact ((hemb s).2 (φ x)).comp (φ.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- A path of thickenings is one for each diffeomorphic manifold. -/
theorem IsThickeningPath.comp_diffeomorph {γ : SSet.Edge v w} (h : IsThickeningPath e e' γ)
    (φ : Diffeomorph (𝓡 d) (𝓡 d) N.carrier M.carrier ∞) :
    IsThickeningPath (e ∘ φ) (e' ∘ φ) γ := by
  obtain ⟨I, f, hf, hγ, h₀, h₁⟩ := h
  refine ⟨I, _, hf.comp_diffeomorph φ, hγ.trans (BordismFamilyOfDim.ext rfl (funext fun β ↦
    Set.ext fun p ↦ and_congr_right fun _ ↦ ?_)), congrArg (· ∘ φ) h₀, congrArg (· ∘ φ) h₁⟩
  exact iff_of_eq (congrArg (p.1.1 ∈ ·) (φ.toEquiv.surjective.range_comp (f p.2))).symm

section HomotopyCategory

open SimplicialSpace (HomotopyCategory)
open SimplicialSpace.HomotopyCategory (ofPaths pathHom)

variable {hX : ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).IsSegalSpace}
  [∀ a, SSet.KanComplex (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).obj a)]
  {x y z : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌}

/-- The canonical isomorphism of two thickenings of one manifold in the homotopy category of the
bordisms in one direction. -/
def thickeningObjIso (hx : IsThickening x M e) (hy : IsThickening y M e') :
    (⟨x⟩ : HomotopyCategory _ hX) ≅ ⟨y⟩ :=
  (ofPaths hX).mapIso (thickeningIso hx hy)

/-- The class of a path of thickenings is the canonical isomorphism. -/
theorem pathHom_eq_thickeningObjIso_hom {γ : SSet.Edge x y} (hx : IsThickening x M e)
    (hy : IsThickening y M e') (h : IsThickeningPath e e' γ) :
    pathHom γ = (thickeningObjIso (hX := hX) hx hy).hom :=
  (HomotopyCategory.ofPaths_map γ).symm.trans
    (congrArg (ofPaths hX).map (h.cls_eq_thickeningHom hx hy))

/-- The canonical isomorphism from a thickening to itself is the identity. -/
theorem thickeningObjIso_refl (hx : IsThickening x M e) :
    thickeningObjIso (hX := hX) hx hx = Iso.refl _ :=
  Iso.ext ((congrArg (ofPaths hX).map (thickeningHom_refl hx)).trans ((ofPaths hX).map_id _))

/-- Canonical isomorphisms between thickenings compose. -/
theorem thickeningObjIso_trans (hx : IsThickening x M e) (hy : IsThickening y M e')
    (hz : IsThickening z M e'') :
    thickeningObjIso (hX := hX) hx hy ≪≫ thickeningObjIso hy hz = thickeningObjIso hx hz :=
  Iso.ext (((ofPaths hX).map_comp _ _).symm.trans
    (congrArg (ofPaths hX).map (thickeningHom_comp hx hy hz)))

end HomotopyCategory

end Canon.Bordism
