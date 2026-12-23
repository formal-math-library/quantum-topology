import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementPair
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ThickeningPath
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ImageSum

/-!
# Paths of pairs of thickenings

The restrictions of a family of embeddings of a disjoint union to the summands have disjoint
images, so such a family over the interval gives a path of pairs at `⟨2⟩`, along which the
comparison of a pair with its fold is natural. Pairs of thickenings are pairs of constant
families.

## Main results

* `Canon.Bordism.IsEmbeddingFamily.comp_inl`, `Canon.Bordism.IsEmbeddingFamily.comp_inr`.
* `Canon.Bordism.thickeningPair_reindex`, `Canon.Bordism.eq_thickeningPair`.
* `Canon.Bordism.exists_isThickeningPath_pair`: the paths of pairs.
* `Canon.Bordism.thickeningObjIso_comp_imageSumIso`: independence of the pair.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {k : Fin 1 → ℕ} {M M' : ClosedManifold d}

section

variable {l : ℕ} {f : TopologicalSimplex l → (M.disjointUnion M').carrier → ℕ → ℝ}

/-- The restriction of a family to the first summand is a family. -/
theorem IsEmbeddingFamily.comp_inl (h : IsEmbeddingFamily f) :
    IsEmbeddingFamily fun s x ↦ f s (Sum.inl x) := by
  obtain ⟨q, R, G, φ, hG, hφ, hval, hemb⟩ := h
  refine ⟨q, R, fun p ↦ G (p.1, Sum.inl p.2), φ,
    hG.comp (contMDiff_fst.prodMk (ContMDiff.inl.comp contMDiff_snd)), hφ, fun s x ↦ hval s _,
    fun s ↦ ⟨(hemb s).1.comp Sum.inl_injective, fun x ↦ ?_⟩⟩
  have hs : ContMDiff (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞
      fun z : (M.disjointUnion M').carrier ↦ G (φ s, z) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hc := mfderiv_comp_inl ((hs (Sum.inl x)).mdifferentiableAt (by simp))
  show Injective (mfderiv (𝓡 d) _ ((fun z ↦ G (φ s, z)) ∘ Sum.inl) x)
  rw [hc]
  exact (hemb s).2 _

/-- The restriction of a family to the second summand is a family. -/
theorem IsEmbeddingFamily.comp_inr (h : IsEmbeddingFamily f) :
    IsEmbeddingFamily fun s x ↦ f s (Sum.inr x) := by
  obtain ⟨q, R, G, φ, hG, hφ, hval, hemb⟩ := h
  refine ⟨q, R, fun p ↦ G (p.1, Sum.inr p.2), φ,
    hG.comp (contMDiff_fst.prodMk (ContMDiff.inr.comp contMDiff_snd)), hφ, fun s x ↦ hval s _,
    fun s ↦ ⟨(hemb s).1.comp Sum.inr_injective, fun x ↦ ?_⟩⟩
  have hs : ContMDiff (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞
      fun z : (M.disjointUnion M').carrier ↦ G (φ s, z) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hc := mfderiv_comp_inr ((hs (Sum.inr x)).mdifferentiableAt (by simp))
  show Injective (mfderiv (𝓡 d) _ ((fun z ↦ G (φ s, z)) ∘ Sum.inr) x)
  rw [hc]
  exact (hemb s).2 _

/-- The restrictions of a family to the two summands have disjoint images. -/
theorem IsEmbeddingFamily.disjoint_inl_inr (h : IsEmbeddingFamily f) (s : TopologicalSimplex l) :
    Disjoint (range fun x ↦ f s (Sum.inl x)) (range fun x ↦ f s (Sum.inr x)) :=
  disjoint_left.2 fun _ ⟨_, hx⟩ ⟨_, hy⟩ ↦ Sum.inl_ne_inr (h.injective s (hx.trans hy.symm))

end

/-- Reindexing a pair of thickened families reindexes the grid and pulls the families back. -/
theorem thickeningPair_reindex {a b : SimplexCategory} {k' : Fin 1 → ℕ}
    {I : IntervalGrid k b.len} {e : TopologicalSimplex b.len → M.carrier → ℕ → ℝ}
    {e' : TopologicalSimplex b.len → M'.carrier → ℕ → ℝ} (he : IsEmbeddingFamily e)
    (he' : IsEmbeddingFamily e') (hd : ∀ s, Disjoint (range (e s)) (range (e' s)))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (thickeningPair I he he' hd).reindex some g f =
      thickeningPair (I.reindex g f) (he.comp_map f) (he'.comp_map f) fun _ ↦ hd _ := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ ?_)
  fin_cases β <;> refine Set.ext fun p ↦ ⟨fun ⟨hb, γ, hγ, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
  · obtain rfl : γ = 0 := Option.some_injective _ hγ
    exact ⟨hb, hp.2⟩
  · exact ⟨hp.1, 0, rfl, I.mapsTo_box_reindex g f (x := timeParam p) hp.1, hp.2⟩
  · obtain rfl : γ = 1 := Option.some_injective _ hγ
    exact ⟨hb, hp.2⟩
  · exact ⟨hp.1, 1, rfl, I.mapsTo_box_reindex g f (x := timeParam p) hp.1, hp.2⟩

/-- Pairs of equal thickened families on equal grids are equal. -/
theorem thickeningPair_congr {a : SimplexCategory} {I J : IntervalGrid k a.len}
    {e e₂ : TopologicalSimplex a.len → M.carrier → ℕ → ℝ}
    {e' e₂' : TopologicalSimplex a.len → M'.carrier → ℕ → ℝ} {he : IsEmbeddingFamily e}
    {he' : IsEmbeddingFamily e'} {hd : ∀ s, Disjoint (range (e s)) (range (e' s))}
    {he₂ : IsEmbeddingFamily e₂} {he₂' : IsEmbeddingFamily e₂'}
    {hd₂ : ∀ s, Disjoint (range (e₂ s)) (range (e₂' s))} (hI : I = J) (h : ∀ s, e s = e₂ s)
    (h' : ∀ s, e' s = e₂' s) :
    thickeningPair I he he' hd = thickeningPair J he₂ he₂' hd₂ := by
  obtain rfl : e = e₂ := funext h
  obtain rfl : e' = e₂' := funext h'
  subst hI
  rfl

/-- The first part of a pair of thickened families. -/
theorem thickeningPair_proj_zero {a : SimplexCategory} {I : IntervalGrid k a.len}
    {e : TopologicalSimplex a.len → M.carrier → ℕ → ℝ}
    {e' : TopologicalSimplex a.len → M'.carrier → ℕ → ℝ} (he : IsEmbeddingFamily e)
    (he' : IsEmbeddingFamily e') (hd : ∀ s, Disjoint (range (e s)) (range (e' s))) :
    (thickeningPair I he he' hd).reindex (SegalGamma.proj 2 0).toFun (fun _ ↦ OrderHom.id) (𝟙 a) =
      thickeningFamily I he := by
  unfold thickeningPair
  exact BordismFamilyOfDim.pair_proj_zero

/-- The second part of a pair of thickened families. -/
theorem thickeningPair_proj_one {a : SimplexCategory} {I : IntervalGrid k a.len}
    {e : TopologicalSimplex a.len → M.carrier → ℕ → ℝ}
    {e' : TopologicalSimplex a.len → M'.carrier → ℕ → ℝ} (he : IsEmbeddingFamily e)
    (he' : IsEmbeddingFamily e') (hd : ∀ s, Disjoint (range (e s)) (range (e' s))) :
    (thickeningPair I he he' hd).reindex (SegalGamma.proj 2 1).toFun (fun _ ↦ OrderHom.id) (𝟙 a) =
      thickeningFamily I he' := by
  unfold thickeningPair
  exact BordismFamilyOfDim.pair_proj_one

/-- A pair whose parts are thickenings is the pair of the constant families. -/
theorem eq_thickeningPair (w : BordismFamilyOfDim (d + 1) 1 2 k (SimplexCategory.mk 0).len)
    {e : M.carrier → ℕ → ℝ} {e' : M'.carrier → ℕ → ℝ}
    (h₀ : IsThickening (w.reindex (SegalGamma.proj 2 0).toFun (fun _ ↦ OrderHom.id) (𝟙 _)) M e)
    (h₁ : IsThickening (w.reindex (SegalGamma.proj 2 1).toFun (fun _ ↦ OrderHom.id) (𝟙 _)) M' e')
    (hd : Disjoint (range e) (range e')) :
    w = thickeningPair w.intervals (IsEmbeddingFamily.of_isSmoothEmbedding h₀.1)
      (IsEmbeddingFamily.of_isSmoothEmbedding h₁.1) fun _ ↦ hd := by
  have hI : w.intervals.reindex (fun _ ↦ OrderHom.id) (𝟙 (SimplexCategory.mk 0)) = w.intervals :=
    w.intervals.reindex_id
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ ?_)
  fin_cases β
  · refine ((BordismFamilyOfDim.reindex_proj_part w 0).symm.trans (h₀.2.trans ?_))
    show {p | timeParam p ∈ (w.intervals.reindex _ _).box ∧ _} = _
    rw [hI]
    rfl
  · refine ((BordismFamilyOfDim.reindex_proj_part w 1).symm.trans (h₁.2.trans ?_))
    show {p | timeParam p ∈ (w.intervals.reindex _ _).box ∧ _} = _
    rw [hI]
    rfl

/-- Pairs thickening the same two manifolds are joined by a path of pairs whose parts and fold
are thickened families of embeddings. -/
theorem exists_isThickeningPath_pair
    {v v' : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌}
    {a a' : M.carrier → ℕ → ℝ} {b b' : M'.carrier → ℕ → ℝ}
    (t₀ : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.proj 2 0)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v) M a)
    (t₁ : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.proj 2 1)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v) M' b)
    (t : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.sumMap 2)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v) (M.disjointUnion M') (Sum.elim a b))
    (t₀' : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.proj 2 0)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v') M a')
    (t₁' : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.proj 2 1)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v') M' b')
    (t' : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.sumMap 2)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v') (M.disjointUnion M') (Sum.elim a' b')) :
    ∃ γ : SSet.Edge v v',
      IsThickeningPath a a' (γ.map (((PBordOfDim (d + 1) 1).segalSpaces.map
        (SegalGamma.proj 2 0)).app (op ⦋0⦌))) ∧
      IsThickeningPath b b' (γ.map (((PBordOfDim (d + 1) 1).segalSpaces.map
        (SegalGamma.proj 2 1)).app (op ⦋0⦌))) ∧
      IsThickeningPath (M := M.disjointUnion M') (Sum.elim a b) (Sum.elim a' b')
        (γ.map (((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.sumMap 2)).app
          (op ⦋0⦌))) := by
  obtain ⟨γ, I, f, hf, hγ, hf₀, hf₁⟩ := exists_isThickeningPath t t'
  have hend : ∀ (w : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌)
      (x : M.carrier → ℕ → ℝ) (y : M'.carrier → ℕ → ℝ) (i : Fin 2)
      (_ : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.proj 2 0)).app
        (op ⦋0⦌)).app (op ⦋0⦌) w) M x)
      (_ : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.proj 2 1)).app
        (op ⦋0⦌)).app (op ⦋0⦌) w) M' y),
      f (stdSimplex.vertex i) = Sum.elim x y →
      IntervalGrid.reindex (b := ⦋1⦌) (a := ⦋0⦌) I (fun _ ↦ OrderHom.id)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) = w.intervals →
      BordismFamilyOfDim.reindex (b := ⦋1⦌) (a := ⦋0⦌)
        (thickeningPair (a := ⦋1⦌) I hf.comp_inl hf.comp_inr hf.disjoint_inl_inr) some
        (fun _ ↦ OrderHom.id) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) = w := by
    intro w x y i hx hy hfi hI
    have hd : Disjoint (range x) (range y) := by
      have := hf.disjoint_inl_inr (stdSimplex.vertex i)
      rwa [hfi] at this
    rw [eq_thickeningPair w hx hy hd, thickeningPair_reindex]
    exact thickeningPair_congr hI
      (fun s ↦ funext fun z ↦ by simp [map_const_eq_vertex, hfi])
      fun s ↦ funext fun z ↦ by simp [map_const_eq_vertex, hfi]
  have hs : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌).δ (1 : Fin 2)
      γ.edge = _ := γ.src_eq
  have ht : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌).δ (0 : Fin 2)
      γ.edge = _ := γ.tgt_eq
  rw [hγ, SimplicialObject.δ_def, SimplexCategory.δ_one_eq_const] at hs
  rw [hγ, SimplicialObject.δ_def, SimplexCategory.δ_zero_eq_const] at ht
  refine ⟨SSet.Edge.mk (thickeningPair (a := ⦋1⦌) I hf.comp_inl hf.comp_inr hf.disjoint_inl_inr)
      ?_ ?_, ⟨I, _, hf.comp_inl, ?_, ?_, ?_⟩, ⟨I, _, hf.comp_inr, ?_, ?_, ?_⟩,
      ⟨I, f, hf, ?_, hf₀, hf₁⟩⟩
  · rw [SimplicialObject.δ_def, SimplexCategory.δ_one_eq_const]
    exact hend v a b 0 t₀ t₁ hf₀
      ((congrArg BordismFamilyOfDim.intervals hs).trans v.intervals.reindex_id)
  · rw [SimplicialObject.δ_def, SimplexCategory.δ_zero_eq_const]
    exact hend v' a' b' 1 t₀' t₁' hf₁
      ((congrArg BordismFamilyOfDim.intervals ht).trans v'.intervals.reindex_id)
  · exact thickeningPair_proj_zero hf.comp_inl hf.comp_inr hf.disjoint_inl_inr
  · simp [hf₀]
  · simp [hf₁]
  · exact thickeningPair_proj_one hf.comp_inl hf.comp_inr hf.disjoint_inl_inr
  · simp [hf₀]
  · simp [hf₁]
  · exact (thickeningPair_fold hf.comp_inl hf.comp_inr hf.disjoint_inl_inr).trans
      (thickeningFamily_congr rfl fun s ↦ funext fun z ↦ by cases z <;> rfl)

section HomotopyCategory

open GammaSpace MonoidalCategory
open SimplicialSpace (HomotopyCategory)
open SimplicialSpace.HomotopyCategory (isoOfEdge pathHom)

attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct
attribute [local instance] kanComplex_pBordOfDim

/-- The isomorphism of a path of thickened embeddings is the canonical one. -/
theorem isoOfEdge_eq_thickeningObjIso
    {hX : ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).IsSegalSpace}
    [∀ a, SSet.KanComplex (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).obj a)]
    {x y : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌}
    {a a' : M.carrier → ℕ → ℝ} {γ : SSet.Edge y x} (hx : IsThickening x M a)
    (hy : IsThickening y M a') (h : IsThickeningPath a' a γ) :
    isoOfEdge (hX := hX) γ = thickeningObjIso hx hy :=
  Iso.ext_inv (pathHom_eq_thickeningObjIso_hom hy hx h)

/-- The comparison of a pair of thickened manifolds with its fold does not depend on the pair: it
commutes with the canonical isomorphisms of thickenings. -/
theorem thickeningObjIso_comp_imageSumIso
    {hB : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace}
    [∀ a, SSet.KanComplex (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).obj a)]
    {v v' : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌}
    {a a' : M.carrier → ℕ → ℝ} {b b' : M'.carrier → ℕ → ℝ}
    (t₀ : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.proj 2 0)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v) M a)
    (t₁ : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.proj 2 1)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v) M' b)
    (t : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.sumMap 2)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v) (M.disjointUnion M') (Sum.elim a b))
    (t₀' : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.proj 2 0)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v') M a')
    (t₁' : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.proj 2 1)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v') M' b')
    (t' : IsThickening ((((PBordOfDim (d + 1) 1).segalSpaces.map (SegalGamma.sumMap 2)).app
      (op ⦋0⦌)).app (op ⦋0⦌) v') (M.disjointUnion M') (Sum.elim a' b')) :
    let T : ∀ {X : ClosedManifold d} {e e' : X.carrier → ℕ → ℝ}
        {f : SegalGamma.mk 2 ⟶ SegalGamma.mk 1}, IsThickening _ X e → IsThickening _ X e' →
        (imagePart (hB := hB) (𝟙 (PBordOfDim (d + 1) 1)) f v ≅ imagePart (𝟙 _) f v') :=
      fun h h' ↦ thickeningObjIso h h'
    ((T t₀ t₀').hom ⊗ₘ (T t₁ t₁').hom) ≫ (imageSumIso (hB := hB) (𝟙 _) v').hom =
      (imageSumIso (hB := hB) (𝟙 _) v).hom ≫ (T t t').hom := by
  intro T
  obtain ⟨γ, h₀, h₁, h⟩ := exists_isThickeningPath_pair t₀' t₁' t' t₀ t₁ t
  have hsum := imageSumIso_edge (hB := hB) (𝟙 (PBordOfDim (d + 1) 1)) γ
  have e₀ := isoOfEdge_eq_thickeningObjIso (hX := hB.isSegalSpace_segalSpaces _) t₀ t₀' h₀
  have e₁ := isoOfEdge_eq_thickeningObjIso (hX := hB.isSegalSpace_segalSpaces _) t₁ t₁' h₁
  have e₂ := isoOfEdge_eq_thickeningObjIso (hX := hB.isSegalSpace_segalSpaces _) t t' h
  rw [show T t₀ t₀' = _ from e₀.symm, show T t₁ t₁' = _ from e₁.symm,
    show T t t' = _ from e₂.symm]
  exact hsum

end HomotopyCategory

end Canon.Bordism
