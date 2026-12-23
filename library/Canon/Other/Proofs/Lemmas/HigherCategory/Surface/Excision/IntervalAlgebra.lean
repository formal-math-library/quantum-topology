import Canon.Other.Proofs.Lemmas.HigherCategory.Surface.Excision.CollarIsotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Surface.Excision.InclusionEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.TopologicalSimplexZero
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Reparametrisation

/-!
# Inclusions of intervals under a height are equivalences

An inclusion of tuples which an isotopy inverts is sent to an equivalence. An inclusion of intervals
containing the same end points is inverted by moving the heights linearly, when the part of the
surface over the open interval is a product.

## Main results

* `Canon.SurfaceTuple.isEquivalenceEdge_chainSimplex_of_isotopy`
* `Canon.isEquivalenceEdge_chainSimplex_preimage`
-/

open CategoryTheory MonoidalCategory Opposite Set Simplicial TopologicalSpace Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanQuadrant 2) M]
  [IsManifold surfaceModel ∞ M] {k : SurfaceStructureKind}

namespace SurfaceTuple

/-- An inclusion of tuples is sent to an equivalence if an isotopy of the larger members keeps all
members and its stage at `1` carries the larger members into the smaller ones. -/
theorem isEquivalenceEdge_chainSimplex_of_isotopy (σ : SurfaceStructure M k)
    (c : ComposableArrows (SurfaceTuple M) 1) {S : Opens M} (G : OpensIsotopy M S)
    (hS : ∀ b, (c.obj 1).obj.member b ≤ S)
    (hV : ∀ t b (x : M), x ∈ (c.obj 1).obj.member b → G.toFun (t, x) ∈ (c.obj 1).obj.member b)
    (hU : ∀ t i b (x : M), (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.1.toFun i = some b →
      x ∈ (c.obj 0).obj.member i → G.toFun (t, x) ∈ (c.obj 0).obj.member i)
    (h₁ : ∀ b (x : M), x ∈ (c.obj 1).obj.member b → ∃ i,
      (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.1.toFun i = some b ∧
        G.toFun (1, x) ∈ (c.obj 0).obj.member i) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (chainSimplex σ (m := op ⦋1⦌) c)) := by
  let f₀ := (c.map (homOfLE (Fin.le_last (0 : Fin 2)))).hom.1
  let f₁ := (c.map (homOfLE (Fin.le_last (1 : Fin 2)))).hom.1
  let g := c.map (homOfLE (Fin.zero_le (1 : Fin 2)))
  have hg : f₀ = g.hom.1 ≫ f₁ := index_map_trans c (Fin.zero_le _) (Fin.le_last _)
  have hb : ∀ {i j}, f₀.toFun i = some j → ∃ b, g.hom.1.toFun i = some b ∧ f₁.toFun b = some j :=
    fun {i j} hij ↦ Option.bind_eq_some_iff.1 (hg ▸ hij : (g.hom.1 ≫ f₁).toFun i = some j)
  have hS₁ : ((c.obj 1).pushed σ f₁).support ≤ S :=
    iSup_le fun j ↦ iSup_le fun b ↦ hS b.1
  have hS₀ : ((c.obj 0).pushed σ f₀).support ≤ S :=
    (support_pushed_le σ g f₁ hg).trans hS₁
  have h00 : ∀ {l} (τ : C(TopologicalSimplex l, ℝ)),
      G.Carries σ (c.obj 0) (c.obj 0) f₀ f₀ τ := fun τ ↦ ⟨hS₀, fun s j x hx ↦ by
    obtain ⟨⟨i, hij⟩, hxi⟩ := Opens.mem_iSup.1 hx
    obtain ⟨b, hib, -⟩ := hb hij
    exact Opens.mem_iSup.2 ⟨⟨i, hij⟩, hU _ i b x hib hxi⟩⟩
  have h11 : ∀ {l} (τ : C(TopologicalSimplex l, ℝ)),
      G.Carries σ (c.obj 1) (c.obj 1) f₁ f₁ τ := fun τ ↦ ⟨hS₁, fun s j x hx ↦ by
    obtain ⟨b, hxb⟩ := Opens.mem_iSup.1 hx
    exact Opens.mem_iSup.2 ⟨b, hV _ b.1 x hxb⟩⟩
  have h10 : G.Carries σ (c.obj 1) (c.obj 0) f₁ f₀
      (ContinuousMap.const (TopologicalSimplex 0) 1) := ⟨hS₁, fun s j x hx ↦ by
    obtain ⟨⟨b, hbj⟩, hxb⟩ := Opens.mem_iSup.1 hx
    obtain ⟨i, hib, hxi⟩ := h₁ b x hxb
    refine Opens.mem_iSup.2 ⟨⟨i, ?_⟩, hxi⟩
    show f₀.toFun i = some j
    rw [hg]
    exact Option.bind_eq_some_iff.2 ⟨b, hib, hbj⟩⟩
  let τ : C(TopologicalSimplex 1, ℝ) :=
    ⟨fun s ↦ s.1 1, (continuous_apply 1).comp continuous_subtype_val⟩
  have hτ : ∀ (a : Fin 2) (s : TopologicalSimplex 0),
      τ (TopologicalSimplex.map (SimplexCategory.δ a : ⦋0⦌ ⟶ ⦋1⦌) s) = if a = 0 then 1 else 0 :=
    fun a s ↦ by
      rw [show s = stdSimplex.vertex 0 from Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _]
      fin_cases a <;> simp [τ, TopologicalSimplex.map, SimplexCategory.toTop₀, SimplexCategory.δ,
        stdSimplex.map_vertex, Pi.single_apply] <;> decide
  refine isEquivalenceEdge_chainSimplex σ c (OpensIsotopy.family h10)
    { edge := OpensIsotopy.family (h00 τ), src_eq := ?_, tgt_eq := ?_ }
    { edge := OpensIsotopy.family (h11 τ), src_eq := ?_, tgt_eq := ?_ }
  · exact (OpensIsotopy.family_comap _ _).trans ((OpensIsotopy.family_eq_inclusion _
      (𝟙 (c.obj 0)) (Category.id_comp f₀).symm (hτ 1)).trans (inclusion_self σ _ _ _ _))
  · exact (OpensIsotopy.family_comap _ _).trans ((OpensIsotopy.family_eq _
      (h00 (ContinuousMap.const _ 1)) (ContinuousMap.ext (hτ 0))).trans
        (OpensIsotopy.inclusion_comp_family h10 g hg (h00 _)).symm)
  · exact (OpensIsotopy.family_comap _ _).trans ((OpensIsotopy.family_eq_inclusion _
      (𝟙 (c.obj 1)) (Category.id_comp f₁).symm (hτ 1)).trans (inclusion_self σ _ _ _ _))
  · exact (OpensIsotopy.family_comap _ _).trans ((OpensIsotopy.family_eq _
      (h11 (ContinuousMap.const _ 1)) (ContinuousMap.ext (hτ 0))).trans
        (OpensIsotopy.family_comp_inclusion h10 g hg (h11 _)).symm)

end SurfaceTuple

namespace IntervalTuple

/-- A strongly cocartesian inclusion of tuples of intervals over an inert map only forgets
intervals and renumbers the others. -/
theorem member_eq_of_isStronglyCocartesian {T : Set ℝ} {U V : IntervalTuple T} (φ : U ⟶ V)
    (hi : SegalGamma.IsInert φ.hom.1)
    (h : (toGamma T).IsStronglyCocartesian ((toGamma T).map φ) φ) {i : Fin U.obj.index.card}
    {j : Fin V.obj.index.card} (hij : φ.hom.1.toFun i = some j) :
    U.obj.member i = V.obj.member j := by
  refine le_antisymm (φ.hom.2.1 i j hij) ?_
  let ι : Fin V.obj.index.card → Fin U.obj.index.card := fun b ↦ (hi b).choose
  have hι : ∀ {i b}, φ.hom.1.toFun i = some b → i = ι b := fun {i b} hib ↦
    (hi b).unique hib (hi b).choose_spec.1
  let W : IntervalTuple T := ⟨⟨V.obj.index, fun b ↦ U.obj.member (ι b)⟩,
    fun a b hab ↦ U.property.1 fun e ↦ hab <| Option.some_injective _
      ((hi a).choose_spec.1.symm.trans ((congrArg φ.hom.1.toFun e).trans (hi b).choose_spec.1)),
    fun b ↦ U.property.2 (ι b)⟩
  let φ' : U ⟶ W := ObjectProperty.homMk ⟨φ.hom.1, fun a b hab ↦ (hι hab) ▸ le_rfl,
    fun a a' b hne ha ha' ↦ absurd ((hι ha).trans (hι ha').symm) hne⟩
  have hL : (toGamma T).IsHomLift ((toGamma T).map φ) φ' := IsHomLift.map (toGamma T) φ'
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property (toGamma T)
    ((toGamma T).map φ) φ (𝟙 _) ((toGamma T).map φ) (Category.comp_id _).symm φ'
  have e : (toGamma T).map χ = 𝟙 V.obj.index :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (toGamma T) V W (𝟙 V.obj.index) χ hχ).symm
  have hχj : χ.hom.1.toFun j = some j := congrArg (fun u ↦ u.toFun j) e
  exact (χ.hom.2.1 j j hχj).trans (le_of_eq (congrArg U.obj.member (hι hij).symm))

end IntervalTuple

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanQuadrant 1) Y]

/-- Over a height whose part over the open interval is a product, an inclusion of tuples of
intervals over an inert map whose intervals contain the same end points is sent to an
equivalence. -/
theorem isEquivalenceEdge_chainSimplex_preimage {T : Set ℝ} (hT₁ : openInterval ⊆ T)
    (hT₂ : T ⊆ closedInterval) (f : C(M, T))
    (h : ∀ J : Opens T, _root_.IsConnected (J : Set T) → IsFinitarySurface (f ⁻¹' (J : Set T)))
    (e : Diffeomorph surfaceModel cylinderModel
      (⟨{x | (f x : ℝ) ∈ openInterval},
        isOpen_Ioo.preimage (continuous_subtype_val.comp f.continuous)⟩ : Opens M)
      (Y × openIntervalOpens) ∞) (he : ∀ x, ((e x).2 : ℝ) = f x.1)
    (σ : SurfaceStructure M k) (c : ComposableArrows (IntervalTuple T) 1)
    (hi : SegalGamma.IsInert c.hom.hom.1)
    (hend : ∀ i j, c.hom.hom.1.toFun i = some j → ∀ t : T, (t : ℝ) ∉ interior T →
      (t ∈ c.left.obj.member i ↔ t ∈ c.right.obj.member j)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (SurfaceTuple.chainSimplex σ (m := op ⦋1⦌)
      (c ⋙ IntervalTuple.preimage f h))) := by
  let fR : C(M, ℝ) := ⟨fun x ↦ f x, continuous_subtype_val.comp f.continuous⟩
  let ι : Fin c.right.obj.index.card → Fin c.left.obj.index.card := fun b ↦ (hi b).choose
  have hι : ∀ b, c.hom.hom.1.toFun (ι b) = some b := fun b ↦ (hi b).choose_spec.1
  let B : Fin c.right.obj.index.card → Set ℝ := fun b ↦ (↑) '' (c.right.obj.member b : Set T)
  let A : Fin c.right.obj.index.card → Set ℝ := fun b ↦ (↑) '' (c.left.obj.member (ι b) : Set T)
  have hnhds : ∀ (J : Opens T) (y : ℝ), y ∈ ((↑) '' (J : Set T) : Set ℝ) → y ∈ Ioo (-1 : ℝ) 1 →
      ((↑) '' (J : Set T) : Set ℝ) ∈ 𝓝 y := by
    rintro J _ ⟨z, hz, rfl⟩ hy
    obtain ⟨O, hO, hOJ⟩ := isOpen_induced_iff.1 J.isOpen
    refine mem_of_superset ((hO.inter isOpen_Ioo).mem_nhds ⟨?_, hy⟩)
      fun v hv ↦ ⟨⟨v, hT₁ hv.2⟩, ?_, rfl⟩
    · rw [← hOJ] at hz; exact hz
    · rw [← hOJ]; exact hv.1
  have hne : ∀ (J : Opens T) (v : ℝ), v ∈ ((↑) '' (J : Set T) : Set ℝ) → v = -1 ∨ v = 1 →
      ∃ z ∈ ((↑) '' (J : Set T) : Set ℝ), z ∈ Ioo (-1 : ℝ) 1 := by
    rintro J _ ⟨z, hz, rfl⟩ hv
    obtain ⟨O, hO, hOJ⟩ := isOpen_induced_iff.1 J.isOpen
    have hzO : z.1 ∈ closure (Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]; exact hT₂ z.2
    obtain ⟨v, hvO, hvI⟩ := mem_closure_iff.1 hzO O hO (by rw [← hOJ] at hz; exact hz)
    exact ⟨v, ⟨⟨v, hT₁ hvI⟩, by rw [← hOJ]; exact hvO, rfl⟩, hvI⟩
  have hAB : ∀ b, A b ⊆ B b := fun b ↦ image_mono (c.hom.hom.2.1 _ _ (hι b))
  have hBI : ∀ b, B b ⊆ Icc (-1) 1 := fun b ↦ image_subset_iff.2 fun z _ ↦ hT₂ z.2
  have hord : ∀ (J : Opens T), _root_.IsConnected (J : Set T) →
      ((↑) '' (J : Set T) : Set ℝ).OrdConnected := fun J hJ ↦
    (hJ.image _ continuous_subtype_val.continuousOn).isPreconnected.ordConnected
  have hmem : ∀ (J : Opens T) (z : T), (z : ℝ) ∈ ((↑) '' (J : Set T) : Set ℝ) ↔ z ∈ J :=
    fun J z ↦ Subtype.val_injective.mem_set_image
  have hAend : ∀ b (t : ℝ), t = -1 ∨ t = 1 → t ∈ B b → t ∈ A b := by
    rintro b _ ht ⟨z, hz, rfl⟩
    refine mem_image_of_mem _ ((hend _ b (hι b) z fun hzi ↦ ?_).2 hz)
    have := interior_mono hT₂ hzi
    rw [interior_Icc] at this
    rcases ht with h' | h' <;> simp [h'] at this
  choose R hR hR' hRm hR1 using fun b ↦ exists_reparametrisation_mapsTo
    ((c.left.property.2 (ι b)).nonempty.image _) (hord _ (c.left.property.2 (ι b))) (hAB b)
    (hBI b) (hnhds _) (hnhds _) (fun h' ↦ (hne _ 1 h' (Or.inr rfl)).imp fun z hz ↦
      ⟨hz.1, hz.2.2⟩)
    (fun h' ↦ (hne _ (-1) h' (Or.inl rfl)).imp fun z hz ↦ ⟨hz.1, hz.2.1⟩) (hAend b)
  obtain ⟨G, hG⟩ := exists_opensIsotopy_height fR e he (B := B)
    (fun x b hx ↦ by
      have hx' : f x ∈ c.right.obj.member b := (hmem _ _).1 hx
      exact mem_of_superset (((c.right.obj.member b).isOpen.preimage f.continuous).mem_nhds hx')
        fun x' hx'' ↦ (hmem _ _).2 hx'')
    (fun y a b ha hb ↦ by
      obtain ⟨z, hz, rfl⟩ := ha
      by_contra hne'
      exact (Opens.coe_disjoint.2 (c.right.property.1 hne')).le_bot ⟨hz, (hmem _ _).1 hb⟩)
    hBI (fun b ↦ hord _ (c.right.property.2 b)) R hR hR' (fun b ↦ (hRm b).mono_right (hAB b))
    hR1 (S := ⨆ b, ⟨f ⁻¹' (c.right.obj.member b : Set T),
      (c.right.obj.member b).isOpen.preimage f.continuous⟩)
    (fun x ↦ Opens.mem_iSup.trans (exists_congr fun b ↦ (hmem _ (f x)).symm))
  have hsegm : ∀ {s : Set ℝ}, s.OrdConnected → ∀ {a b : ℝ}, a ∈ s → b ∈ s → ∀ t,
      a + Real.smoothTransition t * (b - a) ∈ s := fun hs a b ha hb t ↦
    hs.uIcc_subset ha hb <| by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨_, ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, rfl⟩
  refine SurfaceTuple.isEquivalenceEdge_chainSimplex_of_isotopy σ _ G (fun b x hx ↦ ?_)
    (fun t b x hx ↦ ?_) (fun t i b x hib hx ↦ ?_) (fun b x hx ↦ ?_)
  · exact Opens.mem_iSup.2 ⟨b, hx⟩
  · have hxB : fR x ∈ B b := (hmem _ (f x)).2 hx
    refine (hmem _ _).1 ?_
    show fR (G.toFun (t, x)) ∈ B b
    rw [hG t x b hxB]
    exact hsegm (hord _ (c.right.property.2 b)) hxB (hAB b (hRm b hxB)) t
  · obtain rfl : i = ι b := (hi b).unique hib (hι b)
    have hxA : fR x ∈ A b := (hmem _ (f x)).2 hx
    refine (hmem _ _).1 ?_
    show fR (G.toFun (t, x)) ∈ A b
    rw [hG t x b (hAB b hxA)]
    exact hsegm (hord _ (c.left.property.2 _)) hxA (hRm b (hAB b hxA)) t
  · refine ⟨ι b, hι b, (hmem _ _).1 ?_⟩
    have hxB : fR x ∈ B b := (hmem _ (f x)).2 hx
    show fR (G.toFun (1, x)) ∈ A b
    rw [hG 1 x b hxB, Real.smoothTransition.one, one_mul, add_sub_cancel]
    exact hRm b hxB

end Canon
