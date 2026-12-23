/-
Regions of a half-open cylinder on a surface that are products.
-/
import Canon.Lemmas.Links3.Manifold3.ThickenedTorusPiece
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.Topology.HomotopyEquivPathConnected
import Canon.Lemmas.Topology.EndProduct.Boundary
import Canon.Manifold3.Fibration.Proofs.Product
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.Irreducible
import Canon.Topology.ThreeManifold.Moise.Proofs

/-!
# Regions of a half-open cylinder that are products

Let a region below the top of the half-open cylinder on a compact surface with boundary have a
connected complement that reaches the open end.  Then it is irreducible.  So it is a product if the
inclusions of its top and its bottom are homotopy equivalences.

## Main results

* `EndProduct.isIrreducible_of_isPreconnected_compl`: such a region is irreducible.
* `EndProduct.exists_homeomorph_prod`: the product.
-/

open Set Function Topology TopManifold
open scoped Manifold ContDiff unitInterval

namespace EndProduct

section Irreducible

variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [ConnectedSpace P]

/-- The half-open cylinder on a compact connected surface with boundary is irreducible. -/
theorem isIrreducible_cylinder (hP : IsTopologicalManifold 2 P)
    (hb : (TopManifold.boundary 2 P).Nonempty) : Manifold3.IsIrreducible (P × Ioc (0 : ℝ) 1) := by
  have := hP.secondCountableTopology
  have := hP.t2Space
  let S := ↥(TopManifold.boundary 2 P)ᶜ
  have hSo : IsOpen (TopManifold.boundary 2 P)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hP.exists_halfSpace_chart).isOpen_compl
  have hSd := dense_compl_boundary_of_forall_exists_chart hP.exists_halfSpace_chart
  have : ConnectedSpace S :=
    isConnected_iff_connectedSpace.1 ⟨hSd.nonempty, isPreconnected_compl_boundary hP⟩
  have : NoncompactSpace S := not_compactSpace_iff.1 fun h => by
    have hc := (isCompact_iff_compactSpace.2 h).isClosed
    have hu := IsClopen.eq_univ ⟨hc, hSo⟩ hSd.nonempty
    exact hb.ne_empty (compl_univ_iff.1 hu)
  have hch : ∀ x : S, ∃ Ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ Ψ.source :=
    fun x => ((hP.of_isOpen hSo).exists_chart x).resolve_right fun h => x.2
      ((mem_boundary_iff_of_isOpenEmbedding hSo.isOpenEmbedding_subtypeVal x).2 h)
  choose Ψ hΨ using hch
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range Ψ, chartAt := Ψ, mem_chart_source := hΨ, chart_mem_atlas := mem_range_self }
  refine Manifold3.exists_ball_of_bicollar_of_isOpenEmbedding (M := S × ℝ)
    (fun _ hc => Manifold3.isIrreducible_prod_real_of_noncompact _ hc) fun c hc => ?_
  let s : ℝ → Ioc (0 : ℝ) 1 := fun r => ⟨r.sigmoid, r.sigmoid_pos, r.sigmoid_le_one⟩
  have hsr : ∀ t : Ioc (0 : ℝ) 1, (t : ℝ) < 1 → t ∈ range s := fun t ht => by
    obtain ⟨r, hr⟩ := Real.range_sigmoid.ge ⟨t.2.1, ht⟩
    exact ⟨r, Subtype.ext hr⟩
  have hs : IsOpenEmbedding s := by
    refine ⟨.of_comp (by fun_prop) (g := fun t : Ioc (0 : ℝ) 1 => (⟨t, t.2.1.le, t.2.2⟩ : I))
      (by fun_prop) isEmbedding_sigmoid, ?_⟩
    convert isOpen_lt continuous_subtype_val
      (continuous_const (y := (1 : ℝ)) (X := Ioc (0 : ℝ) 1)) using 1
    exact Subset.antisymm (range_subset_iff.2 fun r => r.sigmoid_lt_one) hsr
  refine ⟨Prod.map Subtype.val s, hSo.isOpenEmbedding_subtypeVal.prodMap hs, ?_⟩
  rintro _ ⟨p, rfl⟩
  have h := Published3.notMem_boundary_of_sphereCollar hc p
  have h' := (mem_boundary_prod_iff_of_halfSpace_charts (hP.exists_halfSpace_chart (c p).1)
    (isTopologicalManifold_Ioc.1.exists_halfSpace_chart (c p).2)).not.1 h
  rw [isTopologicalManifold_Ioc.2, not_or] at h'
  obtain ⟨r, hr⟩ := hsr (c p).2 ((c p).2.2.2.lt_of_ne h'.2)
  exact ⟨(⟨_, h'.1⟩, r), Prod.ext rfl hr⟩

/-- **A part of the half-open cylinder is irreducible** when the rest is connected and reaches the
open end, so that it does not lie in a ball. -/
theorem isIrreducible_of_isPreconnected_compl (hP : IsTopologicalManifold 2 P)
    (hb : (TopManifold.boundary 2 P).Nonempty) {Z U : Set (P × Ioc (0 : ℝ) 1)} (hU : IsOpen U)
    (hUZ : U ⊆ Z) (hZ : ∀ p : Z, p ∉ TopManifold.boundary 3 Z → p.1 ∈ U) (hc : IsPreconnected Uᶜ)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ p : P × Ioc (0 : ℝ) 1, (p.2 : ℝ) < ε → p ∉ U) :
    Manifold3.IsIrreducible Z := by
  intro c hcZ
  have := hP.t2Space
  have hm : ∀ p, (c p : P × Ioc (0 : ℝ) 1) ∈ U := fun p =>
    hZ _ (Published3.notMem_boundary_of_sphereCollar hcZ p)
  have hi : IsOpenEmbedding (Set.inclusion hUZ) := .of_continuous_injective_isOpenMap
    (_root_.continuous_inclusion _) (Set.inclusion_injective _) (hU.isOpenMap_inclusion _)
  have hc' : IsOpenEmbedding fun p => (⟨c p, hm p⟩ : U) := .of_comp _ hi hcZ
  obtain ⟨f, hf, ho, hS⟩ := isIrreducible_cylinder hP hb _ (hU.isOpenEmbedding_subtypeVal.comp hc')
  refine Manifold3.exists_ball_subtype_of_range_subset hf ho
    (hS.trans (range_comp Subtype.val fun x => c (x, 0))) <|
    (Manifold3.range_subset_of_image_sphere_subset hf.continuous ho hU hc ?_ ?_).trans hUZ
  · intro hK
    obtain ⟨x⟩ := (inferInstance : Nonempty P)
    have hx : ∀ t : Ioc (0 : ℝ) 1, (t : ℝ) < ε → (x, t) ∈ Uᶜ := fun t => h (x, t)
    obtain ⟨q, hq, hq'⟩ := hK.exists_isMinOn ⟨_, hx ⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩
      ((min_le_left _ _).trans_lt (half_lt_self hε))⟩ (f := fun q => (q.2 : ℝ)) (by fun_prop)
    have h1 := hq' (hx ⟨min (ε / 2) (q.2 / 2), lt_min (half_pos hε) (half_pos q.2.2.1),
      (min_le_right _ _).trans ((half_le_self q.2.2.1.le).trans q.2.2.2)⟩
      ((min_le_left _ _).trans_lt (half_lt_self hε)))
    have h2 : (q.2 : ℝ) ≤ min (ε / 2) (q.2 / 2) := h1
    linarith [min_le_right (ε / 2) ((q.2 : ℝ) / 2), q.2.2.1]
  · rw [hS]
    rintro _ ⟨x, rfl⟩
    exact hm (x, 0)

end Irreducible

section Product

variable {P Q : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P] [ConnectedSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P] [TopologicalSpace Q]
  [CompactSpace Q] [T2Space Q] [ConnectedSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]
  [IsManifold (𝓡∂ 2) ∞ Q]

/-- **A region below the top is a product** when it is a manifold whose complement is connected and
reaches the open end, and when the top and the bottom carry its homotopy type.  The bottom is the
image of the surface `Q` under `i`, and the values on the side are given. -/
theorem exists_homeomorph_prod (hb : ((𝓡∂ 2).boundary P).Nonempty) {Z : Set (P × Ioc (0 : ℝ) 1)}
    [CompactSpace Z] (hZ : IsTopologicalManifold 3 Z) {i : Q → P × Ioc (0 : ℝ) 1} (hi : Injective i)
    (hlt : ∀ y, ((i y).2 : ℝ) < 1) (hiQ : ∀ y, (i y).1 ∈ (𝓡∂ 2).boundary P ↔ y ∈ (𝓡∂ 2).boundary Q)
    (hbd : ∀ p : Z, p ∈ TopManifold.boundary 3 Z ↔
      p.1.1 ∈ (𝓡∂ 2).boundary P ∨ (p.1.2 : ℝ) = 1 ∨ p.1 ∈ range i)
    (ho : IsOpen (Z \ range i)) (hc : IsPreconnected (Z \ range i)ᶜ) {ε : ℝ} (hε : 0 < ε)
    (hεZ : ∀ p : P × Ioc (0 : ℝ) 1, (p.2 : ℝ) < ε → p ∉ Z \ range i)
    (e₀ : ContinuousMap.HomotopyEquiv P Z) (he₀ : ∀ x, (e₀ x).1 = (x, ⟨1, one_pos, le_rfl⟩))
    (e₁ : ContinuousMap.HomotopyEquiv Q Z) (he₁ : ∀ y, (e₁ y).1 = i y)
    (s : C(↥((𝓡∂ 2).boundary P) × I, Z)) (hs : Injective s)
    (hsr : ∀ p : Z, p ∈ range s ↔ p.1.1 ∈ (𝓡∂ 2).boundary P) (hs₀ : ∀ x, s (x, 0) = e₀ x)
    (hs₁ : ∀ q, (s q).1 ∈ range i ↔ q.2 = 1) :
    ∃ H : P × I ≃ₜ Z, (∀ x, (H (x, 0)).1 = (x, ⟨1, one_pos, le_rfl⟩)) ∧
      (∀ p : Z, p ∈ range (fun x => H (x, 1)) ↔ p.1 ∈ range i) ∧
      ∀ (x : ↥((𝓡∂ 2).boundary P)) t, H (x, t) = s (x, t) := by
  have hP : IsTopologicalManifold 2 P := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩
  have hirr := isIrreducible_of_isPreconnected_compl hP (by rwa [boundary_eq_modelBoundary]) ho
    sdiff_subset (fun p hp => ⟨p.2, fun h => hp ((hbd p).2 (.inr (.inr h)))⟩) hc hε hεZ
  have : ConnectedSpace Z := by
    have := hP.pathConnectedSpace
    have := e₀.symm.pathConnectedSpace
    infer_instance
  obtain ⟨cs, hcs⟩ := Manifold3.smoothability_proved.{0, 0}.2 hZ
  have hinj₀ : Injective e₀ := fun x y h => by
    have h := congrArg Subtype.val h
    rw [he₀, he₀] at h
    exact congrArg Prod.fst h
  have hinj₁ : Injective e₁ := fun x y h => by
    have h := congrArg Subtype.val h
    rw [he₁, he₁] at h
    exact hi h
  have hr₀ : ∀ p : Z, p ∈ range e₀ ↔ (p.1.2 : ℝ) = 1 := fun p => by
    refine ⟨?_, fun h => ⟨p.1.1, Subtype.ext ((he₀ _).trans (Prod.ext rfl (Subtype.ext h.symm)))⟩⟩
    rintro ⟨x, rfl⟩
    rw [he₀]
  have hr₁ : ∀ p : Z, p ∈ range e₁ ↔ p.1 ∈ range i := fun p => by
    refine ⟨?_, fun ⟨y, hy⟩ => ⟨y, Subtype.ext ((he₁ y).trans hy)⟩⟩
    rintro ⟨y, rfl⟩
    exact ⟨y, (he₁ y).symm⟩
  have hd : Disjoint (range e₀) (range e₁) := disjoint_left.2 fun p h h' => by
    obtain ⟨y, hy⟩ := (hr₁ p).1 h'
    exact (hlt y).ne (hy ▸ (hr₀ p).1 h)
  have hbQ : range (fun p => s (p, 1)) = e₁ '' (𝓡∂ 2).boundary Q := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, e⟩ := (hs₁ (x, 1)).2 rfl
      exact ⟨y, (hiQ y).1 (by rw [e]; exact (hsr _).1 (mem_range_self _)),
        Subtype.ext ((he₁ y).trans e)⟩
    · rintro _ ⟨y, h, rfl⟩
      obtain ⟨⟨x, t⟩, e⟩ := (hsr (e₁ y)).2 (by rw [he₁]; exact (hiQ y).2 h)
      obtain rfl : t = 1 := (hs₁ (x, t)).1 (by rw [e, he₁]; exact mem_range_self y)
      exact ⟨x, e⟩
  have hbd' : (𝓡∂ 3).boundary Z = range e₀ ∪ range s ∪ range e₁ := by
    ext p
    rw [← boundary_eq_modelBoundary, hbd, mem_union, mem_union, hr₀, hr₁, hsr]
    tauto
  have hm₀ : ∀ q, s q ∈ range e₀ → q.2 = 0 := fun q ⟨x, hx⟩ => by
    have hxb : x ∈ (𝓡∂ 2).boundary P := by
      have h := (hsr _).1 (mem_range_self q)
      rwa [← hx, he₀] at h
    have h : s (⟨x, hxb⟩, 0) = s q := (hs₀ _).trans hx
    exact (congrArg Prod.snd (hs h)).symm
  obtain ⟨H, hH₀, hHs, hH₁⟩ := Manifold3.exists_homeomorph_prod_of_boundary hirr hb e₀.toFun
    e₁.toFun (e₀.continuous.isClosedEmbedding hinj₀).isEmbedding
    (e₁.continuous.isClosedEmbedding hinj₁).isEmbedding hd s hs hs₀ hbQ
    hm₀ (fun q h => (hs₁ q).1 ((hr₁ _).1 h)) hbd'
    (FundamentalGroup.map_bijective_of_homotopyEquiv e₀)
    (FundamentalGroup.map_bijective_of_homotopyEquiv e₁)
  exact ⟨H, fun x => (congrArg Subtype.val (hH₀ x)).trans (he₀ x),
    fun p => (Set.ext_iff.1 hH₁ p).trans (hr₁ p), hHs⟩

end Product

end EndProduct
