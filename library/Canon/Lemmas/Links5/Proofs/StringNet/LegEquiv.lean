/-
The piecewise-linear and the topological string-net spaces of a boundary value are isomorphic.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.ClosingMaps
import Canon.Lemmas.Links5.Proofs.StringNet.CollarSqueeze
import Canon.Lemmas.Links5.Proofs.StringNet.LegClass
import Canon.Lemmas.Links5.Proofs.StringNet.LimitNull
import Canon.Lemmas.Links5.Proofs.StringNet.NearLegs
import Canon.Lemmas.Links5.Proofs.StringNet.NullWithLegs
import Canon.Lemmas.Links5.Proofs.StringNet.Opening

/-!
# The two string-net spaces of a boundary value

For a boundary value whose legs run out of the surface there are two string-net spaces. One is
spanned by piecewise-linear graphs with legs that cross the boundary along given strands, the other
by topological graphs with legs that end at the ends of these strands. They are isomorphic, when the
surface can be pushed back along the strands.

The isomorphism takes a piecewise-linear graph to the same graph without the vertices at the loose
ends. Its inverse takes a topological graph, pushed back along the strands and continued by them, to
the class of the piecewise-linear graphs near it that have these strands.

## Main results

* `Links5.StringNet.IsSqueeze.exists_equiv`: the isomorphism.
* `Links5.StringNet.exists_equiv_collars`: surfaces with parametrised boundary circles.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData ColouredGraph)
open BordismPresentation.StringNets (IsUnitCentral AgreeOutside.trans agreeOutside_self)
open Canon.StringNet (toSpace relationSubspace)
open Published5.StringNet (CircleValue Collars LegFamily GraphWithLegs SpaceWithLegs legClass strands)

universe w s v u

variable {C : Type u} {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
  {V : LegFamily C U} {R F F' O : Set S} {φ : ℝ → S → S}

namespace IsSqueeze

/-- What is not frozen is covered by the surface. -/
theorem univ_subset (h : IsSqueeze σ V R F F' O φ) : univ ⊆ U ∪ interior F := fun _ _ =>
  or_iff_not_imp_left.2 fun hx => h.compl_subset hx

/-- In the end the part of the surface lies in the surface. -/
theorem image_subset (h : IsSqueeze σ V R F F' O φ) : φ 1 '' R ⊆ U := fun _ hx =>
  by_contra fun hxU => disjoint_left.1 h.disjoint_image hx
    (h.subset_frozen (interior_subset (h.subset_interior (interior_subset (h.compl_subset hxU)))))

variable [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {k : Type w} [Field k] [Linear k C]

attribute [local instance] PivotalCategoryB.toOther

/-- **The piecewise-linear and the topological string-net space** of a boundary value. -/
theorem exists_equiv (h : IsSqueeze σ V R F F' O φ) (hC : IsUnitCentral C)
    (hφ : ∀ (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V))
      (Γ : GraphWithLegs σ U V), Γ.toGraphData = closeData G.toGraphData →
      ∃ Γ' : GraphWithLegs σ U V, Γ'.toGraphData = closeData (extendData G.toGraphData φ 1) ∧
        SpaceWithLegs.mk k Γ' = SpaceWithLegs.mk k Γ) :
    ∃ e : SpaceWithLegs k σ U V ≃ₗ[k]
        Canon.StringNet.Space k (topOrientation σ) R (endValue V),
      ∀ (Γ : GraphWithLegs σ U V)
        (G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V)),
        Γ.AgreeOutside (closeData G.toGraphData) ∅ →
          e (SpaceWithLegs.mk k Γ) = toSpace k (topOrientation σ) R (endValue V) G := by
  have := σ.t2Space
  have hloc := isLocal_legClass (k := k) (σ := σ) V
  have hU : IsOpen U := V.2.1
  have hFO : F ⊆ O := (h.subset_interior.trans interior_subset).trans h.subset_frozen
  have hmk : ∀ Γ : GraphWithLegs σ U V, legClass k V Γ.toColouredGraph = SpaceWithLegs.mk k Γ :=
    fun Γ => dif_pos Γ.agree
  have hex : ∀ G : Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V),
      ∃ c, IsLimit F (legClass k V : ColouredGraph C σ univ → _)
        (closeData (extendData G.toGraphData φ 1)) c := fun G =>
    let ⟨_, hΓ⟩ := exists_close h G
    hloc.exists_isLimit hC isOpen_univ hU h.univ_subset hΓ
  choose f hf using hex
  have hrel : relationSubspace k (topOrientation σ) R (endValue V) ≤
      LinearMap.ker (Finsupp.linearCombination k f) := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨n, x, G, L, g, N, hd, ha, hv, rfl⟩ | ⟨G, G', hG, rfl⟩)
    · choose Γ hΓ using fun i => exists_close h (G i)
      have hm := h.isMoveFamily.isMove 1
      have := hloc.sum_isLimit_eq_zero hC isOpen_univ hU h.univ_subset h.isClosed h.isClosed'
        h.subset_interior h.isOpen_frozen h.subset_frozen h.isOpen_image (subset_univ _)
        h.image_subset h.disjoint_image hΓ (fun i => isPLIn_close h (G i)) (h := fun i => φ 1 ∘ g i)
        (fun i => ?_) (fun i => (hΓ i).symm ▸ presents_close h (G i) (hd i).1 (hd i).2)
        (fun i j => (ha i j).1.comp_left) (fun i j => ?_) (fun i j => ?_) hv fun i => hf (G i)
      · simpa [map_sum] using this
      · have := hm.isEmbeddedSquare (h := g i) ⟨(hd i).1.isEmbedding, fun z hz =>
          ⟨((hd i).1.mapsTo hz).1, notMem_empty _⟩, (hd i).1.positive⟩
        exact ⟨this.isEmbedding, fun z hz => mem_image_of_mem _ ((hd i).1.mapsTo hz).1,
          this.positive⟩
      · rw [image_comp, image_comp, (ha i j).2.1]
      · rw [image_comp, hΓ, hΓ]
        exact agreeOutside_close h (G i) (G j) (ha i j).2.2
    · obtain ⟨Γ, hΓ⟩ := exists_close h G
      obtain ⟨Γ', hΓ'⟩ := exists_close h G'
      have := (hloc.isLimit_of_isIsotopicRel hC isOpen_univ hU h.isClosed h.univ_subset
        h.isOpen_frozen hFO hΓ hΓ' (isPLIn_close h G) (isIsotopicRel_close h hG hΓ hΓ')
        (hf G)).unique isOpen_univ hΓ' h.isClosed h.isOpen_frozen hFO (isPLIn_close h G') (hf G')
      simp [this]
  let b := (relationSubspace k (topOrientation σ) R (endValue V)).liftQ
    (Finsupp.linearCombination k f) hrel
  have hb : ∀ G, b (toSpace k (topOrientation σ) R (endValue V) G) = f G := fun G => by
    simp [b, toSpace]
  -- the map in the other direction
  choose T Γ' hT hΓ' using exists_open (C := C) (σ := σ) h
  have hTa : ∀ Γ : GraphWithLegs σ U V, Γ.AgreeOutside (closeData (T Γ).toGraphData) ∅ := fun Γ =>
    hT Γ ▸ ⟨(hΓ' Γ).2, (hΓ' Γ).1⟩
  let t : SpaceWithLegs k σ U V →ₗ[k] Canon.StringNet.Space k (topOrientation σ) R (endValue V) :=
    Submodule.liftQ _ (Finsupp.linearCombination k fun Γ =>
      toSpace k (topOrientation σ) R (endValue V) (T Γ)) (Submodule.span_le.2 fun c hc => by
        obtain ⟨n, x, Γ, M, d, y, hd, hy, ha, h0, rfl⟩ := hc
        simpa [map_sum] using sum_toSpace_close_eq_zero h (fun i => hTa (Γ i)) hd hy ha h0)
  have ht : ∀ Γ, t (SpaceWithLegs.mk k Γ) = toSpace k (topOrientation σ) R (endValue V) (T Γ) :=
    fun Γ => (Submodule.liftQ_apply _ _ _).trans (by simp)
  have h1 : b ∘ₗ t = LinearMap.id := by
    refine SpaceWithLegs.hom_ext fun Γ => ?_
    obtain ⟨Γ'', h2, h3⟩ := hφ (T Γ) (Γ' Γ) (hT Γ)
    have h4 := hf (T Γ)
    rw [← h2] at h4
    calc
      b (t (SpaceWithLegs.mk k Γ)) = f (T Γ) := by rw [ht, hb]
      _ = SpaceWithLegs.mk k Γ'' := h4.eq.symm.trans (hmk Γ'')
      _ = SpaceWithLegs.mk k Γ := by
        rw [h3, ← hmk, ← hmk]
        exact hloc.congr (hΓ' Γ)
  have h2 : t ∘ₗ b = LinearMap.id := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_)
    obtain ⟨Γ, hΓ⟩ := exists_close h G
    obtain ⟨H, hH, hGH⟩ := exists_isIsotopic_extend h G
    obtain ⟨p, ⟨⟨Γ₁, Q, hΓ₁, h2, h3⟩, h4⟩, h5⟩ := (((frequently_nearby isOpen_univ hΓ h.isClosed
      h.isOpen_frozen hFO (isPLIn_close h G)).and_eventually (hf G)).and_eventually
        (sameIn_mem_nearby F _)).exists
    have hRF : Rᶜ ⊆ F :=
      (compl_subset_compl.2 h.subset).trans (h.compl_subset.trans interior_subset)
    have hend : ∀ b, (endValue V).point b ∉ R := fun b => h.end_notMem _ (List.getElem_mem _)
    obtain ⟨H₁, e₁, i₁⟩ := exists_isIsotopic_of_close h.isOpen hRF hend (hH ▸ hΓ) h2
    obtain ⟨H₂, e₂, i₂⟩ := exists_isIsotopic_of_close h.isOpen hRF hend e₁ h3
    let Γ₂ : GraphWithLegs σ U V := ⟨Γ₁, agreeOutside_strands h G hΓ₁ h5⟩
    have e₃ : Γ₂.toGraphData = closeData H₂.toGraphData := topData_injective e₂
    calc
      t (b (toSpace k (topOrientation σ) R (endValue V) G)) = t (SpaceWithLegs.mk k Γ₂) := by
        rw [hb, ← h4 Γ₁ hΓ₁, ← hmk]
      _ = toSpace k (topOrientation σ) R (endValue V) H₂ :=
        (ht Γ₂).trans (toSpace_eq_of_close (e₃ ▸ ⟨(hTa Γ₂).2, (hTa Γ₂).1⟩))
      _ = toSpace k (topOrientation σ) R (endValue V) G :=
        ((hGH.toSpace_eq k).trans ((i₁.toSpace_eq k).trans (i₂.toSpace_eq k))).symm
  exact ⟨.ofLinearMap t b h2 h1, fun Γ G hG =>
    (ht Γ).trans (toSpace_eq_of_close (AgreeOutside.trans ⟨(hTa Γ).2, (hTa Γ).1⟩ hG))⟩

end IsSqueeze

variable [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {k : Type w} [Field k] [Linear k C]

attribute [local instance] PivotalCategoryB.toOther

/-- **The two string-net spaces of a surface with parametrised boundary circles.** -/
theorem exists_equiv_collars (hC : IsUnitCentral C) {A : Type} [Fintype A] (c : Collars σ A)
    (W : A → CircleValue C) :
    ∃ e : SpaceWithLegs k σ c.interior (c.value W) ≃ₗ[k] Canon.StringNet.Space k
        (topOrientation σ) (⋃ a, c.map a '' {x | x.2 ≤ -1})ᶜ (endValue (c.value W)),
      ∀ Γ G, Γ.AgreeOutside (closeData G.toGraphData) ∅ →
        e (SpaceWithLegs.mk k Γ) = toSpace k _ _ (endValue (c.value W)) G := by
  obtain ⟨_, _, _, _, h, hφ⟩ := exists_isSqueeze c W k hC
  exact h.exists_equiv hC hφ

end Links5.StringNet
