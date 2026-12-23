import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Models.FurtherTheory.DefectTQFT.Renumbering

/-!
# Dual graphs of renumbered triangulations

A ribbon graph dual to a triangulation of a bordism stays dual when the vertices get other numbers
in the same order on every simplex.

## Main results

* `FurtherTheory.Renumbering.marks_dualSurface_renumber`: the dual surface is the same.
* `FurtherTheory.Renumbering.isDualGraph_renumber`: the dual graphs are the same.
* `FurtherTheory.Renumbering.volumeFactor_renumber`: so are the weights of the 3-strata.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR TriangulationB DefectTQFT Set

noncomputable section

universe w v u

namespace FurtherTheory.Renumbering

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The dual surface does not see such a renumbering. -/
theorem marks_dualSurface_renumber (S : BordismB.ExtendedSurface)
    (τ : OrderedTriangulation S.surface) (π : Equiv.Perm (Fin τ.toTriangulation.numVertices))
    (hπ : ∀ u v, u < v → {u, v} ∈ τ.toTriangulation.faces → π u < π v) :
    (D.dualSurface S (τ.renumber π hπ)).marks = (D.dualSurface S τ).marks := by
  have mark : ∀ (f g : ℝ → S.surface.carrier) (p : Bool)
      (hf : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 1 ≠ 0) (hg : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) g 0 1 ≠ 0), f = g →
      (⟨f 0, p, _, hf, D.T⟩ : MarkedPoint C S.surface) = ⟨g 0, p, _, hg, D.T⟩ := by
    rintro f _ p hf hg rfl
    rfl
  have key : ∀ s : (τ.renumber π hπ).toTriangulation.Simplex 2,
      D.dualMark (τ.renumber π hπ) s = D.dualMark τ (reindexSimplexEquiv π 2 s) := fun s =>
    mark _ _ _ _ _ (funext fun u => DFunLike.congr_fun (toSingular_reindexSimplexEquiv hπ s) _)
  exact Set.Subset.antisymm (Set.range_subset_iff.2 fun s => ⟨_, (key s).symm⟩)
    (Set.range_subset_iff.2 fun s => ⟨(reindexSimplexEquiv π 2).symm s,
      (key _).trans (congrArg _ (Equiv.apply_symm_apply _ s))⟩)

/-- A graph seen from a target with the same marked points. -/
def copyTop {X : DecoratedSurface C} {E : BordismB.ExtendedSurface}
    {W : BordismB X.surface E.surface} {m n : Set (MarkedPoint C E.surface)} {hm : m.Finite}
    {hm' : InjOn MarkedPoint.pt m} {hn : n.Finite} {hn' : InjOn MarkedPoint.pt n}
    (G : CobordismGraph (S := X) (S' := ⟨E, m, hm, hm'⟩) W) (e : m = n) :
    CobordismGraph (S := X) (S' := ⟨E, n, hn, hn'⟩) W where
  bottom := G.bottom
  top := G.top
  diagram := G.diagram
  nhd := G.nhd
  chart := G.chart
  isOpen_nhd := G.isOpen_nhd
  support_subset_nhd := G.support_subset_nhd
  contMDiffOn_chart := G.contMDiffOn_chart
  injOn_chart := G.injOn_chart
  preservesAt_chart := G.preservesAt_chart
  bottom_end := G.bottom_end
  marks_bottom := G.marks_bottom
  top_end a ha := (G.top_end a ha).imp fun _ h => ⟨e ▸ h.1, h.2⟩
  marks_top p hp := G.marks_top p (e.symm ▸ hp)

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {π : Equiv.Perm (Fin τ'.toTriangulation.numVertices)}
  {hπ : ∀ u v, u < v → {u, v} ∈ τ'.toTriangulation.faces → π u < π v}
  (t : BordismTriangulation W τ (τ'.renumber π hπ))
  (κ : Equiv.Perm (Fin t.toTriangulation.numVertices))
  (hκ : ∀ u v, u < v → {u, v} ∈ t.toTriangulation.faces → κ u < κ v)
  (h₀ : StrictMono fun v => κ (t.inVertex v)) (h₁ : StrictMono fun v => κ (t.outVertex (π v)))

theorem dualWeight_renumber (s : Finset (Fin t.toTriangulation.numVertices)) :
    SpecialOrbifoldDatum.dualWeight (t.renumber κ hκ h₀ h₁) (s.map κ.toEmbedding) =
      SpecialOrbifoldDatum.dualWeight t s := by
  have h : ∀ {N : ℕ} (f g : Fin N → Fin t.toTriangulation.numVertices) (r : Finset (Fin N)),
      (∀ v, g v = κ (f v)) → (r.image g = s.map κ.toEmbedding ↔ r.image f = s) := fun f g r e => by
    obtain rfl : g = κ ∘ f := funext e
    rw [← Finset.image_image, Finset.map_eq_image]
    exact (Finset.image_injective κ.injective).eq_iff
  classical
  refine if_congr (or_congr (exists_congr fun r => and_congr_right fun _ =>
    h t.inVertex _ r fun _ => rfl) ⟨fun ⟨r, hr, e⟩ => ?_, fun ⟨r, hr, e⟩ => ?_⟩) rfl rfl
  · refine ⟨_, (image_mem_reindex_faces_iff (σ := π) r).2 hr, ?_⟩
    exact Finset.image_image.trans ((h (fun v => t.outVertex (π v)) _ r fun _ => rfl).1 e)
  · obtain ⟨r, hr', rfl⟩ := exists_image_reindexVertex hr
    exact ⟨r, hr', (h (fun v => t.outVertex (π v)) _ r fun _ => rfl).2
      (Finset.image_image.symm.trans e)⟩

theorem isDualGraph_renumber
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' (τ'.renumber π hπ)) W)
    (hG : D.IsDualGraph t G) :
    D.IsDualGraph (t.renumber κ hκ h₀ h₁)
      (copyTop G (marks_dualSurface_renumber D S' τ' π hπ)) := by
  obtain ⟨ribbonAt, couponAt, owner, h1, h2, h3, h4, h5, h6, h7⟩ := hG
  have hvert : ∀ {d : ℕ} (s : t.toTriangulation.Simplex d) i,
      ((reindexSimplexEquiv κ d).symm s).vertex i = κ (s.vertex i) := fun s i =>
    vertex_reindexSimplexEquiv_symm hκ s i
  have hsign : ∀ s : t.toTriangulation.Simplex 3,
      (t.renumber κ hκ h₀ h₁).sign ((reindexSimplexEquiv κ 3).symm s) = t.sign s := fun s =>
    congrArg t.sign (Equiv.apply_symm_apply _ s)
  have hcoord : ∀ x v, coordinates (t.toTriangulation.reindex κ) x (κ v) =
      coordinates t.toTriangulation x v := fun x v =>
    congrArg (coordinates t.toTriangulation x) (κ.symm_apply_apply v)
  have hlocal : ∀ (h : G.nhd.Nonempty) (s : t.toTriangulation.Simplex 3),
      D.localCoord (t.renumber κ hκ h₀ h₁) (copyTop G (marks_dualSurface_renumber D S' τ' π hπ)) h
        ((reindexSimplexEquiv κ 3).symm s) = D.localCoord t G h s := fun h s => by
    funext i p
    exact (congrArg _ (hvert s i)).trans (hcoord _ _)
  have hsimplex : ∀ x (s : Finset (Fin t.toTriangulation.numVertices)),
      x ∈ (t.toTriangulation.reindex κ).simplex (s.map κ.toEmbedding) ↔
        x ∈ t.toTriangulation.simplex s := fun x s => by
    refine ⟨fun ⟨y, hy, e⟩ => ⟨reindexHomeomorph _ κ y, ?_, e⟩, fun ⟨y, hy, e⟩ =>
      ⟨(reindexHomeomorph _ κ).symm y, comp_mem_closedFace κ.symm hy, ?_⟩⟩
    · have e' : (s.map κ.toEmbedding).map κ.symm.toEmbedding = s := by
        rw [Finset.map_map, ← Equiv.trans_toEmbedding, Equiv.self_trans_symm,
          Equiv.refl_toEmbedding, Finset.map_refl]
      exact (congrArg (y.1 ∘ κ ∈ AbstractSimplicialComplex.closedFace ·) e').mp
        (comp_mem_closedFace κ hy)
    · exact (congrArg t.toTriangulation.toHomeomorph (Homeomorph.apply_symm_apply _ y)).trans e
  have hface : ∀ (s : t.toTriangulation.Simplex 3) i, ((reindexSimplexEquiv κ 3).symm s).face i =
      (reindexSimplexEquiv κ 2).symm (s.face i) := fun s i => by
    refine Subtype.ext ?_
    refine Eq.trans ?_ (Finset.map_erase κ.toEmbedding s.1 (s.vertex i)).symm
    exact congrArg (s.1.map κ.toEmbedding).erase (hvert s i)
  have hedge : ∀ (s : t.toTriangulation.Simplex 3) i j h,
      ((reindexSimplexEquiv κ 3).symm s).edge i j h =
        (reindexSimplexEquiv κ 1).symm (s.edge i j h) := fun s i j h => by
    refine Subtype.ext ?_
    refine Eq.trans ?_ (Finset.map_insert κ.toEmbedding (s.vertex i) {s.vertex j}).symm
    rw [Finset.map_singleton]
    exact congrArg₂ (fun a b => ({a, b} : Finset _)) (hvert s i) (hvert s j)
  let owner' := fun e => (reindexSimplexEquiv κ 3).symm (owner (reindexSimplexEquiv κ 1 e))
  have hlabel : ∀ s : t.toTriangulation.Simplex 3,
      D.tetrahedronLabel (t.renumber κ hκ h₀ h₁) owner' ((reindexSimplexEquiv κ 3).symm s) =
        D.tetrahedronLabel t owner s := fun s => by
    have hpsi : ∀ i j h, SpecialOrbifoldDatum.psiExponent (t.renumber κ hκ h₀ h₁) owner'
        ((reindexSimplexEquiv κ 3).symm s) i j h =
          SpecialOrbifoldDatum.psiExponent t owner s i j h := fun i j h => by
      have hw := (congrArg (fun e => SpecialOrbifoldDatum.dualWeight (t.renumber κ hκ h₀ h₁) e.1)
        (hedge s i j h)).trans (dualWeight_renumber t κ hκ h₀ h₁ _)
      have ho : owner' (((reindexSimplexEquiv κ 3).symm s).edge i j h) =
          (reindexSimplexEquiv κ 3).symm (owner (s.edge i j h)) :=
        congrArg (fun e => (reindexSimplexEquiv κ 3).symm (owner e))
          ((congrArg (reindexSimplexEquiv κ 1) (hedge s i j h)).trans
            (Equiv.apply_symm_apply _ _))
      by_cases h' : owner (s.edge i j h) = s
      · exact (if_pos (ho.trans (congrArg _ h'))).trans (hw.trans (if_pos h').symm)
      · exact (if_neg fun e =>
          h' ((reindexSimplexEquiv κ 3).symm.injective (ho.symm.trans e))).trans
          (if_neg h').symm
    unfold SpecialOrbifoldDatum.tetrahedronLabel
    simp only [hpsi]
    exact if_congr (by rw [hsign]) rfl rfl
  refine ⟨ribbonAt.trans (reindexSimplexEquiv κ 2).symm,
    couponAt.trans (reindexSimplexEquiv κ 3).symm, owner',
    fun e => ?_, h2, fun c => (h3 c).trans (hlabel _).symm, fun c top => ⟨?_, (h4 c top).2⟩,
    fun h c => ?_, fun h ρ u hu hu' => ?_, fun h ρ s i hs => ?_⟩
  · have h := (Finset.map_subset_map (f := κ.toEmbedding)).2 (h1 (reindexSimplexEquiv κ 1 e))
    exact (congrArg Subtype.val
      ((reindexSimplexEquiv κ 1).symm_apply_apply e).symm).trans_subset h
  · have h := congrArg (List.map (reindexSimplexEquiv κ 2).symm) (h4 c top).1
    rw [List.map_map, List.map_map] at h
    exact h.trans <| (List.map_congr_left fun i _ => (hface (couponAt c) i).symm).trans <|
      congrArg (fun ε => (SpecialOrbifoldDatum.legFaces ε top).map _) (hsign _).symm
  · exact (congrArg₂ (fun ε (l : Fin 4 → ℝ × ℝ × ℝ → ℝ) =>
      SpecialOrbifoldDatum.IsAcrossTetrahedron ε fun i q => l i (G.diagram.plaque c q))
        (hsign _) (hlocal h _)).mpr (h5 h c)
  · obtain ⟨a, s, hs, hm⟩ := h6 h ρ u hu hu'
    refine ⟨fun w hw => ?_, (reindexSimplexEquiv κ 3).symm s, Finset.map_subset_map.2 hs,
      (hsimplex _ _).2 hm⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
    exact (a v hv).trans_eq (hcoord _ v).symm
  · obtain ⟨s, rfl⟩ := (reindexSimplexEquiv κ 3).symm.surjective s
    have hs' : s.face i = ribbonAt ρ :=
      (reindexSimplexEquiv κ 2).symm.injective ((hface s i).symm.trans hs)
    let Φ : ℤˣ → (Fin 4 → ℝ × ℝ × ℝ → ℝ) → Set W.carrier →
        (Fin G.diagram.graph.coupons → Prop) → Prop := fun ε L Q B =>
      let P := {u | u ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ u ∈ RibbonGraphB.openCube ∧
        G.chart h (G.diagram.strand ρ u) ∈ Q}
      let l := fun j u => L j (G.diagram.strand ρ u)
      ∀ u ∈ P, SpecialOrbifoldDatum.IsTowardsFace ε i (fun j => l j u)
          (RibbonGraphB.outward (G.diagram.graph.dir ρ) * derivWithin (l i) P u) ∧
        (∀ c, B c → ∀ q ∈ RibbonGraphB.unitSquare,
          SpecialOrbifoldDatum.IsBesideCoupon (fun j => l j u)
            (fun j => L j (G.diagram.plaque c q))
            (G.diagram.strand ρ u = G.diagram.plaque c q)) ∧
        (SpecialOrbifoldDatum.IsInStar Finset.univ (fun j => l j u) →
          let d := SpecialOrbifoldDatum.coordVelocity L (G.diagram.strand ρ u)
          SpecialOrbifoldDatum.IsFramedBySheets ε i
            (∃ c, G.diagram.strand ρ u ∈ G.diagram.plaque c '' RibbonGraphB.unitSquare)
            (RibbonGraphB.outward (G.diagram.graph.dir ρ) • d (deriv (G.diagram.strand ρ) u))
            (d (G.diagram.framing ρ u)))
    have eQ : (t.toTriangulation.reindex κ).simplex ((reindexSimplexEquiv κ 3).symm s).1 =
        t.toTriangulation.simplex s.1 := Set.ext fun x => hsimplex x s.1
    have eB : (fun c => couponAt.trans (reindexSimplexEquiv κ 3).symm c =
        (reindexSimplexEquiv κ 3).symm s) = fun c => couponAt c = s :=
      funext fun c => propext (reindexSimplexEquiv κ 3).symm.injective.eq_iff
    exact (congr (congr (congr (congrArg Φ (hsign s)) (hlocal h s)) eQ) eB).mpr (h7 h ρ s i hs')

theorem volumeFactor_renumber : D.volumeFactor (t.renumber κ hκ h₀ h₁) = D.volumeFactor t := by
  refine congrArg (fun n => ((D.phi ^ n : kˣ) : k)) (Fintype.sum_equiv κ _ _ fun v => ?_).symm
  exact (dualWeight_renumber t κ hκ h₀ h₁ {v}).symm.trans
    (congrArg _ (Finset.map_singleton _ v))

end FurtherTheory.Renumbering

end
