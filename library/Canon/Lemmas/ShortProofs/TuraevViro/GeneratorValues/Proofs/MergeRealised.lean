/-
The functional of a band through a merge of the target of a cobordism.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Replacement
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.FlipRealised
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.MergeErasure
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.MergeStep

/-!
# A merge of the target of a cobordism under a band

A merge of three triangles at a vertex off the spine of a band on the target of a triangulated
cobordism gives a triangulated cobordism into the merged surface and a band on that surface along
the same edges, named through the numbering of its vertices.  The two maps have the same
functional of the band.

## Main results

* `IsBistellar.exists_band_merge`: the band and its functional on the two ends of the tetrahedron.
* `IsBistellar.exists_band_merge_realisation`: the band and its functional after the layered
  cobordism.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open TuraevViro.Excision (IsReplacement IsPartialComposite)
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Combinatorial

variable {n n' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {a b c x : Fin n} {φ : Fin n' → Fin n}

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι'']
  {mM nB : ℕ} {ι' : Type} {KS : PreAbstractSimplicialComplex (Fin 4)}
  {KS' : PreAbstractSimplicialComplex (Fin nB)}
  {PS : Set (Fin 3 → Fin 4)} {PS' : Set (Fin 3 → Fin nB)} {vS : ι' → Fin 4} {vS' : ι' → Fin nB}
  {SR : DiscClosure KS PS vS}
  {SR' : DiscClosure KS' PS' vS'} {LR : PreAbstractSimplicialComplex (Fin 4)}
  {QR : Set (Fin 4 → Fin 4)} {R : RelativeComplex SR SR' LR QR}
  {M : PreAbstractSimplicialComplex (Fin mM)} {e : Fin 4 → Fin n} {e' : Fin nB → Fin n'}
  {q : Fin n → Fin mM} {q' : Fin n' → Fin mM} {g : Fin 4 → Fin mM} {π : Equiv.Perm (Fin 4)}

open Classical in
/-- **A band through the tetrahedron of a merge.**  The three edges at the merged vertex `x` are
off the spine; the tetrahedron has the places `1`, `3`, `2`, `0` at `x`, `a`, `b`, `c`. -/
theorem IsBistellar.exists_band_merge (h : IsBistellar K K' {a, b, c} {x} φ)
    (hpos : ∀ t : Fin 3 → Fin n', StrictMono t → Finset.univ.image (φ ∘ t) ∈ K.faces →
      (t ∈ P' ↔ φ ∘ t ∈ P))
    (hdisc : ∀ j, (walk S'.toMap (S'.base.1 (Sum.inr j))).map (fun y => (φ y.1.1, φ y.1.2)) =
      (walk S.toMap (S.base.1 (Sum.inr j))).map fun y => (y.1.1, y.1.2))
    {dT : K.Dart} {tc : K.OrdTriangle} (hdT : dT.1 = (x, a)) (htc : S.face dT = Sum.inl tc)
    (hc : triangleVertices tc = {x, a, b})
    (hR : IsReplacement R S S' M e e' q q' g) (hq : ∀ i, q' i = q (φ i))
    (hK : IsMergeSource π KS)
    (hK' : ∀ s : Finset (Fin nB),
      s ∈ KS'.faces ↔ s.Nonempty ∧ s.image R.target ⊆ {π 0, π 2, π 3})
    (hp : π 1 ∉ Set.range R.target) (hL : (Finset.univ : Finset (Fin 4)) ∈ LR.faces)
    (hQ : (id : Fin 4 → Fin 4) ∈ QR ↔ Equiv.Perm.sign π = 1)
    (hx : e (π 1) = x) (ha : e (π 3) = a) (hb : e (π 2) = b) (hc' : e (π 0) = c)
    (Y : ι → Center C) {Γ : Set K.OrdEdge} {j : Rm → K.Dart} {σ : ι'' → ι}
    (hband : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) Γ j fun i => Sum.inr (σ i))
    (hs : hband.cutRim.IsCutSphere k C S.orientation S.base)
    (hΓ : ∀ y : K.Dart, y.1.1 = x → S.toMap.edge y ∉ Γ)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D})
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    ∃ (j' : Rm → K'.Dart)
      (h' : IsBandIn Sh S'.toMap S'.orientation S'.base (S'.colours Y) (renamedEdges K' φ Γ) j'
        fun i => Sum.inr (σ i))
      (hs' : h'.cutRim.IsCutSphere k C S'.orientation S'.base),
      (∀ b, φ (j' b).1.1 = (j b).1.1 ∧ φ (j' b).1.2 = (j b).1.2) ∧
        ∀ (gr : ∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q)
          (θ : ∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k),
          (h'.bandFunctional hs' gr θ r.1 D.1⁻¹).comp (hR.partialMap k Y r D) =
            hband.bandFunctional hs gr θ r.1 D.1⁻¹ := by
  obtain ⟨D₀, V₀, E₀, F₀, _, M₀, o₀, ι₁, b₁, b₀, hc₁, D₁, V₁, E₁, F₁, _, M₁, ιv, dv, ιe, xe,
    ⟨hV, hE⟩, ⟨hu, hw⟩, ⟨hx₁, hx₂⟩, hι, hb₁, hcol⟩ :=
    h.exists_mergeErasure hpos hdisc hdT htc hc
  obtain ⟨Y₀, hY₁, hnone₁⟩ := hcol Y
  have hqi := hR.source_pushout.strictMono_inl.injective
  obtain ⟨j', h', hs', hj', hF⟩ := IsBandIn.exists_merge hR hK hK' hp hL hQ
    (hdT.trans (by rw [hx, ha])) (hu.trans (by rw [ha, hb])) (hw.trans (by rw [hx, hc']))
    hc₁ hb₁ hV hE (hx₁.trans (by rw [hb, hx])) (hx₂.trans (by rw [hc', hx]))
    (fun y => by rw [hq, hq, (hι y).1, (hι y).2]; exact ⟨rfl, rfl⟩)
    Y Y₀ hY₁ hnone₁ r D hdim hband hs fun y hy => hΓ y (hy.trans hx)
  have hset : {a : K'.OrdEdge | ∃ b ∈ Γ, q' a.1.1 = q b.1.1 ∧ q' a.1.2 = q b.1.2} =
      renamedEdges K' φ Γ := by
    ext ed
    simp only [renamedEdges, Set.mem_ofPred_eq, hq, hqi.eq_iff]
  revert h' hs' hF
  rw [hset]
  exact fun h' hs' hF => ⟨j', h', hs',
    fun b => ⟨hqi ((hq _).symm.trans (hj' b).1.symm), hqi ((hq _).symm.trans (hj' b).2.symm)⟩, hF⟩

end Combinatorial

section Realised

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {X₀ X₁ : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism X₀ X₁}
  {T₀ : SurfaceTriangulation reversed X₀ p} {T T' : SurfaceTriangulation reversed X₁ p}
  {a b c x : Fin T.triangulation.numVertices}
  {φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices}
  {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι'']

open Classical in
/-- **A merge of the target under a band.**  The cobordism into `T` with the tetrahedron of the
merge layered on it goes into `T'`, and its map followed by the functional of the band of `T'` is
the map into `T` followed by that of the band of `T`. -/
theorem IsBistellar.exists_band_merge_realisation (K : CobordismTriangulation W T₀ T)
    (h : IsBistellar T.triangulation.complex.toPreAbstractSimplicialComplex
      T'.triangulation.complex.toPreAbstractSimplicialComplex {a, b, c} {x} φ)
    (hpoint : ∀ (y : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hy : (y : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy' : (stdSimplex.map φ y : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      ¬{a, b, c} ⊆ (carrier y).image φ →
        T'.triangulation.toHomeomorph ⟨_, hy⟩ = T.triangulation.toHomeomorph ⟨_, hy'⟩)
    (hnew : ({a, b, c} : Finset _).image K.relative.target ∉ K.triangulation.faces)
    (hpos : ∀ t : Fin 3 → Fin T'.triangulation.numVertices, StrictMono t →
      Finset.univ.image (φ ∘ t) ∈ T.triangulation.complex.faces →
        (T'.triangulation.IsPositiveOrdering (orientBy reversed X₁.orientation) t ↔
          T.triangulation.IsPositiveOrdering (orientBy reversed X₁.orientation) (φ ∘ t)))
    (hdisc : ∀ j, (walk T'.closure.toMap (T'.closure.base.1 (Sum.inr j))).map
        (fun y => (φ y.1.1, φ y.1.2)) =
      (walk T.closure.toMap (T.closure.base.1 (Sum.inr j))).map fun y => (y.1.1, y.1.2))
    (Y : ι → Center C) {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {σ : ι'' → ι}
    (hband : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base
      (T.closure.colours Y) Γ j fun i => Sum.inr (σ i))
    (hs : hband.cutRim.IsCutSphere k C T.closure.orientation T.closure.base)
    (hΓ : ∀ y : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, y.1.1 = x →
      T.closure.toMap.edge y ∉ Γ)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D})
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    ∃ (K' : CobordismTriangulation W T₀ T')
      (f : Fin K.triangulation.numVertices → Fin K'.triangulation.numVertices)
      (j' : Rm → T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
      (h' : IsBandIn Sh T'.closure.toMap T'.closure.orientation T'.closure.base
        (T'.closure.colours Y)
        (renamedEdges T'.triangulation.complex.toPreAbstractSimplicialComplex φ Γ) j'
        fun i => Sum.inr (σ i))
      (hs' : h'.cutRim.IsCutSphere k C T'.closure.orientation T'.closure.base),
      StrictMono f ∧ Function.Surjective f ∧
      (∀ s, s ∈ K'.triangulation.faces ↔ (∃ t ∈ K.triangulation.faces, t.image f = s) ∨
        s.Nonempty ∧ s ⊆ (({a, b, c} : Finset _) ∪ {x}).image (f ∘ K.relative.target)) ∧
      (∀ y, K'.relative.source y = f (K.relative.source y)) ∧
      (∀ y, K'.relative.target y = f (K.relative.target (φ y))) ∧
      (∀ b, φ (j' b).1.1 = (j b).1.1 ∧ φ (j' b).1.2 = (j b).1.2) ∧
      ∀ (gr : ∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q)
        (θ : ∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k),
        (h'.bandFunctional hs' gr θ r.1 D.1⁻¹).comp (K'.relative.map k Y r D) =
          (hband.bandFunctional hs gr θ r.1 D.1⁻¹).comp (K.relative.map k Y r D) := by
  obtain ⟨dT, tc, htc, hc, hdT⟩ := h.exists_dart_face_merge (S := T.closure)
  wlog hdT' : dT.1 = (x, a) generalizing a b
  · simp only [Finset.insert_comm a b, Finset.pair_comm a b] at h hpoint hnew hc ⊢
    exact this h hpoint hnew hc hdT.symm (hdT.resolve_left hdT')
  obtain ⟨K', f, hf, hfs, hfaces, hold, hsrc, htgt⟩ := h.exists_realisation K hpoint hnew
  obtain ⟨π, KS, KS', PS, PS', vS, vS', SA, SB, QR, R, M, i, i', hR, hx, ha, hb, hc', -, hRt, -,
    hK, hK', hQ, p', hp⟩ := h.exists_mergeReplacement K.relative hf hfaces
      K'.relative.isOrientation hold hnew rfl rfl K'.relative hsrc htgt hdT' htc hc
  have hsub : ∀ s : Finset (Fin 3), s.image R.target ⊆ {π 0, π 2, π 3} := fun s z hz => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz
    rw [hRt]
    have key : ∀ (π : Equiv.Perm (Fin 4)) (y : Fin 3),
        (π 1).succAbove y ∈ ({π 0, π 2, π 3} : Finset (Fin 4)) := by decide +kernel
    exact key π y
  obtain ⟨j', h', hs', hj', hF⟩ := h.exists_band_merge (S := T.closure) (S' := T'.closure)
    hpos hdisc hdT' htc hc hR (fun _ => rfl)
    (fun s => (hK s).trans (and_congr_right fun _ => by tauto))
    (fun s => (hK' s).trans (iff_self_and.2 fun _ => hsub s))
    (by rw [hRt]; rintro ⟨y, hy⟩; exact Fin.succAbove_ne _ y hy)
    Finset.univ_nonempty hQ hx ha hb hc' Y hband hs hΓ r D hdim
  refine ⟨K', f, j', h', hs', hf, hfs, hfaces, hsrc, htgt, hj', fun gr θ => ?_⟩
  rw [← hp.partialMap_comp_map k Y r D, ← LinearMap.comp_assoc, hF gr θ]

end Realised

end ShortProofs.TuraevViroExtended
