/-
The functional of a band through a flip of the target of a cobordism.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Realisation
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Replacement
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipStep
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.FlipErasure

/-!
# A flip of the target of a cobordism under a band

A flip of a diagonal off the spine of a band on the target of a triangulated cobordism gives a
triangulated cobordism into the flipped surface and a band on that surface along the same edges,
named through the numbering of its vertices.  The two maps have the same functional of the band.

## Main definitions

* `renamedEdges`: the edges of the second surface over a set of edges of the first.

## Main results

* `IsFlip.exists_band`: the band and its functional on the two ends of the tetrahedron.
* `IsFlip.exists_band_realisation`: the band and its functional after the layered cobordism.
-/

open CategoryTheory MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open TuraevViro.Excision (IsReplacement IsPartialComposite)
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The edges whose ends are, renamed by `φ`, the ends of an edge of `Γ`. -/
def renamedEdges {n n' : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (K' : PreAbstractSimplicialComplex (Fin n')) (φ : Fin n' → Fin n) (Γ : Set K.OrdEdge) :
    Set K'.OrdEdge :=
  {e | ∃ e₀ ∈ Γ, φ e.1.1 = e₀.1.1 ∧ φ e.1.2 = e₀.1.2}

section Combinatorial

variable {n n' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {a b c d : Fin n} {φ : Fin n' → Fin n}

/-- The edge of a dart, renamed. -/
theorem edge_renamed (hφ : StrictMono φ) {y : K.Dart} {y' : K'.Dart} (h₁ : φ y'.1.1 = y.1.1)
    (h₂ : φ y'.1.2 = y.1.2) :
    φ (Dart.edge y').1.1 = (Dart.edge y).1.1 ∧ φ (Dart.edge y').1.2 = (Dart.edge y).1.2 := by
  rcases lt_or_gt_of_ne y'.2.1 with hlt | hlt
  · rw [show (Dart.edge y').1 = y'.1 from congrArg Subtype.val (dif_pos hlt),
      show (Dart.edge y).1 = y.1 from congrArg Subtype.val (dif_pos (h₁ ▸ h₂ ▸ hφ hlt))]
    exact ⟨h₁, h₂⟩
  · rw [show (Dart.edge y').1 = (y'.1.2, y'.1.1) from congrArg Subtype.val (dif_neg hlt.not_gt),
      show (Dart.edge y).1 = (y.1.2, y.1.1) from
        congrArg Subtype.val (dif_neg (h₁ ▸ h₂ ▸ hφ hlt).not_gt)]
    exact ⟨h₂, h₁⟩

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι'']
  {mM : ℕ} {ι' : Type} {KS KS' : PreAbstractSimplicialComplex (Fin 4)}
  {PS PS' : Set (Fin 3 → Fin 4)} {vS vS' : ι' → Fin 4} {SR : DiscClosure KS PS vS}
  {SR' : DiscClosure KS' PS' vS'} {LR : PreAbstractSimplicialComplex (Fin 4)}
  {QR : Set (Fin 4 → Fin 4)} {R : RelativeComplex SR SR' LR QR}
  {M : PreAbstractSimplicialComplex (Fin mM)} {e : Fin 4 → Fin n} {e' : Fin 4 → Fin n'}
  {q : Fin n → Fin mM} {q' : Fin n' → Fin mM} {g : Fin 4 → Fin mM} {π : Equiv.Perm (Fin 4)}

open Classical in
/-- **A band through the tetrahedron of a flip.**  The diagonal `ab`, with `c` on its left, is
off the spine; the tetrahedron has the places `1`, `3`, `2`, `0` at `a`, `b`, `c`, `d`. -/
theorem IsFlip.exists_band (h : IsFlip S S' a b c d φ) {dT : K.Dart} {tc : K.OrdTriangle}
    (hdT : dT.1 = (a, b)) (htc : S.face dT = Sum.inl tc) (hc : triangleVertices tc = {a, b, c})
    (hR : IsReplacement R S S' M e e' q q' g) (hq : ∀ x, q' x = q (φ x))
    (hK : IsFirstCut π KS) (hK' : IsSecondCut π KS')
    (hL : (Finset.univ : Finset (Fin 4)) ∈ LR.faces)
    (hQ : (id : Fin 4 → Fin 4) ∈ QR ↔ Equiv.Perm.sign π = 1)
    (ha : e (π 1) = a) (hb : e (π 3) = b) (hc' : e (π 2) = c) (hd : e (π 0) = d)
    (Y : ι → Center C) {Γ : Set K.OrdEdge} {j : Rm → K.Dart} {σ : ι'' → ι}
    (hband : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) Γ j fun i => Sum.inr (σ i))
    (hs : hband.cutRim.IsCutSphere k C S.orientation S.base) (hΓ : S.toMap.edge dT ∉ Γ)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    ∃ (j' : Rm → K'.Dart)
      (h' : IsBandIn Sh S'.toMap S'.orientation S'.base (S'.colours Y) (renamedEdges K' φ Γ) j'
        fun i => Sum.inr (σ i))
      (hs' : h'.cutRim.IsCutSphere k C S'.orientation S'.base),
      (∀ b, φ (j' b).1.1 = (j b).1.1 ∧ φ (j' b).1.2 = (j b).1.2) ∧
        ∀ (gr : ∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q)
          (θ : ∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) (w : k),
          (h'.bandFunctional hs' gr θ r.1 w).comp (hR.partialMap k Y r D) =
            hband.bandFunctional hs gr θ r.1 w := by
  obtain ⟨D₀, V₀, E₀, F₀, _, M₀, o₀, ι₁, ι₂, dT', b₁, b₂, b₀, b₀', hc₁, hc₂, ⟨hu, hw⟩,
    ⟨⟨d₁, d₂⟩, ⟨u₁, u₂⟩, w₁, w₂⟩, hι, hb₁, hb₂, hb₀, -, hdisc, hcol⟩ :=
    h.exists_flipErasure hdT htc hc
  obtain ⟨Y₀, hY₁, hY₂, hnone₁, hnone₂⟩ := hcol Y
  have hqi := hR.source_pushout.strictMono_inl.injective
  have hid : ∀ {f : Fin 4 → Fin 4}, StrictMono f → f = id := fun hf =>
    funext fun i => le_antisymm (hf.le_id i) (hf.id_le i)
  have he : ∀ x, φ (e' x) = e x := fun x => hqi (by
    rw [← hq, hR.source_pushout.comp_eq, hR.target_pushout.comp_eq, hid R.source_strictMono,
      hid R.target_strictMono])
  have hdart : ∀ {y : K'.Dart} {i l : Fin 4}, φ y.1.1 = e i → φ y.1.2 = e l →
      y.1 = (e' i, e' l) := fun h₁ h₂ => Prod.ext
    (h.strictMono.injective (h₁.trans (he _).symm)) (h.strictMono.injective (h₂.trans (he _).symm))
  obtain ⟨j', h', hs', hj', hF⟩ := IsBandIn.exists_flip hR hK hK' hL hQ
    (hdT.trans (by rw [ha, hb])) (hu.trans (by rw [hb, hc'])) (hw.trans (by rw [ha, hd]))
    (hdart (d₁.trans hd.symm) (d₂.trans hc'.symm)) (hdart (u₁.trans hc'.symm) (u₂.trans ha.symm))
    (hdart (w₁.trans hd.symm) (w₂.trans hb.symm))
    (fun x => by rw [hq, hq, (hι x).1, (hι x).2]; exact ⟨rfl, rfl⟩) hc₁ hc₂ hb₁ hb₂ hb₀ hdisc
    Y Y₀ hY₁ hnone₁ hY₂ hnone₂ r D hband hs hΓ
  have hset : hc₂.1.edgeMap '' (hc₁.1.edgeMap ⁻¹' Γ) = renamedEdges K' φ Γ := by
    ext ed
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      obtain ⟨x, rfl⟩ := M₀.edge_surjective e₀
      refine ⟨hc₁.1.edgeMap (M₀.edge x), he₀, ?_⟩
      rw [hc₁.1.edgeMap_edge, hc₂.1.edgeMap_edge]
      exact edge_renamed h.strictMono (hι x).1 (hι x).2
    · rintro ⟨e₁, he₁, h₁, h₂⟩
      have hne : ed ≠ S'.toMap.edge dT' := fun hed => h.edge_notMem (by
        rcases lt_or_gt_of_ne dT'.2.1 with hlt | hlt
        · rw [hed, show (S'.toMap.edge dT').1 = dT'.1 from congrArg Subtype.val (dif_pos hlt)]
            at h₁ h₂
          rw [Finset.pair_comm, ← d₁, ← d₂, h₁, h₂]
          exact e₁.2.2
        · rw [hed, show (S'.toMap.edge dT').1 = (dT'.1.2, dT'.1.1) from
            congrArg Subtype.val (dif_neg hlt.not_gt)] at h₁ h₂
          rw [← d₁, ← d₂, h₁, h₂]
          exact e₁.2.2)
      obtain ⟨e₀, rfl⟩ : ed ∈ Set.range hc₂.1.edgeMap := by
        rw [hc₂.1.range_edgeMap]; exact hne
      obtain ⟨x, rfl⟩ := M₀.edge_surjective e₀
      refine ⟨_, ?_, rfl⟩
      rw [hc₂.1.edgeMap_edge] at h₁ h₂
      have := edge_renamed h.strictMono (hι x).1 (hι x).2
      show hc₁.1.edgeMap (M₀.edge x) ∈ Γ
      rwa [hc₁.1.edgeMap_edge, show S.toMap.edge (ι₁ x) = e₁ from
        Subtype.ext (Prod.ext (this.1.symm.trans h₁) (this.2.symm.trans h₂))]
  revert h' hs' hF
  rw [hset]
  exact fun h' hs' hF => ⟨j', h', hs',
    fun b => ⟨hqi ((hq _).symm.trans (hj' b).1.symm), hqi ((hq _).symm.trans (hj' b).2.symm)⟩, hF⟩

end Combinatorial

section Realised

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {X₀ X₁ : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism X₀ X₁}
  {T₀ : SurfaceTriangulation reversed X₀ p} {T T' : SurfaceTriangulation reversed X₁ p}
  {a b c d : Fin T.triangulation.numVertices}
  {φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices}
  {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι'']

open Classical in
/-- **A flip of the target under a band.**  The cobordism into `T` with the tetrahedron of the
flip layered on it goes into `T'`, and its map followed by the functional of the band of `T'` is
the map into `T` followed by that of the band of `T`. -/
theorem IsFlip.exists_band_realisation (K : CobordismTriangulation W T₀ T)
    (h : IsFlip T.closure T'.closure a b c d φ)
    (hpoint : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ x : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      ¬{c, d} ⊆ (carrier x).image φ →
        T'.triangulation.toHomeomorph ⟨_, hx⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩)
    (hcd : {K.relative.target c, K.relative.target d} ∉ K.triangulation.faces)
    (Y : ι → Center C) {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {σ : ι'' → ι}
    (hband : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base
      (T.closure.colours Y) Γ j fun i => Sum.inr (σ i))
    (hs : hband.cutRim.IsCutSphere k C T.closure.orientation T.closure.base)
    (hΓ : ∀ y : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, y.1 = (a, b) →
      T.closure.toMap.edge y ∉ Γ)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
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
        s.Nonempty ∧ s ⊆ ({a, b, c, d} : Finset _).image (f ∘ K.relative.target)) ∧
      (∀ x, K'.relative.source x = f (K.relative.source x)) ∧
      (∀ x, K'.relative.target x = f (K.relative.target (φ x))) ∧
      (∀ b, φ (j' b).1.1 = (j b).1.1 ∧ φ (j' b).1.2 = (j b).1.2) ∧
      ∀ (gr : ∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q)
        (θ : ∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) (w : k),
        (h'.bandFunctional hs' gr θ r.1 w).comp (K'.relative.map k Y r D) =
          (hband.bandFunctional hs gr θ r.1 w).comp (K.relative.map k Y r D) := by
  obtain ⟨e, t, hface, ht, he⟩ := h.exists_dart_face
  wlog he' : e.1 = (a, b) generalizing a b
  · simp only [Finset.insert_comm a b] at ht ⊢
    refine this h.swap (fun y hy => ?_) ht he.symm (he.resolve_left he')
    rw [show T.closure.toMap.edge y = T.closure.toMap.edge y.swap from
      (Dart.edge_eq_iff y y.swap).2 (Or.inr rfl)]
    exact hΓ _ (Prod.ext (congrArg Prod.snd hy) (congrArg Prod.fst hy))
  obtain ⟨K', f, hf, hfs, hfaces, hold, hsrc, htgt⟩ := h.exists_flipRealisation K hpoint hcd
  obtain ⟨π, KS, KS', PS, PS', vS, vS', SA, SB, QR, R, M, i, i', hR, ha, hb, hc, hd, -, hK, hK',
    hQ, p', hp⟩ := h.exists_replacement K.relative hf hfaces K'.relative.isOrientation hold hcd
      K'.relative hsrc htgt he' hface ht
  obtain ⟨j', h', hs', hj', hF⟩ := h.exists_band he' hface ht hR (fun _ => rfl) hK hK'
    Finset.univ_nonempty hQ ha hb hc hd Y hband hs (hΓ e he') r D
  refine ⟨K', f, j', h', hs', hf, hfs, hfaces, hsrc, htgt, hj', fun gr θ w => ?_⟩
  rw [← hp.partialMap_comp_map k Y r D, ← LinearMap.comp_assoc, hF gr θ w]

end Realised

end ShortProofs.TuraevViroExtended
