/-
Filling systems with one seam.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.LeastFlags

/-!
# Filling systems with one seam

The class of an arc in a simply connected surface is determined by the parts of the free boundary
that it joins. If two such surfaces with their least filling systems are glued along one open
boundary, the filling system of the glued surface consists of the least one and of the seam.

## Main definitions

* `StatementNotions.OpenModuli.ArcClass.parts`: the parts of the boundary that an arc joins.
* `StatementNotions.OpenModuli.SurfaceFamily.seamArcs`: the least filling system with a seam.
* `StatementNotions.OpenModuli.FlaggedFamily.HasSeam`: one filling system of a flag is of this form.

## Main results

* `StatementNotions.OpenModuli.FlaggedFamily.HasSeam.strip_comp`,
  `StatementNotions.OpenModuli.FlaggedFamily.IsLeastAt.hasSeam`: gluing of such surfaces.
-/

open ChainFactorization Set Function Manifold
open scoped unitInterval ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

namespace ArcClass

variable {S : Type*} [TopologicalSpace S] {B : Set S}

/-- The parts of the boundary that the arcs of a class join. -/
def parts : ArcClass B → ConnectedComponents B × ConnectedComponents B :=
  ZerothHomotopy.lift (fun γ => (.mk ⟨γ.1 0, γ.2.1⟩, .mk ⟨γ.1 1, γ.2.2⟩)) fun γ γ' p => by
    have hp := continuous_subtype_val.comp p.continuous
    have h0 := mk_eq_mk_of_continuous (f := fun t => (⟨(p t).1 0, (p t).2.1⟩ : B))
      ((hp.eval_const 0).subtype_mk _) 0 1
    have h1 := mk_eq_mk_of_continuous (f := fun t => (⟨(p t).1 1, (p t).2.2⟩ : B))
      ((hp.eval_const 1).subtype_mk _) 0 1
    simp only [p.source, p.target] at h0 h1
    exact Prod.ext h0 h1

theorem parts_mk (γ : Arcs B) :
    parts (.mk γ) = (.mk ⟨γ.1 0, γ.2.1⟩, .mk ⟨γ.1 1, γ.2.2⟩) := rfl

theorem parts_reverse (c : ArcClass B) : c.reverse.parts = c.parts.swap := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  have h : ∀ t, (reversePath γ).1 t = γ.1 (unitInterval.symm t) := fun _ => rfl
  rw [show reverse (.mk γ) = .mk (reversePath γ) from rfl, parts_mk, parts_mk]
  simp only [h, unitInterval.symm_zero, unitInterval.symm_one, Prod.swap]

/-- Any two parts of the boundary of a path-connected space are joined by an arc. -/
theorem exists_parts_eq [PathConnectedSpace S] (p q : ConnectedComponents B) :
    ∃ c : ArcClass B, c.parts = (p, q) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨γ⟩ := PathConnectedSpace.joined x.1 y.1
  refine ⟨.mk ⟨γ.toContinuousMap, by simp, by simp⟩, ?_⟩
  simp [parts_mk]

end ArcClass

/-- In a simply connected surface the parts that an arc joins determine its class. -/
theorem injective_parts {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [SimplyConnectedSpace S] :
    Injective (ArcClass.parts (B := (𝓡∂ 2).boundary S)) := fun c c' h => by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨γ', rfl⟩ := ZerothHomotopy.mk_surjective c'
  exact ArcClass.mk_eq_mk_of_parts (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Embeddings carry the ends of arcs to the ends of the images. -/
theorem IsEmbeddingFamily.parts_arcs {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] {n : ℕ} {φ : ExtendedSimplex n → M → N}
    (hφ : IsEmbeddingFamily φ) (c : ArcClass ((𝓡∂ 2).boundary M)) :
    (hφ.arcs c).parts = c.parts.map hφ.mapParts hφ.mapParts := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  rfl

namespace SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' : OpenClosedBoundary L} {n : ℕ}
  {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily α'' β'' n}

variable (X) in
/-- The least filling system and the classes of the arcs that join two parts of the free
boundary. -/
def seamArcs (p q : ConnectedComponents ((𝓡∂ 2).boundary X.carrier)) :
    Set (ArcClass ((𝓡∂ 2).boundary X.carrier)) :=
  X.leastArcs ∪ {c | c.parts = (p, q) ∨ c.parts = (q, p)}

/-- Identifications of surfaces respect filling systems with one seam. -/
theorem image_seamArcs [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Z.carrier]
    {i : ExtendedSimplex n → X.carrier → Z.carrier} (hi : IsEmbeddingFamily i)
    (hs : ∀ b, Surjective (i b))
    {f : Fin α''.numOpen ⊕ Fin β''.numOpen → Fin α.numOpen ⊕ Fin β.numOpen} (hfs : Surjective f)
    (hf : ∀ e b z, (Z.collarStrip b e).toFun z = i b ((X.collarStrip b (f e)).toFun z))
    (p q : ConnectedComponents ((𝓡∂ 2).boundary X.carrier)) :
    hi.arcs '' X.seamArcs p q = Z.seamArcs (hi.mapParts p) (hi.mapParts q) := by
  rw [seamArcs, seamArcs, image_union, image_leastArcs hi hs hfs hf]
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro _ ⟨c, hc | hc, rfl⟩
    exacts [.inl (by rw [hi.parts_arcs, hc]; rfl), .inr (by rw [hi.parts_arcs, hc]; rfl)]
  · have key : ∀ {p q} {c : ArcClass ((𝓡∂ 2).boundary Z.carrier)},
        c.parts = (hi.mapParts p, hi.mapParts q) → ∃ a, a.parts = (p, q) ∧ hi.arcs a = c :=
      fun {p q} c hc => by
        obtain ⟨a, ha⟩ := ArcClass.exists_parts_eq p q
        exact ⟨a, ha, injective_parts (by rw [hi.parts_arcs, ha, hc]; rfl)⟩
    rintro c (hc | hc)
    · obtain ⟨a, ha, rfl⟩ := key hc
      exact ⟨a, .inl ha, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := key hc
      exact ⟨a, .inr ha, rfl⟩

namespace IsGluedAt

variable {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier} {p : Fin α.numOpen ⊕ Fin β.numOpen}
  {q : Fin α'.numOpen ⊕ Fin β'.numOpen} {f : Fin α''.numOpen ⊕ Fin β''.numOpen →
    (Fin α.numOpen ⊕ Fin β.numOpen) ⊕ (Fin α'.numOpen ⊕ Fin β'.numOpen)}

/-- The least filling systems of two surfaces and the arc along which they are glued. -/
theorem image_leastArcs_union [SimplyConnectedSpace Z.carrier] (h : IsGluedAt X Y Z i j p q f) :
    h.left.arcs '' X.leastArcs ∪ h.right.arcs '' Y.leastArcs =
      Z.seamArcs (h.side (.inl p) true) (h.side (.inl p) false) := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hi := h.left.isLocalDiffeomorph_apply b
  have hj := h.right.isLocalDiffeomorph_apply b
  let K : (Fin α.numOpen ⊕ Fin β.numOpen) ⊕ (Fin α'.numOpen ⊕ Fin β'.numOpen) → Strip Z.carrier :=
    Sum.elim (Strip.map hi (h.left.injective b) ∘ X.collarStrip b)
      (Strip.map hj (h.right.injective b) ∘ Y.collarStrip b)
  have hK : ∀ e, Z.collarStrip b e = K (f e) := fun e => Strip.ext (funext fun z => by
    rw [h.collarStrip]
    cases f e <;> rfl)
  have hpq : K (.inl p) = K (.inr q) :=
    Strip.ext (funext fun z => (h.eq_iff b _ _).2 ⟨z, rfl, rfl⟩)
  have h1 : h.left.arcs '' X.leastArcs ∪ h.right.arcs '' Y.leastArcs =
      constantArcs _ ∪ arcClasses K := by
    rw [constantArcs_union hi hj (eq_univ_of_forall (h.mem_range b)), arcClasses_sum,
      ← mapArcs_arcClasses, ← mapArcs_arcClasses, leastArcs, leastArcs, image_union, image_union]
    exact union_union_union_comm _ _ _ _
  have h2 : arcClasses (Z.collarStrip b) = ⋃ e, {.mk (K (f e)).arc, .reverse (.mk (K (f e)).arc)} :=
    iUnion_congr fun e => by rw [hK]
  have h0 : ∀ k, (ArcClass.parts (.mk (K k).arc) : _ × _) = (h.side k true, h.side k false) :=
    fun k => by cases k <;> rfl
  have h3 : ∀ k, .mk (K k).arc ∈ Z.seamArcs (h.side (.inl p) true) (h.side (.inl p) false) :=
    fun k => by
      by_cases hk : k = .inl p
      · exact .inr (.inl (hk ▸ h0 _))
      by_cases hk' : k = .inr q
      · exact .inr (.inl (by rw [hk', ← hpq, h0]))
      obtain ⟨e, rfl⟩ := h.exists_eq k hk hk'
      exact .inl (.inr (h2.ge (mem_iUnion.2 ⟨e, .inl rfl⟩)))
  have h4 : ∀ c ∈ Z.seamArcs (h.side (.inl p) true) (h.side (.inl p) false), c.reverse ∈
      Z.seamArcs (h.side (.inl p) true) (h.side (.inl p) false) := fun c hc =>
    hc.imp reverse_mem_leastArcs fun hc => hc.symm.imp (fun hc => by
      rw [ArcClass.parts_reverse, hc]; rfl) fun hc => by rw [ArcClass.parts_reverse, hc]; rfl
  rw [h1]
  refine Subset.antisymm (union_subset (subset_union_left.trans subset_union_left)
    (iUnion_subset fun k => pair_subset (h3 k) (h4 _ (h3 k)))) (union_subset
      (union_subset_union_right _ ?_) ?_)
  · rw [h2]
    exact iUnion_subset fun e => subset_iUnion_of_subset (f e) subset_rfl
  · rintro c (hc | hc)
    · exact .inr (mem_iUnion.2 ⟨.inl p, .inl (injective_parts (hc.trans (h0 _).symm))⟩)
    · refine .inr (mem_iUnion.2 ⟨.inl p, .inr (injective_parts (hc.trans ?_))⟩)
      rw [ArcClass.parts_reverse, h0]
      rfl

end IsGluedAt

end SurfaceFamily

namespace FlaggedFamily

variable {L : Type u} {T : OrientationTheory L} {α α' β γ δ : OpenClosedBoundary L} {n : ℕ}
  {P : Type} [Preorder P] {k : P} {V : Type*} {m m' : V}

/-- The surfaces are simply connected, and the filling system with index `k` consists of the least
one and of the arc between the sides with the marks `m` and `m'`. -/
structure HasSeam (x : FlaggedFamily T α β n P) (k : P)
    (v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V) (m m' : V) : Prop where
  simplyConnectedSpace : SimplyConnectedSpace x.surface.carrier
  flag_eq : ∀ {e s e' s'}, v e s = m → v e' s' = m' →
    x.flag k = x.surface.seamArcs (x.surface.side e s) (x.surface.side e' s')

/-- Strips glued to the incoming boundaries keep the seam. -/
theorem HasSeam.strip_comp {s : FlaggedFamily T α α' n P} {x : FlaggedFamily T α' β n P}
    {z : FlaggedFamily T α β n P} {i j e} {v : Fin α'.numOpen ⊕ Fin β.numOpen → Bool → V}
    (hx : x.HasSeam k v m m') (hs : IsStrip e s) (h : IsComposite s x z i j) :
    z.HasSeam k (fun l => v (l.map e.intervals id)) m m' := by
  obtain ⟨h, -, hf⟩ := h
  have hj := h.isPairIso_right hs.1
  have := hx.simplyConnectedSpace
  have hz : SimplyConnectedSpace z.surface.carrier := by
    let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
    exact ((hj.isEmbeddingFamily.isOpenEmbedding b).isEmbedding.toHomeomorphOfSurjective
      (hj.surjective b)).symm.toHomotopyEquiv.simplyConnectedSpace
  have hc : ∀ l b t, (z.surface.collarStrip b l).toFun t =
      j b ((x.surface.collarStrip b (l.map e.intervals id)).toFun t) := fun l b t => by
    rcases l with l | l
    · exact (h.incoming l b t).trans ((congrArg (i b) (hs.1.1 l b t)).symm.trans (h.glue _ b t))
    · exact h.outgoing l b t
  refine ⟨hz, fun {l t l' t'} hl hl' => ?_⟩
  rw [hf, hs.1.image_arcs_union_left h (x.isFilling_flag k), hx.flag_eq hl hl',
    SurfaceFamily.image_seamArcs _ hj.surjective
      (Sum.map_surjective.2 ⟨e.intervals.surjective, surjective_id⟩) hc,
    SurfaceFamily.mapParts_side _ (hc l), SurfaceFamily.mapParts_side _ (hc l')]

/-- A surface with one outgoing boundary that is fed into another one: the least filling systems
give the least one and the seam. -/
theorem IsLeastAt.hasSeam {s : FlaggedFamily T γ γ n P} {x : FlaggedFamily T α β n P}
    {u : FlaggedFamily T (γ.union α) (γ.union β) n P} {y : FlaggedFamily T (γ.union β) δ n P}
    {z : FlaggedFamily T (γ.union α) δ n P} {i₁ j₁ i j} (hx : x.IsLeastAt k) (hy : y.IsLeastAt k)
    (hs : IsStrip (.refl γ) s) (h : IsUnion s x u i₁ j₁) (h' : IsComposite u y z i j)
    (o : Fin β.numOpen) (ho : ∀ k, k = o) {v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V}
    {w : Fin (γ.union β).numOpen ⊕ Fin δ.numOpen → Bool → V} (hv : x.surface.IsPolygon v)
    (hw : y.surface.IsPolygon w) (hvw : ∀ e s e' s', v e s = w e' s' → ∃ t, v (.inr o) t = v e s ∧
      w (.inl (Fin.natAdd γ.numOpen o)) t = v e s) :
    z.HasSeam k (fun e => (SurfaceFamily.fedEnds α β γ δ e).elim v w) (v (.inr o) true)
      (v (.inr o) false) := by
  obtain ⟨h, -, hf⟩ := h
  obtain ⟨h', -, hf'⟩ := h'
  have H := h.isGluedAt hs.1 h' o ho
  have := hx.simplyConnectedSpace
  have := hy.simplyConnectedSpace
  have hz := H.simplyConnectedSpace
  refine ⟨hz, fun {e t e' t'} he he' => ?_⟩
  have hi₁ := h'.left.isEmbeddingFamily.comp h.left.isEmbeddingFamily
  have h₁ : hi₁.arcs '' s.flag k ⊆ z.surface.leastArcs := by
    refine image_subset_iff.2 fun c _ => hs.1.arcs_mem hi₁ (fun b l =>
      ⟨.inl (Fin.castAdd α.numOpen l), fun t => ?_⟩) SurfaceFamily.isFilling_leastArcs c
    exact ((h'.incoming _ b t).trans (congrArg (i b) (h.incoming_left l b t))).symm
  have h₂ : ∀ e t t', (SurfaceFamily.fedEnds α β γ δ e).elim v w t = v (.inr o) t' →
      z.surface.side e t = H.side (.inl (.inr o)) t' := fun e t t' he =>
    (H.side_apply e t).symm.trans (H.side_eq hv hw hvw he)
  rw [hf', hf, image_union, h.left.isEmbeddingFamily.image_arcs_comp
    h'.left.isEmbeddingFamily hi₁ fun _ _ => rfl, h.right.isEmbeddingFamily.image_arcs_comp
    h'.left.isEmbeddingFamily H.left fun _ _ => rfl, hx.flag_eq, hy.flag_eq, union_assoc,
    H.image_leastArcs_union, h₂ e t true he, h₂ e' t' false he']
  exact union_eq_right.2 (h₁.trans subset_union_left)

end FlaggedFamily

end StatementNotions.OpenModuli

end
