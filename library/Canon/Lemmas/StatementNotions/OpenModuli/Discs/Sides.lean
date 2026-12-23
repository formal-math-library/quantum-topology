/-
The parts of the free boundary at the two sides of an open boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Ends
import Canon.Lemmas.StatementNotions.OpenModuli.FamilyArcs
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.SmoothIso

/-!
# The sides of an open boundary

An open boundary of a surface lies between two parts of the free boundary. Embeddings of surfaces
carry the parts of the free boundary along.

## Main definitions

* `StatementNotions.OpenModuli.IsEmbeddingFamily.mapParts`: the effect of a family of embeddings on
  the parts of the boundary.
* `StatementNotions.OpenModuli.SurfaceFamily.side`: the part of the free boundary on one side of an
  open boundary.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {m n : ℕ} {M N P Q : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]

/-- The points of a space that can be reached from one another through a connected space. -/
theorem mk_eq_mk_of_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace X] {f : X → Y} (hf : Continuous f) (x x' : X) :
    ConnectedComponents.mk (f x) = ConnectedComponents.mk (f x') :=
  ConnectedComponents.coe_eq_coe'.2
    ((isPreconnected_range hf).subset_connectedComponent (mem_range_self x') (mem_range_self x))

namespace IsEmbeddingFamily

variable {φ : ExtendedSimplex n → M → N} (hφ : IsEmbeddingFamily φ)

/-- The effect of a family of embeddings on the parts of the boundary. -/
def mapParts : ConnectedComponents ((𝓡∂ 2).boundary M) → ConnectedComponents ((𝓡∂ 2).boundary N) :=
  Continuous.connectedComponentsMap (f := fun x : (𝓡∂ 2).boundary M =>
    (⟨φ ((ExtendedSimplex.chart n).symm 0) x, (hφ.mem_boundary_iff _).2 x.2⟩ : (𝓡∂ 2).boundary N))
    (((hφ.isOpenEmbedding _).continuous.comp continuous_subtype_val).subtype_mk _)

/-- All members of a family have the same effect on the parts of the boundary. -/
theorem mapParts_mk (b : ExtendedSimplex n) {x : (𝓡∂ 2).boundary M} {y : (𝓡∂ 2).boundary N}
    (h : φ b x = y) : hφ.mapParts (.mk x) = .mk y := by
  obtain rfl : (⟨φ b x, (hφ.mem_boundary_iff _).2 x.2⟩ : (𝓡∂ 2).boundary N) = y := Subtype.ext h
  exact mk_eq_mk_of_continuous (f := fun b =>
    (⟨φ b x, (hφ.mem_boundary_iff _).2 x.2⟩ : (𝓡∂ 2).boundary N))
    ((hφ.contMDiff_uncurry.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _) _ b

/-- Commuting squares of families of embeddings have commuting effects. -/
theorem mapParts_mapParts {ψ : ExtendedSimplex n → N → Q} (hψ : IsEmbeddingFamily ψ)
    {φ' : ExtendedSimplex n → M → P} (hφ' : IsEmbeddingFamily φ')
    {ψ' : ExtendedSimplex n → P → Q} (hψ' : IsEmbeddingFamily ψ')
    (h : ∀ b x, ψ b (φ b x) = ψ' b (φ' b x)) (c : ConnectedComponents ((𝓡∂ 2).boundary M)) :
    hψ.mapParts (hφ.mapParts c) = hψ'.mapParts (hφ'.mapParts c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact congrArg _ (Subtype.ext (h _ _))

/-- Triangles of families of embeddings have commuting effects. -/
theorem mapParts_comp {ψ : ExtendedSimplex n → N → Q} (hψ : IsEmbeddingFamily ψ)
    {χ : ExtendedSimplex n → M → Q} (hχ : IsEmbeddingFamily χ) (h : ∀ b x, ψ b (φ b x) = χ b x)
    (c : ConnectedComponents ((𝓡∂ 2).boundary M)) :
    hψ.mapParts (hφ.mapParts c) = hχ.mapParts c := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact congrArg _ (Subtype.ext (h _ _))

/-- The parts of the boundary of a family after a change of the parameter. -/
theorem mapParts_comap (θ : Fin (m + 1) → Fin (n + 1)) : (hφ.comap θ).mapParts = hφ.mapParts :=
  funext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ((hφ.comap θ).mapParts_mk ((ExtendedSimplex.chart m).symm 0)
      (y := ⟨_, (hφ.mem_boundary_iff _).2 x.2⟩) rfl).trans (hφ.mapParts_mk _ rfl).symm

end IsEmbeddingFamily

/-- The two parts of the boundary of the half-annulus, the positive numbers for `true`. -/
def annulusSide (s : Bool) : ConnectedComponents ((𝓡∂ 2).boundary halfAnnulus) :=
  .mk (if s then ⟨middlePoint 0, middleArc.2.1⟩ else ⟨middlePoint 1, middleArc.2.2⟩)

/-- The part of the boundary of the half-annulus to which a real number belongs. -/
theorem mk_eq_annulusSide (z : (𝓡∂ 2).boundary halfAnnulus) :
    ConnectedComponents.mk z = annulusSide (0 < z.1.1.1 1) := by
  have hb : ∀ z : halfAnnulus, z ∈ (𝓡∂ 2).boundary halfAnnulus ↔ z.1.1 0 = 0 := fun z => by
    rw [ModelWithCorners.boundary_open, mem_preimage, euclideanHalfSpace_mem_boundary_iff]
  have hp : ∀ t : ℝ, ‖(!₂[0, t] : Plane)‖ = |t| := fun t => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
  have hz : ∀ z : (𝓡∂ 2).boundary halfAnnulus, z.1.1.1 = !₂[0, z.1.1.1 1] := fun z => by
    ext i
    fin_cases i
    exacts [(hb _).1 z.2, rfl]
  have key : ∀ ε : ℝ, |ε| = 1 → ∀ z w : (𝓡∂ 2).boundary halfAnnulus, 0 < ε * z.1.1.1 1 →
      0 < ε * w.1.1.1 1 → ConnectedComponents.mk z = .mk w := fun ε hε z w hz' hw' => by
    have h1 : ∀ t : ℝ, 0 < t → |ε * t| = t := fun t ht => by
      rw [abs_mul, hε, one_mul, abs_of_pos ht]
    let f : Ioo (1 : ℝ) 8 → (𝓡∂ 2).boundary halfAnnulus := fun t => ⟨⟨⟨!₂[0, ε * t], le_rfl⟩,
      (t.2.1.trans_eq ((hp _).trans (h1 t (one_pos.trans t.2.1))).symm :),
      (((hp _).trans (h1 t (one_pos.trans t.2.1))).trans_lt t.2.2 :)⟩, (hb _).2 rfl⟩
    have hf : Continuous f := ((Continuous.subtype_mk (by fun_prop) _).subtype_mk _).subtype_mk _
    have : PreconnectedSpace (Ioo (1 : ℝ) 8) := Subtype.preconnectedSpace isPreconnected_Ioo
    have h2 : ∀ v : (𝓡∂ 2).boundary halfAnnulus, 0 < ε * v.1.1.1 1 → ∃ t, f t = v := fun v hv => by
      have h3 : ε * (ε * v.1.1.1 1) = v.1.1.1 1 := by rw [← mul_assoc, ← abs_mul_abs_self, hε]; ring
      have h4 : ‖v.1.1.1‖ = ε * v.1.1.1 1 := by
        rw [hz v, hp, ← h3, h1 _ hv, h3]
        rfl
      exact ⟨⟨ε * v.1.1.1 1, h4 ▸ v.1.2⟩, Subtype.ext <| Subtype.ext <| Subtype.ext <|
        (congrArg (fun t => !₂[0, t]) h3).trans (hz v).symm⟩
    obtain ⟨t, rfl⟩ := h2 z hz'
    obtain ⟨t', rfl⟩ := h2 w hw'
    exact mk_eq_mk_of_continuous hf _ _
  by_cases h : 0 < z.1.1.1 1
  · rw [annulusSide, if_pos (by simpa using h)]
    exact key 1 (by simp) _ _ (by simpa using h) (by simp [middlePoint])
  · rw [annulusSide, if_neg (by simpa using h)]
    refine key (-1) (by simp) _ _ (neg_one_mul (z.1.1.1 1) ▸ neg_pos.2 ?_) (by simp [middlePoint])
    refine (not_lt.1 h).lt_of_ne fun h => ?_
    have h5 : 1 < ‖z.1.1.1‖ := z.1.2.1
    rw [hz, hp, h, abs_zero] at h5
    linarith

namespace SurfaceFamily

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {X : SurfaceFamily α β n}

/-- The collars of an open boundary as a family of embeddings. -/
theorem isEmbeddingFamily_collarStrip (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    IsEmbeddingFamily fun b => (X.collarStrip b e).toFun := by
  rcases e with k | k
  exacts [(X.isCollar_incoming k).isEmbeddingFamily, (X.isCollar_outgoing k).isEmbeddingFamily]

variable (X) in
/-- The part of the free boundary on one side of an open boundary: on the side of its source for
`false`, on the side of its target for `true`. -/
def side (e : Fin α.numOpen ⊕ Fin β.numOpen) (s : Bool) :
    ConnectedComponents ((𝓡∂ 2).boundary X.carrier) :=
  (isEmbeddingFamily_collarStrip (X := X) e).mapParts (annulusSide s)

/-- The side of an open boundary on which a boundary point of its collar lies. -/
theorem mk_eq_side {b : ExtendedSimplex n} {e : Fin α.numOpen ⊕ Fin β.numOpen} {z : halfAnnulus}
    {x : (𝓡∂ 2).boundary X.carrier} (h : (X.collarStrip b e).toFun z = x) :
    ConnectedComponents.mk x = X.side e (0 < z.1.1 1) := by
  have hc := isEmbeddingFamily_collarStrip (X := X) e
  have hz : z ∈ (𝓡∂ 2).boundary halfAnnulus := (hc.mem_boundary_iff b).1 (h ▸ x.2)
  rw [side, ← mk_eq_annulusSide ⟨z, hz⟩]
  exact (hc.mapParts_mk b h).symm

/-- Embeddings carry the sides of collars to those of the images. -/
theorem mapParts_side {Z : SurfaceFamily α' β' n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    (hi : IsEmbeddingFamily i) {e : Fin α.numOpen ⊕ Fin β.numOpen}
    {e' : Fin α'.numOpen ⊕ Fin β'.numOpen}
    (h : ∀ b z, (Z.collarStrip b e').toFun z = i b ((X.collarStrip b e).toFun z)) (s : Bool) :
    hi.mapParts (X.side e s) = Z.side e' s :=
  (isEmbeddingFamily_collarStrip e).mapParts_comp hi (isEmbeddingFamily_collarStrip e')
    (fun b z => (h b z).symm) _

/-- Embeddings that agree on two collars agree on their sides. -/
theorem mapParts_side_eq {Y : SurfaceFamily α' β' n} {i : ExtendedSimplex n → X.carrier → M}
    {j : ExtendedSimplex n → Y.carrier → M} (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    {e : Fin α.numOpen ⊕ Fin β.numOpen} {e' : Fin α'.numOpen ⊕ Fin β'.numOpen}
    (h : ∀ b z, i b ((X.collarStrip b e).toFun z) = j b ((Y.collarStrip b e').toFun z)) (s : Bool) :
    hi.mapParts (X.side e s) = hj.mapParts (Y.side e' s) :=
  (isEmbeddingFamily_collarStrip e).mapParts_mapParts hi (isEmbeddingFamily_collarStrip e') hj h _

variable (X) in
/-- The sides of the open boundaries do not depend on the parameter. -/
theorem side_comap (θ : Fin (m + 1) → Fin (n + 1)) (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    (X.comap θ).side e = X.side e := funext fun s => by
  refine congrFun (Eq.trans ?_ (isEmbeddingFamily_collarStrip (X := X) e |>.mapParts_comap θ))
    (annulusSide s)
  rcases e with k | k <;> rfl

/-- Isomorphisms carry the sides of open boundaries to each other. -/
theorem IsSmoothIso.mapParts_side {Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsSmoothIso X Y φ)
    (e : Fin α.numOpen ⊕ Fin β.numOpen) (s : Bool) :
    h.isEmbeddingFamily.mapParts (X.side e s) = Y.side e s :=
  SurfaceFamily.mapParts_side _ (fun b z => by
    rcases e with k | k
    exacts [(h.incoming k b z).symm, (h.outgoing k b z).symm]) s

/-- Both boundaries of a thin strip have the same sides. -/
theorem IsStrip.side_eq {e : BoundaryIso α β} (h : IsStrip e X) (k : Fin α.numOpen) (s : Bool) :
    X.side (.inr (e.intervals k)) s = X.side (.inl k) s := by
  have h' : (fun b => (X.collarStrip b (.inr (e.intervals k))).toFun) =
      fun b => (X.collarStrip b (.inl k)).toFun := funext fun b => funext fun z => h.1 k b z
  simp only [side, h']

section Composite

variable {Y : SurfaceFamily β γ n} {Z : SurfaceFamily α γ n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
  (h : IsComposite X Y Z i j)

include h

end Composite

section Union

variable {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily (α.union α') (β.union β') n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
  (h : IsUnion X Y Z i j)

include h

/-- The sides of the boundaries of the first part of a union. -/
theorem IsUnion.mapParts_left (e : Fin α.numOpen ⊕ Fin β.numOpen) (s : Bool) :
    h.left.isEmbeddingFamily.mapParts (X.side e s) =
      Z.side (e.map (Fin.castAdd _) (Fin.castAdd _)) s :=
  mapParts_side _ (fun b z => by
    rcases e with k | k
    exacts [h.incoming_left k b z, h.outgoing_left k b z]) s

/-- The sides of the boundaries of the second part of a union. -/
theorem IsUnion.mapParts_right (e : Fin α'.numOpen ⊕ Fin β'.numOpen) (s : Bool) :
    h.right.isEmbeddingFamily.mapParts (Y.side e s) =
      Z.side (e.map (Fin.natAdd _) (Fin.natAdd _)) s :=
  mapParts_side _ (fun b z => by
    rcases e with k | k
    exacts [h.incoming_right k b z, h.outgoing_right k b z]) s

end Union

end SurfaceFamily

end StatementNotions.OpenModuli
