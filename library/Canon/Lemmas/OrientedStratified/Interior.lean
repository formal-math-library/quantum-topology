/-
Interior points of stratified manifolds with boundary.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Operations

/-!
# Interior points

* `OrientedStratified.mem_interiorPoints_iff`: any chart decides whether a point is interior.
* `OrientedStratified.Stratification.mem_interior_iff_of_isOrientedIsoAt`,
  `OrientedStratified.Stratification.neatAt_iff_of_isOrientedIsoAt`:
  isomorphisms respect interior points and neatness.
* `OrientedStratified.Stratification.mem_interior_prodHalf_iff`: the interior of `X × [0, ∞)`.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

namespace SignedModel

variable {j : ℕ} {C : Set (Fin j → ℝ)}

/-- The members of the groupoid of degree changes send interior points to interior points. -/
theorem keepsInterior_degreeGroupoid (τ : OpenPartialHomeomorph (SignedModel C) (SignedModel C))
    (h : τ ∈ degreeGroupoid C) (p : SignedModel C) (hp : p ∈ τ.source) : KeepsInterior τ p :=
  (h.1 p hp).1

/-- The members of the groupoid of smooth changes send interior points to interior points. -/
theorem keepsInterior_smoothGroupoid (τ : OpenPartialHomeomorph (SignedModel C) (SignedModel C))
    (h : τ ∈ smoothGroupoid C) (p : SignedModel C) (hp : p ∈ τ.source) : KeepsInterior τ p :=
  (h.1 p hp).1

/-- Multiplying signs does not move interior points. -/
theorem keepsInterior_mulSign (σ : ℤˣ) (p : SignedModel C) :
    KeepsInterior (mulSign σ : SignedModel C → SignedModel C) p :=
  Iff.rfl

end SignedModel

namespace OrientedStratified

section Points

variable {j : ℕ} {C : Set (Fin j → ℝ)} {G : StructureGroupoid (SignedModel C)}
  [ClosedUnderRestriction G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {a : MaximalAtlas G X} {b : MaximalAtlas G Y}
  (hG : ∀ τ ∈ G, ∀ p ∈ τ.source, KeepsInterior τ p)

include hG in
omit [ClosedUnderRestriction G] in
/-- Whether a point is interior is decided by any chart at it. -/
theorem mem_interiorPoints_iff {e : OpenPartialHomeomorph X (SignedModel C)} (he : e ∈ a.charts)
    {x : X} (hx : x ∈ e.source) :
    x ∈ interiorPoints a ↔ ((e x).2 : Fin j → ℝ) ∈ interior C := by
  refine ⟨fun ⟨e', he', hx', h⟩ => ?_, fun h => ⟨e, he, hx, h⟩⟩
  have := hG _ (a.compatible e he e' he') (e x)
    ⟨e.map_source hx, by change e.symm (e x) ∈ e'.source; rwa [e.left_inv hx]⟩
  refine this.2 ?_
  change ((e' (e.symm (e x))).2 : Fin j → ℝ) ∈ interior C
  rwa [e.left_inv hx]

include hG in
omit [ClosedUnderRestriction G] in
/-- Isomorphisms respect interior points. -/
theorem mem_interiorPoints_iff_of_isIsoAt {f : X → Y} {x : X}
    (h : MaximalAtlas.IsIsoAt a b f x) : f x ∈ interiorPoints b ↔ x ∈ interiorPoints a := by
  obtain ⟨e, he, e', he', hx, hm, heq⟩ := h
  rw [mem_interiorPoints_iff hG he hx, mem_interiorPoints_iff hG he' (hm hx),
    show e' (f x) = e x from heq hx]

omit [ClosedUnderRestriction G] in
/-- The interior points form an open set. -/
theorem isOpen_interiorPoints : IsOpen (interiorPoints a) := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨e, he, hx, h⟩ => ?_
  have hc : ContinuousAt (fun y => ((e y).2 : Fin j → ℝ)) x :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.comp (e.continuousAt hx)
  filter_upwards [e.open_source.mem_nhds hx,
    hc.preimage_mem_nhds (isOpen_interior.mem_nhds h)] with y hy hy'
  exact ⟨e, he, hy, hy'⟩

end Points

namespace Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] {S : Stratification C n X} {S' : Stratification C n Y}

/-- The strata through `x` are neat at `x`: interior for the stratum exactly when interior for
the manifold. -/
def NeatAt (S : Stratification C n X) (x : X) : Prop :=
  ∀ j (hx : x ∈ S.stratum j),
    (⟨x, hx⟩ : S.stratum j) ∈ interiorPoints (S.strataAtlas j) ↔ x ∈ S.interior

/-- An isomorphism respects the interior. -/
theorem mem_interior_iff_of_isOrientedIsoAt {f : X → Y} {x : X}
    (h : S.IsOrientedIsoAt S' f x) : f x ∈ S'.interior ↔ x ∈ S.interior :=
  mem_interiorPoints_iff_of_isIsoAt keepsInterior_degreeGroupoid h.1

/-- An isomorphism respects neatness. -/
theorem neatAt_iff_of_isOrientedIsoAt {f : X → Y} {x : X} (h : S.IsOrientedIsoAt S' f x) :
    S'.NeatAt (f x) ↔ S.NeatAt x := by
  have key : ∀ j (hx : x ∈ S.stratum j) (hy : f x ∈ S'.stratum j),
      (⟨f x, hy⟩ : S'.stratum j) ∈ interiorPoints (S'.strataAtlas j) ↔
        (⟨x, hx⟩ : S.stratum j) ∈ interiorPoints (S.strataAtlas j) := fun j hx hy => by
    obtain ⟨φ, hφ, hφi⟩ := h.2.2 j hx
    rw [show (⟨f x, hy⟩ : S'.stratum j) = φ ⟨x, hx⟩ from Subtype.ext hφ.self_of_nhds.symm]
    exact mem_interiorPoints_iff_of_isIsoAt keepsInterior_smoothGroupoid hφi
  refine ⟨fun hn j hx => ?_, fun hn j hy => ?_⟩
  · have hy := (mem_stratum_iff h.2.1.self_of_nhds j).2 hx
    rw [← key j hx hy, hn j hy, mem_interior_iff_of_isOrientedIsoAt h]
  · have hx := (mem_stratum_iff h.2.1.self_of_nhds j).1 hy
    rw [key j hx hy, hn j hx, mem_interior_iff_of_isOrientedIsoAt h]

/-- The interior is open. -/
theorem isOpen_interior (S : Stratification C n X) : IsOpen S.interior :=
  isOpen_interiorPoints

/-- Reversing orientations keeps the interior. -/
theorem interior_rev (S : Stratification C n X) : S.rev.interior = S.interior := by
  ext x
  obtain ⟨e, he, hx⟩ := S.orientation.exists_mem_source x
  have he' : e.trans (mulSign (-1)).toOpenPartialHomeomorph ∈ S.rev.orientation.charts :=
    MaximalAtlas.trans_mem_push _ _ rfl rev_mem_degreeGroupoid he
  rw [interior, interior, mem_interiorPoints_iff keepsInterior_degreeGroupoid he hx,
    mem_interiorPoints_iff keepsInterior_degreeGroupoid he' ⟨hx, trivial⟩]
  rfl

/-- Reversing orientations keeps neatness. -/
theorem neatAt_rev_iff (S : Stratification C n X) (x : X) : S.rev.NeatAt x ↔ S.NeatAt x := by
  have key : ∀ j (hx : x ∈ S.stratum j),
      (⟨x, hx⟩ : S.stratum j) ∈ interiorPoints (S.rev.strataAtlas j) ↔
        (⟨x, hx⟩ : S.stratum j) ∈ interiorPoints (S.strataAtlas j) := fun j hx => by
    obtain ⟨e, he, hxe⟩ := (S.strataAtlas j).exists_mem_source ⟨x, hx⟩
    have he' : e.trans (mulSign (-1)).toOpenPartialHomeomorph ∈ (S.rev.strataAtlas j).charts :=
      MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid he
    exact (mem_interiorPoints_iff keepsInterior_smoothGroupoid he' ⟨hxe, trivial⟩).trans
      (mem_interiorPoints_iff keepsInterior_smoothGroupoid he hxe).symm
  refine forall_congr' fun j => forall_congr' fun hx => ?_
  rw [interior_rev]
  exact ⟨fun h => (key j hx).symm.trans h, fun h => (key j hx).trans h⟩

section Product

variable {S : Stratification fullSpace n X}

/-- The interior of `X × [0, ∞)` consists of the points off `X × 0`. -/
theorem mem_interior_prodHalf_iff (S : Stratification fullSpace n X)
    (p : X × (Ici 0 : Set ℝ)) : p ∈ S.prodHalf.interior ↔ 0 < (p.2 : ℝ) := by
  obtain ⟨e, he, hx⟩ := S.orientation.exists_mem_source p.1
  have he' : MaximalAtlas.prodChart (Ici 0) e ∈ S.prodHalf.orientation.charts :=
    MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn n (Ici 0))) S.orientation
      (fun _ => liftPartial_mem_degreeGroupoid (Ici 0)) he
  rw [interior, mem_interiorPoints_iff keepsInterior_degreeGroupoid he'
    ⟨⟨hx, trivial⟩, trivial⟩]
  show snocEquiv n _ ∈ _root_.interior (lastIn n (Ici 0)) ↔ _
  rw [interior_lastIn, interior_Ici]
  simp [lastIn, snocEquiv_apply]
  rfl

/-- The product with the half line is neat. -/
theorem neatAt_prodHalf (S : Stratification fullSpace n X) (p : X × (Ici 0 : Set ℝ)) :
    S.prodHalf.NeatAt p := by
  rintro (_ | j) hp
  · exact absurd hp.1 id
  · rw [mem_interior_prodHalf_iff]
    let ψ := prodStratumHomeomorph S.skeleton (Ici 0) j
    obtain ⟨e, he, hx⟩ := (S.strataAtlas j).exists_mem_source (ψ ⟨p, hp⟩).1
    let A := (S.strataAtlas j).prod (Ici 0) (G' := smoothGroupoid (lastIn j (Ici 0)))
      fun _ => liftPartial_mem_smoothGroupoid (Ici 0)
    have hA : (A.comap ψ ψ.isLocalHomeomorph).IsIsoAt A ψ ⟨p, hp⟩ :=
      MaximalAtlas.isIsoAt_comap _ _ _ _
    have he' : MaximalAtlas.prodChart (Ici 0) e ∈ A.charts :=
      MaximalAtlas.prodChart_mem_prod (S.strataAtlas j) _ he
    show (⟨p, hp⟩ : stratumOf _ (j + 1)) ∈ interiorPoints (A.comap ψ ψ.isLocalHomeomorph) ↔ _
    refine (mem_interiorPoints_iff_of_isIsoAt keepsInterior_smoothGroupoid hA).symm.trans
      ((mem_interiorPoints_iff keepsInterior_smoothGroupoid he'
        ⟨⟨hx, trivial⟩, trivial⟩).trans ?_)
    show snocEquiv j _ ∈ _root_.interior (lastIn j (Ici 0)) ↔ _
    rw [interior_lastIn, interior_Ici]
    simp [lastIn, snocEquiv_apply, ψ, prodStratumHomeomorph]
    rfl

/-- A manifold without boundary has only interior points. -/
theorem mem_interior_toHalf (S : Stratification fullSpace n X) (x : X) : x ∈ S.toHalf.interior := by
  obtain ⟨e, he, hx⟩ := S.orientation.exists_mem_source x
  have he' : e.trans (interiorChange n) ∈ S.toHalf.orientation.charts :=
    MaximalAtlas.trans_mem_push _ _ (interiorChange_source n) (toHalf_mem_degreeGroupoid n) he
  refine ⟨_, he', ⟨hx, by rw [interiorChange_source]; trivial⟩, ?_⟩
  exact (isSmoothChangeAt_interiorChange n (e x)).1.1 (by
    show _ ∈ _root_.interior (univ : Set (Fin n → ℝ))
    rw [interior_univ]
    trivial)

end Product

end Stratification

end OrientedStratified
