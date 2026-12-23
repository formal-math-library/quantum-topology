/-
The interior of a stratified manifold with boundary.
-/
import Canon.Lemmas.OrientedStratified.FrontierFinite
import Canon.Lemmas.OrientedStratified.Interior

/-!
# The interior of a manifold with boundary

The interior of a stratified manifold with boundary, whose strata are neat, is a stratified manifold
without boundary: the steps are induced, and the charts are those of the manifold, which take values
in the interior of the half space. Near an interior point the isomorphisms are the same.

## Main definitions and results

* `OrientedStratified.Stratification.inner`: the interior.
* `OrientedStratified.Stratification.isIsoAt_inner_iff`
* `OrientedStratified.Stratification.isOrientedIsoAt_inner_iff`
* `OrientedStratified.MfdWithBoundary.inner`: the interior with the conditions on the strata.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped Manifold

noncomputable section

universe u

namespace MaximalAtlas

section PushOn

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {G : StructureGroupoid H}
  {G' : StructureGroupoid H'} [ClosedUnderRestriction G']
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {l : OpenPartialHomeomorph H H'}

/-- The atlas whose charts are those of `a` followed by the map `l` of the models, which need only
be defined on the values of the charts. -/
def pushOn (a : MaximalAtlas G X) (l : OpenPartialHomeomorph H H')
    (ha : ∀ e ∈ a.charts, MapsTo e e.source l.source)
    (hG : ∀ τ ∈ G, l.symm ≫ₕ (τ ≫ₕ l) ∈ G') : MaximalAtlas G' X :=
  generate ((fun e => e ≫ₕ l) '' a.charts)
    (fun x => by
      obtain ⟨e, he, hx⟩ := a.exists_mem_source x
      exact ⟨e ≫ₕ l, mem_image_of_mem _ he, hx, ha e he hx⟩)
    (by
      rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
        ← OpenPartialHomeomorph.trans_assoc e.symm e' l]
      exact hG _ (a.compatible e he e' he'))

theorem trans_mem_pushOn (ha : ∀ e ∈ a.charts, MapsTo e e.source l.source)
    (hG : ∀ τ ∈ G, l.symm ≫ₕ (τ ≫ₕ l) ∈ G') {e : OpenPartialHomeomorph X H} (he : e ∈ a.charts) :
    e ≫ₕ l ∈ (a.pushOn l ha hG).charts :=
  subset_generate _ _ (mem_image_of_mem _ he)

/-- Following the charts of two atlases by one map of the models does not change the
isomorphisms. -/
theorem isIsoAt_pushOn_iff [ClosedUnderRestriction G]
    (ha : ∀ e ∈ a.charts, MapsTo e e.source l.source)
    (hb : ∀ e ∈ b.charts, MapsTo e e.source l.source)
    (hG : ∀ τ ∈ G, l.symm ≫ₕ (τ ≫ₕ l) ∈ G') (hG' : ∀ τ ∈ G', l ≫ₕ (τ ≫ₕ l.symm) ∈ G)
    {f : X → Y} {x : X} :
    IsIsoAt (a.pushOn l ha hG) (b.pushOn l hb hG) f x ↔ IsIsoAt a b f x := by
  refine ⟨fun ⟨d, hd, d', hd', hx, hm, heq⟩ => ?_, fun ⟨e, he, e', he', hx, hm, heq⟩ =>
    ⟨e ≫ₕ l, trans_mem_pushOn ha hG he, e' ≫ₕ l, trans_mem_pushOn hb hG he', ⟨hx, ha e he hx⟩,
      fun y hy => ⟨hm hy.1, hb e' he' (hm hy.1)⟩, fun y hy => ?_⟩⟩
  · obtain ⟨e, he, hxe⟩ := a.exists_mem_source x
    obtain ⟨e', he', hxe'⟩ := b.exists_mem_source (f x)
    -- the map `f` read in the charts `e` and `e'`, followed by `l`
    let τ := ((e ≫ₕ l).symm ≫ₕ d) ≫ₕ (d'.symm ≫ₕ (e' ≫ₕ l))
    have hτ : τ ∈ G' := G'.trans
      ((a.pushOn l ha hG).compatible _ (trans_mem_pushOn ha hG he) d hd)
      ((b.pushOn l hb hG).compatible d' hd' _ (trans_mem_pushOn hb hG he'))
    have hback (y : X) (hy : y ∈ e.source) : (e ≫ₕ l).symm (l (e y)) = y :=
      (e ≫ₕ l).left_inv ⟨hy, ha e he hy⟩
    have hback' (y : X) (hy : y ∈ d.source) : d'.symm (d y) = f y := by
      rw [← heq hy]
      exact d'.left_inv (hm hy)
    have hread (y : X) (hy : y ∈ e.source) (hy' : y ∈ d.source) : τ (l (e y)) = l (e' (f y)) := by
      show l (e' (d'.symm (d ((e ≫ₕ l).symm (l (e y)))))) = _
      rw [hback y hy, hback' y hy']
    have hf : ContinuousAt f x := IsIsoAt.continuousAt
      (a := a.pushOn l ha hG) (b := b.pushOn l hb hG) ⟨d, hd, d', hd', hx, hm, heq⟩
    obtain ⟨u, hu, huo, hxu⟩ := eventually_nhds_iff.1 (hf.eventually (e'.open_source.mem_nhds hxe'))
    have hs : IsOpen (u ∩ d.source) := huo.inter d.open_source
    have hmem (y : X) (hy : y ∈ (e.restr (u ∩ d.source)).source) :
        y ∈ e.source ∧ y ∈ u ∧ y ∈ d.source := by
      rw [e.restr_source' _ hs] at hy
      exact ⟨hy.1, hy.2.1, hy.2.2⟩
    refine ⟨e.restr (u ∩ d.source) ≫ₕ (l ≫ₕ (τ ≫ₕ l.symm)),
      a.trans_mem (a.restr_mem he hs) (hG' τ hτ), e', he',
      ⟨?_, ha e he hxe, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩,
      fun y hy => hu y (hmem y hy.1).2.1, fun y hy => ?_⟩
    · show x ∈ (e.restr (u ∩ d.source)).source
      rw [e.restr_source' _ hs]
      exact ⟨hxe, hxu, hx⟩
    · exact (e ≫ₕ l).map_source ⟨hxe, ha e he hxe⟩
    · show (e ≫ₕ l).symm (l (e x)) ∈ d.source
      rwa [hback x hxe]
    · show d ((e ≫ₕ l).symm (l (e x))) ∈ d'.target
      rw [hback x hxe, ← heq hx]
      exact d'.map_source (hm hx)
    · show d'.symm (d ((e ≫ₕ l).symm (l (e x)))) ∈ (e' ≫ₕ l).source
      rw [hback x hxe, hback' x hx]
      exact ⟨hxe', hb e' he' hxe'⟩
    · show τ (l (e x)) ∈ l.target
      rw [hread x hxe hx]
      exact l.map_source (hb e' he' hxe')
    · obtain ⟨h1, h2, h3⟩ := hmem y hy.1
      show e' (f y) = l.symm (τ (l (e y)))
      rw [hread y h1 h3, l.left_inv (hb e' he' (hu y h2))]
  · simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans]
    rw [show e' (f y) = e y from heq hy.1]

end PushOn

section Comap

variable {H : Type*} [TopologicalSpace H] {G : StructureGroupoid H} [ClosedUnderRestriction G]
  {X Y X₀ Y₀ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X₀]
  [TopologicalSpace Y₀]

/-- Near a point of an open piece, a map of pieces is an isomorphism exactly when the map of the
whole spaces is. -/
theorem isIsoAt_comap_comap_iff (a : MaximalAtlas G X) (b : MaximalAtlas G Y) {i : X₀ → X}
    {i' : Y₀ → Y} (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i') {f : X₀ → Y₀} {g : X → Y}
    {x : X₀} (h : i' ∘ f =ᶠ[𝓝 x] g ∘ i) :
    IsIsoAt (a.comap i hi.isLocalHomeomorph) (b.comap i' hi'.isLocalHomeomorph) f x ↔
      IsIsoAt a b g (i x) := by
  have h1 := isIsoAt_comap a i hi.isLocalHomeomorph x
  have h2 := isIsoAt_comap b i' hi'.isLocalHomeomorph (f x)
  refine ⟨fun hf => h1.of_comp_right ((hf.comp h2).congr h.symm), fun hg => ?_⟩
  have h3 := (h1.comp hg).congr h
  exact h2.of_comp_left h3 (hi'.isEmbedding.isInducing.continuousAt_iff.2 h3.continuousAt)

end Comap

end MaximalAtlas

namespace SignedModel

open OrientedStratified

open Classical in
/-- The identity of the interior of the half space, from the model of manifolds with boundary to the
model of those without. -/
def innerChange (j : ℕ) :
    OpenPartialHomeomorph (SignedModel (halfSpace j)) (SignedModel (fullSpace j)) where
  toFun p := (p.1, ⟨p.2, trivial⟩)
  invFun q := (q.1, if h : (q.2 : Fin j → ℝ) ∈ halfSpace j then ⟨q.2, h⟩
    else ⟨0, match j with
      | 0 => trivial
      | _ + 1 => le_refl (0 : ℝ)⟩)
  source := {p | (p.2 : Fin j → ℝ) ∈ interior (halfSpace j)}
  target := {q | (q.2 : Fin j → ℝ) ∈ interior (halfSpace j)}
  map_source' _ h := h
  map_target' q h := by
    show ((dite _ _ _ : halfSpace j) : Fin j → ℝ) ∈ interior (halfSpace j)
    rwa [dif_pos (interior_subset h)]
  left_inv' p _ := by simp
  right_inv' q h := by
    refine Prod.ext rfl (Subtype.ext ?_)
    show ((dite _ _ _ : halfSpace j) : Fin j → ℝ) = q.2
    rw [dif_pos (interior_subset h)]
  open_source := isOpen_interior.preimage (continuous_subtype_val.comp continuous_snd)
  open_target := isOpen_interior.preimage (continuous_subtype_val.comp continuous_snd)
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by
    refine continuousOn_fst.prodMk (IsInducing.subtypeVal.continuousOn_iff.2 ?_)
    refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun q h => ?_
    show ((dite _ _ _ : halfSpace j) : Fin j → ℝ) = q.2
    rw [dif_pos (interior_subset h)]

theorem isSmoothChangeAt_innerChange {j : ℕ} (p : SignedModel (halfSpace j))
    (hp : p ∈ (innerChange j).source) : IsSmoothChangeAt 1 (innerChange j) p := by
  refine ⟨⟨fun _ => by simp [fullSpace], fun _ => hp⟩, id, ?_, contDiffAt_id, ?_⟩
  · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_discrete {p.1}).mem_nhds rfl)] with q hq
    exact ⟨hq, rfl⟩
  · simp [innerChange, sign_one, Int.units_mul_self, ContinuousLinearMap.det]

theorem isSmoothChangeAt_innerChange_symm {j : ℕ} (q : SignedModel (fullSpace j))
    (hq : q ∈ (innerChange j).target) : IsSmoothChangeAt 1 (innerChange j).symm q := by
  have hval (r : SignedModel (fullSpace j)) (hr : r ∈ (innerChange j).target) :
      (((innerChange j).symm r).2 : Fin j → ℝ) = r.2 :=
    congrArg (fun t : SignedModel (fullSpace j) => (t.2 : Fin j → ℝ)) ((innerChange j).right_inv hr)
  refine ⟨⟨fun _ => (innerChange j).map_target hq, fun _ => by simp [fullSpace]⟩, id, ?_,
    contDiffAt_id, ?_⟩
  · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_discrete {q.1}).mem_nhds rfl), (innerChange j).open_target.mem_nhds hq] with r hr hr'
    exact ⟨hr, hval r hr'⟩
  · have h : ((innerChange j).symm q).1 = q.1 := rfl
    simp [h, sign_one, Int.units_mul_self, ContinuousLinearMap.det]

end SignedModel

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y X₀ Y₀ : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace X₀] [TopologicalSpace Y₀]

section Comap

variable {S : Stratification C n X} {S' : Stratification C n Y} {i : X₀ → X} {i' : Y₀ → Y}
  {f : X₀ → Y₀} {g : X → Y} {x : X₀}

/-- Near a point of an open piece, a map of pieces is an isomorphism of the strata exactly when the
map of the whole manifolds is. -/
theorem isIsoAt_comap_comap_iff (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i')
    (h : i' ∘ f =ᶠ[𝓝 x] g ∘ i) :
    (S.comap i hi).IsIsoAt (S'.comap i' hi') f x ↔ S.IsIsoAt S' g (i x) := by
  have h0 : (∀ᶠ y in 𝓝 x, ∀ j, f y ∈ (S'.comap i' hi').skeleton j ↔ y ∈ (S.comap i hi).skeleton j) ↔
      ∀ᶠ z in 𝓝 (i x), ∀ j, g z ∈ S'.skeleton j ↔ z ∈ S.skeleton j := by
    rw [← hi.map_nhds_eq, eventually_map]
    refine eventually_congr (h.mono fun y hy => forall_congr' fun j => ?_)
    show (i' (f y) ∈ S'.skeleton j ↔ i y ∈ S.skeleton j) ↔ _
    rw [show i' (f y) = g (i y) from hy]
  refine and_congr h0 (forall_congr' fun j => forall_congr' fun hx => ?_)
  let ι : (S.comap i hi).stratum j → S.stratum j := fun y => ⟨i y, y.2⟩
  let ι' : (S'.comap i' hi').stratum j → S'.stratum j := fun y => ⟨i' y, y.2⟩
  have hι : IsOpenEmbedding ι := hi.restrictPreimage (S.stratum j)
  have hι' : IsOpenEmbedding ι' := hi'.restrictPreimage (S'.stratum j)
  have h1 : ((S.comap i hi).strataAtlas j).IsIsoAt (S.strataAtlas j) ι ⟨x, hx⟩ :=
    MaximalAtlas.isIsoAt_comap (S.strataAtlas j) ι hι.isLocalHomeomorph _
  have hval : ∀ᶠ y : (S.comap i hi).stratum j in 𝓝 ⟨x, hx⟩, i' (f y) = g (i y) :=
    continuous_subtype_val.continuousAt.eventually
      (show ∀ᶠ y in 𝓝 ((⟨x, hx⟩ : (S.comap i hi).stratum j) : X₀), i' (f y) = g (i y) from h)
  constructor
  · rintro ⟨φ, hφ, hφi⟩
    obtain ⟨ψ, hψ, hψx, hright, hleft⟩ := h1.exists_inverse
    have ht : Tendsto ψ (𝓝 (ι ⟨x, hx⟩)) (𝓝 ⟨x, hx⟩) := by
      simpa only [ContinuousAt, hψx] using hψ.continuousAt
    refine ⟨ι' ∘ φ ∘ ψ, ?_, (MaximalAtlas.isIsoAt_comap_comap_iff _ _ hι hι' ?_).1 hφi⟩
    · filter_upwards [hright, ht.eventually (hφ.and hval)] with y hy hy'
      show i' (φ (ψ y)) = g y
      rw [hy'.1, hy'.2, show i (ψ y) = y from congrArg Subtype.val hy]
    · filter_upwards [hleft] with y hy
      simp only [Function.comp_apply, hy]
  · rintro ⟨φ, hφ, hφi⟩
    have hx' : i' (f x) = φ (ι ⟨x, hx⟩) := h.self_of_nhds.trans hφ.self_of_nhds.symm
    let x' : (S'.comap i' hi').stratum j :=
      ⟨f x, show i' (f x) ∈ S'.stratum j from hx' ▸ (φ (ι ⟨x, hx⟩)).2⟩
    have h2 : ((S'.comap i' hi').strataAtlas j).IsIsoAt (S'.strataAtlas j) ι' x' :=
      MaximalAtlas.isIsoAt_comap (S'.strataAtlas j) ι' hι'.isLocalHomeomorph _
    obtain ⟨ψ, -, -, hright, -⟩ := h2.exists_inverse
    have ht : Tendsto (φ ∘ ι) (𝓝 ⟨x, hx⟩) (𝓝 (ι' x')) := by
      rw [show ι' x' = φ (ι ⟨x, hx⟩) from Subtype.ext hx']
      exact hφi.continuousAt.comp hι.continuous.continuousAt
    have hψ : ι' ∘ (ψ ∘ φ ∘ ι) =ᶠ[𝓝 ⟨x, hx⟩] φ ∘ ι := ht.eventually hright
    refine ⟨ψ ∘ φ ∘ ι, ?_, (MaximalAtlas.isIsoAt_comap_comap_iff _ _ hι hι' hψ).2 hφi⟩
    filter_upwards [hψ, hval, hι.continuous.continuousAt.eventually hφ] with y h1 h2 h3
    exact hi'.injective ((congrArg Subtype.val h1).trans (h3.trans h2.symm))

/-- Near a point of an open piece, a map of pieces is an oriented isomorphism exactly when the map
of the whole manifolds is. -/
theorem isOrientedIsoAt_comap_comap_iff (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i')
    (h : i' ∘ f =ᶠ[𝓝 x] g ∘ i) :
    (S.comap i hi).IsOrientedIsoAt (S'.comap i' hi') f x ↔ S.IsOrientedIsoAt S' g (i x) :=
  and_congr (MaximalAtlas.isIsoAt_comap_comap_iff _ _ hi hi' h) (isIsoAt_comap_comap_iff hi hi' h)

end Comap

theorem toFull_mem_degreeGroupoid (j : ℕ)
    (τ : OpenPartialHomeomorph (SignedModel (halfSpace j)) (SignedModel (halfSpace j)))
    (hτ : τ ∈ degreeGroupoid (halfSpace j)) :
    (innerChange j).symm ≫ₕ (τ ≫ₕ innerChange j) ∈ degreeGroupoid (fullSpace j) :=
  conj_mem_degreeGroupoid (σ := 1) isSmoothChangeAt_innerChange isSmoothChangeAt_innerChange_symm hτ

theorem toFull_mem_smoothGroupoid (j : ℕ)
    (τ : OpenPartialHomeomorph (SignedModel (halfSpace j)) (SignedModel (halfSpace j)))
    (hτ : τ ∈ smoothGroupoid (halfSpace j)) :
    (innerChange j).symm ≫ₕ (τ ≫ₕ innerChange j) ∈ smoothGroupoid (fullSpace j) :=
  conj_mem_smoothGroupoid (σ := 1) isSmoothChangeAt_innerChange isSmoothChangeAt_innerChange_symm hτ

theorem ofFull_mem_degreeGroupoid (j : ℕ)
    (τ : OpenPartialHomeomorph (SignedModel (fullSpace j)) (SignedModel (fullSpace j)))
    (hτ : τ ∈ degreeGroupoid (fullSpace j)) :
    innerChange j ≫ₕ (τ ≫ₕ (innerChange j).symm) ∈ degreeGroupoid (halfSpace j) :=
  conj_mem_degreeGroupoid (σ := 1) (l := (innerChange j).symm) isSmoothChangeAt_innerChange_symm
    isSmoothChangeAt_innerChange hτ

theorem ofFull_mem_smoothGroupoid (j : ℕ)
    (τ : OpenPartialHomeomorph (SignedModel (fullSpace j)) (SignedModel (fullSpace j)))
    (hτ : τ ∈ smoothGroupoid (fullSpace j)) :
    innerChange j ≫ₕ (τ ≫ₕ (innerChange j).symm) ∈ smoothGroupoid (halfSpace j) :=
  conj_mem_smoothGroupoid (σ := 1) (l := (innerChange j).symm) isSmoothChangeAt_innerChange_symm
    isSmoothChangeAt_innerChange hτ

/-- The charts at interior points take values in the interior of the half space. -/
theorem mapsTo_innerChange_source {j : ℕ} {G : StructureGroupoid (SignedModel (halfSpace j))}
    (hG : ∀ τ ∈ G, ∀ p ∈ τ.source, KeepsInterior τ p) {a : MaximalAtlas G X}
    (ha : ∀ x, x ∈ interiorPoints a) (e : OpenPartialHomeomorph X (SignedModel (halfSpace j)))
    (he : e ∈ a.charts) : MapsTo e e.source (innerChange j).source :=
  fun x hx => (mem_interiorPoints_iff hG he hx).1 (ha x)

section ToFull

variable {S : Stratification halfSpace n X} {S' : Stratification halfSpace n Y}

/-- A stratified manifold with boundary all of whose points are interior points, of the manifold and
of their strata, read as a manifold without boundary. -/
def toFull (S : Stratification halfSpace n X) (h : ∀ x, x ∈ S.interior)
    (h' : ∀ j x, x ∈ interiorPoints (S.strataAtlas j)) : Stratification fullSpace n X where
  skeleton := S.skeleton
  monotone := S.monotone
  skeleton_top := S.skeleton_top
  orientation := S.orientation.pushOn (innerChange n)
    (mapsTo_innerChange_source keepsInterior_degreeGroupoid h)
    (toFull_mem_degreeGroupoid n)
  strataAtlas j := (S.strataAtlas j).pushOn (innerChange j)
    (mapsTo_innerChange_source keepsInterior_smoothGroupoid (h' j))
    (toFull_mem_smoothGroupoid j)
  t2Space := S.t2Space
  secondCountableTopology := S.secondCountableTopology
  isModel := Or.inl rfl

variable {h : ∀ x, x ∈ S.interior} {h' : ∀ j x, x ∈ interiorPoints (S.strataAtlas j)}
  {k : ∀ x, x ∈ S'.interior} {k' : ∀ j x, x ∈ interiorPoints (S'.strataAtlas j)}
  {f : X → Y} {x : X}

theorem isIsoAt_toFull_iff : (S.toFull h h').IsIsoAt (S'.toFull k k') f x ↔ S.IsIsoAt S' f x :=
  and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ => exists_congr fun _ =>
    and_congr_right fun _ => MaximalAtlas.isIsoAt_pushOn_iff
      (mapsTo_innerChange_source keepsInterior_smoothGroupoid (h' j))
      (mapsTo_innerChange_source keepsInterior_smoothGroupoid (k' j))
      (toFull_mem_smoothGroupoid j) (ofFull_mem_smoothGroupoid j)

theorem isOrientedIsoAt_toFull_iff :
    (S.toFull h h').IsOrientedIsoAt (S'.toFull k k') f x ↔ S.IsOrientedIsoAt S' f x :=
  and_congr (MaximalAtlas.isIsoAt_pushOn_iff
    (mapsTo_innerChange_source keepsInterior_degreeGroupoid h)
    (mapsTo_innerChange_source keepsInterior_degreeGroupoid k)
    (toFull_mem_degreeGroupoid n) (ofFull_mem_degreeGroupoid n)) isIsoAt_toFull_iff

end ToFull

section Inner

variable {S : Stratification halfSpace n X} {S' : Stratification halfSpace n Y}

/-- The interior of a stratified manifold with boundary whose strata are neat, as a stratified
manifold without boundary. -/
def inner (S : Stratification halfSpace n X)
    (hS : ∀ j (x : S.stratum j), x ∈ interiorPoints (S.strataAtlas j) ↔ (x : X) ∈ S.interior) :
    Stratification fullSpace n S.interior :=
  have h (x : S.interior) := isOrientedIsoAt_comap S Subtype.val
    S.isOpen_interior.isOpenEmbedding_subtypeVal x
  (S.comap Subtype.val S.isOpen_interior.isOpenEmbedding_subtypeVal).toFull
    (fun x => (mem_interior_iff_of_isOrientedIsoAt (h x)).1 x.2)
    (fun j x => ((neatAt_iff_of_isOrientedIsoAt (h x)).1 (fun j hx => hS j ⟨_, hx⟩) j x.2).2
      ((mem_interior_iff_of_isOrientedIsoAt (h x)).1 x.1.2))

variable {hS : ∀ j (x : S.stratum j), x ∈ interiorPoints (S.strataAtlas j) ↔ (x : X) ∈ S.interior}
  {hS' : ∀ j (x : S'.stratum j), x ∈ interiorPoints (S'.strataAtlas j) ↔ (x : Y) ∈ S'.interior}

theorem mem_stratum_inner_iff {j : ℕ} {x : S.interior} :
    x ∈ (S.inner hS).stratum j ↔ (x : X) ∈ S.stratum j :=
  Iff.rfl

/-- Near an interior point, a map of the interiors is an isomorphism of the strata exactly when the
map of the whole manifolds is. -/
theorem isIsoAt_inner_iff {f : S.interior → S'.interior} {g : X → Y} {x : S.interior}
    (h : ∀ᶠ y in 𝓝 x, (f y : Y) = g y) :
    (S.inner hS).IsIsoAt (S'.inner hS') f x ↔ S.IsIsoAt S' g x := by
  unfold inner
  exact isIsoAt_toFull_iff.trans (isIsoAt_comap_comap_iff _ _ h)

/-- Near an interior point, a map of the interiors is an oriented isomorphism exactly when the map
of the whole manifolds is. -/
theorem isOrientedIsoAt_inner_iff {f : S.interior → S'.interior} {g : X → Y} {x : S.interior}
    (h : ∀ᶠ y in 𝓝 x, (f y : Y) = g y) :
    (S.inner hS).IsOrientedIsoAt (S'.inner hS') f x ↔ S.IsOrientedIsoAt S' g x := by
  unfold inner
  exact isOrientedIsoAt_toFull_iff.trans (isOrientedIsoAt_comap_comap_iff _ _ h)

end Inner

end OrientedStratified.Stratification

/-- The interior of a stratified manifold with boundary, a stratified manifold without boundary. -/
def OrientedStratified.MfdWithBoundary.inner {n : ℕ} (M : MfdWithBoundary.{u} n) : Mfd.{u} n where
  carrier := M.strat.interior
  strat := M.strat.inner M.neat
  isFrontierFinite := by
    have h := M.interior_isFrontierFinite.preimage
      (T := M.strat.comap Subtype.val M.strat.isOpen_interior.isOpenEmbedding_subtypeVal)
      IsEmbedding.subtypeVal (by rw [Subtype.range_coe]) fun _ _ => Iff.rfl
    rwa [Subtype.coe_preimage_self] at h
