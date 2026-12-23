/-
Curves on the auxiliary surface of a closure of a knot exterior.
-/
import Canon.Lemmas.Knot.EssentialDiscLongitude
import Canon.Lemmas.Sutured.ClosureCurve
import Canon.Lemmas.Topology.Separating
import Canon.Sutured.KnotExterior

/-!
# Closures of knot exteriors

The boundary of a knot exterior is a torus, which neither of the two meridional sutures separates.
So in every closure a curve of the auxiliary surface next to one of its edges is non-separating on
`R̄`: from one side of it to the other one gets across the other edge.

## Main results

* `Sutured.SuturedManifold.Closure.hasNonseparatingCurve_of_isPreconnected`: a suture that does not
  separate the boundary gives a non-separating curve if there is another suture.
* `Sutured.SuturedManifold.IsKnotExterior.hasNonseparatingCurve`: so every closure of a knot
  exterior has one.
-/

open Set Topology Filter Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

section Side

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {σ : ℝ} {P : Set M}

/-- The points of a collar over an open set form an open part of the boundary. -/
theorem image_collar_mem_nhdsWithin (i : Fin γ.numAnnuli) {V : Set (Circle × ℝ)} (hV : IsOpen V)
    {p : Circle × ℝ} (hp : p ∈ V) :
    γ.collar i '' V ∈ 𝓝[(𝓡∂ 3).boundary M] (γ.collar i p) := by
  have hW : IsOpen {q : (Fin γ.numAnnuli × Circle) × ℝ | q.1.1 = i ∧ (q.1.2, q.2) ∈ V} :=
    ((isOpen_discrete {i}).preimage (continuous_fst.comp continuous_fst)).inter
      (hV.preimage (by fun_prop))
  have h := (γ.isOpenEmbedding_collars.isOpenMap _ hW).mem_nhds
    ⟨((i, p.1), p.2), ⟨rfl, hp⟩, rfl⟩
  rw [nhdsWithin_eq_map_subtype_coe (γ.collar_subset i (mem_range_self p))]
  refine mem_map.2 (mem_of_superset h ?_)
  rintro _ ⟨⟨⟨_, w⟩, s⟩, ⟨rfl, hs⟩, rfl⟩
  exact ⟨(w, s), hs, rfl⟩

/-- If a suture does not separate the boundary, and there is another one, then a side without the
edge next to that suture is joined to the edges of the others. -/
theorem IsSide.eq_of_isPreconnected (hP : γ.IsSide σ P) {i k : Fin γ.numAnnuli} (hik : k ≠ i)
    (hi : IsPreconnected ((𝓡∂ 3).boundary M \ range (γ.suture i))) {f : M → Bool}
    (hf : ContinuousOn f (P \ range fun z => γ.collar i (z, σ))) {a : Bool}
    (ha : ∀ l ≠ i, ∀ z, f (γ.collar l (z, σ)) = a) {x : M}
    (hx : x ∈ P \ range fun z => γ.collar i (z, σ)) : f x = a := by
  classical
  have hσ := hP.sq_eq_one
  have hσσ (t : ℝ) : σ * (σ * t) = t := by rw [← mul_assoc, hσ, one_mul]
  set E : Set M := range fun z => γ.collar i (z, σ)
  have hc (l : Fin γ.numAnnuli) : Continuous (γ.collar l) := (γ.collar l).contMDiff.continuous
  have hE : IsClosed E := (isCompact_range ((hc i).comp (by fun_prop))).isClosed
  have hinj (l : Fin γ.numAnnuli) : Function.Injective (γ.collar l) :=
    (γ.collar_isEmbedding l).injective
  have hne {l : Fin γ.numAnnuli} (hl : l ≠ i) (p q) : γ.collar l p ≠ γ.collar i q := fun h =>
    disjoint_left.1 (γ.collar_disjoint hl) (mem_range_self p) ⟨q, h.symm⟩
  have hmemE {w : Circle} {s : ℝ} (hs : 1 < σ * s) : γ.collar i (w, s) ∈ P \ E := by
    refine ⟨(hP.mem_iff _ _).2 hs.le, ?_⟩
    rintro ⟨z, hz⟩
    obtain rfl : σ = s := (Prod.ext_iff.1 (hinj i hz)).2
    exact hs.ne' hσ
  have hmemE' {l : Fin γ.numAnnuli} (hl : l ≠ i) {w : Circle} {s : ℝ} (hs : 1 ≤ σ * s) :
      γ.collar l (w, s) ∈ P \ E :=
    ⟨(hP.mem_iff _ _).2 hs, fun ⟨_, hz⟩ => hne hl _ _ hz.symm⟩
  -- the value next to the edge
  set b : Bool := f (γ.collar i (1, σ * 2))
  have hb (w : Circle) (s : ℝ) (hs : 1 < σ * s) : f (γ.collar i (w, s)) = b := by
    have h := (isPreconnected_univ (α := Circle)).prod (isPreconnected_Ioi (a := (1 : ℝ)))
    have h1 := h.constant (f := fun q : Circle × ℝ => f (γ.collar i (q.1, σ * q.2)))
      (hf.comp ((hc i).comp (by fun_prop)).continuousOn fun q hq =>
        hmemE (by rw [hσσ]; exact hq.2)) (x := (w, σ * s)) (y := (1, 2)) ⟨trivial, hs⟩
        ⟨trivial, by norm_num⟩
    simpa only [hσσ] using h1
  have ha' {l : Fin γ.numAnnuli} (hl : l ≠ i) (w : Circle) (s : ℝ) (hs : 1 ≤ σ * s) :
      f (γ.collar l (w, s)) = a := by
    have h := (isPreconnected_univ (α := Circle)).prod (isPreconnected_Ici (a := (1 : ℝ)))
    have h1 := h.constant (f := fun q : Circle × ℝ => f (γ.collar l (q.1, σ * q.2)))
      (hf.comp ((hc l).comp (by fun_prop)).continuousOn fun q hq =>
        hmemE' hl (by rw [hσσ]; exact hq.2)) (x := (w, σ * s)) (y := (1, 1)) ⟨trivial, hs⟩
        ⟨trivial, mem_Ici.2 le_rfl⟩
    simpa only [hσσ, mul_one, ha l hl] using h1
  -- extend the function by this value up to the suture, and by `a` to the rest
  let B : Set M := γ.collar i '' {p | 0 < σ * p.2 ∧ σ * p.2 ≤ 1}
  let g : M → Bool := fun y => if y ∈ P \ E then f y else if y ∈ B then b else a
  have hB : B ⊆ γ.annuli := by
    rintro _ ⟨⟨w, s⟩, hs, rfl⟩
    refine mem_iUnion.2 ⟨i, _, ?_, rfl⟩
    have h1 := hs.1
    have h2 := hs.2
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> constructor <;> simp only at h1 h2 ⊢ <;>
      linarith
  have hg1 (w : Circle) (s : ℝ) (hs : 0 < σ * s) : g (γ.collar i (w, s)) = b := by
    by_cases h : 1 < σ * s
    · exact (if_pos (hmemE h)).trans (hb w s h)
    · have h1 : γ.collar i (w, s) ∉ P \ E := fun h1 => h1.2 ⟨w, by
        have h2 : σ * s = 1 := le_antisymm (not_lt.1 h) ((hP.mem_iff _ _).1 h1.1)
        rw [← hσσ s, h2, mul_one]⟩
      exact (if_neg h1).trans (if_pos ⟨(w, s), ⟨hs, not_lt.1 h⟩, rfl⟩)
  have hg2 (w : Circle) (s : ℝ) (hs : σ * s < 0) : g (γ.collar i (w, s)) = a := by
    have h1 : γ.collar i (w, s) ∉ P \ E := fun h1 => by
      have := (hP.mem_iff _ _).1 h1.1
      simp only at this
      linarith
    have h2 : γ.collar i (w, s) ∉ B := by
      rintro ⟨q, hq, h2⟩
      obtain rfl := hinj i h2
      exact hq.1.not_gt hs
    exact (if_neg h1).trans (if_neg h2)
  have hg3 {l : Fin γ.numAnnuli} (hl : l ≠ i) (w : Circle) (s : ℝ) : g (γ.collar l (w, s)) = a := by
    by_cases h : 1 ≤ σ * s
    · exact (if_pos (hmemE' hl h)).trans (ha' hl w s h)
    · have h1 : γ.collar l (w, s) ∉ P \ E := fun h1 => h ((hP.mem_iff _ _).1 h1.1)
      have h2 : γ.collar l (w, s) ∉ B := fun ⟨_, _, h2⟩ => hne hl _ _ h2.symm
      exact (if_neg h1).trans (if_neg h2)
  have hg : ContinuousOn g ((𝓡∂ 3).boundary M \ range (γ.suture i)) := by
    rintro y ⟨hy, hys⟩
    suffices h : ∀ᶠ z in 𝓝[(𝓡∂ 3).boundary M] y, g z = g y from
      (continuousWithinAt_const.congr_of_eventuallyEq h rfl).mono sdiff_subset
    by_cases hyc : ∃ l p, γ.collar l p = y
    · obtain ⟨l, ⟨w, s⟩, rfl⟩ := hyc
      by_cases hl : l = i
      · subst hl
        have hs : σ * s ≠ 0 := fun h => hys ⟨w, by
          rw [← hσσ s, h, mul_zero, suture]⟩
        rcases hs.lt_or_gt with hs | hs
        · refine mem_of_superset (image_collar_mem_nhdsWithin l (V := {q | σ * q.2 < 0})
            (isOpen_lt (by fun_prop) continuous_const) hs) ?_
          rintro _ ⟨⟨v, t⟩, ht, rfl⟩
          exact (hg2 v t ht).trans (hg2 w s hs).symm
        · refine mem_of_superset (image_collar_mem_nhdsWithin l (V := {q | 0 < σ * q.2})
            (isOpen_lt continuous_const (by fun_prop)) hs) ?_
          rintro _ ⟨⟨v, t⟩, ht, rfl⟩
          exact (hg1 v t ht).trans (hg1 w s hs).symm
      · refine mem_of_superset (image_collar_mem_nhdsWithin l isOpen_univ (mem_univ (w, s))) ?_
        rintro _ ⟨⟨v, t⟩, -, rfl⟩
        exact (hg3 hl v t).trans (hg3 hl w s).symm
    · have hya : y ∉ γ.annuli := fun h => by
        obtain ⟨l, p, -, h⟩ := mem_iUnion.1 h
        exact hyc ⟨l, p, h⟩
      by_cases hyP : y ∈ P
      · have hyE : y ∉ E := fun ⟨z, h⟩ => hyc ⟨i, _, h⟩
        have h1 : P \ E ∈ 𝓝[(𝓡∂ 3).boundary M] y := inter_mem (hP.mem_nhds_boundary y hyP hya)
          (nhdsWithin_le_nhds (hE.isOpen_compl.mem_nhds hyE))
        filter_upwards [h1, nhdsWithin_le_of_mem h1 ((hf y ⟨hyP, hyE⟩).eventually
          ((isOpen_discrete {f y}).mem_nhds rfl))] with z hz hz'
        exact (if_pos hz).trans ((show f z = f y from hz').trans (if_pos ⟨hyP, hyE⟩).symm)
      · filter_upwards [nhdsWithin_le_nhds (hP.isClosed.isOpen_compl.mem_nhds hyP),
          nhdsWithin_le_nhds (γ.isClosed_annuli.isOpen_compl.mem_nhds hya)] with z hz hz'
        have h0 {z : M} (hz : z ∉ P) (hz' : z ∉ γ.annuli) : g z = a :=
          (if_neg fun h => hz h.1).trans (if_neg fun h => hz' (hB h))
        exact (h0 hz hz').trans (h0 hyP hya).symm
  have hk : γ.suture k 1 ∈ (𝓡∂ 3).boundary M \ range (γ.suture i) :=
    ⟨γ.collar_subset _ (mem_range_self _), fun ⟨_, h⟩ => hne hik _ _ h.symm⟩
  have hx' : x ∈ (𝓡∂ 3).boundary M \ range (γ.suture i) := by
    refine ⟨hP.subset_boundary hx.1, ?_⟩
    rintro ⟨z, rfl⟩
    have := (hP.mem_iff _ _).1 hx.1
    norm_num at this
  have h := hi.constant hg hx' hk
  have h1 : γ.suture k 1 ∉ P \ E := fun h => by
    have := (hP.mem_iff _ _).1 h.1
    norm_num at this
  have h2 : γ.suture k 1 ∉ B := fun ⟨_, _, h⟩ => hne hik _ _ h.symm
  simpa only [g, if_pos hx, if_neg h1, if_neg h2] using h

end Side

namespace Closure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {γ : SuturedManifold o}
  {oY : Manifold.Orientation I Y} (C : γ.Closure oY)

/-- The auxiliary surface is not separated by an edge. -/
theorem isPreconnected_compl_range_edge (i : Fin γ.numAnnuli) :
    IsPreconnected (range (C.edge i))ᶜ := by
  classical
  have : ConnectedSpace C.T := C.isOfType.connectedSpace
  have : T2Space C.T := C.isOfType.t2Space
  obtain ⟨c, hc, hc0⟩ := C.isOfType.exists_collar_of_boundary_eq C.edge C.edge_isEmbedding
    C.edge_disjoint C.boundary_eq
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  have hne {q : EuclideanHalfSpace 1} (hq : 0 < halfLineCoord q) (w : Circle) :
      c (q, (i, w)) ∈ (range (C.edge i))ᶜ := by
    rintro ⟨z, hz⟩
    have h := hc.injective ((hc0 i z).trans hz)
    obtain rfl : halfLineMk 0 = q := (Prod.ext_iff.1 h).1
    rw [halfLineCoord_mk_of_nonneg le_rfl] at hq
    exact hq.false
  set b : Bool := f (c (halfLineMk 1, (i, 1)))
  have hb {q : EuclideanHalfSpace 1} (hq : 0 < halfLineCoord q) (w : Circle) :
      f (c (q, (i, w))) = b := by
    have h := (isPreconnected_univ (α := Circle)).prod (isPreconnected_Ioi (a := (0 : ℝ)))
    have h1 := h.constant (f := fun q : Circle × ℝ => f (c (halfLineMk q.2, (i, q.1))))
      (hf.comp (hc.continuous.comp ((continuous_halfLineMk.comp continuous_snd).prodMk
        (continuous_const.prodMk continuous_fst))).continuousOn fun q hq => hne (by
          rw [halfLineCoord_mk_of_nonneg (le_of_lt hq.2)]
          exact hq.2) _) (x := (w, halfLineCoord q)) (y := (1, 1)) ⟨trivial, hq⟩
        ⟨trivial, by norm_num⟩
    simpa only [halfLineMk_coord] using h1
  let g : C.T → Bool := fun y => if y ∈ range (C.edge i) then b else f y
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ range (C.edge i)
    · obtain ⟨z, rfl⟩ := hy
      have h := (hc.isOpenMap _ (isOpen_univ.prod ((isOpen_discrete {i}).prod
        isOpen_univ))).mem_nhds ⟨(halfLineMk 0, (i, z)), ⟨trivial, rfl, trivial⟩, rfl⟩
      rw [hc0] at h
      have key (q : EuclideanHalfSpace 1) (w : Circle) : g (c (q, (i, w))) = b := by
        by_cases hq : c (q, (i, w)) ∈ range (C.edge i)
        · exact if_pos hq
        · refine (if_neg hq).trans (hb ((halfLineCoord_nonneg q).lt_of_ne fun h0 => hq ⟨w, ?_⟩) w)
          rw [← hc0, h0, halfLineMk_coord]
      refine (continuousAt_const (y := b)).congr (mem_of_superset h ?_)
      rintro _ ⟨⟨q, _, w⟩, ⟨-, rfl, -⟩, rfl⟩
      exact (key q w).symm
    · have ho : IsOpen (range (C.edge i))ᶜ :=
        (isCompact_range (C.edge i).continuous).isClosed.isOpen_compl
      exact (hf.continuousAt (ho.mem_nhds hy)).congr
        (mem_of_superset (ho.mem_nhds hy) fun z hz => (if_neg hz).symm)
  simpa only [g, if_neg (show x ∉ range (C.edge i) from hx),
    if_neg (show y ∉ range (C.edge i) from hy)] using
      isPreconnected_univ.constant hg.continuousOn (mem_univ x) (mem_univ y)

variable {C} {τ : Icc (-1 : ℝ) 1} {P : Set M}

/-- If a suture does not separate the boundary of `M`, and there is another one, then a face is not
separated by its edge next to that suture. -/
theorem IsFace.isConnected_diff_edge (hF : C.IsFace τ P) {i k : Fin γ.numAnnuli} (hik : k ≠ i)
    (hi : IsPreconnected ((𝓡∂ 3).boundary M \ range (γ.suture i))) :
    IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = τ ∧ p.2 ∈ range (C.edge i)}) := by
  set S := C.surface \ C.inclT '' {p | (p.1 : ℝ) = τ ∧ p.2 ∈ range (C.edge i)} with hS
  rw [C.image_inclT_height] at hS
  have hT {y : C.T} (hy : y ∈ (range (C.edge i))ᶜ) : C.inclT (τ, y) ∈ S := by
    rw [hS, hF.surface_eq]
    exact ⟨.inr (mem_range_self _), fun ⟨z, hz, h⟩ => hy (hF.injective h ▸ hz)⟩
  have hM {x : M} (hx : x ∈ P \ range fun z => γ.collar i (z, (τ : ℝ))) : C.inclM x ∈ S := by
    rw [hS, hF.surface_eq]
    refine ⟨.inl (mem_image_of_mem _ hx.1), ?_⟩
    rintro ⟨_, ⟨z, rfl⟩, h⟩
    exact hx.2 ⟨z, hF.injOn (hF.isSide.mem_edge i z) hx.1 ((hF.glue_edge i z).symm.trans h)⟩
  have hk (l : Fin γ.numAnnuli) (hl : l ≠ i) (z : Circle) : C.edge l z ∈ (range (C.edge i))ᶜ :=
    fun h => disjoint_left.1 (C.edge_disjoint hl) (mem_range_self z) h
  refine ⟨⟨_, hT (hk k hik 1)⟩, isPreconnected_of_forall_constant fun f hf => ?_⟩
  have h1 {y : C.T} (hy : y ∈ (range (C.edge i))ᶜ) :
      f (C.inclT (τ, y)) = f (C.inclT (τ, C.edge k 1)) :=
    (C.isPreconnected_compl_range_edge i).constant (f := fun y => f (C.inclT (τ, y)))
      (hf.comp (C.inclT.continuous.comp (by fun_prop)).continuousOn fun _ h => hT h) hy
      (hk k hik 1)
  have h2 {x : M} (hx : x ∈ P \ range fun z => γ.collar i (z, (τ : ℝ))) :
      f (C.inclM x) = f (C.inclT (τ, C.edge k 1)) :=
    hF.isSide.eq_of_isPreconnected hik hi (f := fun x => f (C.inclM x))
      (hf.comp C.inclM.continuous.continuousOn fun _ h => hM h)
      (fun l hl z => by rw [← hF.glue_edge, h1 (hk l hl z)]) hx
  have h3 : ∀ w ∈ S, f w = f (C.inclT (τ, C.edge k 1)) := by
    rintro w ⟨hw, hw'⟩
    rw [hF.surface_eq] at hw
    rw [C.image_inclT_height] at hw'
    rcases hw with ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
    · refine h2 ⟨hx, ?_⟩
      rintro ⟨z, rfl⟩
      exact hw' ⟨_, mem_range_self z, hF.glue_edge i z⟩
    · exact h1 fun h => hw' ⟨y, h, rfl⟩
  exact fun x hx y hy => (h3 x hx).trans (h3 y hy).symm

/-- If a suture does not separate the boundary of `M`, and there is another one, then a curve next
to it on the auxiliary surface is non-separating. -/
theorem hasNonseparatingCurve_of_isPreconnected [T2Space Y] (C : γ.Closure oY)
    {i k : Fin γ.numAnnuli} (hik : k ≠ i)
    (hi : IsPreconnected ((𝓡∂ 3).boundary M \ range (γ.suture i))) : C.HasNonseparatingCurve :=
  C.hasNonseparatingCurve_iff.2 ⟨C.edge i, C.edge_isEmbedding i,
    C.isFace_plus.isConnected_diff_edge hik hi, C.isFace_minus.isConnected_diff_edge hik hi⟩

end Closure

section KnotExterior

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
  {K : Knot.Link (𝓡 3) Z 1} {j : M → Z}
  {oZ : Manifold.Orientation (𝓡 3) Z}

/-- A meridional suture does not separate the boundary torus of a knot exterior. -/
theorem IsKnotExterior.isPreconnected_boundary_diff (h : γ.IsKnotExterior K j oZ)
    (i : Fin γ.numAnnuli) : IsPreconnected ((𝓡∂ 3).boundary M \ range (γ.suture i)) := by
  obtain ⟨T, hj, -, -, hr, -, -, hs⟩ := h
  obtain ⟨t, ht⟩ := hs i
  let e : M ≃ₜ T.exterior := hj.toHomeomorph.trans (Homeomorph.setCongr hr)
  have he (x : M) : (e x : Z) = j x := rfl
  have hb : (𝓡∂ 3).boundary M = e ⁻¹' TopManifold.boundary 3 T.exterior := by
    rw [TopManifold.preimage_boundary, TopManifold.boundary_eq_modelBoundary]
  let φ : Circle × Circle → M := fun p => e.symm (T.boundaryHomeomorph p)
  have hφ : Continuous φ :=
    e.symm.continuous.comp (continuous_subtype_val.comp T.boundaryHomeomorph.continuous)
  have hjφ (p : Circle × Circle) : j (φ p) = T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) := by
    rw [← he, e.apply_symm_apply, T.boundaryHomeomorph_apply, T.coe_boundaryCoord]
  suffices h : (𝓡∂ 3).boundary M \ range (γ.suture i) = φ '' ({Circle.exp t} ×ˢ univ)ᶜ from
    h ▸ ((Circle.isConnected_compl_singleton_prod_univ _ _).image φ hφ.continuousOn).isPreconnected
  have hinj : Function.Injective φ :=
    e.symm.injective.comp (Subtype.val_injective.comp T.boundaryHomeomorph.injective)
  have key (p : Circle × Circle) : φ p ∈ range (γ.suture i) ↔ p.1 = Circle.exp t := by
    rw [← hj.injective.mem_set_image, ht]
    constructor
    · rintro ⟨⟨t, w⟩, ⟨rfl, hw⟩, h⟩
      have h1 : φ (Circle.exp t, ⟨w, hw⟩) = φ p := hj.injective (by
        rw [hjφ, T.apply_arg_exp]
        exact h)
      rw [← hinj h1]
    · intro h
      refine ⟨(t, p.2), ⟨rfl, p.2.2⟩, ?_⟩
      rw [hjφ, h, T.apply_arg_exp]
  ext x
  constructor
  · rintro ⟨hx, hxs⟩
    rw [hb] at hx
    have hp : φ (T.boundaryHomeomorph.symm ⟨e x, hx⟩) = x := by
      simp only [φ, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
    exact ⟨_, fun h => hxs (hp ▸ (key _).2 h.1), hp⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, fun h => hp ⟨(key p).1 h, trivial⟩⟩
    rw [hb, mem_preimage, e.apply_symm_apply]
    exact (T.boundaryHomeomorph p).2

end KnotExterior

/-- **The second condition on the auxiliary surface holds in every closure of a knot exterior.** -/
theorem IsKnotExterior.hasNonseparatingCurve {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    {K : Knot.Link (𝓡 3) Z 1} {j : M → Z} {oZ : Manifold.Orientation (𝓡 3) Z}
    (h : γ.IsKnotExterior K j oZ) {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y] {oY : Manifold.Orientation I Y}
    (C : γ.Closure oY) : C.HasNonseparatingCurve := by
  have hn : γ.numAnnuli = 2 := by
    obtain ⟨-, -, -, -, -, hn, -⟩ := h
    exact hn
  exact C.hasNonseparatingCurve_of_isPreconnected (i := ⟨0, by omega⟩) (k := ⟨1, by omega⟩)
    (by simp) (h.isPreconnected_boundary_diff _)

end Sutured.SuturedManifold
