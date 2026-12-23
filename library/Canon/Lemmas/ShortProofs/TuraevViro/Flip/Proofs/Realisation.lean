/-
A bistellar move of the target triangulation is realised by a tetrahedron.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Converse
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Existence
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Smoothing
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.SmoothingCard
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Layer
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.KeptOrientation
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Relative

/-!
# Bistellar moves of the triangulation of the target

A triangulation of a cobordism whose target triangulation is changed by one bistellar move gives
one into the changed triangulation: a tetrahedron is layered on the replaced triangles, absorbed
by a collar, and the tetrahedra are made smooth again.  It keeps the old tetrahedra with their
orientations, so that `IsBistellar.exists_isPartialComposite` applies to it.

## Main results

* `exists_map_eq`: a point over the image of a map of vertices comes from one.
* `IsBistellar.exists_realisation`: the triangulation into the changed surface.
* `IsFlip.exists_flipRealisation`: the same for a flip.
-/

open Set Function Topology BordismB TuraevViro TriangulationB AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- A point over the image of an injective map of vertices comes from a point. -/
theorem exists_map_eq {n m : ℕ} {τ : Fin n → Fin m} (hτ : Injective τ)
    (y : stdSimplex ℝ (Fin m)) (hy : ∀ i ∈ carrier y, i ∈ range τ) :
    ∃ x : stdSimplex ℝ (Fin n), stdSimplex.map τ x = y := by
  have h0 : ∀ i, i ∉ range τ → y i = 0 := fun i hi =>
    by_contra fun h => hi (hy i (mem_carrier.2 h))
  refine ⟨⟨fun i => y (τ i), fun i => y.2.1 _, ?_⟩, ?_⟩
  · rw [← y.2.2]
    exact Fintype.sum_of_injective τ hτ _ _ h0 fun _ => rfl
  · refine Subtype.ext (funext fun j => ?_)
    by_cases hj : j ∈ range τ
    · obtain ⟨i, rfl⟩ := hj
      exact map_apply_injective hτ _ i
    · refine by_contra fun hne => hj ?_
      obtain ⟨i, hi, -⟩ := exists_of_map_ne_zero (fun e => hne (e.trans (h0 j hj).symm))
      exact ⟨i, hi⟩

/-- A point lies in a closed simplex exactly when its carrier does. -/
theorem mem_closedFace_iff_carrier {m : ℕ} (x : stdSimplex ℝ (Fin m)) (s : Finset (Fin m)) :
    (x : Fin m → ℝ) ∈ closedFace s ↔ carrier x ⊆ s :=
  ⟨fun h _ hi => by_contra fun hs => mem_carrier.1 hi (h.2 _ hs),
    fun h => ⟨x.2, fun _ hi => by_contra fun hx => hi (h (mem_carrier.2 hx))⟩⟩

open Classical in
/-- A point whose vertices leave out `b` is, mapped, on the facet opposite the image of `b`. -/
theorem map_mem_facetsOpposite {n' n m : ℕ} {A B : Finset (Fin n)} {φ : Fin n' → Fin n}
    {τ : Fin n → Fin m} (hτ : Injective τ) (hφ : Injective φ) {b : Fin n} (hb : b ∈ B)
    (z : stdSimplex ℝ (Fin n')) (hz : (carrier z).image φ ⊆ (A ∪ B).erase b) :
    (stdSimplex.map (τ ∘ φ) z : Fin m → ℝ) ∈
      facetsOpposite (A.image τ ∪ B.image τ) (B.image τ) := by
  refine ⟨(mem_closedFace_iff_carrier _ _).2 ?_, τ b, Finset.mem_image_of_mem _ hb, ?_⟩
  · rw [carrier_map (hτ.comp hφ), ← Finset.image_image, ← Finset.image_union]
    exact Finset.image_subset_image (hz.trans (Finset.erase_subset _ _))
  · refine by_contra fun hne => ?_
    have hm := mem_carrier.2 hne
    rw [carrier_map (hτ.comp hφ), ← Finset.image_image] at hm
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 hm
    exact (Finset.mem_erase.1 (hz hj)).1 (hτ hje)

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S S'}
  {T₀ : SurfaceTriangulation reversed S p} {T T' : SurfaceTriangulation reversed S' p}
  {φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices}

/-- The points of the tetrahedra of a triangulation with all coordinates at least an eighth. -/
def tetrahedraCores {X : Type} [TopologicalSpace X] (U : TriangulationB X) :
    Set U.complex.stdRealization :=
  ⋃ s ∈ {s | s ∈ U.faces ∧ s.card = 4}, {x | ∀ i ∈ s, 1 / 8 ≤ (x : Fin U.numVertices → ℝ) i}

/-- The cores of the tetrahedra are closed. -/
theorem isClosed_tetrahedraCores {X : Type} [TopologicalSpace X] (U : TriangulationB X) :
    IsClosed (tetrahedraCores U) := (toFinite _).isClosed_biUnion fun s _ => by
  convert isClosed_biInter (s := (s : Set (Fin U.numVertices))) fun i _ =>
    isClosed_le (continuous_const (y := (1 / 8 : ℝ)))
      ((continuous_apply i).comp
        (continuous_subtype_val (p := (· ∈ U.complex.stdRealization)))) using 1
  ext x
  simp

open Classical in
/-- **An old tetrahedron keeps its positive orderings** when the triangulation is enlarged with
the same points on the cores of the tetrahedra and then made smooth without moving the triangles. -/
theorem isPositiveOrderingOver_comp_cast (W : TwoBordism S S') {U U₀ : TriangulationB W.Collapsed}
    (e : U₀.numVertices = U.numVertices) (hcard : ∀ s ∈ U₀.faces, s.card ≤ 4)
    (hL : ∀ t ∈ U.faces, t.image (Fin.cast e.symm) ∈ U₀.faces)
    (hkeep : ∀ (y : U₀.complex.stdRealization) (x : U.complex.stdRealization),
      (∀ i, (y : Fin U₀.numVertices → ℝ) i = (x : Fin U.numVertices → ℝ) (Fin.cast e i)) →
        x ∈ tetrahedraCores U → U₀.toHomeomorph y = U.toHomeomorph x)
    {o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ 2)) W.carrier}
    {h₂ : U₀.complex.stdRealization ≃ₜ W.Collapsed}
    (hfix : ∀ (z : U₀.complex.stdRealization) (b : Finset (Fin U₀.numVertices)), b.card ≤ 3 →
      (z : Fin U₀.numVertices → ℝ) ∈ closedFace b → h₂ z = U₀.toHomeomorph z)
    (hsmooth : (TriangulationB.ofHomeomorph U₀.complex h₂).IsSmoothlyOrientable o
      (Quot.mk W.SameSegment) 3)
    (hint : ∀ v : Fin 4 → Fin U₀.numVertices, Injective v → ∀ z ∈ openCell U₀.complex v,
      ∃ p, ((𝓡∂ 1).prod (𝓡∂ 2)).IsInteriorPoint p ∧ Quot.mk W.SameSegment p = h₂ z)
    {u : Fin 4 → Fin U.numVertices} (hu : U.IsPositiveOrderingOver o (Quot.mk _) u) :
    (TriangulationB.ofHomeomorph U₀.complex h₂).IsPositiveOrderingOver o (Quot.mk _)
      (Fin.cast e.symm ∘ u) := by
  obtain ⟨hui, huU, F, hFπ, hF⟩ := hu
  set f : Fin U.numVertices → Fin U₀.numVertices := Fin.cast e.symm
  have hf : StrictMono f := fun _ _ hij => hij
  have hfib : ∀ p q : W.carrier, ((𝓡∂ 1).prod (𝓡∂ 2)).IsInteriorPoint p →
      Quot.mk W.SameSegment q = Quot.mk W.SameSegment p → q = p := fun p q hp he => by
    refine ((collapsed_mk_eq_iff W).1 he.symm).elim (fun e => (show p = q from e).symm) ?_
    rintro ⟨y, u, _, hu, _⟩
    exact absurd (outSide_subset_boundary W ⟨(u, y), hu.symm⟩)
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (x := p)).1 hp)
  have hfu : Finset.univ.image (f ∘ u) ∈ U₀.faces := by
    rw [← Finset.image_image]; exact hL _ huU
  have hfui : Injective (f ∘ u) := hf.injective.comp hui
  have hc4 : (Finset.univ.image (f ∘ u)).card = 4 := by
    rw [Finset.card_image_of_injective _ hfui]; simp
  obtain ⟨v, hv, hvpos⟩ := (hsmooth _ hfu).2 hc4
  have hvi : Injective v := hvpos.1
  have hmem : ∀ i, ∃ j, v j = (f ∘ u) i := fun i => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1
      (hv.symm ▸ Finset.mem_image_of_mem (f ∘ u) (Finset.mem_univ i))
    exact ⟨j, hj⟩
  choose τv hτv using hmem
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective τv (Finite.injective_iff_bijective.1
    fun i j hij => hfui ((hτv i).symm.trans ((congrArg v hij).trans (hτv j))))
  have hvπ : v ∘ π = f ∘ u := funext hτv
  have hvL : Finset.univ.image v ∈ U₀.complex.faces := hv.symm ▸ hfu
  let O : Set (EuclideanSpace ℝ (Fin 3)) := {t | (∀ i, 1 / 8 < t i) ∧ ∑ i, t i < 7 / 8}
  have hO : IsOpen O := by
    rw [show O = (⋂ i, {t | 1 / 8 < t i}) ∩ {t | ∑ i, t i < 7 / 8} by ext; simp [O]]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (PiLp.continuous_apply 2 _ i)).inter
      (isOpen_lt (continuous_finsetSum _ fun i _ => PiLp.continuous_apply 2 _ i) continuous_const)
  have hsign := sign_eq_one_of_eqOn_faces (τ := π) hcard
    (by simp [Module.finrank_prod]) hfib U₀.toHomeomorph h₂
    (fun z b hb hzb => hfix z b hb hzb) hvi hvL (hint v hvi) hvpos (hvπ ▸ hfu) hF hO
    (fun t ht => ⟨fun i => by linarith [ht.1 i], by linarith [ht.2]⟩)
    ⟨WithLp.toLp 2 fun _ => 1 / 4, fun _ => by norm_num, by simp; norm_num⟩
    fun t ht => by
      have hcore' : (⟨_, U.complex.map_mem_realization u huU
          (fun j => Finset.mem_image_of_mem u (Finset.mem_univ j))
          (TriangulationB.barycentric t)⟩ : U.complex.stdRealization) ∈ tetrahedraCores U := by
        refine mem_biUnion (x := Finset.univ.image u) ⟨huU, by
          rw [Finset.card_image_of_injective _ hui]; simp⟩ fun i hi => ?_
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
        show 1 / 8 ≤ stdSimplex.map u (TriangulationB.barycentric t) (u j)
        rw [map_apply_injective hui]
        refine Fin.cases ?_ (fun k => (ht.1 k).le) j
        show 1 / 8 ≤ 1 - ∑ i, t.1 i
        linarith [ht.2]
      rw [hFπ t]
      refine (hkeep _ _ (fun i => ?_) hcore').symm
      show stdSimplex.map (v ∘ π) (TriangulationB.barycentric t) i =
        stdSimplex.map u (TriangulationB.barycentric t) (Fin.cast e i)
      rw [hvπ, ← stdSimplex.map_comp_apply]
      exact map_apply_injective hf.injective _ (Fin.cast e i)
  exact hvπ ▸ (TriangulationB.IsPositiveOrderingOver.comp_perm hvpos π).1 hsign

open Classical in
/-- The replaced triangles in the old triangulation, parametrised by the new ones. -/
theorem IsBistellar.exists_topParametrisation (K : CobordismTriangulation W T₀ T)
    {A B : Finset (Fin T.triangulation.numVertices)}
    (h : IsBistellar T.triangulation.complex.toPreAbstractSimplicialComplex
      T'.triangulation.complex.toPreAbstractSimplicialComplex A B φ)
    (hpoint : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ x : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      ¬A ⊆ (carrier x).image φ →
        T'.triangulation.toHomeomorph ⟨_, hx⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩)
    (hnew : A.image K.relative.target ∉ K.triangulation.faces)
    {top : Set (Fin K.triangulation.numVertices → ℝ)}
    (htop : top = facetsOpposite (A.image K.relative.target ∪ B.image K.relative.target)
      (B.image K.relative.target)) :
    ∃ g : (Fin K.triangulation.numVertices → ℝ) → W.Collapsed,
      ContinuousOn g top ∧ InjOn g top ∧
      g '' top = K.triangulation.toHomeomorph ''
        {x | x.1 ∈ closedFace (A.image K.relative.target ∪ B.image K.relative.target)} ∧
      (∀ x, x.1 ∈ top → g x.1 = K.triangulation.toHomeomorph x) ∧
      ∀ (z : stdSimplex ℝ (Fin T'.triangulation.numVertices))
        (hz : (z : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization),
        (stdSimplex.map (K.relative.target ∘ φ) z : Fin _ → ℝ) ∈ top →
          g (stdSimplex.map (K.relative.target ∘ φ) z : Fin _ → ℝ) =
            Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, T'.triangulation.toHomeomorph ⟨_, hz⟩)) := by
  subst htop
  set U := K.triangulation with hU
  set τ := K.relative.target with hτdef
  have hτ : Injective τ := K.relative.target_strictMono.injective
  have hφ : Injective φ := h.strictMono.injective
  have himgτ : ∀ s ∈ T.triangulation.faces, s.image τ ∈ U.faces := K.relative.image_target_mem
  let jt : S'.carrier → W.Collapsed := fun q => Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q))
  have hjt : Injective jt := by
    simp only [jt, zero_eq_halfLineMk]
    exact injective_mk_targetCollar W
  have hsU : (A ∪ B).image τ = A.image τ ∪ B.image τ := Finset.image_union _ _
  -- the parametrisation of the new triangles
  let top : Set (Fin U.numVertices → ℝ) := facetsOpposite (A.image τ ∪ B.image τ) (B.image τ)
  have htopex : ∀ x ∈ top, ∃ z : stdSimplex ℝ (Fin T'.triangulation.numVertices),
      (∃ i ∈ B, (carrier z).image φ ⊆ (A ∪ B).erase i) ∧ carrier z ∈ T'.triangulation.faces ∧
        ((stdSimplex.map (τ ∘ φ) z : stdSimplex ℝ _) : Fin U.numVertices → ℝ) = x := by
    rintro x ⟨hx, i, hi, h0⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
    have hsub : carrier (⟨x, hx.1⟩ : stdSimplex ℝ _) ⊆ ((A ∪ B).erase b).image τ := fun v hv => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1
        (hsU.symm ▸ (mem_closedFace_iff_carrier ⟨x, hx.1⟩ _).1 hx hv : v ∈ (A ∪ B).image τ)
      exact Finset.mem_image_of_mem _
        (Finset.mem_erase.2 ⟨fun e => mem_carrier.1 hv (by rw [e]; exact h0), hj⟩)
    obtain ⟨z, hz⟩ := exists_map_eq (hτ.comp hφ) ⟨x, hx.1⟩ fun v hv => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hsub hv)
      by_contra hne
      have hjB := h.eq_singleton j fun ⟨q, hq⟩ => hne ⟨q, congrArg τ hq⟩
      exact (Finset.mem_erase.1 hj).1 (Finset.mem_singleton.1 (hjB ▸ hb)).symm
    rw [← hz, carrier_map (hτ.comp hφ), ← Finset.image_image,
      Finset.image_subset_image_iff hτ] at hsub
    exact ⟨z, ⟨b, hb, hsub⟩, (h.faces_iff _).2 (Or.inr ⟨carrier_nonempty z, b, hb, hsub⟩),
      congrArg Subtype.val hz⟩
  obtain ⟨a₀, ha₀⟩ := h.nonempty_left
  have : Nonempty (stdSimplex ℝ (Fin T'.triangulation.numVertices)) := by
    obtain ⟨q, -⟩ : a₀ ∈ range φ := by_contra fun hn =>
      Finset.disjoint_left.1 h.disjoint ha₀ (h.eq_singleton a₀ hn ▸ Finset.mem_singleton_self a₀)
    exact ⟨⟨_, single_mem_stdSimplex ℝ q⟩⟩
  choose! coord hcoord1 hcoord2 hcoord3 using htopex
  let g : (Fin U.numVertices → ℝ) → W.Collapsed := fun x =>
    if hx : (fun i => x (τ (φ i))) ∈ T'.triangulation.complex.stdRealization then
      jt (T'.triangulation.toHomeomorph ⟨_, hx⟩)
    else U.toHomeomorph ⟨Pi.single (τ a₀) 1, mem_biUnion (U.singleton_mem (τ a₀))
      ⟨single_mem_stdSimplex ℝ _, fun i hi => Pi.single_eq_of_ne (by simpa using hi) _⟩⟩
  have hzmem : ∀ x ∈ top, (coord x : Fin _ → ℝ) ∈ T'.triangulation.complex.stdRealization :=
    fun x hx => (mem_stdRealization_iff T'.triangulation.complex (coord x)).2 (hcoord2 x hx)
  have hcoe : ∀ x ∈ top, (fun i => x (τ (φ i))) = (coord x : Fin _ → ℝ) := fun x hx =>
    funext fun i =>
      (congrFun (hcoord3 x hx) (τ (φ i))).symm.trans (map_apply_injective (hτ.comp hφ) _ i)
  have hgA : ∀ x (hx : x ∈ top),
      g x = jt (T'.triangulation.toHomeomorph ⟨_, hzmem x hx⟩) := fun x hx => by
    have hx' : (fun i => x (τ (φ i))) ∈ T'.triangulation.complex.stdRealization :=
      (hcoe x hx).symm ▸ hzmem x hx
    simp only [g, dif_pos hx']
    simp only [hcoe x hx]
  have hgc : ContinuousOn g top := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun x : top => jt (T'.triangulation.toHomeomorph
      ⟨fun i => x.1 (τ (φ i)), (hcoe x.1 x.2).symm ▸ hzmem x.1 x.2⟩)) ?_ fun x => ?_
    · exact continuous_quot_mk.comp (W.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
        (continuous_const.prodMk
        (T'.triangulation.toHomeomorph.continuous.comp ((continuous_pi fun i =>
          (continuous_apply (τ (φ i))).comp
            (continuous_subtype_val (p := (· ∈ top)))).subtype_mk _))))
    · show _ = g x.1
      rw [hgA x.1 x.2]
      simp only [hcoe x.1 x.2]
  have hginj : InjOn g top := fun x hx x' hx' hxx' => by
    rw [hgA x hx, hgA x' hx'] at hxx'
    have he : coord x = coord x' :=
      Subtype.ext (congrArg Subtype.val (T'.triangulation.toHomeomorph.injective (hjt hxx')) :)
    rw [← hcoord3 x hx, he, hcoord3 x' hx']
  -- an old point outside the new vertices keeps its position
  have hkept : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (_ : (carrier x).image φ ∈ T.triangulation.faces), ¬A ⊆ (carrier x).image φ :=
    fun x hK hs => h.notMem (T.triangulation.down_closed _ hK _ hs h.nonempty_left)
  -- the rim is kept
  have hside : ∀ x, x.1 ∈ top → g x.1 = U.toHomeomorph x := by
    rintro ⟨x, hxU⟩ hx
    have hcar : carrier (stdSimplex.map (τ ∘ φ) (coord x)) ∈ U.faces :=
      (mem_stdRealization_iff U.complex _).1 ((hcoord3 x hx).symm ▸ hxU)
    rw [carrier_map (hτ.comp hφ), ← Finset.image_image] at hcar
    have hnA : ¬A ⊆ (carrier (coord x)).image φ := fun hs =>
      hnew (U.down_closed _ hcar _ (Finset.image_subset_image hs) (h.nonempty_left.image _))
    have hK : (carrier (coord x)).image φ ∈ T.triangulation.faces :=
      ((h.mem_or_subset (hcoord2 x hx)).resolve_right fun hh => hnA hh.1).1
    have hy : (stdSimplex.map φ (coord x) : Fin _ → ℝ) ∈ T.triangulation.complex.stdRealization :=
      (mem_stdRealization_iff _ _).2 (by rw [carrier_map hφ]; exact hK)
    rw [hgA x hx, hpoint _ (hzmem x hx) hy hnA]
    refine (K.target_point _ hy (map_mem_stdRealization hτ himgτ hy)).symm.trans
      (congrArg _ (Subtype.ext ?_))
    show (stdSimplex.map τ (stdSimplex.map φ (coord x)) : Fin _ → ℝ) = x
    rw [stdSimplex.map_comp_apply]
    exact hcoord3 x hx
  have hgim : g '' top =
      U.toHomeomorph '' {x | x.1 ∈ closedFace (A.image τ ∪ B.image τ)} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨y, hy⟩, hyq⟩ :=
        T.triangulation.toHomeomorph.surjective (T'.triangulation.toHomeomorph ⟨_, hzmem x hx⟩)
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
      let y' : stdSimplex ℝ (Fin T.triangulation.numVertices) := ⟨y, hys.1⟩
      have hyT := (mem_stdRealization_iff T.triangulation.complex y').1 hy
      have hsub : carrier y' ⊆ A ∪ B := by
        by_cases hyB : B ⊆ carrier y'
        · exact h.subset_union _ hyT hyB
        obtain ⟨z, hz⟩ := exists_map_eq hφ y' fun i hi => by_contra fun hn =>
          hyB (h.eq_singleton i hn ▸ Finset.singleton_subset_iff.2 hi)
        have hzK : (carrier z).image φ = carrier y' := by rw [← carrier_map hφ, hz]
        have hzT' : (z : Fin _ → ℝ) ∈ T'.triangulation.complex.stdRealization :=
          (mem_stdRealization_iff _ _).2
            ((h.faces_iff _).2 (Or.inl ⟨hzK ▸ hyT, hzK ▸ hyB⟩))
        have hzy : (⟨_, (mem_stdRealization_iff T.triangulation.complex (stdSimplex.map φ z)).2
            (by rw [hz]; exact hyT)⟩ : T.triangulation.complex.stdRealization) = ⟨y, hy⟩ :=
          Subtype.ext (congrArg Subtype.val hz :)
        have hpt := (hpoint z hzT' _ (hkept z (hzK ▸ hyT))).trans
          ((congrArg T.triangulation.toHomeomorph hzy).trans hyq)
        have he : z = coord x :=
          Subtype.ext (congrArg Subtype.val (T'.triangulation.toHomeomorph.injective hpt) :)
        obtain ⟨i, -, hi⟩ := hcoord1 x hx
        rw [← hzK, he]
        exact hi.trans (Finset.erase_subset _ _)
      have hy' : (y' : Fin _ → ℝ) ∈ T.triangulation.complex.stdRealization := hy
      refine ⟨⟨_, map_mem_stdRealization (L := U.complex) hτ himgτ hy'⟩, ?_, ?_⟩
      · show (stdSimplex.map τ y' : Fin U.numVertices → ℝ) ∈ closedFace _
        rw [mem_closedFace_iff_carrier, carrier_map hτ, ← hsU]
        exact Finset.image_subset_image hsub
      · refine (K.target_point y' hy' (map_mem_stdRealization hτ himgτ hy')).trans ?_
        rw [hgA x hx]
        exact congrArg jt hyq
    · rintro _ ⟨⟨x, hxU⟩, hx, rfl⟩
      have hx' : x ∈ stdSimplex ℝ (Fin U.numVertices) := hx.1
      have hxs : carrier (⟨x, hx'⟩ : stdSimplex ℝ _) ⊆ (A ∪ B).image τ :=
        hsU.symm ▸ (mem_closedFace_iff_carrier ⟨x, hx'⟩ _).1 hx
      obtain ⟨i, hi, hxi⟩ := h.exists_subset_facet K.relative hnew
        ((mem_stdRealization_iff U.complex ⟨x, hx'⟩).1 hxU) hxs
      obtain ⟨y, hy⟩ := exists_map_eq hτ ⟨x, hx'⟩ fun v hv =>
        (Finset.mem_image.1 (hxi hv)).imp fun j hj => hj.2
      rw [← hy, carrier_map hτ, Finset.image_subset_image_iff hτ] at hxi
      have hyK := T.triangulation.down_closed _ (h.facet_mem i hi) _ hxi (carrier_nonempty y)
      have hyT : (y : Fin _ → ℝ) ∈ T.triangulation.complex.stdRealization :=
        (mem_stdRealization_iff _ _).2 hyK
      obtain ⟨⟨z, hz⟩, hzq⟩ :=
        T'.triangulation.toHomeomorph.surjective (T.triangulation.toHomeomorph ⟨_, hyT⟩)
      obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 hz
      let z' : stdSimplex ℝ (Fin T'.triangulation.numVertices) := ⟨z, hzs.1⟩
      obtain ⟨b, hb, htop'⟩ : ∃ b ∈ B, (carrier z').image φ ⊆ (A ∪ B).erase b := by
        rcases h.mem_or_subset ((mem_stdRealization_iff T'.triangulation.complex z').1 hz) with
          ⟨hK, hnB⟩ | ⟨-, hb⟩
        · have hyz : (stdSimplex.map φ z' : Fin _ → ℝ) ∈
              T.triangulation.complex.stdRealization :=
            (mem_stdRealization_iff _ _).2 (by rw [carrier_map hφ]; exact hK)
          have hzy : stdSimplex.map φ z' = y := Subtype.ext (congrArg Subtype.val
            (T.triangulation.toHomeomorph.injective
              ((hpoint z' hz hyz (hkept z' hK)).symm.trans hzq)) :)
          obtain ⟨b, hb, hbz⟩ := Finset.not_subset.1 hnB
          rw [← hzy, carrier_map hφ] at hxi
          exact ⟨b, hb, fun v hv => Finset.mem_erase.2
            ⟨fun e => hbz (e ▸ hv), Finset.mem_of_mem_erase (hxi hv)⟩⟩
        · exact hb
      have hmA : (stdSimplex.map (τ ∘ φ) z' : Fin _ → ℝ) ∈ top :=
        map_mem_facetsOpposite hτ hφ hb z' htop'
      refine ⟨_, hmA, ?_⟩
      have hcz : (coord _ : Fin _ → ℝ) = z := (hcoe _ hmA).symm.trans (funext fun i =>
        map_apply_injective (hτ.comp hφ) z' i)
      rw [hgA _ hmA]
      simp only [hcz, hzq]
      refine (K.target_point y hyT (map_mem_stdRealization hτ himgτ hyT)).symm.trans
        (congrArg _ (Subtype.ext (congrArg Subtype.val hy :)))
  refine ⟨g, hgc, hginj, hgim, hside, fun z hz hm => (hgA _ hm).trans ?_⟩
  refine congrArg (fun q => jt (T'.triangulation.toHomeomorph q))
    (Subtype.ext ((hcoe _ hm).symm.trans (funext fun i => ?_)))
  exact map_apply_injective (hτ.comp hφ) z i

open Classical in
/-- **A bistellar move of the target is realised by a layered tetrahedron.**  Let `T'` be `T`
after a bistellar move, with the same points wherever the vertices `A` do not all have weight,
and let `A` be no simplex of a triangulation of `W` into `T`.  Then `W` is triangulated into `T'`
by the old complex with the tetrahedron `A ∪ B`, the old tetrahedra with their orientations. -/
theorem IsBistellar.exists_realisation (K : CobordismTriangulation W T₀ T)
    {A B : Finset (Fin T.triangulation.numVertices)}
    (h : IsBistellar T.triangulation.complex.toPreAbstractSimplicialComplex
      T'.triangulation.complex.toPreAbstractSimplicialComplex A B φ)
    (hpoint : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ x : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      ¬A ⊆ (carrier x).image φ →
        T'.triangulation.toHomeomorph ⟨_, hx⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩)
    (hnew : A.image K.relative.target ∉ K.triangulation.faces) :
    ∃ (K' : CobordismTriangulation W T₀ T')
      (f : Fin K.triangulation.numVertices → Fin K'.triangulation.numVertices),
      StrictMono f ∧ Surjective f ∧
      (∀ s, s ∈ K'.triangulation.faces ↔ (∃ t ∈ K.triangulation.faces, t.image f = s) ∨
        s.Nonempty ∧ s ⊆ (A ∪ B).image (f ∘ K.relative.target)) ∧
      (∀ u : Fin 4 → Fin K.triangulation.numVertices, Injective u →
        Finset.univ.image u ∈ K.triangulation.faces →
          (K'.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              (f ∘ u) ↔
            K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              u)) ∧
      (∀ x, K'.relative.source x = f (K.relative.source x)) ∧
      ∀ x, K'.relative.target x = f (K.relative.target (φ x)) := by
  have hX := isTopologicalManifold_collapsed W
  set U := K.triangulation with hU
  set τ := K.relative.target with hτdef
  set σ := K.relative.source with hσdef
  have hσ : StrictMono σ := K.relative.source_strictMono
  have hτs : StrictMono τ := K.relative.target_strictMono
  have hτ : Injective τ := hτs.injective
  have hφ : Injective φ := h.strictMono.injective
  let jt : S'.carrier → W.Collapsed := fun q => Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q))
  have himgσ : ∀ s ∈ T₀.triangulation.faces, s.image σ ∈ U.faces :=
    K.relative.image_source_mem
  have himgτ : ∀ s ∈ T.triangulation.faces, s.image τ ∈ U.faces :=
    K.relative.image_target_mem
  have hstd : ∀ x : U.complex.stdRealization, (x : Fin U.numVertices → ℝ) ∈
      stdSimplex ℝ (Fin U.numVertices) := fun x => by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 x.2
    exact hs.1
  -- the boundary of the old triangulation
  let car : U.complex.stdRealization → Finset (Fin U.numVertices) :=
    fun x => carrier (⟨x.1, hstd x⟩ : stdSimplex ℝ _)
  have hbd : ∀ x : U.complex.stdRealization,
      U.toHomeomorph x ∈ TopManifold.boundary 3 W.Collapsed ↔
        (∃ s ∈ T₀.triangulation.faces, s.image σ = car x) ∨
          ∃ s ∈ T.triangulation.faces, s.image τ = car x := fun x =>
    toHomeomorph_mem_boundary_iff_of_points W hσ hτs himgσ himgτ K.source_point K.target_point
      (car x) x fun v => by
        rw [mem_carrier]
        exact ⟨fun hv => hv.ne', fun hv => ((hstd x).1 v).lt_of_ne' hv⟩
  have hsU : (A ∪ B).image τ = A.image τ ∪ B.image τ := Finset.image_union _ _
  let top : Set (Fin U.numVertices → ℝ) := facetsOpposite (A.image τ ∪ B.image τ) (B.image τ)
  obtain ⟨g, hgc, hginj, hgim, hside, hgtop⟩ := h.exists_topParametrisation K hpoint hnew rfl
  have hkept : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (_ : (carrier x).image φ ∈ T.triangulation.faces), ¬A ⊆ (carrier x).image φ :=
    fun x hK hs => h.notMem (T.triangulation.down_closed _ hK _ hs h.nonempty_left)
  -- the points kept inside the old tetrahedra
  have hcoreb :
      Disjoint (U.toHomeomorph '' tetrahedraCores U) (TopManifold.boundary 3 W.Collapsed) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hb
    obtain ⟨s, ⟨-, hs⟩, hxs⟩ := mem_iUnion₂.1 hx
    have hsub : s ⊆ car x := fun i hi =>
      mem_carrier.2 (show x.1 i ≠ 0 by linarith [hxs i hi])
    rcases (hbd x).1 hb with ⟨t, ht, hxt⟩ | ⟨t, ht, hxt⟩
    · have := (Finset.card_le_card (hsub.trans hxt.superset)).trans Finset.card_image_le
      have := T₀.closure.card_le_three t ht
      omega
    · have := (Finset.card_le_card (hsub.trans hxt.superset)).trans Finset.card_image_le
      have := T.closure.card_le_three t ht
      omega
  obtain ⟨U₀, e, hU₀, hkeep, hkeepF, htop⟩ := exists_layered_triangulation hX U
    (h.nonempty_left.image τ) (h.nonempty_right.image τ) ((Finset.disjoint_image hτ).2 h.disjoint)
    (fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      rw [← hsU, ← Finset.image_erase hτ]
      exact himgτ _ (h.facet_mem j hj))
    hnew
    (fun x hx => by
      obtain ⟨i, hi, hxi⟩ := h.exists_subset_facet K.relative hnew
        ((mem_stdRealization_iff U.complex ⟨x.1, hstd x⟩).1 x.2)
        (hsU.symm ▸ (mem_closedFace_iff_carrier ⟨x.1, hstd x⟩ _).1 hx)
      obtain ⟨t, ht, hte⟩ := Finset.subset_image_iff.1 hxi
      exact (hbd x).2 (Or.inr ⟨t, T.triangulation.down_closed _ (h.facet_mem i hi) _ ht
        (Finset.image_nonempty.1 (hte ▸ carrier_nonempty _)), hte⟩))
    (fun x hx hxB => by
      have hsub : B.image τ ⊆ car x := fun i hi => mem_carrier.2 (hxB i hi)
      rcases (hbd x).1 hx with ⟨t, ht, hxt⟩ | ⟨t, ht, hxt⟩
      · exact absurd (hsub.trans hxt.superset) (h.not_subset_source K.relative ht)
      · rw [← hxt, Finset.image_subset_image_iff hτ] at hsub
        refine (mem_closedFace_iff_carrier ⟨x.1, hstd x⟩ _).2 ?_
        show car x ⊆ _
        rw [← hsU, ← hxt]
        exact Finset.image_subset_image (h.subset_union t ht hsub))
    g hgc hginj hgim hside (U.toHomeomorph.isClosedMap _ (isClosed_tetrahedraCores U)) hcoreb
  have hcard : ∀ s ∈ U₀.faces, s.card ≤ 4 := fun s hs =>
    card_le_four_of_isTopologicalManifold hX U₀ hs
  obtain ⟨h₂, hfix, hsmooth⟩ :=
    exists_smoothing_tetrahedra W U₀ hcard (orientBy reversed W.orientation)
  set U₂ := TriangulationB.ofHomeomorph U₀.complex h₂ with hU₂
  let f : Fin U.numVertices → Fin U₀.numVertices := Fin.cast e.symm
  have hf : StrictMono f := fun _ _ hij => hij
  have hfs : Surjective f := fun x => ⟨Fin.cast e x, rfl⟩
  have hfaces : ∀ s, s ∈ U₀.faces ↔ (∃ t ∈ U.faces, t.image f = s) ∨
      s.Nonempty ∧ s ⊆ (A ∪ B).image (f ∘ τ) := by
    intro s
    have hcast : ∀ t : Finset (Fin U₀.numVertices), (t.image (Fin.cast e)).image f = t :=
      fun t => by
      rw [Finset.image_image]; exact Finset.image_id
    rw [hU₀, ← Finset.image_image, ← hsU]
    refine or_congr ⟨fun hs => ⟨_, hs, hcast s⟩, ?_⟩ (and_congr_right fun _ => ?_)
    · rintro ⟨t, ht, rfl⟩
      rwa [Finset.image_image, show Fin.cast e ∘ f = id from rfl, Finset.image_id]
    · conv_rhs => rw [← hcast s]
      exact (Finset.image_subset_image_iff hf.injective).symm
  have hL : ∀ t ∈ U.faces, t.image f ∈ U₀.faces := fun t ht => (hfaces _).2 (Or.inl ⟨t, ht, rfl⟩)
  have hmapf : ∀ (y : stdSimplex ℝ (Fin U.numVertices)) (i : Fin U₀.numVertices),
      stdSimplex.map f y i = y (Fin.cast e i) := fun y i =>
    map_apply_injective hf.injective y (Fin.cast e i)
  -- the two ends
  have hsrc : StrictMono (f ∘ σ) := hf.comp hσ
  have htgt : StrictMono (f ∘ τ ∘ φ) := hf.comp (hτs.comp h.strictMono)
  have himgs : ∀ s ∈ T₀.triangulation.faces, s.image (f ∘ σ) ∈ U₂.faces := fun s hs => by
    rw [← Finset.image_image]
    exact hL _ (himgσ s hs)
  have himgt : ∀ s ∈ T'.triangulation.faces, s.image (f ∘ τ ∘ φ) ∈ U₂.faces := fun s hs => by
    rw [show s.image (f ∘ τ ∘ φ) = (s.image φ).image (f ∘ τ) by rw [Finset.image_image]; rfl]
    rcases h.mem_or_subset hs with ⟨hK, -⟩ | ⟨-, i, -, hi⟩
    · rw [← Finset.image_image]
      exact hL _ (himgτ _ hK)
    · exact (hfaces _).2 (Or.inr ⟨((T'.triangulation.nonempty_of_mem s hs).image φ).image _,
        Finset.image_subset_image (hi.trans (Finset.erase_subset _ _))⟩)
  have hsp : ∀ (x : stdSimplex ℝ (Fin T₀.triangulation.numVertices))
      (hx : (x : Fin T₀.triangulation.numVertices → ℝ) ∈ T₀.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map (f ∘ σ) x : Fin U₀.numVertices → ℝ) ∈ U₂.complex.stdRealization),
      U₂.toHomeomorph ⟨_, hy⟩ =
        Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, T₀.triangulation.toHomeomorph ⟨_, hx⟩)) := by
    intro x hx hy
    have hcar := (mem_stdRealization_iff T₀.triangulation.complex x).1 hx
    have hyU := map_mem_stdRealization (L := U.complex) hσ.injective himgσ hx
    have hxc : car ⟨_, hyU⟩ = (carrier x).image σ := carrier_map hσ.injective x
    have h0 : ∃ i ∈ B.image τ, stdSimplex.map σ x i = 0 := by
      by_contra! hne
      exact h.not_subset_source K.relative hcar
        (hxc ▸ fun i hi => mem_carrier.2 (hne i hi))
    show h₂ ⟨_, hy⟩ = _
    rw [hfix ⟨_, hy⟩ (carrier (stdSimplex.map (f ∘ σ) x)) ?_
      ((mem_closedFace_iff_carrier _ _).2 subset_rfl)]
    · exact (hkeep ⟨_, hy⟩ ⟨_, hyU⟩ (fun i => by
        show stdSimplex.map (f ∘ σ) x i = stdSimplex.map σ x (Fin.cast e i)
        rw [← stdSimplex.map_comp_apply]
        exact hmapf _ i) ((hbd _).2 (Or.inl ⟨_, hcar, hxc.symm⟩)) h0).trans
          (K.source_point x hx hyU)
    · rw [carrier_map hsrc.injective]
      exact Finset.card_image_le.trans (T₀.closure.card_le_three _ hcar)
  have htp : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map (f ∘ τ ∘ φ) x : Fin U₀.numVertices → ℝ) ∈ U₂.complex.stdRealization),
      U₂.toHomeomorph ⟨_, hy⟩ = jt (T'.triangulation.toHomeomorph ⟨_, hx⟩) := by
    intro x hx hy
    have hcar := (mem_stdRealization_iff T'.triangulation.complex x).1 hx
    show h₂ ⟨_, hy⟩ = _
    rw [hfix ⟨_, hy⟩ (carrier (stdSimplex.map (f ∘ τ ∘ φ) x)) (by
        rw [carrier_map htgt.injective]
        exact Finset.card_image_le.trans (T'.closure.card_le_three _ hcar))
      ((mem_closedFace_iff_carrier _ _).2 subset_rfl)]
    have hw : ∀ i, stdSimplex.map (f ∘ τ ∘ φ) x i =
        stdSimplex.map (τ ∘ φ) x (Fin.cast e i) := fun i => by
      rw [← stdSimplex.map_comp_apply]
      exact hmapf _ i
    rcases h.mem_or_subset hcar with ⟨hK, hnB⟩ | ⟨-, b, hb, hsub⟩
    · have hyT : (stdSimplex.map φ x : Fin _ → ℝ) ∈ T.triangulation.complex.stdRealization :=
        (mem_stdRealization_iff _ _).2 (by rw [carrier_map hφ]; exact hK)
      have hyU := map_mem_stdRealization (L := U.complex) hτ himgτ hyT
      have hxc : car ⟨_, hyU⟩ = ((carrier x).image φ).image τ :=
        (carrier_map hτ (stdSimplex.map φ x)).trans (by rw [carrier_map hφ])
      have h0 : ∃ i ∈ B.image τ, stdSimplex.map τ (stdSimplex.map φ x) i = 0 := by
        by_contra! hne
        refine hnB ((Finset.image_subset_image_iff hτ).1 ?_)
        rw [← hxc]
        exact fun i hi => mem_carrier.2 (hne i hi)
      refine (hkeep ⟨_, hy⟩ ⟨_, hyU⟩ (fun i => ?_) ((hbd _).2 (Or.inr ⟨_, hK, hxc.symm⟩)) h0).trans
        ((K.target_point _ hyT hyU).trans ?_)
      · show stdSimplex.map (f ∘ τ ∘ φ) x i =
          stdSimplex.map τ (stdSimplex.map φ x) (Fin.cast e i)
        rw [hw, stdSimplex.map_comp_apply]
      · rw [hpoint x hx hyT (hkept x hK)]
    · have hwA : (fun i => (stdSimplex.map (f ∘ τ ∘ φ) x : Fin _ → ℝ) (Fin.cast e.symm i)) ∈
          top := by
        rw [show (fun i => (stdSimplex.map (f ∘ τ ∘ φ) x : Fin _ → ℝ) (Fin.cast e.symm i)) =
          (stdSimplex.map (τ ∘ φ) x : Fin _ → ℝ) from funext fun i => hw _]
        exact map_mem_facetsOpposite hτ hφ hb x hsub
      rw [htop ⟨_, hy⟩ hwA, show (fun i => (stdSimplex.map (f ∘ τ ∘ φ) x : Fin _ → ℝ)
          (Fin.cast e.symm i)) = (stdSimplex.map (τ ∘ φ) x : Fin _ → ℝ) from funext fun i => hw _]
      rw [show (fun i => (stdSimplex.map (f ∘ τ ∘ φ) x : Fin _ → ℝ) (Fin.cast e.symm i)) =
          (stdSimplex.map (τ ∘ φ) x : Fin _ → ℝ) from funext fun i => hw _] at hwA
      exact hgtop x hx hwA
  obtain ⟨R, hRs, hRt⟩ := exists_relativeComplex_of_points W U₂ hsmooth (f ∘ σ) (f ∘ τ ∘ φ) hsrc
    htgt himgs himgt hsp htp
  -- the old tetrahedra keep their orientations
  have hint : ∀ v : Fin 4 → Fin U₀.numVertices, Injective v → ∀ z ∈ openCell U₀.complex v,
      ∃ p, ((𝓡∂ 1).prod (𝓡∂ 2)).IsInteriorPoint p ∧ Quot.mk W.SameSegment p = h₂ z := by
    intro v hv z hz
    have h' : h₂ z ∈ (TopManifold.boundary 3 W.Collapsed)ᶜ := fun hb => by
      have hsub : Finset.univ.image v ⊆
          Finset.univ.filter fun i => 0 < (z : Fin U₀.numVertices → ℝ) i := fun k hk => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz j⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin] at hle
      rcases (toHomeomorph_mem_boundary_iff_of_points (U := U₂) W hsrc htgt himgs himgt hsp htp
        (Finset.univ.filter fun i => 0 < (z : Fin U₀.numVertices → ℝ) i) z
        fun i => by simp).1 hb with ⟨t, ht, hte⟩ | ⟨t, ht, hte⟩
      all_goals rw [← hte] at hle
      · have := hle.trans (Finset.card_image_le.trans (T₀.closure.card_le_three t ht))
        omega
      · have := hle.trans (Finset.card_image_le.trans (T'.closure.card_le_three t ht))
        omega
    rw [← range_mk_interior W] at h'
    obtain ⟨p, hp⟩ := h'
    exact ⟨p, (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (x := (p : W.carrier))).2
      p.2, hp⟩
  have hold1 : ∀ u : Fin 4 → Fin U.numVertices,
      U.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) u →
        U₂.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) (f ∘ u) :=
    fun u hu => isPositiveOrderingOver_comp_cast W e hcard hL
      (fun y x hyx hx => hkeepF y x hyx (mem_image_of_mem _ hx)) hfix hsmooth hint hu
  refine ⟨⟨U₂, R, fun x hx hy => ?_, fun x hx hy => ?_⟩, f, hf, hfs, hfaces,
    fun u hu huU => ⟨fun hpos => by_contra fun hneg => ?_, hold1 u⟩,
    fun x => congrFun hRs x, fun x => congrFun hRt x⟩
  · have hy' : (stdSimplex.map (f ∘ σ) x : Fin U₀.numVertices → ℝ) ∈ U₂.complex.stdRealization :=
      hRs ▸ hy
    refine Eq.trans ?_ (hsp x hx hy')
    exact congrArg _ (Subtype.ext (congrArg (fun q => (stdSimplex.map q x : _ → ℝ)) hRs))
  · have hy' : (stdSimplex.map (f ∘ τ ∘ φ) x : Fin U₀.numVertices → ℝ) ∈
        U₂.complex.stdRealization := hRt ▸ hy
    refine Eq.trans ?_ (htp x hx hy')
    exact congrArg _ (Subtype.ext (congrArg (fun q => (stdSimplex.map q x : _ → ℝ)) hRt))
  · have h01 : (0 : Fin 4) ≠ 1 := by decide
    have h1 := hold1 _
      ((K.relative.isOrientation.comp_swap_mem_iff hu huU h01).2 hneg)
    exact (R.isOrientation.comp_swap_mem_iff (hf.injective.comp hu)
      (by rw [← Finset.image_image]; exact hL _ huU) h01).1 h1 hpos

variable {a b c d : Fin T.triangulation.numVertices}

open Classical in
/-- **A flip of the target is realised by a layered tetrahedron.**  Let `T'` be `T` with a
diagonal flipped, with the same points wherever both ends of the new diagonal do not both have
weight, and let the new diagonal be no edge of a triangulation of `W` into `T`.  Then `W` is
triangulated into `T'` by the old complex with the tetrahedron of the quadrilateral, the old
tetrahedra with their orientations. -/
theorem IsFlip.exists_flipRealisation (K : CobordismTriangulation W T₀ T)
    (h : IsFlip T.closure T'.closure a b c d φ)
    (hpoint : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ x : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      ¬{c, d} ⊆ (carrier x).image φ →
        T'.triangulation.toHomeomorph ⟨_, hx⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩)
    (hcd : {K.relative.target c, K.relative.target d} ∉ K.triangulation.faces) :
    ∃ (K' : CobordismTriangulation W T₀ T')
      (f : Fin K.triangulation.numVertices → Fin K'.triangulation.numVertices),
      StrictMono f ∧ Surjective f ∧
      (∀ s, s ∈ K'.triangulation.faces ↔ (∃ t ∈ K.triangulation.faces, t.image f = s) ∨
        s.Nonempty ∧ s ⊆ ({a, b, c, d} : Finset _).image (f ∘ K.relative.target)) ∧
      (∀ u : Fin 4 → Fin K.triangulation.numVertices, Injective u →
        Finset.univ.image u ∈ K.triangulation.faces →
          (K'.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              (f ∘ u) ↔
            K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              u)) ∧
      (∀ x, K'.relative.source x = f (K.relative.source x)) ∧
      ∀ x, K'.relative.target x = f (K.relative.target (φ x)) := by
  rw [show ({a, b, c, d} : Finset (Fin T.triangulation.numVertices)) = {c, d} ∪ {a, b} by
    ext; simp; tauto]
  exact h.isBistellar.exists_realisation K hpoint (by simpa using hcd)

end ShortProofs.TuraevViroExtended
