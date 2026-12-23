/-
The target surface of a triangulated whiskering.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CollapsedManifold
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.CollapsedWhisker
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.ReplacedClosure
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.SurfaceOrderings
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.SubTriangulation
import Canon.Lemmas.StringNet.GraphBimodule

/-!
# The target surface of a triangulated whiskering

Let a triangulated cylinder over the glued surface `A` and a triangulated cobordism from `T` to
`T'` make a triangulation of a collapsed whiskering with target `B`.  Then `B` is triangulated by
`T'` and the part of the triangulation `U` of `A` outside `T`, and this surface is the one ending
in `U` with its part `T` replaced through the cobordism.

## Main results

* `exists_free_of_free`, `exists_free_of_common`: the rims of the ends of a cobordism.
* `outside_mem_range`: a simplex of `U` outside `T` lies in the kept part.
* `exists_target_triangulation`: the triangulation of `B`.
* `exists_whiskered_surface`: the extended surface, the replacement and the swapped parts.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB TuraevViro TuraevViro.Excision

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- A point carried by a vertex alone is that vertex. -/
theorem eq_of_carrier_eq_singleton {n : ℕ} {x y : stdSimplex ℝ (Fin n)} {v : Fin n}
    (hx : carrier x = {v}) (hy : carrier y = {v}) : x = y := by
  refine stdSimplex.ext (funext fun i => ?_)
  have h0 : ∀ z : stdSimplex ℝ (Fin n), carrier z = {v} → ∀ j, j ≠ v → z j = 0 :=
    fun z hz j hj => by_contra fun h => hj (Finset.mem_singleton.1 (hz ▸ mem_carrier.2 h))
  have h1 : ∀ z : stdSimplex ℝ (Fin n), carrier z = {v} → z v = 1 := fun z hz => by
    have h : ∑ i, z i = 1 := z.2.2
    rwa [Finset.sum_eq_single v (fun j _ hj => h0 z hz j hj) (by simp)] at h
  rcases eq_or_ne i v with rfl | hi
  · rw [h1 x hx, h1 y hy]
  · rw [h0 x hx i hi, h0 y hy i hi]

/-- Points of a triangulation at one place have the same coordinates. -/
theorem eq_of_point_eq {Y : Type*} [TopologicalSpace Y] (V : TriangulationB Y)
    {x y : stdSimplex ℝ (Fin V.numVertices)}
    {hx : (x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization}
    {hy : (y : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization}
    (h : V.toHomeomorph ⟨_, hx⟩ = V.toHomeomorph ⟨_, hy⟩) : x = y :=
  stdSimplex.ext (congrArg (fun w : V.complex.stdRealization => (w : Fin V.numVertices → ℝ))
    (V.toHomeomorph.injective h))

variable {N P : ClosedOrientedManifold 1} {reversed : Bool} {ι ι' : Type}
  {p : ι → N.carrier} {p' : ι' → P.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {l : BordismB N P}
  {A B : BordismB (ClosedOrientedManifold.empty 1) P}
  {W : BordismB.TwoBordism S S'} {X : BordismB.TwoBordism A B}
  {a₁ : S.carrier → A.carrier} {a₂ : l.carrier → A.carrier}
  {b₁ : S'.carrier → B.carrier} {b₂ : l.carrier → B.carrier}
  {j : W.carrier → X.carrier} {j' : (TwoBordism.cylinder l).carrier → X.carrier}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
  {U : SurfaceTriangulation reversed A p'}
  {e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices}

/-- A free side of one end of a triangulated cobordism is one of the other end. -/
theorem exists_free_of_free (K : CobordismTriangulation W T T') :
    (∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      Surfaces.IsFree {s | T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s}
        d →
      ∃ d' : T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        Surfaces.IsFree
          {s | T'.triangulation.IsPositiveOrdering (orientBy reversed S'.orientation) s} d' ∧
        K.relative.target d'.1.1 = K.relative.source d.1.1 ∧
        K.relative.target d'.1.2 = K.relative.source d.1.2) ∧
    ∀ d' : T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      Surfaces.IsFree {s | T'.triangulation.IsPositiveOrdering (orientBy reversed S'.orientation) s}
        d' →
      ∃ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        Surfaces.IsFree
          {s | T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s} d ∧
        K.relative.source d.1.1 = K.relative.target d'.1.1 ∧
        K.relative.source d.1.2 = K.relative.target d'.1.2 := by
  have hord := isTriangleOrder_of_isSmoothlyOrientable T.smooth
  have hord' := isTriangleOrder_of_isSmoothlyOrientable T'.smooth
  constructor
  · intro d hd
    obtain ⟨i, hi⟩ := (Surfaces.isFree_iff hord T.closure d).1 hd
    obtain ⟨d', hd', he⟩ := List.mem_map.1 ((congrArg
      (fun L => (K.relative.source d.1.1, K.relative.source d.1.2) ∈ L)
      (K.relative.disc_sides i)).mp (List.mem_map_of_mem
        ((StringNet.mem_walk_base_iff T.closure.toMap T.closure.base.2 _ d).2 hi)))
    exact ⟨d', (Surfaces.isFree_iff hord' T'.closure d').2
      ⟨i, (StringNet.mem_walk_base_iff T'.closure.toMap T'.closure.base.2 _ d').1 hd'⟩,
      (Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2⟩
  · intro d' hd'
    obtain ⟨i, hi⟩ := (Surfaces.isFree_iff hord' T'.closure d').1 hd'
    obtain ⟨d, hd, he⟩ := List.mem_map.1 ((congrArg
      (fun L => (K.relative.target d'.1.1, K.relative.target d'.1.2) ∈ L)
      (K.relative.disc_sides i)).mpr (List.mem_map_of_mem
        ((StringNet.mem_walk_base_iff T'.closure.toMap T'.closure.base.2 _ d').2 hi)))
    exact ⟨d, (Surfaces.isFree_iff hord T.closure d).2
      ⟨i, (StringNet.mem_walk_base_iff T.closure.toMap T.closure.base.2 _ d).1 hd⟩,
      (Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2⟩

/-- The ends of a triangulated cobordism meet in free sides only. -/
theorem exists_free_of_common (K : CobordismTriangulation W T T') {s}
    (hs : s ∈ T.triangulation.faces) {s'} (hs' : s' ∈ T'.triangulation.faces)
    (heq : s.image K.relative.source = s'.image K.relative.target) :
    ∃ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      Surfaces.IsFree {t | T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) t}
        d ∧
        s ⊆ {d.1.1, d.1.2} := by
  have hord := isTriangleOrder_of_isSmoothlyOrientable T.smooth
  obtain ⟨i, d, hd, hsd⟩ := K.relative.common_faces s hs s' hs' heq
  exact ⟨d, (Surfaces.isFree_iff hord T.closure d).2
    ⟨i, (StringNet.mem_walk_base_iff T.closure.toMap T.closure.base.2 _ d).1 hd⟩, hsd⟩

/-- A point carried exactly by a simplex of `U` outside `T` is a point of `l` off its incoming
end. -/
theorem exists_eq_of_carrier_outside (hA : BordismB.IsGluing S l A a₁ a₂) (he : StrictMono e)
    (heU : ∀ s ∈ T.triangulation.faces, s.image e ∈ U.triangulation.faces)
    (hep : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization),
      U.triangulation.toHomeomorph ⟨_, hy⟩ = a₁ (T.triangulation.toHomeomorph ⟨_, hx⟩))
    {z : stdSimplex ℝ (Fin U.triangulation.numVertices)}
    (hz : (z : Fin U.triangulation.numVertices → ℝ) ∈ U.triangulation.complex.stdRealization)
    (hout : ∀ u ∈ T.triangulation.faces, u.image e ≠ carrier z) :
    ∃ w, a₂ w = U.triangulation.toHomeomorph ⟨_, hz⟩ ∧
      w ∉ l.inCollar '' {q | q.1.1 0 = 0} := by
  have hS : ∀ s, a₁ s ≠ U.triangulation.toHomeomorph ⟨_, hz⟩ := fun s hs => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := T.triangulation.toHomeomorph.surjective s
    let x' : stdSimplex ℝ (Fin T.triangulation.numVertices) :=
      ⟨x, T.triangulation.complex.realization_subset_stdSimplex hx⟩
    have hy := map_mem_stdRealization (K := T.triangulation.complex)
      (L := U.triangulation.complex) he.injective
          heU (x := x') hx
    have hzx : stdSimplex.map e x' = z :=
      eq_of_point_eq U.triangulation ((hep x' hx hy).trans hs)
    exact hout _ ((mem_stdRealization_iff T.triangulation.complex x').1 hx)
      (by rw [← carrier_map he.injective, hzx])
  rcases hA.exists_eq (U.triangulation.toHomeomorph ⟨_, hz⟩) with ⟨s, hs⟩ | ⟨w, hw⟩
  · exact absurd hs (hS s)
  · refine ⟨w, hw, fun hwin => ?_⟩
    obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_inSeam_iff l w).1 hwin
    exact hS _ (((hA.eq_iff _ _).2 ⟨y, rfl, rfl⟩).trans hw)

/-- **A simplex of `U` outside `T` lies in the kept part.** -/
theorem outside_mem_range (hA : BordismB.IsGluing S l A a₁ a₂) (he : StrictMono e)
    (heU : ∀ s ∈ T.triangulation.faces, s.image e ∈ U.triangulation.faces)
    (hep : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization),
      U.triangulation.toHomeomorph ⟨_, hy⟩ = a₁ (T.triangulation.toHomeomorph ⟨_, hx⟩))
    {c : Finset (Fin U.triangulation.numVertices)} (hc : c ∈ U.triangulation.faces)
    (hout : ∀ u ∈ T.triangulation.faces, u.image e ≠ c)
    {z : stdSimplex ℝ (Fin U.triangulation.numVertices)}
    (hz : (z : Fin U.triangulation.numVertices → ℝ) ∈ U.triangulation.complex.stdRealization)
    (hsub : carrier z ⊆ c) : U.triangulation.toHomeomorph ⟨_, hz⟩ ∈ range a₂ :=
  mem_of_carrier_eq U.triangulation (isCompact_range hA.continuous_right).isClosed
    (fun z hz hzc => by
      obtain ⟨w, hw, -⟩ := exists_eq_of_carrier_outside hA he heU hep hz (hzc ▸ hout)
      exact ⟨w, hw⟩)
    hz hsub hc

variable (h : TwoBordism.IsHorizontalGluing W (TwoBordism.cylinder l) X a₁ a₂ b₁ b₂ j j')
  (K : CobordismTriangulation W T T') {U₀ : SurfaceTriangulation reversed A p'}
  (Z : CobordismTriangulation (TwoBordism.cylinder A) U₀ U) (he : StrictMono e)
  (heU : ∀ s ∈ T.triangulation.faces, s.image e ∈ U.triangulation.faces)
  (hep : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
    (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
    (hy : (stdSimplex.map e x : Fin U.triangulation.numVertices → ℝ) ∈
      U.triangulation.complex.stdRealization),
    U.triangulation.toHomeomorph ⟨_, hy⟩ = a₁ (T.triangulation.toHomeomorph ⟨_, hx⟩))
  {V : TriangulationB X.Collapsed} {f : Fin Z.triangulation.numVertices → Fin V.numVertices}
  {g : Fin K.triangulation.numVertices → Fin V.numVertices}
  (hpush : IsPushout T.triangulation.complex.toPreAbstractSimplicialComplex
      Z.triangulation.complex.toPreAbstractSimplicialComplex
      K.triangulation.complex.toPreAbstractSimplicialComplex
      V.complex.toPreAbstractSimplicialComplex (Z.relative.target ∘ e) K.relative.source f g)
  (hT' : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
    (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈
      T'.triangulation.complex.stdRealization),
    ∃ hy : (stdSimplex.map (g ∘ K.relative.target) x : Fin V.numVertices → ℝ) ∈
        V.complex.stdRealization,
      V.toHomeomorph ⟨_, hy⟩ =
        Quot.mk _ (X.targetCollar (halfLineMk 0, b₁ (T'.triangulation.toHomeomorph ⟨_, hx⟩))))
  (hU : ∀ (x : stdSimplex ℝ (Fin U.triangulation.numVertices))
    (hx : (x : Fin U.triangulation.numVertices → ℝ) ∈ U.triangulation.complex.stdRealization)
    (q : l.carrier), U.triangulation.toHomeomorph ⟨_, hx⟩ = a₂ q →
    ∃ hy : (stdSimplex.map (f ∘ Z.relative.target) x : Fin V.numVertices → ℝ) ∈
        V.complex.stdRealization,
      V.toHomeomorph ⟨_, hy⟩ = Quot.mk _ (X.targetCollar (halfLineMk 0, b₂ q)))

include h he heU hep hpush hT' hU in
/-- **The triangulation of the target**: `T'` and the simplices of `U` outside `T`, with the
vertices in the order of the whiskering. -/
theorem exists_target_triangulation :
    ∃ (U' : TriangulationB B.carrier) (k : Fin U'.numVertices → Fin V.numVertices),
      StrictMono k ∧
      (∀ s, s ∈ U'.faces ↔
        (∃ u ∈ T'.triangulation.faces, u.image (g ∘ K.relative.target) = s.image k) ∨
          ∃ t ∈ U.triangulation.faces, (∃ c ∈ U.triangulation.faces,
            (∀ u ∈ T.triangulation.faces, u.image e ≠ c) ∧ t ⊆ c) ∧
              t.image (f ∘ Z.relative.target) = s.image k) ∧
      (∀ r : Finset (Fin V.numVertices), (∃ b, ∀ (z : stdSimplex ℝ (Fin V.numVertices))
          (hz : (z : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization), carrier z = r →
          V.toHomeomorph ⟨_, hz⟩ = Quot.mk _ (X.targetCollar (halfLineMk 0, b))) →
        r ∈ V.faces → ∃ s : Finset (Fin U'.numVertices), s.image k = r) ∧
      (∀ r : Finset (Fin V.numVertices),
        ((∃ u ∈ T'.triangulation.faces, u.image (g ∘ K.relative.target) = r) ∨
          ∃ t ∈ U.triangulation.faces, (∃ c ∈ U.triangulation.faces,
            (∀ u ∈ T.triangulation.faces, u.image e ≠ c) ∧ t ⊆ c) ∧
              t.image (f ∘ Z.relative.target) = r) → ∃ s ∈ U'.faces, s.image k = r) ∧
      ∀ (x : stdSimplex ℝ (Fin U'.numVertices))
        (hx : (x : Fin U'.numVertices → ℝ) ∈ U'.complex.stdRealization),
        ∃ hy : (stdSimplex.map k x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization,
          V.toHomeomorph ⟨_, hy⟩ =
            Quot.mk _ (X.targetCollar (halfLineMk 0, U'.toHomeomorph ⟨_, hx⟩)) := by
  classical
  let F : Set (Finset (Fin V.numVertices)) := {r |
    (∃ u ∈ T'.triangulation.faces, u.image (g ∘ K.relative.target) = r) ∨
      ∃ t ∈ U.triangulation.faces, (∃ c ∈ U.triangulation.faces,
        (∀ u ∈ T.triangulation.faces, u.image e ≠ c) ∧ t ⊆ c) ∧
          t.image (f ∘ Z.relative.target) = r}
  have hgT : Injective (g ∘ K.relative.target) :=
    hpush.strictMono_inr.injective.comp K.relative.target_strictMono.injective
  have hfU : Injective (f ∘ Z.relative.target) :=
    hpush.strictMono_inl.injective.comp Z.relative.target_strictMono.injective
  have hFV : ∀ r ∈ F, r ∈ V.faces := by
    rintro r (⟨u, hu, rfl⟩ | ⟨t, ht, -, rfl⟩)
    · rw [← Finset.image_image]
      exact hpush.image_inr_mem _ (K.relative.image_target_mem u hu)
    · rw [← Finset.image_image]
      exact hpush.image_inl_mem _ (Z.relative.image_target_mem t ht)
  have hdown : ∀ r ∈ F, ∀ r' : Finset (Fin V.numVertices), r' ⊆ r → r'.Nonempty → r' ∈ F := by
    rintro r (⟨u, hu, rfl⟩ | ⟨t, ht, ⟨c, hc, hout, htc⟩, rfl⟩) r' hsub hne
    · obtain ⟨u', hu', rfl⟩ := Finset.subset_image_iff.1 hsub
      exact Or.inl
        ⟨u', T'.triangulation.down_closed u hu u' hu' (Finset.image_nonempty.1 hne), rfl⟩
    · obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.1 hsub
      exact Or.inr ⟨t', U.triangulation.down_closed t ht t' ht' (Finset.image_nonempty.1 hne),
        ⟨c, hc, hout, ht'.trans htc⟩, rfl⟩
  have hι : Continuous fun b : B.carrier => Quot.mk X.SameSegment
      (X.targetCollar (halfLineMk 0, b)) :=
    continuous_quot_mk.comp (X.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hrange : ∀ (z : stdSimplex ℝ (Fin V.numVertices))
      (hz : (z : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization),
      V.toHomeomorph ⟨_, hz⟩ ∈ range (fun b : B.carrier => Quot.mk X.SameSegment
        (X.targetCollar (halfLineMk 0, b))) ↔ carrier z ∈ F := by
    intro z hz
    constructor
    · rintro ⟨b, hb⟩
      have hcaseT : ∀ s, b = b₁ s → carrier z ∈ F := fun s hs => by
        obtain ⟨⟨x, hx⟩, rfl⟩ := T'.triangulation.toHomeomorph.surjective s
        let x' : stdSimplex ℝ (Fin T'.triangulation.numVertices) :=
          ⟨x, T'.triangulation.complex.realization_subset_stdSimplex hx⟩
        obtain ⟨hy, hp⟩ := hT' x' hx
        have hzx : stdSimplex.map (g ∘ K.relative.target) x' = z := by
          refine eq_of_point_eq V (hx := hy) (hy := hz) (hp.trans ?_)
          rw [← hb, hs]
          rfl
        refine Or.inl ⟨_, (mem_stdRealization_iff T'.triangulation.complex x').1 hx, ?_⟩
        rw [← carrier_map hgT, hzx]
      rcases h.2.1.exists_eq b with ⟨s, hs⟩ | ⟨w, hw⟩
      · exact hcaseT s hs.symm
      obtain ⟨⟨x, hx⟩, hxw⟩ := U.triangulation.toHomeomorph.surjective (a₂ w)
      let x' : stdSimplex ℝ (Fin U.triangulation.numVertices) :=
        ⟨x, U.triangulation.complex.realization_subset_stdSimplex hx⟩
      have hcx := (mem_stdRealization_iff U.triangulation.complex x').1 hx
      by_cases hin : ∃ u ∈ T.triangulation.faces, u.image e = carrier x'
      · obtain ⟨u, hu, hue⟩ := hin
        obtain ⟨x₀, hx₀, hmap⟩ := exists_map_eq_of_carrier he.injective hue.symm
        have hx₀m : (x₀ : Fin T.triangulation.numVertices → ℝ) ∈
            T.triangulation.complex.stdRealization :=
          (mem_stdRealization_iff _ _).2 (hx₀ ▸ hu)
        have hpt := hep x₀ hx₀m (map_mem_stdRealization (K := T.triangulation.complex)
          (L := U.triangulation.complex) he.injective
          heU hx₀m)
        have hee : a₁ (T.triangulation.toHomeomorph ⟨_, hx₀m⟩) = a₂ w := by
          rw [← hpt, ← hxw]
          exact congrArg U.triangulation.toHomeomorph (Subtype.ext
            (congrArg (fun y : stdSimplex ℝ (Fin U.triangulation.numVertices) => y.1) hmap))
        obtain ⟨y, -, rfl⟩ := (h.1.eq_iff _ _).1 hee
        exact hcaseT (S'.outCollar (halfLineMk 0, y))
          (hw.symm.trans ((h.2.1.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm)
      · obtain ⟨hy, hp⟩ := hU x' hx w hxw
        have hzx : stdSimplex.map (f ∘ Z.relative.target) x' = z := by
          refine eq_of_point_eq V (hx := hy) (hy := hz) (hp.trans ?_)
          rw [← hb, hw]
        refine Or.inr ⟨_, hcx, ⟨_, hcx, fun u hu hue => hin ⟨u, hu, hue⟩, subset_rfl⟩, ?_⟩
        rw [← carrier_map hfU, hzx]
    · rintro (⟨u, hu, hue⟩ | ⟨t, ht, ⟨c, hc, hout, htc⟩, hte⟩)
      · obtain ⟨x, hxu, rfl⟩ := exists_map_eq_of_carrier hgT hue.symm
        obtain ⟨hy, hp⟩ := hT' x ((mem_stdRealization_iff _ _).2 (hxu ▸ hu))
        exact ⟨_, hp.symm⟩
      · obtain ⟨x, hxt, rfl⟩ := exists_map_eq_of_carrier hfU hte.symm
        have hx : (x : Fin U.triangulation.numVertices → ℝ) ∈
            U.triangulation.complex.stdRealization := (mem_stdRealization_iff _ _).2 (hxt ▸ ht)
        obtain ⟨w, hw⟩ := outside_mem_range h.1 he heU hep hc hout hx (hxt ▸ htc)
        obtain ⟨hy, hp⟩ := hU x hx w hw.symm
        exact ⟨_, hp.symm⟩
  obtain ⟨U', k, hk, hkr, hkf, hpt⟩ := exists_subTriangulation V hι
    (injective_mk_targetCollar X) F hFV hdown hrange
  have hlift : ∀ r ∈ F, ∃ s ∈ U'.faces, s.image k = r := fun r hr => by
    have himg : (Finset.univ.filter fun v => k v ∈ r).image k = r := by
      ext v
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
        exact (Finset.mem_filter.1 hu).2
      · obtain ⟨u, rfl⟩ := (hkr v).2 (hdown r hr _ (Finset.singleton_subset_iff.2 hv)
          (Finset.singleton_nonempty v))
        exact Finset.mem_image_of_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ u, hv⟩)
    exact ⟨_, (hkf _).2 (himg.symm ▸ hr), himg⟩
  refine ⟨U', k, hk, hkf, fun r ⟨b, hb⟩ hr => ?_, hlift, hpt⟩
  obtain ⟨z, hz⟩ := exists_carrier_eq (V.nonempty_of_mem r hr)
  have hzm : (z : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization :=
    (mem_stdRealization_iff _ _).2 (hz ▸ hr)
  obtain ⟨s, -, hs⟩ := hlift r (hz ▸ (hrange z hzm).1 ⟨b, (hb z hzm hz).symm⟩)
  exact ⟨s, hs⟩

include h he heU hep hpush hT' hU in
/-- **The target surface of the whiskering** and the replacement through the cobordism. -/
theorem exists_whiskered_surface :
    ∃ (U' : SurfaceTriangulation reversed B p') (m : ℕ) (M : PreAbstractSimplicialComplex (Fin m))
      (e' : Fin T'.triangulation.numVertices → Fin U'.triangulation.numVertices)
      (q : Fin U.triangulation.numVertices → Fin m) (q' : Fin U'.triangulation.numVertices → Fin m)
      (g' : Fin K.triangulation.numVertices → Fin m) (pM : Fin m → Fin V.numVertices),
      IsReplacement K.relative U.closure U'.closure M e e' q q' g' ∧
      IsPartSwap T.triangulation.complex.toPreAbstractSimplicialComplex
        {s | T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s}
        T'.triangulation.complex.toPreAbstractSimplicialComplex
        {s | T'.triangulation.IsPositiveOrdering (orientBy reversed S'.orientation) s}
        U.triangulation.complex.toPreAbstractSimplicialComplex
        {s | U.triangulation.IsPositiveOrdering (orientBy reversed A.orientation) s}
        U'.triangulation.complex.toPreAbstractSimplicialComplex
        {s | U'.triangulation.IsPositiveOrdering (orientBy reversed B.orientation) s}
        K.triangulation.complex.toPreAbstractSimplicialComplex M e e' K.relative.source
        K.relative.target q q' g' ∧
      IsPushout U.triangulation.complex.toPreAbstractSimplicialComplex
        Z.triangulation.complex.toPreAbstractSimplicialComplex M
        V.complex.toPreAbstractSimplicialComplex Z.relative.target q f pM ∧
      (∀ x, pM (g' x) = g x) ∧
      ∀ (x : stdSimplex ℝ (Fin U'.triangulation.numVertices))
        (hx : (x : Fin U'.triangulation.numVertices → ℝ) ∈
          U'.triangulation.complex.stdRealization),
        ∃ hy : (stdSimplex.map (pM ∘ q') x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization,
          V.toHomeomorph ⟨_, hy⟩ =
            Quot.mk _ (X.targetCollar (halfLineMk 0, U'.triangulation.toHomeomorph ⟨_, hx⟩)) := by
  classical
  obtain ⟨Ut, k, hk, hkf, hkr, hlift, hpt⟩ :=
    exists_target_triangulation h K Z he heU hep hpush hT' hU
  have hgT : Injective (g ∘ K.relative.target) :=
    hpush.strictMono_inr.injective.comp K.relative.target_strictMono.injective
  have hfU : StrictMono (f ∘ Z.relative.target) :=
    hpush.strictMono_inl.comp Z.relative.target_strictMono
  have hι : Injective fun b : B.carrier => Quot.mk X.SameSegment
      (X.targetCollar (halfLineMk 0, b)) := injective_mk_targetCollar X
  -- the vertices of `T'` in the target
  have hex : ∀ x, ∃ v, k v = g (K.relative.target x) := fun x => by
    obtain ⟨s, -, hs⟩ := hlift _ (Or.inl ⟨{x}, T'.triangulation.singleton_mem x, rfl⟩)
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1
      (hs.ge (by simp : g (K.relative.target x) ∈ ({x} : Finset _).image (g ∘ K.relative.target)))
    exact ⟨v, hv⟩
  choose e' he' using hex
  have he'c : k ∘ e' = g ∘ K.relative.target := funext he'
  have he'm : StrictMono e' := fun x y hxy => hk.lt_iff_lt.1
    (by rw [he', he']; exact hpush.strictMono_inr (K.relative.target_strictMono hxy))
  have he'U : ∀ s ∈ T'.triangulation.faces, s.image e' ∈ Ut.faces := fun s hs =>
    (hkf _).2 (Or.inl ⟨s, hs, by rw [Finset.image_image, he'c]⟩)
  -- the union of `U` and the cobordism
  let sM := Finset.univ.image (f ∘ Z.relative.target) ∪ Finset.univ.image g
  let o := sM.orderIsoOfFin rfl
  have hmq : ∀ x, f (Z.relative.target x) ∈ sM := fun x =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem (f ∘ Z.relative.target) (Finset.mem_univ x))
  have hmg : ∀ x, g x ∈ sM := fun x =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ x))
  have hmk : ∀ v, k v ∈ sM := fun v => by
    rcases (hkf {v}).1 (Ut.singleton_mem v) with ⟨u, -, hu⟩ | ⟨t, -, -, ht⟩
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hu.ge (by simp : k v ∈ ({v} : Finset _).image k))
      exact hx ▸ hmg _
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (ht.ge (by simp : k v ∈ ({v} : Finset _).image k))
      exact hx ▸ hmq _
  let q : Fin U.triangulation.numVertices → Fin sM.card := fun x => o.symm ⟨_, hmq x⟩
  let g' : Fin K.triangulation.numVertices → Fin sM.card := fun x => o.symm ⟨_, hmg x⟩
  let q' : Fin Ut.numVertices → Fin sM.card := fun x => o.symm ⟨_, hmk x⟩
  let pM : Fin sM.card → Fin V.numVertices := fun x => (o x).1
  have hpM : StrictMono pM := fun x y hxy => o.strictMono hxy
  have hq : ∀ x, pM (q x) = f (Z.relative.target x) := fun x =>
    congrArg Subtype.val (o.apply_symm_apply _)
  have hg : ∀ x, pM (g' x) = g x := fun x => congrArg Subtype.val (o.apply_symm_apply _)
  have hq' : ∀ x, pM (q' x) = k x := fun x => congrArg Subtype.val (o.apply_symm_apply _)
  have hqm : StrictMono q := fun x y hxy => hpM.lt_iff_lt.1 (by rw [hq, hq]; exact hfU hxy)
  have hgm : StrictMono g' := fun x y hxy =>
    hpM.lt_iff_lt.1 (by rw [hg, hg]; exact hpush.strictMono_inr hxy)
  have hq'm : StrictMono q' := fun x y hxy => hpM.lt_iff_lt.1 (by rw [hq', hq']; exact hk hxy)
  have hqi : ∀ t : Finset (Fin U.triangulation.numVertices),
      (t.image q).image pM = (t.image Z.relative.target).image f := fun t => by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => hq x
  have hgi : ∀ t : Finset (Fin K.triangulation.numVertices),
      (t.image g').image pM = t.image g := fun t => by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => hg x
  have hq'i : ∀ t : Finset (Fin Ut.numVertices), (t.image q').image pM = t.image k := fun t => by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => hq' x
  let M : PreAbstractSimplicialComplex (Fin sM.card) :=
    ⟨{r | (∃ t ∈ U.triangulation.faces, t.image q = r) ∨
      ∃ t ∈ K.triangulation.faces, t.image g' = r}, by
      rintro r (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨(U.triangulation.nonempty_of_mem t ht).image q, fun u hu hne => ?_⟩
        obtain ⟨v, hv, rfl⟩ := Finset.subset_image_iff.1 hu
        exact Or.inl
          ⟨v, U.triangulation.down_closed t ht v hv (Finset.image_nonempty.1 hne), rfl⟩
      · refine ⟨(K.triangulation.nonempty_of_mem t ht).image g', fun u hu hne => ?_⟩
        obtain ⟨v, hv, rfl⟩ := Finset.subset_image_iff.1 hu
        exact Or.inr
          ⟨v, K.triangulation.down_closed t ht v hv (Finset.image_nonempty.1 hne), rfl⟩⟩
  have hMv : ∀ x : Fin sM.card, {x} ∈ M.faces := fun x => by
    rcases Finset.mem_union.1 (o x).2 with hx | hx <;> obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hx
    · exact Or.inl ⟨{y}, U.triangulation.singleton_mem y,
        by simp [show q y = x from hpM.injective ((hq y).trans hy)]⟩
    · exact Or.inr ⟨{y}, K.triangulation.singleton_mem y,
        by simp [show g' y = x from hpM.injective ((hg y).trans hy)]⟩
  -- a simplex of `U` shared with the cobordism
  have hshared : ∀ t : Finset (Fin U.triangulation.numVertices), t ∈ U.triangulation.faces →
      ∀ t' ∈ K.triangulation.faces, (t.image Z.relative.target).image f = t'.image g →
      ∃ u ∈ T.triangulation.faces, u.image e = t ∧ u.image K.relative.source = t' := by
    intro t ht t' ht' heq
    obtain ⟨u, hu, hue⟩ := hpush.common _ (Z.relative.image_target_mem t ht) t' ht' heq
    have hue' : u.image e = t := Finset.image_injective Z.relative.target_strictMono.injective
      (by rw [Finset.image_image, hue])
    refine ⟨u, hu, hue', Finset.image_injective hpush.strictMono_inr.injective ?_⟩
    rw [← heq, ← hue, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => (hpush.comp_eq x).symm
  have hleft : IsPushout T.triangulation.complex.toPreAbstractSimplicialComplex
      U.triangulation.complex.toPreAbstractSimplicialComplex
      K.triangulation.complex.toPreAbstractSimplicialComplex M e K.relative.source q g' :=
    { strictMono_left := he
      strictMono_right := K.relative.source_strictMono
      strictMono_inl := hqm
      strictMono_inr := hgm
      image_left_mem := heU
      image_right_mem := fun u hu => K.relative.image_source_mem u hu
      comp_eq := fun x => hpM.injective ((hq _).trans ((hpush.comp_eq x).trans (hg _).symm))
      faces_iff := fun _ => Iff.rfl
      common := fun t ht t' ht' heq => by
        obtain ⟨u, hu, hue, -⟩ := hshared t ht t' ht' (by rw [← hqi, heq, hgi])
        exact ⟨u, hu, hue⟩
      singleton_mem_left := U.triangulation.singleton_mem
      singleton_mem_right := K.triangulation.singleton_mem
      singleton_mem := hMv }
  have hright : IsPushout T'.triangulation.complex.toPreAbstractSimplicialComplex
      Ut.complex.toPreAbstractSimplicialComplex
      K.triangulation.complex.toPreAbstractSimplicialComplex M e' K.relative.target q' g' :=
    { strictMono_left := he'm
      strictMono_right := K.relative.target_strictMono
      strictMono_inl := hq'm
      strictMono_inr := hgm
      image_left_mem := he'U
      image_right_mem := fun u hu => K.relative.image_target_mem u hu
      comp_eq := fun x => hpM.injective ((hq' _).trans ((he' x).trans (hg _).symm))
      faces_iff := fun r => by
        constructor
        · rintro (⟨t, ht, rfl⟩ | hr)
          · by_cases hin : ∃ u ∈ T.triangulation.faces, u.image e = t
            · obtain ⟨u, hu, rfl⟩ := hin
              refine Or.inr ⟨_, K.relative.image_source_mem u hu, ?_⟩
              rw [Finset.image_image, Finset.image_image]
              exact Finset.image_congr fun x _ => (hleft.comp_eq x).symm
            · obtain ⟨s, hs, hst⟩ := hlift _ (Or.inr
                ⟨t, ht, ⟨t, ht, fun u hu hue => hin ⟨u, hu, hue⟩, subset_rfl⟩, rfl⟩)
              refine Or.inl ⟨s, hs, Finset.image_injective hpM.injective ?_⟩
              rw [hq'i, hqi, hst, Finset.image_image]
          · exact Or.inr hr
        · rintro (⟨t, ht, rfl⟩ | hr)
          · rcases (hkf t).1 ht with ⟨u, hu, hut⟩ | ⟨t₀, ht₀, -, htt⟩
            · refine Or.inr ⟨_, K.relative.image_target_mem u hu,
                Finset.image_injective hpM.injective ?_⟩
              rw [hgi, hq'i, Finset.image_image, hut]
            · refine Or.inl ⟨t₀, ht₀, Finset.image_injective hpM.injective ?_⟩
              rw [hqi, hq'i, Finset.image_image, htt]
          · exact Or.inr hr
      common := fun t ht t' ht' heq => by
        have heq' : t.image k = t'.image g := by rw [← hq'i, heq, hgi]
        rcases (hkf t).1 ht with ⟨u, hu, hut⟩ | ⟨r, hr, ⟨c, hc, hout, hrc⟩, hrt⟩
        · exact ⟨u, hu, Finset.image_injective hk.injective
            (by rw [Finset.image_image, he'c, hut])⟩
        -- the simplex is on the seam
        obtain ⟨u, hu, hue, hut'⟩ := hshared r hr t' ht'
          (by rw [Finset.image_image, hrt, heq'])
        obtain ⟨x, hxu⟩ := exists_carrier_eq (T.triangulation.nonempty_of_mem u hu)
        have hx : (x : Fin T.triangulation.numVertices → ℝ) ∈
            T.triangulation.complex.stdRealization := (mem_stdRealization_iff _ _).2 (hxu ▸ hu)
        have hy := map_mem_stdRealization (K := T.triangulation.complex)
          (L := U.triangulation.complex) he.injective
          heU hx
        obtain ⟨w, hw⟩ := outside_mem_range h.1 he heU hep hc hout hy
          (by rw [carrier_map he.injective, hxu, hue]; exact hrc)
        obtain ⟨y, hxy, -⟩ := (h.1.eq_iff _ _).1 ((hep x hx hy).symm.trans hw.symm)
        obtain ⟨⟨x', hx'⟩, hxy'⟩ :=
          T'.triangulation.toHomeomorph.surjective (S'.outCollar (halfLineMk 0, y))
        let z : stdSimplex ℝ (Fin T'.triangulation.numVertices) :=
          ⟨x', T'.triangulation.complex.realization_subset_stdSimplex hx'⟩
        have hKs : ∀ s ∈ T.triangulation.faces,
            s.image K.relative.source ∈ K.triangulation.faces :=
          fun s hs => K.relative.image_source_mem s hs
        have hKt : ∀ s ∈ T'.triangulation.faces,
            s.image K.relative.target ∈ K.triangulation.faces :=
          fun s hs => K.relative.image_target_mem s hs
        have hmap : stdSimplex.map K.relative.source x = stdSimplex.map K.relative.target z := by
          refine eq_of_point_eq K.triangulation
            (hx := map_mem_stdRealization (K := T.triangulation.complex)
              K.relative.source_strictMono.injective hKs hx)
            (hy := map_mem_stdRealization (K := T'.triangulation.complex)
              K.relative.target_strictMono.injective hKt (x := z) hx') ?_
          rw [K.source_point x hx, K.target_point z hx', zero_eq_halfLineMk, hxy,
            show T'.triangulation.toHomeomorph ⟨(z : Fin T'.triangulation.numVertices → ℝ), hx'⟩ =
              S'.outCollar (halfLineMk 0, y)
              from hxy']
          exact (mk_sourceCollar_eq_mk_targetCollar_iff W _ _).2 ⟨y, rfl, rfl⟩
        have hz : (carrier z).image K.relative.target = t' := by
          rw [← hut', ← hxu, ← carrier_map K.relative.source_strictMono.injective, hmap,
            carrier_map K.relative.target_strictMono.injective]
        refine ⟨carrier z, (mem_stdRealization_iff T'.triangulation.complex z).1 hx',
          Finset.image_injective hk.injective ?_⟩
        rw [Finset.image_image, he'c, ← Finset.image_image, hz, ← heq']
      singleton_mem_left := Ut.singleton_mem
      singleton_mem_right := K.triangulation.singleton_mem
      singleton_mem := hMv }
  have hbig : IsPushout U.triangulation.complex.toPreAbstractSimplicialComplex
      Z.triangulation.complex.toPreAbstractSimplicialComplex M
      V.complex.toPreAbstractSimplicialComplex Z.relative.target q f pM :=
    { strictMono_left := Z.relative.target_strictMono
      strictMono_right := hqm
      strictMono_inl := hpush.strictMono_inl
      strictMono_inr := hpM
      image_left_mem := fun u hu => Z.relative.image_target_mem u hu
      image_right_mem := fun u hu => Or.inl ⟨u, hu, rfl⟩
      comp_eq := fun x => (hq x).symm
      faces_iff := fun s => by
        rw [hpush.faces_iff]
        constructor
        · rintro (hs | ⟨t, ht, rfl⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨t.image g', Or.inr ⟨t, ht, rfl⟩, hgi t⟩
        · rintro (hs | ⟨t, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, rfl⟩)
          · exact Or.inl hs
          · exact Or.inl ⟨_, Z.relative.image_target_mem u hu, (hqi u).symm⟩
          · exact Or.inr ⟨u, hu, (hgi u).symm⟩
      common := fun t ht t' ht' heq => by
        rcases ht' with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · rw [hqi] at heq
          exact ⟨u, hu, (Finset.image_injective hpush.strictMono_inl.injective heq).symm⟩
        · rw [hgi] at heq
          obtain ⟨w, hw, hwt⟩ := hpush.common t ht u hu heq
          exact ⟨w.image e, heU w hw, by rw [Finset.image_image, hwt]⟩
      singleton_mem_left := Z.triangulation.singleton_mem
      singleton_mem_right := hMv
      singleton_mem := V.singleton_mem }
  -- positive orderings
  have hord := isTriangleOrder_of_isSmoothlyOrientable T.smooth
  have hord' := isTriangleOrder_of_isSmoothlyOrientable T'.smooth
  have hordU := isTriangleOrder_of_isSmoothlyOrientable U.smooth
  have hmapr : ∀ σ : Fin 3 → Fin T'.triangulation.numVertices,
      T'.triangulation.IsPositiveOrdering (orientBy reversed S'.orientation) σ →
        Ut.IsPositiveOrdering (orientBy reversed B.orientation) (e' ∘ σ) := fun σ hσ =>
    isPositiveOrderingOver_of_lift he'm.injective he'U (Φ := b₁) (φ := b₁)
      (fun x hx hy => hι (by
        obtain ⟨hy₁, hp₁⟩ := hpt _ hy
        obtain ⟨hy₂, hp₂⟩ := hT' x hx
        refine (hp₁.symm.trans ?_).trans hp₂
        refine congrArg V.toHomeomorph (Subtype.ext ?_)
        exact congrArg (fun w : stdSimplex ℝ (Fin V.numVertices) => w.1)
          ((stdSimplex.map_comp_apply _ _ _).trans (by rw [he'c]))))
      (fun _ => rfl)
      (fun x hx => by
        obtain ⟨hd, ho⟩ := h.2.1.2.2.2.1 x
          (notMem_image_zero_of_isInteriorPoint S'.isLocalDiffeomorph_outCollar hx)
        exact ⟨hd.mdifferentiableAt (by simp), preservesAt_orientBy_both reversed ho⟩)
      hσ
  have hmapl : ∀ σ : Fin 3 → Fin T.triangulation.numVertices,
      T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) σ →
        U.triangulation.IsPositiveOrdering (orientBy reversed A.orientation) (e ∘ σ) :=
    fun σ hσ => isPositiveOrderingOver_of_lift he.injective heU (Φ := a₁) (φ := a₁)
      (fun x hx hy => hep x hx hy) (fun _ => rfl)
      (fun x hx => by
        obtain ⟨hd, ho⟩ := h.1.2.2.2.1 x
          (notMem_image_zero_of_isInteriorPoint S.isLocalDiffeomorph_outCollar hx)
        exact ⟨hd.mdifferentiableAt (by simp), preservesAt_orientBy_both reversed ho⟩)
      hσ
  have htransfer : ∀ (σ : Fin 3 → Fin U.triangulation.numVertices)
      (σ' : Fin 3 → Fin Ut.numVertices), k ∘ σ' = (f ∘ Z.relative.target) ∘ σ →
      (∀ u ∈ T.triangulation.faces, u.image e ≠ Finset.univ.image σ) →
      U.triangulation.IsPositiveOrdering (orientBy reversed A.orientation) σ →
        Ut.IsPositiveOrdering (orientBy reversed B.orientation) σ' := by
    intro σ σ' hσσ hout hσ
    have hσi : Injective σ := hσ.1
    have hσm : Finset.univ.image σ ∈ U.triangulation.faces := hσ.2.1
    have hσ'i : Injective σ' := Injective.of_comp (f := k)
      (hσσ ▸ hfU.injective.comp hσi)
    refine isPositiveOrdering_transfer (α := a₂) (β := b₂)
      (oL := orientBy reversed l.orientation) h.1.injective_right hσ'i
      ((hkf _).2 (Or.inr ⟨_, hσm, ⟨_, hσm, hout, subset_rfl⟩,
        by rw [Finset.image_image, Finset.image_image, hσσ]⟩))
      (fun t hy hy' => ?_) hσ
    have hct : carrier (stdSimplex.map σ (TriangulationB.barycentric t)) =
        Finset.univ.image σ := by
      rw [carrier_map hσi]
      refine congrArg _ (Finset.eq_univ_of_forall fun i => mem_carrier.2 ?_)
      exact (ShortProofs.TVClosedValues.barycentric_pos t i).ne'
    obtain ⟨w, hw, hwin⟩ := exists_eq_of_carrier_outside h.1 he heU hep hy (hct.symm ▸ hout)
    obtain ⟨hy₂, hp₂⟩ := hU _ hy w hw.symm
    obtain ⟨hy₁, hp₁⟩ := hpt _ hy'
    obtain ⟨hda, hoa⟩ := h.1.2.2.2.2.1 w hwin
    obtain ⟨hdb, hob⟩ := h.2.1.2.2.2.2.1 w hwin
    refine ⟨w, hw, hι (hp₂.symm.trans (Eq.trans ?_ hp₁)),
      ⟨hda, preservesAt_orientBy_both reversed hoa⟩, hdb, preservesAt_orientBy_both reversed hob⟩
    refine congrArg V.toHomeomorph (Subtype.ext ?_)
    exact congrArg (fun w : stdSimplex ℝ (Fin V.numVertices) => w.1)
      (((stdSimplex.map_comp_apply _ _ _).trans (by rw [← hσσ])).trans
        (stdSimplex.map_comp_apply _ _ _).symm)
  have hsmooth : Ut.IsSmoothlyOrientable (orientBy reversed B.orientation) id 2 := fun s hs => by
    have hcard : (s.image k).card = s.card := Finset.card_image_of_injective _ hk.injective
    rcases (hkf s).1 hs with ⟨u, hu, hus⟩ | ⟨t, ht, ⟨c, hc, hout, htc⟩, hts⟩
    · have hsu : u.image e' = s := Finset.image_injective hk.injective
        (by rw [Finset.image_image, he'c, hus])
      obtain ⟨hcu, hex⟩ := T'.smooth u hu
      rw [← hsu, Finset.card_image_of_injective _ he'm.injective]
      refine ⟨hcu, fun h3 => ?_⟩
      obtain ⟨v, rfl, hv⟩ := hex h3
      exact ⟨e' ∘ v, Finset.image_image.symm, hmapr v hv⟩
    · have hcs : t.card = s.card := by
        rw [← hcard, ← hts, Finset.card_image_of_injective _ hfU.injective]
      refine ⟨hcs ▸ (U.smooth t ht).1, fun h3 => ?_⟩
      obtain rfl : t = c :=
        Finset.eq_of_subset_of_card_le htc ((U.smooth c hc).1.trans (hcs.trans h3).ge)
      obtain ⟨v, hv, hvp⟩ := (U.smooth t ht).2 (hcs.trans h3)
      have hv' : ∀ i, ∃ a, k a = f (Z.relative.target (v i)) := fun i => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hts.le (Finset.mem_image_of_mem
          (f ∘ Z.relative.target) (hv ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))))
        exact ⟨a, ha⟩
      choose v' hv' using hv'
      refine ⟨v', Finset.image_injective hk.injective ?_,
        htransfer v v' (funext hv') (hv.symm ▸ hout) hvp⟩
      rw [Finset.image_image, show k ∘ v' = (f ∘ Z.relative.target) ∘ v from funext hv',
        ← Finset.image_image, hv, hts]
  have hordUt := isTriangleOrder_of_isSmoothlyOrientable hsmooth
  -- the marked vertices
  have hmk' : ∀ i, ∃ v, k v = f (Z.relative.target (U.marked i)) ∧
      Ut.simplex {v} = {B.outCollar (halfLineMk 0, p' i)} := fun i => by
    obtain ⟨x, hxc⟩ := exists_carrier_eq (Finset.singleton_nonempty (U.marked i))
    have hx : (x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization :=
      (mem_stdRealization_iff _ _).2 (hxc ▸ U.triangulation.singleton_mem _)
    have hxA : U.triangulation.toHomeomorph ⟨_, hx⟩ = A.outCollar (halfLineMk 0, p' i) := by
      have hm : U.triangulation.toHomeomorph ⟨_, hx⟩ ∈ U.triangulation.simplex {U.marked i} :=
        ⟨_, ⟨x.2, fun v hv => by_contra fun hne => hv (hxc ▸ mem_carrier.2 hne)⟩, rfl⟩
      rw [U.simplex_marked] at hm
      rw [← zero_eq_halfLineMk]
      exact hm
    obtain ⟨εa, hεa, houta⟩ := h.1.2.2.2.2.2.2.2
    obtain ⟨εb, hεb, houtb⟩ := h.2.1.2.2.2.2.2.2.2
    have h0 : ((halfLineMk 0, p' i) : EuclideanHalfSpace 1 × P.carrier).1.1 0 = 0 :=
      halfLineCoord_mk_of_nonneg le_rfl
    obtain ⟨hy, hp⟩ := hU x hx (l.outCollar (halfLineMk 0, p' i))
      (hxA.trans (houta _ (h0.trans_lt hεa)).symm)
    rw [houtb _ (h0.trans_lt hεb)] at hp
    have hcv : carrier (stdSimplex.map (f ∘ Z.relative.target) x) =
        {f (Z.relative.target (U.marked i))} := by
      rw [carrier_map hfU.injective, hxc]
      simp
    obtain ⟨s, hs⟩ := hkr {f (Z.relative.target (U.marked i))}
      ⟨B.outCollar (halfLineMk 0, p' i), fun z hz hzc => by
        rw [← hp]
        exact congrArg V.toHomeomorph (Subtype.ext (congrArg
          (fun w : stdSimplex ℝ (Fin V.numVertices) => w.1)
          (eq_of_carrier_eq_singleton hzc hcv)))⟩
      (V.singleton_mem _)
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (hs.ge (Finset.mem_singleton_self _))
    refine ⟨v, hv, Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨?_, ?_⟩⟩
    · obtain ⟨y, hyc⟩ := exists_carrier_eq (Finset.singleton_nonempty v)
      exact ⟨_, ⟨⟨y.1, (mem_stdRealization_iff Ut.complex y).2 (hyc ▸ Ut.singleton_mem v)⟩,
        ⟨y.2, fun u hu => by_contra fun hne => hu (hyc ▸ mem_carrier.2 hne)⟩, rfl⟩⟩
    · rintro _ ⟨⟨y, hyr⟩, hyf, rfl⟩
      let z : stdSimplex ℝ (Fin Ut.numVertices) :=
        ⟨y, Ut.complex.realization_subset_stdSimplex hyr⟩
      have hzc : carrier z = {v} := Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨carrier_nonempty z, fun u hu => by_contra fun hne =>
          mem_carrier.1 hu (hyf.2 u (by simpa using hne))⟩
      obtain ⟨hy', hp'⟩ := hpt z hyr
      refine hι (hp'.symm.trans (Eq.trans (congrArg V.toHomeomorph (Subtype.ext (congrArg
        (fun w : stdSimplex ℝ (Fin V.numVertices) => w.1)
        (eq_of_carrier_eq_singleton (v := f (Z.relative.target (U.marked i))) ?_ hcv)))) hp))
      rw [carrier_map hk.injective, hzc, Finset.image_singleton, hv]
  choose marked hmarked hsimplex using hmk'
  -- the closure
  have hswap : IsPartSwap T.triangulation.complex.toPreAbstractSimplicialComplex
      {s | T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s}
      T'.triangulation.complex.toPreAbstractSimplicialComplex
      {s | T'.triangulation.IsPositiveOrdering (orientBy reversed S'.orientation) s}
      U.triangulation.complex.toPreAbstractSimplicialComplex
      {s | U.triangulation.IsPositiveOrdering (orientBy reversed A.orientation) s}
      Ut.complex.toPreAbstractSimplicialComplex
      {s | Ut.IsPositiveOrdering (orientBy reversed B.orientation) s}
      K.triangulation.complex.toPreAbstractSimplicialComplex M e e' K.relative.source
      K.relative.target q q' g' :=
    { left := hleft
      right := hright
      order_left := hordU
      order_right := hordUt
      part_left := Surfaces.isCoherent_of_discClosure hord T.closure
      part_right := Surfaces.isCoherent_of_discClosure hord' T'.closure
      map_left := fun a b c habc => by
        have := hmapl _ habc
        rwa [show e ∘ ![a, b, c] = ![e a, e b, e c] from
          funext fun i => by fin_cases i <;> rfl] at this
      map_right := fun a b c habc => by
        have := hmapr _ habc
        rwa [show e' ∘ ![a, b, c] = ![e' a, e' b, e' c] from
          funext fun i => by fin_cases i <;> rfl] at this
      outside := fun a b c a' b' c' ha hb hc hf hout => by
        have hk' : ∀ {x y}, q x = q' y → k y = f (Z.relative.target x) := fun {x y} hxy => by
          rw [← hq', ← hxy, hq]
        refine ⟨fun hp => htransfer ![a, b, c] ![a', b', c'] (funext fun i => ?_)
          (by rw [image_vecThree]; exact hout) hp, fun hp => ?_⟩
        · fin_cases i
          exacts [hk' ha, hk' hb, hk' hc]
        obtain ⟨hab, hac, hbc, -⟩ := hordUt.triangle _ _ _ hp
        refine (hordU.positive a b c (fun hh => hab (hk.injective (by rw [hk' ha, hk' hb, hh])))
          (fun hh => hac (hk.injective (by rw [hk' ha, hk' hc, hh])))
          (fun hh => hbc (hk.injective (by rw [hk' hb, hk' hc, hh]))) hf).resolve_right
          fun hp' => hordUt.asymm _ _ _ hp (htransfer ![a, c, b] ![a', c', b']
            (funext fun i => ?_) (by rw [image_vecThree, Finset.pair_comm c b]; exact hout) hp')
        fin_cases i
        exacts [hk' ha, hk' hc, hk' hb]
      rim_left := (exists_free_of_free K).1
      rim_right := (exists_free_of_free K).2
      seam := fun s hs s' hs' heq => exists_free_of_common K hs hs' heq }
  obtain ⟨D, hD⟩ := hswap.exists_discClosure U.closure marked fun i =>
    hpM.injective (by rw [hq', hmarked, hq])
  refine ⟨⟨Ut, hsmooth, marked, fun i => (hsimplex i).trans (by rw [zero_eq_halfLineMk]), D⟩,
    sM.card, M, e', q, q', g', pM, ⟨hleft, hright, hD⟩, hswap, hbig, hg, fun x hx => ?_⟩
  rw [show pM ∘ q' = k from funext hq']
  exact hpt x hx

end ShortProofs.TuraevViroExtended
