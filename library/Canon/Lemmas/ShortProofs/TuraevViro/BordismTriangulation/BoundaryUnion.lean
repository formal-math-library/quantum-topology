/-
The boundary of a collapsed cobordism triangulated by the two ends.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CircleSimplices
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CollapsedManifold
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.GluedTriangulation

/-!
# The union of the two ends

When the triangulations of the source and the target of a cobordism agree on the circles and have
no common chord, the two complexes, glued along the circles, triangulate the boundary of the
collapsed cobordism, with an order of the vertices that extends both orders.

## Main results

* `ShortProofs.TuraevViroExtended.exists_boundaryTriangulation`
-/

open Set Function Topology BordismB TuraevViro Manifold
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} (W : BordismB.TwoBordism S S')
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}

/-- The vertices on the circles in order, with their partners in the other surface. -/
theorem exists_circleVertices (hagree : T.AgreeOnCircles T') (hno : T.HaveNoCommonChord T') :
    ∃ (c : ℕ) (a : Fin c → Fin T.triangulation.numVertices)
      (b : Fin c → Fin T'.triangulation.numVertices),
      StrictMono a ∧ StrictMono b ∧ (∀ v, T.OnCircles {v} ↔ v ∈ range a) ∧
      (∀ u : Finset (Fin c), u.image a ∈ T.triangulation.faces →
        u.image b ∈ T'.triangulation.faces → T.OnCircles (u.image a)) ∧
      ∀ (z : stdSimplex ℝ (Fin c)) (y : N.carrier),
        T.IsCirclePoint (stdSimplex.map a z) y → T'.IsCirclePoint (stdSimplex.map b z) y := by
  classical
  set V := Finset.univ.filter fun v => T.OnCircles {v}
  let a : Fin V.card → Fin T.triangulation.numVertices := V.orderEmbOfFin rfl
  have haV : ∀ i, T.OnCircles {a i} := fun i =>
    (Finset.mem_filter.1 (V.orderEmbOfFin_mem rfl i)).2
  have hrange : ∀ v, T.OnCircles {v} ↔ v ∈ range a := fun v => by
    simp only [a, Finset.range_orderEmbOfFin, V, Finset.coe_filter, Finset.mem_univ, true_and,
      mem_ofPred_eq]
  by_cases hN : Nonempty N.carrier
  · obtain ⟨φ, hφ⟩ := hagree hN
    refine ⟨V.card, a, φ ∘ a, (V.orderEmbOfFin rfl).strictMono,
      fun i j h => hφ.1 (haV i) (haV j) ((V.orderEmbOfFin rfl).strictMono h), hrange,
      fun u hu hu' => hno φ hφ _ hu (fun v hv => ?_) (by rwa [Finset.image_image]),
      fun z y h => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact haV i
    · rw [← stdSimplex.map_comp_apply]
      exact hφ.2 _ y h
  · have hempty : IsEmpty (Fin V.card) := ⟨fun i => hN (by
      obtain ⟨_, y, -⟩ := haV i
      exact ⟨y⟩)⟩
    refine ⟨V.card, a, isEmptyElim, (V.orderEmbOfFin rfl).strictMono, fun i => isEmptyElim i,
      hrange, fun u hu _ => ?_, fun z y _ => (hN ⟨y⟩).elim⟩
    obtain ⟨v, hv⟩ := T.triangulation.nonempty_of_mem _ hu
    obtain ⟨i, -, -⟩ := Finset.mem_image.1 hv
    exact isEmptyElim i

/-- **The two ends triangulate the boundary of the collapsed cobordism.** -/
theorem exists_boundaryTriangulation (hagree : T.AgreeOnCircles T')
    (hno : T.HaveNoCommonChord T') :
    ∃ (U : TriangulationB (TopManifold.boundary 3 W.Collapsed))
      (σ : Fin T.triangulation.numVertices → Fin U.numVertices)
      (τ : Fin T'.triangulation.numVertices → Fin U.numVertices),
      StrictMono σ ∧ StrictMono τ ∧
      (∀ s, s ∈ U.faces ↔ (∃ t ∈ T.triangulation.faces, t.image σ = s) ∨
        ∃ t ∈ T'.triangulation.faces, t.image τ = s) ∧
      (∀ t ∈ T.triangulation.faces, ∀ t' ∈ T'.triangulation.faces,
        t.image σ = t'.image τ → T.OnCircles t) ∧
      (∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
        (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map σ x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
        (U.toHomeomorph ⟨_, hy⟩ : W.Collapsed) =
          Quot.mk _ (W.sourceCollar (halfLineMk 0, T.triangulation.toHomeomorph ⟨_, hx⟩))) ∧
      ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
        (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map τ x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
        (U.toHomeomorph ⟨_, hy⟩ : W.Collapsed) =
          Quot.mk _ (W.targetCollar (halfLineMk 0, T'.triangulation.toHomeomorph ⟨_, hx⟩)) := by
  classical
  obtain ⟨c, a, b, ha, hb, hrange, hchord, hpt⟩ := exists_circleVertices hagree hno
  have hmono : ∀ {s t : Finset (Fin T.triangulation.numVertices)}, T.OnCircles t → s ⊆ t →
      T.OnCircles s := fun ⟨x, y, h, hpos⟩ hst => ⟨x, y, h, fun v hv => hpos v (hst hv)⟩
  let C : AbstractSimplicialComplex (Fin c) :=
    { faces := {u | u.Nonempty ∧ T.OnCircles (u.image a)}
      isRelLowerSet_faces := fun u hu =>
        ⟨hu.1, fun w hw hne => ⟨hne, hmono hu.2 (Finset.image_subset_image hw)⟩⟩
      singleton_mem := fun i => ⟨Finset.singleton_nonempty i, by
        rw [Finset.image_singleton]
        exact (hrange _).2 ⟨i, rfl⟩⟩ }
  have hmkS : Continuous fun q => Quot.mk W.SameSegment (W.sourceCollar (halfLineMk 0, q)) :=
    continuous_quot_mk.comp (W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hmkT : Continuous fun q => Quot.mk W.SameSegment (W.targetCollar (halfLineMk 0, q)) :=
    continuous_quot_mk.comp (W.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hbd := boundary_collapsed_of_isEmpty W
  let Φ : S.carrier → TopManifold.boundary 3 W.Collapsed := fun q =>
    ⟨_, hbd.ge (Or.inl ⟨q, rfl⟩)⟩
  let Φ' : S'.carrier → TopManifold.boundary 3 W.Collapsed := fun q =>
    ⟨_, hbd.ge (Or.inr ⟨q, rfl⟩)⟩
  have hmeet : ∀ (x : T.triangulation.complex.stdRealization)
      (y : T'.triangulation.complex.stdRealization),
      Φ (T.triangulation.toHomeomorph x) = Φ' (T'.triangulation.toHomeomorph y) ↔
      ∃ z : stdSimplex ℝ (Fin c), (z : Fin c → ℝ) ∈ C.stdRealization ∧
        (stdSimplex.map a z : Fin T.triangulation.numVertices → ℝ) = x ∧
        (stdSimplex.map b z : Fin T'.triangulation.numVertices → ℝ) = y := by
    intro x y
    rw [Subtype.ext_iff]
    show Quot.mk W.SameSegment _ = Quot.mk W.SameSegment _ ↔ _
    rw [mk_sourceCollar_eq_mk_targetCollar_iff]
    constructor
    · rintro ⟨y₀, hq, hq'⟩
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 x.2
      obtain ⟨r', hr', hyr⟩ := mem_iUnion₂.1 y.2
      set xs : stdSimplex ℝ (Fin T.triangulation.numVertices) := ⟨x.1, hxr.1⟩
      set ys : stdSimplex ℝ (Fin T'.triangulation.numVertices) := ⟨y.1, hyr.1⟩
      have h0 : (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) = halfLineMk 0 := zero_eq_halfLineMk
      have hcx : T.IsCirclePoint xs y₀ := ⟨x.2, hq.trans (by rw [h0])⟩
      have hcy : T'.IsCirclePoint ys y₀ := ⟨y.2, hq'.trans (by rw [h0])⟩
      have hsupp : ∀ v, (x : Fin T.triangulation.numVertices → ℝ) v ≠ 0 → v ∈ range a :=
        fun v hv => (hrange v).1 (hcx.onCircles_singleton ((hxr.1.1 v).lt_of_ne' hv))
      have hz : (fun i => (x : Fin T.triangulation.numVertices → ℝ) (a i)) ∈
          stdSimplex ℝ (Fin c) := ⟨fun i => hxr.1.1 _,
        (Fintype.sum_of_injective a ha.injective _ _
          (fun v hv => by_contra fun h => hv (hsupp v h)) fun i => rfl).trans hxr.1.2⟩
      have hmap : stdSimplex.map a ⟨_, hz⟩ = xs := by
        refine Subtype.ext (funext fun v => ?_)
        by_cases hv : v ∈ range a
        · obtain ⟨i, rfl⟩ := hv
          exact map_apply_injective ha.injective ⟨_, hz⟩ i
        · refine Eq.trans ?_ (by_contra fun h => hv (hsupp v (Ne.symm h)) :
            (0 : ℝ) = (x : Fin T.triangulation.numVertices → ℝ) v)
          exact by_contra fun h => hv ((exists_of_map_ne_zero h).imp fun i hi => hi.1)
      refine ⟨⟨_, hz⟩, ?_, congrArg Subtype.val hmap, congrArg Subtype.val
        ((hpt _ y₀ (hmap.symm ▸ hcx)).unique hcy)⟩
      refine (mem_stdRealization_iff C _).2 ⟨carrier_nonempty _, ?_⟩
      rw [← carrier_map ha.injective, hmap]
      exact ⟨xs, y₀, hcx, fun v hv => (hxr.1.1 v).lt_of_ne' (mem_carrier.1 hv)⟩
    · rintro ⟨z, hz, hzx, hzy⟩
      obtain ⟨y₀, hy₀⟩ := exists_isCirclePoint_of_onCircles
        ((mem_stdRealization_iff C z).1 hz).2 (stdSimplex.map a z) fun v hv => by
          by_contra h
          exact hv (by rw [← carrier_map ha.injective]; exact mem_carrier.2 h)
      obtain ⟨hx₀, he⟩ := hy₀
      obtain ⟨hx₁, he'⟩ := hpt z y₀ ⟨hx₀, he⟩
      rw [show x = ⟨_, hx₀⟩ from Subtype.ext hzx.symm, show y = ⟨_, hx₁⟩ from Subtype.ext hzy.symm]
      exact ⟨y₀, he.trans (by rw [zero_eq_halfLineMk]), he'.trans (by rw [zero_eq_halfLineMk])⟩
  obtain ⟨U, σ, τ, hσ, hτ, -, hcom, -, hfaces, hsrc, htgt, -⟩ :=
    exists_glued_triangulation T.triangulation T'.triangulation C ha hb
      (fun u hu hu' => ⟨Finset.image_nonempty.1 (T.triangulation.nonempty_of_mem _ hu),
        hchord u hu hu'⟩)
      (hmkS.subtype_mk _ : Continuous Φ) (hmkT.subtype_mk _ : Continuous Φ')
      (fun q q' h => injective_mk_sourceCollar W (congrArg Subtype.val h))
      (fun q q' h => injective_mk_targetCollar W (congrArg Subtype.val h))
      (eq_univ_of_forall fun w => (hbd.le w.2).imp (fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩)
        fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩) hmeet
  refine ⟨U, σ, τ, hσ, hτ, hfaces, fun t ht t' ht' he => ?_,
    fun x hx hy => congrArg Subtype.val (hsrc x hx hy),
    fun x hx hy => congrArg Subtype.val (htgt x hx hy)⟩
  -- a common simplex consists of vertices of the circles
  set u := Finset.univ.filter fun i => a i ∈ t
  have key : ∀ v ∈ t, ∃ i, a i = v ∧ b i ∈ t' := fun v hv => by
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem σ hv :
      σ v ∈ t'.image τ)
    obtain ⟨i, hi, rfl⟩ := hcom v w hwv.symm
    exact ⟨i, hi, hw⟩
  have hu : u.image a = t := by
    ext v
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      exact (Finset.mem_filter.1 hi).2
    · obtain ⟨i, rfl, -⟩ := key v h
      exact Finset.mem_image_of_mem a (by simp [u, h])
  refine hu ▸ hchord u (hu.symm ▸ ht) (T'.triangulation.down_closed t' ht' _ (fun w hw => ?_)
    ((Finset.image_nonempty.1 (hu.symm ▸ T.triangulation.nonempty_of_mem t ht :
      (u.image a).Nonempty)).image b))
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨j, hj, hjt⟩ := key _ (Finset.mem_filter.1 hi).2
  exact ha.injective hj ▸ hjt

end ShortProofs.TuraevViroExtended
