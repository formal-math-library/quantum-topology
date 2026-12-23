/-
Reparametrisations of the line coordinate of an embedded cylinder.
-/
import Canon.Topology.Stratified.Conical.Cylinder
import Canon.Lemmas.Topology.Conical.DisjointUnionFamily

/-!
# Reparametrisations of an embedded cylinder

Let `φ : ℝ × X → Y` be an open embedding of the cylinder on a singular manifold.  Its products of
charts are charts of `Y`, so the stratum of `φ (t, x)` does not depend on `t`, and a family of maps
that moves `φ (t, x)` to `φ (θ (e, t), x)` with `θ` smooth is a conically smooth family.

## Main results

* `Topology.IsOpenCylinderEmbedding.strat_eq`: the stratum does not depend on the line coordinate.
* `Topology.IsOpenCylinderEmbedding.isConicallySmoothFamilyOn_reparam`: a smooth change of the
  line coordinate is conically smooth.
-/

open Set Filter

noncomputable section

namespace Topology

namespace IsOpenCylinderEmbedding

variable {X Y : ConicallySmoothStratifiedSpace} {φ : ℝ × X.carrier → Y.carrier}

/-- The product with the line of a chart of the base of an embedded cylinder. -/
abbrev lineChart (φ : ℝ × X.carrier → Y.carrier)
    (η : BasicChart ConicallySmoothStructure X.toStratifiedSpace) :
    BasicChart ConicallySmoothStructure Y.toStratifiedSpace :=
  ⟨η.dim + 1, η.link, η.str,
    fun z => φ (z.1 0, η.map (WithLp.toLp 2 fun i => z.1 i.succ, z.2))⟩

/-- The product chart takes the value of the cylinder at the coordinates split off the first. -/
theorem lineChart_map_cons (φ : ℝ × X.carrier → Y.carrier)
    (η : BasicChart ConicallySmoothStructure X.toStratifiedSpace) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin η.dim)) (c : OpenCone η.link.carrier) :
    (lineChart φ η).map (WithLp.toLp 2 (Fin.cons t fun i => p i), c) = φ (t, η.map (p, c)) := by
  show φ (_, _) = _
  simp

/-- The stratum of a point of an embedded cylinder does not depend on the line coordinate. -/
theorem strat_eq (h : IsOpenCylinderEmbedding φ) (t t' : ℝ) (x : X.carrier) :
    Y.toStratifiedSpace.strat (φ (t, x)) = Y.toStratifiedSpace.strat (φ (t', x)) := by
  obtain ⟨η, hη, p, hp⟩ := X.str.exists_mem_range_map x
  obtain ⟨-, G, hG, -⟩ := Y.str.isStratifiedOpenEmbedding_map (h.2.1 η hη)
  have key : ∀ s : ℝ, Y.toStratifiedSpace.strat (φ (s, η.map p)) =
      G.base (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin (η.dim + 1))) η.link
        (WithLp.toLp 2 (Fin.cons s fun i => p.1 i), p.2)) := fun s => by
    rw [← lineChart_map_cons φ η s p.1 p.2]
    exact (congrArg Y.toStratifiedSpace.strat (congrFun hG _).symm).trans (G.comm _)
  rw [← hp, key t, key t']
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The part of `E × Y` over a set of parameters and line coordinates is open. -/
theorem isOpen_image_coordinates (h : IsOpenCylinderEmbedding φ) {S : Set (E × ℝ)}
    (hS : IsOpen S) :
    IsOpen ((fun w : E × (ℝ × X.carrier) => (w.1, φ w.2)) '' {w | (w.1, w.2.1) ∈ S}) :=
  (IsOpenEmbedding.id.prodMap h.1).isOpenMap _
    (hS.preimage (continuous_fst.prodMk continuous_snd.fst))

/-- A smooth change of the line coordinate of an embedded cylinder, depending smoothly on
parameters, is a conically smooth family. -/
theorem isConicallySmoothFamilyOn_reparam (h : IsOpenCylinderEmbedding φ) {S : Set (E × ℝ)}
    (hS : IsOpen S) {θ : E × ℝ → ℝ} (hθ : ContDiffOn ℝ (⊤ : ℕ∞) θ S)
    {f : E × Y.carrier → Y.carrier}
    (hf : ∀ e t x, (e, t) ∈ S → f (e, φ (t, x)) = φ (θ (e, t), x)) :
    IsConicallySmoothFamilyOn E
      ((fun w : E × (ℝ × X.carrier) => (w.1, φ w.2)) '' {w | (w.1, w.2.1) ∈ S}) f := by
  intro χ hχ ψ hψ g hg
  have := Y.str.compactSpace_link hχ
  refine ConicalLevel.SmoothOn.of_local fun z hz => ?_
  obtain ⟨⟨e, t, x⟩, -, hw⟩ := hz.1
  obtain ⟨η, hη, hx⟩ := X.str.exists_mem_range_map x
  let τ := lineChart φ η
  have hτ : τ ∈ Y.charts := h.2.1 η hη
  have := Y.str.compactSpace_link hτ
  have hτe := Y.str.isOpenEmbedding_map hτ
  have hψe := Y.str.isOpenEmbedding_map hψ
  have : Nonempty (EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  let W : Set ((E × EuclideanSpace ℝ (Fin χ.dim)) × OpenCone χ.link.carrier) :=
    {y | χ.map (y.1.2, y.2) ∈ range τ.map}
  have hW : IsOpen W := hτe.isOpen_range.preimage ((Y.str.isOpenEmbedding_map hχ).continuous.comp
    (continuous_fst.snd.prodMk continuous_snd))
  have hzW : z ∈ W := by
    obtain ⟨p, hp⟩ := hx
    refine ⟨(WithLp.toLp 2 (Fin.cons t fun i => p.1 i), p.2), ?_⟩
    rw [lineChart_map_cons φ η t p.1 p.2, hp]
    exact congrArg Prod.snd hw
  refine ⟨W, hW, hzW, ?_⟩
  -- the coordinates in the product chart, and the change of its line coordinate
  let a := Function.invFun τ.map ∘ χ.map
  let u : E × EuclideanSpace ℝ (Fin τ.dim) → EuclideanSpace ℝ (Fin τ.dim) := fun q =>
    WithLp.toLp 2 (Fin.cons (θ (q.1, q.2 0)) fun i => q.2 i.succ)
  let V : Set (E × EuclideanSpace ℝ (Fin τ.dim)) := {q | (q.1, q.2 0) ∈ S}
  have hcoord : ContDiff ℝ (⊤ : ℕ∞) fun q : E × EuclideanSpace ℝ (Fin τ.dim) => (q.1, q.2 0) :=
    contDiff_fst.prodMk ((contDiff_piLp_apply 2).comp contDiff_snd)
  have hV : IsOpen V := hS.preimage hcoord.continuous
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) u V := by
    refine contDiffOn_euclidean.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hθ.comp hcoord.contDiffOn fun q hq => hq).congr fun q _ => by simp [u]
    · exact (((contDiff_piLp_apply 2).comp contDiff_snd).contDiffOn
        (f := fun q : E × EuclideanSpace ℝ (Fin τ.dim) => q.2 j.succ)).congr fun q _ => by simp [u]
  have ha : ∀ y ∈ W, τ.map (a (y.1.2, y.2)) = χ.map (y.1.2, y.2) := fun y hy =>
    Function.invFun_eq hy
  have hpair := ((smoothOn_transition Y.str hχ hτ a (χ.map ⁻¹' range τ.map)
    fun y hy => Function.invFun_eq hy).comp
      (Conical.smoothOn_base χ.str (U := W)
        (u := fun p : E × EuclideanSpace ℝ (Fin χ.dim) => p.2) isOpen_univ
        contDiff_snd.contDiffOn (mapsTo_univ _ _)) fun y hy => hy).pair
      (ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin χ.dim)))
  -- membership and the value of the family in the product chart
  have key : ∀ y ∈ χ.prodMap E ⁻¹'
      ((fun w : E × (ℝ × X.carrier) => (w.1, φ w.2)) '' {w | (w.1, w.2.1) ∈ S} ∩
        f ⁻¹' range ψ.map) ∩ W,
      (y.1.1, (a (y.1.2, y.2)).1) ∈ V ∧
        f (χ.prodMap E y) = τ.map (u (y.1.1, (a (y.1.2, y.2)).1), (a (y.1.2, y.2)).2) := by
    intro y hy
    obtain ⟨⟨e', t', x'⟩, hS', hw'⟩ := hy.1.1
    have he : e' = y.1.1 := congrArg Prod.fst hw'
    have hv : φ (t', x') = τ.map (a (y.1.2, y.2)) :=
      (congrArg Prod.snd hw').trans (ha y hy.2).symm
    obtain ⟨ht, hx'⟩ := Prod.mk.inj (h.1.injective hv)
    refine ⟨show (y.1.1, (a (y.1.2, y.2)).1 0) ∈ S from he ▸ ht ▸ hS', ?_⟩
    show f _ = φ (_, _)
    rw [← hw', hf e' t' x' hS', he]
    refine congrArg φ (Prod.ext ?_ ?_)
    · simp [u, ht]
    · simp [u, hx']
  let b := Function.invFun ψ.map ∘ τ.map
  have hmove := (Conical.smoothOn_base τ.str (U := {q | q.1 ∈ V}) (u := u) hV hu fun q hq => hq)
  refine (((smoothOn_transition Y.str hτ hψ b (τ.map ⁻¹' range ψ.map)
    fun y hy => Function.invFun_eq hy).comp
      (hmove.comp (hpair.mono inter_subset_right) fun y hy => (key y hy).1)
      fun y hy => ?_)).congr fun y hy => hψe.injective ((hg hy.1).trans ?_)
  · show τ.map _ ∈ range ψ.map
    have := hy.1.2
    rw [mem_preimage, (key y hy).2] at this
    exact this
  · refine (key y hy).2.trans (Eq.symm ?_)
    refine Function.invFun_eq (f := ψ.map) ?_
    have := hy.1.2
    rw [mem_preimage, (key y hy).2] at this
    exact this

end IsOpenCylinderEmbedding

end Topology
