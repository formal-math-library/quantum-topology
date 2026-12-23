/-
Tetrahedra of a collapsed manifold lifted to the universal cover.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Ptolemy.IdealPoints
import Canon.Lemmas.Ptolemy.InteriorEquivalence
import Canon.Ptolemy.Decoration
import Mathlib.Analysis.Convex.Contractible

/-!
# Lifted tetrahedra

For a triangulation of a manifold with collapsed boundary, the points of a tetrahedron that do not
go to cone points form a convex set, mapped into the interior of the manifold. This map has, for
each class of paths from the base point to the barycentre, one lift to the universal cover. The
lifts of two tetrahedra across a face agree on the face when the classes differ by the crossing,
and translation by a loop changes the class.

Route: uniqueness of lifts on a connected domain.

## Main definitions and results

* `TetrahedralGluing.offCones`, `TetrahedralGluing.offConesMap`: the domain and the map.
* `TetrahedralGluing.liftCell`, with `TetrahedralGluing.liftCell_loopTrans` and
  `TetrahedralGluing.liftCell_crossing`: the lifts.
* `TetrahedralGluing.exists_liftCell_eq`, `TetrahedralGluing.liftCell_injective`: the lifts over a
  point.
-/

noncomputable section

open Set Topology
open scoped Manifold unitInterval

universe u v

namespace TetrahedralGluing

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}
  (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)

/-- A coordinate equal to one leaves nothing to the others. -/
lemma coord_eq_zero_of_eq_one {x : stdSimplex ℝ (Fin 4)} {i j : Fin 4}
    (hi : (x : Fin 4 → ℝ) i = 1) (hj : j ≠ i) : (x : Fin 4 → ℝ) j = 0 := by
  have h2 := x.2.2
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), show x.1 i = 1 from hi] at h2
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => x.2.1 k).1 (by linarith) j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- The points of a tetrahedron that do not go to cone points. -/
def offCones (t : τ) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | h (Quot.mk g.Glued ⟨t, x⟩) ∉ BoundaryCollapse.conePoints M}

variable (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices)
include hcone

lemma mem_offCones {t : τ} {x : stdSimplex ℝ (Fin 4)} (hx : ∀ i, (x : Fin 4 → ℝ) i ≠ 1) :
    x ∈ g.offCones h t := fun hc => by
  obtain ⟨v, hv, he⟩ := hcone hc
  exact g.not_mem_idealVertices hx (h.injective he ▸ hv)

lemma convex_offCones (t : τ) :
    Convex ℝ (((↑) : stdSimplex ℝ (Fin 4) → Fin 4 → ℝ) '' g.offCones h t) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  let z : stdSimplex ℝ (Fin 4) := ⟨_, convex_stdSimplex ℝ (Fin 4) x.2 y.2 ha hb hab⟩
  refine ⟨z, ?_, rfl⟩
  by_cases hz : ∀ i, (z : Fin 4 → ℝ) i ≠ 1
  · exact g.mem_offCones h hcone hz
  obtain ⟨i, hi⟩ := not_forall_not.1 hz
  have hi' : a * (x : Fin 4 → ℝ) i + b * (y : Fin 4 → ℝ) i = 1 := hi
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rwa [show z = y from Subtype.ext (by simp [z, hb1])]
  have hx1 : (x : Fin 4 → ℝ) i = 1 := by
    refine le_antisymm ((Finset.single_le_sum (fun k _ => x.2.1 k) (Finset.mem_univ i)).trans_eq
      x.2.2) ?_
    have hy1 : (y : Fin 4 → ℝ) i ≤ 1 :=
      (Finset.single_le_sum (fun k _ => y.2.1 k) (Finset.mem_univ i)).trans_eq y.2.2
    by_contra! hlt
    nlinarith [mul_lt_mul_of_pos_left hlt ha', mul_le_mul_of_nonneg_left hy1 hb]
  rwa [show z = x from Subtype.ext (funext fun j => by
    rcases eq_or_ne j i with rfl | hne
    · exact hi.trans hx1.symm
    · exact (coord_eq_zero_of_eq_one hi hne).trans (coord_eq_zero_of_eq_one hx1 hne).symm)]

/-- The barycentre, among the points off the cone points. -/
def centreOff (t : τ) : ↥(g.offCones h t) :=
  ⟨simplexCentre, g.mem_offCones h hcone fun _ => show (1 : ℝ) / 4 ≠ 1 by norm_num⟩

lemma simplyConnectedSpace_offCones (t : τ) : SimplyConnectedSpace ↥(g.offCones h t) := by
  have := (g.convex_offCones h hcone t).contractibleSpace
    ⟨_, mem_image_of_mem _ (g.centreOff h hcone t).2⟩
  have := ((IsEmbedding.subtypeVal (p := (· ∈ stdSimplex ℝ (Fin 4)))).homeomorphImage
    (g.offCones h t)).contractibleSpace
  infer_instance

lemma locallyPathConnectedSpace_offCones (t : τ) :
    LocallyPathConnectedSpace ↥(g.offCones h t) := by
  have := (g.convex_offCones h hcone t).locallyPathConnectedSpace
  exact ((IsEmbedding.subtypeVal (p := (· ∈ stdSimplex ℝ (Fin 4)))).homeomorphImage
    (g.offCones h t)).isOpenEmbedding.locallyPathConnectedSpace

lemma isOpen_compl_conePoints : IsOpen (BoundaryCollapse.conePoints M)ᶜ := by
  refine isOpen_compl_iff.2 ?_
  rw [← h.isClosed_preimage]
  refine isClosed_of_subset_idealVertices fun p hp => ?_
  obtain ⟨v, hv, he⟩ := hcone hp
  exact h.injective he ▸ hv

/-- The map of the points off the cone points into the manifold. -/
def offConesMap (t : τ) : C(↥(g.offCones h t), M) where
  toFun x := ((BoundaryCollapse.interiorHomeo (g.isOpen_compl_conePoints h hcone)).symm
    ⟨h (Quot.mk g.Glued ⟨t, x.1⟩), x.2⟩).1
  continuous_toFun := by
    refine continuous_subtype_val.comp ((Homeomorph.continuous _).comp ?_)
    exact (h.continuous.comp (continuous_quot_mk.comp
      (continuous_sigmaMk.comp continuous_subtype_val))).subtype_mk _

lemma mk_offConesMap (t : τ) (x : ↥(g.offCones h t)) :
    (Quot.mk _ (g.offConesMap h hcone t x) : BoundaryCollapse M) = h (Quot.mk g.Glued ⟨t, x.1⟩) :=
  congrArg Subtype.val ((BoundaryCollapse.interiorHomeo (M := M) _).apply_symm_apply _)

lemma offConesMap_notMem_boundary (t : τ) (x : ↥(g.offCones h t)) :
    g.offConesMap h hcone t x ∉ (𝓡∂ 3).boundary M := fun hb =>
  x.2 ⟨_, hb, g.mk_offConesMap h hcone t x⟩

/-- The map depends only on the point of the glued space. -/
lemma offConesMap_congr {t t' : τ} {x : ↥(g.offCones h t)} {x' : ↥(g.offCones h t')}
    (e : (Quot.mk g.Glued ⟨t, x.1⟩ : g.space) = Quot.mk g.Glued ⟨t', x'.1⟩) :
    g.offConesMap h hcone t x = g.offConesMap h hcone t' x' :=
  congrArg (fun w => ((BoundaryCollapse.interiorHomeo (M := M)
    (g.isOpen_compl_conePoints h hcone)).symm w).1) (Subtype.ext (congrArg h e))

/-- Away from the vertices it is the map into the manifold. -/
lemma offConesMap_eq_complementMap (z : IdealPoint τ) :
    g.offConesMap h hcone z.1.1 ⟨z.1.2, g.mem_offCones h hcone z.2⟩ =
      g.complementMap h hcone (g.idealMk z) :=
  rfl

variable {x₀ : M} [PathConnectedSpace M] [LocallyPathConnectedSpace M]

omit hcone in
lemma isCoveringMap_universalCover :
    IsCoveringMap (UniversalCover.proj : UniversalCover M x₀ → M) :=
  UniversalCover.isCoveringMap_proj
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M)

omit g h hcone in
lemma continuous_loopTrans (p : FundamentalGroup.Concat M x₀) :
    Continuous (UniversalCover.loopTrans p : UniversalCover M x₀ → UniversalCover M x₀) := by
  let _ := UniversalCover.mulAction x₀
  exact (UniversalCover.isQuotientCoveringMap_proj
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M)).continuous_const_smul p

lemma existsUnique_liftCell (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) :
    ∃! F : C(↥(g.offCones h t), UniversalCover M x₀),
      F (g.centreOff h hcone t) = ⟨g.complementMap h hcone (g.centre t), ξ⟩ ∧
        UniversalCover.proj ∘ F = g.offConesMap h hcone t := by
  have := g.simplyConnectedSpace_offCones h hcone t
  have := g.locallyPathConnectedSpace_offCones h hcone t
  exact isCoveringMap_universalCover.existsUnique_continuousMap_lifts _ _ _ rfl

/-- The lift of a tetrahedron that sends the barycentre to a class of paths. -/
def liftCell (t : τ) (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) :
    C(↥(g.offCones h t), UniversalCover M x₀) :=
  (g.existsUnique_liftCell h hcone t ξ).exists.choose

lemma liftCell_centre (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) :
    g.liftCell h hcone t ξ (g.centreOff h hcone t) = ⟨g.complementMap h hcone (g.centre t), ξ⟩ :=
  (g.existsUnique_liftCell h hcone t ξ).exists.choose_spec.1

lemma proj_liftCell (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : ↥(g.offCones h t)) :
    (g.liftCell h hcone t ξ x).proj = g.offConesMap h hcone t x :=
  congrFun (g.existsUnique_liftCell h hcone t ξ).exists.choose_spec.2 x

/-- Translation by a loop puts it in front of the class. -/
theorem liftCell_loopTrans (p : FundamentalGroup.Concat M x₀) (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : ↥(g.offCones h t)) :
    UniversalCover.loopTrans p (g.liftCell h hcone t ξ x) =
      g.liftCell h hcone t ((FundamentalGroup.toPath p.unop).trans ξ) x := by
  refine DFunLike.congr_fun ((g.existsUnique_liftCell h hcone t _).unique
    (y₁ := (⟨_, continuous_loopTrans p⟩ : C(UniversalCover M x₀, UniversalCover M x₀)).comp
      (g.liftCell h hcone t ξ))
    ⟨?_, funext fun y => g.proj_liftCell h hcone t ξ y⟩
    ⟨g.liftCell_centre h hcone t _, funext (g.proj_liftCell h hcone t _)⟩) x
  show UniversalCover.loopTrans p _ = _
  rw [g.liftCell_centre h hcone t ξ]
  rfl

/-- Different classes give different lifts at every point. -/
theorem liftCell_injective {t : τ}
    {ξ ξ' : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))}
    {x : ↥(g.offCones h t)}
    (e : g.liftCell h hcone t ξ x = g.liftCell h hcone t ξ' x) : ξ = ξ' := by
  have := g.simplyConnectedSpace_offCones h hcone t
  have e' := congrFun (isCoveringMap_universalCover.eq_of_comp_eq
    (g.liftCell h hcone t ξ).continuous (g.liftCell h hcone t ξ').continuous
    (funext fun y => (g.proj_liftCell h hcone t ξ y).trans (g.proj_liftCell h hcone t ξ' y).symm)
    x e) (g.centreOff h hcone t)
  rw [g.liftCell_centre, g.liftCell_centre] at e'
  exact eq_of_heq (Sigma.mk.inj e').2

/-- Along a path from the barycentre the lift appends the image of the path. -/
theorem liftCell_eq (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    {b : ↥(g.offCones h t)} (γ : Path (g.centreOff h hcone t) b) :
    g.liftCell h hcone t ξ b = ⟨g.offConesMap h hcone t b,
      ξ.trans (Path.Homotopic.Quotient.mk (γ.map (g.offConesMap h hcone t).continuous))⟩ := by
  refine Eq.trans ?_ (UniversalCover.monodromy_proj
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M) ξ _)
  have hΓ := isCoveringMap_universalCover.monodromy_mk_eq_of_lift
    (γ.map (g.offConesMap h hcone t).continuous) ⟨⟨g.complementMap h hcone (g.centre t), ξ⟩, rfl⟩
    (Γ := fun s => g.liftCell h hcone t ξ (γ s))
    ((g.liftCell h hcone t ξ).continuous.comp γ.continuous)
    (fun s => g.proj_liftCell h hcone t ξ (γ s))
    (by rw [γ.source]; exact g.liftCell_centre h hcone t ξ)
  exact (congrArg (g.liftCell h hcone t ξ) γ.target.symm).trans hΓ.symm

/-- Every point over the manifold at a point of a tetrahedron is on one of its lifts. -/
theorem exists_liftCell_eq (t : τ) (x : ↥(g.offCones h t)) (w : UniversalCover M x₀)
    (hw : w.proj = g.offConesMap h hcone t x) : ∃ ξ, g.liftCell h hcone t ξ x = w := by
  have := g.simplyConnectedSpace_offCones h hcone t
  obtain ⟨y, c⟩ := w
  obtain rfl : y = g.offConesMap h hcone t x := hw
  let γ := PathConnectedSpace.somePath (g.centreOff h hcone t) x
  refine ⟨c.trans (Path.Homotopic.Quotient.mk
    (γ.map (g.offConesMap h hcone t).continuous)).symm, ?_⟩
  refine (g.liftCell_eq h hcone t _ γ).trans (congrArg (Sigma.mk _) ?_)
  exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans
    ((congrArg c.trans (Path.Homotopic.Quotient.symm_trans _)).trans
      (Path.Homotopic.Quotient.trans_refl c))

omit hcone in
/-- The coordinates of the point of the partner face glued to a point. -/
def acrossPoint (f : τ × Fin 4) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => (x : Fin 4 → ℝ) ((g.vertexMap f).symm c), fun _ => x.2.1 _,
    (Equiv.sum_comp (g.vertexMap f).symm (fun c => (x : Fin 4 → ℝ) c)).trans x.2.2⟩

omit hcone [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
lemma continuous_acrossPoint (f : τ × Fin 4) : Continuous (g.acrossPoint f) :=
  have hc : Continuous fun (x : stdSimplex ℝ (Fin 4)) c => x.1 ((g.vertexMap f).symm c) :=
    continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val
  hc.subtype_mk fun x => (g.acrossPoint f x).2

omit hcone [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
lemma mk_acrossPoint {f : τ × Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (hx : (x : Fin 4 → ℝ) f.2 = 0) :
    (Quot.mk g.Glued ⟨f.1, x⟩ : g.space) =
      Quot.mk g.Glued ⟨(g.partner f).1, g.acrossPoint f x⟩ :=
  Quot.sound ⟨f.2, hx, rfl, fun c =>
    congrArg (x : Fin 4 → ℝ) ((g.vertexMap f).symm_apply_apply c)⟩

omit hcone [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
lemma acrossPoint_mem_offCones {f : τ × Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (hx : (x : Fin 4 → ℝ) f.2 = 0) (hm : x ∈ g.offCones h f.1) :
    g.acrossPoint f x ∈ g.offCones h (g.partner f).1 := by
  show h _ ∉ _
  rw [← g.mk_acrossPoint hx]
  exact hm

/-- **The lifts agree across a face.** -/
theorem liftCell_crossing (f : τ × Fin 4)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre f.1)))
    (x : stdSimplex ℝ (Fin 4)) (hx : (x : Fin 4 → ℝ) f.2 = 0) (hm : x ∈ g.offCones h f.1) :
    g.liftCell h hcone (g.partner f).1
        (ξ.trans (Path.Homotopic.Quotient.mk
          ((g.crossing f).map (g.complementMap h hcone).continuous)))
        ⟨g.acrossPoint f x, g.acrossPoint_mem_offCones h hx hm⟩ =
      g.liftCell h hcone f.1 ξ ⟨x, hm⟩ := by
  let F : Set (stdSimplex ℝ (Fin 4)) := {y | (y : Fin 4 → ℝ) f.2 = 0} ∩ g.offCones h f.1
  have hF : IsPreconnected F := by
    rw [← IsEmbedding.subtypeVal.toIsInducing.isPreconnected_image]
    have e : Subtype.val '' F = ({y | y f.2 = 0} : Set (Fin 4 → ℝ)) ∩
        Subtype.val '' g.offCones h f.1 :=
      Set.ext fun y => ⟨fun ⟨z, hz, e⟩ => ⟨e ▸ hz.1, z, hz.2, e⟩,
        fun ⟨h1, z, hz, e⟩ => ⟨z, ⟨(congrFun e f.2).trans h1, hz⟩, e⟩⟩
    rw [e]
    exact (Convex.inter (fun a ha b hb p q _ _ _ => by
      show p * a f.2 + q * b f.2 = 0
      rw [show a f.2 = 0 from ha, show b f.2 = 0 from hb]; ring)
      (g.convex_offCones h hcone f.1)).isPreconnected
  have := isPreconnected_iff_preconnectedSpace.1 hF
  set ξ' := ξ.trans (Path.Homotopic.Quotient.mk
    ((g.crossing f).map (g.complementMap h hcone).continuous))
  -- the centre of the face
  let fc : F := ⟨towardsFace f.2 1,
    show (1 - ((1 : I) : ℝ)) / 4 + (if f.2 = f.2 then (0 : ℝ) else ((1 : I) : ℝ) / 3) = 0 by simp,
    g.mem_offCones h hcone (towardsFace_ne_one _ _)⟩
  let seg : ∀ f : τ × Fin 4, Path (g.centreOff h hcone f.1)
      (⟨towardsFace f.2 1, g.mem_offCones h hcone (towardsFace_ne_one _ _)⟩ :
        ↥(g.offCones h f.1)) := fun f =>
    { toFun := fun s => ⟨towardsFace f.2 s, g.mem_offCones h hcone (towardsFace_ne_one _ _)⟩
      continuous_toFun := by
        refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).subtype_mk _
        by_cases hi : i = f.2 <;> simp [hi] <;> fun_prop
      source' := Subtype.ext (Subtype.ext (funext fun i => by
        simp [towardsFace, centreOff, simplexCentre]))
      target' := rfl }
  have hseg : ∀ (f : τ × Fin 4)
      (η : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre f.1))),
      g.liftCell h hcone f.1 η
          ⟨towardsFace f.2 1, g.mem_offCones h hcone (towardsFace_ne_one _ _)⟩ =
        ⟨_, η.trans (Path.Homotopic.Quotient.mk
          ((g.toFaceCentre f).map (g.complementMap h hcone).continuous))⟩ :=
    fun f η => g.liftCell_eq h hcone f.1 η (seg f)
  have hacross : g.acrossPoint f (towardsFace f.2 1) = towardsFace (g.partner f).2 1 :=
    Subtype.ext (funext fun c => by
      show (1 - ((1 : I) : ℝ)) / 4 + (if (g.vertexMap f).symm c = f.2 then (0 : ℝ) else _) =
        (1 - ((1 : I) : ℝ)) / 4 + (if c = (g.partner f).2 then (0 : ℝ) else _)
      simp [Equiv.symm_apply_eq, g.vertexMap_self])
  have key := congrFun (isCoveringMap_universalCover.eq_of_comp_eq
    (g₁ := fun y : F => g.liftCell h hcone (g.partner f).1 ξ'
      ⟨g.acrossPoint f y.1, g.acrossPoint_mem_offCones h y.2.1 y.2.2⟩)
    (g₂ := fun y : F => g.liftCell h hcone f.1 ξ ⟨y.1, y.2.2⟩)
    ((g.liftCell h hcone (g.partner f).1 ξ').continuous.comp (Continuous.subtype_mk
      ((g.continuous_acrossPoint f).comp continuous_subtype_val) _))
    ((g.liftCell h hcone f.1 ξ).continuous.comp (continuous_subtype_val.subtype_mk _))
    (funext fun y => by
      show UniversalCover.proj _ = UniversalCover.proj _
      rw [proj_liftCell, proj_liftCell]
      exact g.offConesMap_congr h hcone (g.mk_acrossPoint y.2.1).symm)
    fc ?_) ⟨x, hx, hm⟩
  · exact key
  show g.liftCell h hcone (g.partner f).1 ξ' _ = g.liftCell h hcone f.1 ξ _
  rw [show (⟨g.acrossPoint f fc.1, g.acrossPoint_mem_offCones h fc.2.1 fc.2.2⟩ :
      ↥(g.offCones h (g.partner f).1)) =
    ⟨towardsFace (g.partner f).2 1, g.mem_offCones h hcone (towardsFace_ne_one _ _)⟩ from
      Subtype.ext hacross, hseg (g.partner f) ξ', hseg f ξ]
  have aux : ∀ {p q q' r : M} (η : Path.Homotopic.Quotient x₀ p) (a : Path p q) (b : Path r q')
      (e : q = q'),
      (⟨q', (η.trans (Path.Homotopic.Quotient.mk (a.trans (b.symm.cast e rfl)))).trans
        (Path.Homotopic.Quotient.mk b)⟩ : UniversalCover M x₀) =
      ⟨q, η.trans (Path.Homotopic.Quotient.mk a)⟩ := by
    rintro p q _ r η a b rfl
    rw [Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  refine Eq.trans ?_ (aux ξ ((g.toFaceCentre f).map (g.complementMap h hcone).continuous)
    ((g.toFaceCentre (g.partner f)).map (g.complementMap h hcone).continuous)
    (congrArg (g.complementMap h hcone) (g.faceCentre_eq f)))
  refine congrArg (fun w => (⟨_, (ξ.trans (Path.Homotopic.Quotient.mk w)).trans _⟩ :
    UniversalCover M x₀)) ?_
  rw [crossing, Path.map_trans]
  exact Path.ext rfl

end TetrahedralGluing

end
