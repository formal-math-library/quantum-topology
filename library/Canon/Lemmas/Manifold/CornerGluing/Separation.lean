/-
Glued manifolds with corners: maps out of them and the Hausdorff property.
-/
import Canon.Lemmas.Manifold.CornerGluing

/-!
# Maps out of glued manifolds, and when these are Hausdorff

Points of two pieces are glued as soon as smooth maps near them, in both directions, take one to the
other and respect the cores; that these maps are inverse to each other follows.  The glued
manifold is Hausdorff if two points which are limits of the same points of the cores are glued.

## Main results

* `Manifold.GluingPieces.glued_of_contDiff`: points glued by smooth maps in both directions.
* `Manifold.GluingPieces.exists_continuous_extension`: continuous maps out of the glued manifold.
* `Manifold.GluingPieces.t2Space_of_glued`: the criterion for the Hausdorff property.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.GluingPieces

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {U : Type*} {I : ModelWithCorners ℝ E H} {P : GluingPieces.{u} H U}

/-- One of the two maps that glue: near `z` the map `G`, read in the model space, is smooth and
takes the points of one core to points of the other with the same parameter. -/
def Carries (I : ModelWithCorners ℝ E H) (P : GluingPieces.{u} H U) (i j : P.Index) (G : E → E)
    (z : H) : Prop :=
  ∀ᶠ x in 𝓝 z, ContDiffWithinAt ℝ ∞ G (range I) (I x) ∧ G (I x) ∈ range I ∧
    (x ∈ P.core i → I.symm (G (I x)) ∈ P.core j ∧ P.param j (I.symm (G (I x))) = P.param i x)

/-- On an open set where both maps are defined they are inverse to each other. -/
theorem eq_of_core [T2Space H] {i j : P.Index} {g g' : H → H} {A : Set H} (hA : IsOpen A)
    (hAi : A ⊆ P.dom i) (hg : ContinuousOn (g' ∘ g) A)
    (h : ∀ x ∈ A, x ∈ P.core i → g x ∈ P.core j ∧ P.param j (g x) = P.param i x)
    (h' : ∀ x ∈ A, g x ∈ P.core j →
      g' (g x) ∈ P.core i ∧ P.param i (g' (g x)) = P.param j (g x)) :
    EqOn (g' ∘ g) id A := by
  have h1 : EqOn (g' ∘ g) id (A ∩ P.core i) := fun x hx => by
    obtain ⟨a, b⟩ := h x hx.1 hx.2
    obtain ⟨c, d⟩ := h' x hx.1 a
    exact P.injOn i c hx.2 (d.trans b)
  exact h1.of_subset_closure hg continuousOn_id inter_subset_left fun x hx =>
    hA.inter_closure ⟨hx, P.subset_closure i (hAi hx)⟩

/-- A map of the model space given by a smooth map of the vector space. -/
theorem contDiffOn_reading {G : E → E} {A : Set H} {p : H → Prop}
    (h : ∀ x ∈ A, ContDiffWithinAt ℝ ∞ G (range I) (I x) ∧ G (I x) ∈ range I ∧ p x) :
    ContDiffOn ℝ ∞ (I ∘ (fun x => I.symm (G (I x))) ∘ I.symm) (I.symm ⁻¹' A ∩ range I) := by
  refine ContDiffOn.congr (f := G) ?_ ?_
  · rintro _ ⟨hy, x, rfl⟩
    rw [mem_preimage, I.left_inv] at hy
    exact (h x hy).1.mono inter_subset_right
  · rintro _ ⟨hy, x, rfl⟩
    rw [mem_preimage, I.left_inv] at hy
    simp only [Function.comp_apply, I.left_inv]
    exact I.right_inv (h x hy).2.1

/-- **Points glued by smooth maps in both directions.** -/
theorem glued_of_contDiff [T2Space H] {i j : P.Index} {z : P.dom i} {w : P.dom j} {G G' : E → E}
    (hG : P.Carries I i j G z) (hG' : P.Carries I j i G' w) (hzw : G (I z) = I w)
    (hwz : G' (I w) = I z) : P.Glued I ⟨i, z⟩ ⟨j, w⟩ := by
  set g : H → H := fun x => I.symm (G (I x))
  set g' : H → H := fun x => I.symm (G' (I x))
  have hcont : ∀ {F : E → E} {x : H}, ContDiffWithinAt ℝ ∞ F (range I) (I x) →
      ContinuousAt (fun x => I.symm (F (I x))) x := fun {F x} hF =>
    I.continuous_symm.continuousAt.comp (hF.continuousWithinAt.tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨I.continuous.tendsto x, Eventually.of_forall mem_range_self⟩))
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (inter_mem hG ((P.dom i).isOpen.mem_nhds z.2))
  obtain ⟨W, hW, hWo, hwW⟩ := mem_nhds_iff.1 (inter_mem hG' ((P.dom j).isOpen.mem_nhds w.2))
  have hgV : ContinuousOn g V := fun x hx => (hcont (hV hx).1.1).continuousWithinAt
  have hgW : ContinuousOn g' W := fun x hx => (hcont (hW hx).1.1).continuousWithinAt
  set A := V ∩ g ⁻¹' W
  set B := W ∩ g' ⁻¹' V
  have hA : IsOpen A := hgV.isOpen_inter_preimage hVo hWo
  have hB : IsOpen B := hgW.isOpen_inter_preimage hWo hVo
  have hgz : g z = w := by rw [show g z = I.symm (G (I z)) from rfl, hzw, I.left_inv]
  have hgw : g' w = z := by rw [show g' w = I.symm (G' (I w)) from rfl, hwz, I.left_inv]
  have h1 : EqOn (g' ∘ g) id A := eq_of_core hA (fun x hx => (hV hx.1).2)
    (hgW.comp (hgV.mono inter_subset_left) fun x hx => hx.2) (fun x hx => (hV hx.1).1.2.2)
    fun x hx => (hW hx.2).1.2.2
  have h2 : EqOn (g ∘ g') id B := eq_of_core hB (fun x hx => (hW hx.1).2)
    (hgV.comp (hgW.mono inter_subset_left) fun x hx => hx.2) (fun x hx => (hW hx.1).1.2.2)
    fun x hx => (hV hx.2).1.2.2
  have hAB : ∀ x ∈ A, g x ∈ B := fun x hx => ⟨hx.2, by
    rw [mem_preimage, show g' (g x) = x from h1 hx]
    exact hx.1⟩
  have hBA : ∀ x ∈ B, g' x ∈ A := fun x hx => ⟨hx.2, by
    rw [mem_preimage, show g (g' x) = x from h2 hx]
    exact hx.1⟩
  set e : OpenPartialHomeomorph H H :=
    { toFun := g
      invFun := g'
      source := A
      target := B
      map_source' := hAB
      map_target' := hBA
      left_inv' := h1
      right_inv' := h2
      open_source := hA
      open_target := hB
      continuousOn_toFun := hgV.mono inter_subset_left
      continuousOn_invFun := hgW.mono inter_subset_left }
  refine ⟨e, ?_, ⟨hzV, by rw [mem_preimage, hgz]; exact hwW⟩, hgz, fun x hx => (hV hx.1).2,
    fun x hx => (hW hx.1).2, fun x hx => ⟨⟨fun h => ((hV hx.1).1.2.2 h).1, fun h => ?_⟩,
      fun h => ((hV hx.1).1.2.2 h).2⟩⟩
  · exact mem_groupoid_of_pregroupoid.2 ⟨contDiffOn_reading fun x hx => (hV hx.1).1,
      contDiffOn_reading fun x hx => (hW hx.1).1⟩
  · have := ((hW hx.2).1.2.2 h).1
    rwa [show I.symm (G' (I (g x))) = x from h1 hx] at this

/-- Continuous maps on the pieces that are given on the cores by one map agree at glued points. -/
theorem Glued.apply_eq {Z : Type*} [TopologicalSpace Z] [T2Space Z] {F : U → Z}
    {f : P.Index → H → Z} (hf : ∀ i, ContinuousOn (f i) (P.dom i))
    (h : ∀ i, ∀ x ∈ P.dom i, x ∈ P.core i → f i x = F (P.param i x)) {a b : P.Point}
    (hab : P.Glued I a b) : f a.1 a.2 = f b.1 b.2 := by
  obtain ⟨g, -, ha, hgb, hs, ht, hg⟩ := hab
  have h1 : EqOn (f b.1 ∘ g) (f a.1) (g.source ∩ P.core a.1) := fun x hx => by
    obtain ⟨h2, h3⟩ := hg x hx.1
    rw [Function.comp_apply, h _ _ (ht (g.map_source hx.1)) (h2.1 hx.2), h3 hx.2,
      h _ _ (hs hx.1) hx.2]
  have h2 := h1.of_subset_closure ((hf b.1).comp g.continuousOn fun x hx => ht (g.map_source hx))
    ((hf a.1).mono hs) inter_subset_left
    (fun x hx => g.open_source.inter_closure ⟨hx, P.subset_closure a.1 (hs hx)⟩) ha
  rw [Function.comp_apply, hgb] at h2
  exact h2.symm

/-- **A map out of the glued manifold** given on the pieces by continuous maps that on the cores are
one map of the common set. -/
theorem exists_continuous_extension {Z : Type*} [TopologicalSpace Z] [T2Space Z] {F : U → Z}
    {f : P.Index → H → Z} (hf : ∀ i, ContinuousOn (f i) (P.dom i))
    (h : ∀ i, ∀ x ∈ P.dom i, x ∈ P.core i → f i x = F (P.param i x)) :
    ∃ Φ : P.Space I → Z, Continuous Φ ∧ ∀ i (z : P.dom i), Φ (P.incl I i z) = f i z :=
  ⟨Quotient.lift (fun a : P.Point => f a.1 a.2) fun _ _ hab => Glued.apply_eq hf h hab,
    (continuous_sigma fun i => continuousOn_iff_continuous_domRestrict.1 (hf i)).quotient_lift _,
    fun _ _ => rfl⟩

/-- **The Hausdorff property.**  It is enough that points of two pieces are glued if they are limits
of the same points of the cores. -/
theorem t2Space_of_glued [T2Space H]
    (h : ∀ (i j : P.Index) (z : P.dom i) (w : P.dom j),
      (map (P.param i) (𝓝[P.core i] z) ⊓ map (P.param j) (𝓝[P.core j] w)).NeBot →
        P.Glued I ⟨i, z⟩ ⟨j, w⟩) : T2Space (P.Space I) := by
  refine t2_iff_nhds.2 fun {x y} hxy => ?_
  obtain ⟨i, z, rfl⟩ := exists_incl_eq x
  obtain ⟨j, w, rfl⟩ := exists_incl_eq y
  refine incl_eq_incl_iff.2 (h i j z w (inf_neBot_iff.2 fun {S} hS {T} hT => ?_))
  obtain ⟨V, hV, hzV, hVS⟩ := mem_nhdsWithin.1 (mem_map.1 hS)
  obtain ⟨W, hW, hwW, hWT⟩ := mem_nhdsWithin.1 (mem_map.1 hT)
  have hz : P.incl I i '' (Subtype.val ⁻¹' V) ∈ 𝓝 (P.incl I i z) :=
    (isOpenMap_incl i _ (hV.preimage continuous_subtype_val)).mem_nhds (mem_image_of_mem _ hzV)
  have hw : IsOpen (P.incl I j '' (Subtype.val ⁻¹' W)) :=
    isOpenMap_incl j _ (hW.preimage continuous_subtype_val)
  obtain ⟨_, ⟨a, haV, rfl⟩, haW⟩ :=
    (inf_neBot_iff.1 hxy) hz (hw.mem_nhds (mem_image_of_mem _ hwW))
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 (hw.preimage (continuous_incl (I := I) i))
  have haO : (a : H) ∈ V ∩ O ∩ P.dom i := ⟨⟨haV, by
    rw [← mem_preimage, hOeq]
    exact haW⟩, a.2⟩
  obtain ⟨x, ⟨⟨hxV, hxO⟩, hxi⟩, hxc⟩ := mem_closure_iff.1 (P.subset_closure i a.2) _
    ((hV.inter hO).inter (P.dom i).isOpen) haO
  have hx : (⟨x, hxi⟩ : P.dom i) ∈ P.incl I i ⁻¹' (P.incl I j '' (Subtype.val ⁻¹' W)) := by
    rw [← hOeq]
    exact hxO
  obtain ⟨y, hyW, hyx⟩ := hx
  obtain ⟨g, -, hxg, hgx, -, -, hg⟩ := incl_eq_incl_iff.1 hyx.symm
  obtain ⟨h1, h2⟩ := hg x hxg
  refine ⟨P.param i x, hVS ⟨hxV, hxc⟩, ?_⟩
  rw [← h2 hxc]
  exact hWT ⟨by rw [show g x = y from hgx]; exact hyW, h1.1 hxc⟩

end Manifold.GluingPieces
