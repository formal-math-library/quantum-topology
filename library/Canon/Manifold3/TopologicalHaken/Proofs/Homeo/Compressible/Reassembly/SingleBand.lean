/-
The core of one band of a system of discs.
-/
import Canon.Lemmas.LowDimensionalTopology.EdgeSlides
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.BuiltPlanes
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.DropBand

/-!
# The core of one band

Leaving out one band gives a manifold with boundary that holds the core and the other bands.  In
it labels linked by the other pairs are seen in one component of the boundary, at points away from
all bands of height two.

## Main definitions and results

* `LowDimensionalTopology.DiscSystem.single`, `isTopologicalManifoldWithBoundary_single_core`.
* `LowDimensionalTopology.Blueprint.exists_point_off_bands`.
* `LowDimensionalTopology.Blueprint.mem_connectedComponentIn_of_linked`.
-/

open Set Metric Topology Function
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

/-- A chart is carried by two open embeddings of one neighbourhood. -/
theorem exists_chart_of_isOpenEmbedding {A M N H : Type*} [TopologicalSpace A] [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace H] {f : A → M} {g : A → N} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (a : A) {e : OpenPartialHomeomorph N H} (he : g a ∈ e.source) :
    ∃ e' : OpenPartialHomeomorph M H, f a ∈ e'.source := by
  have : Nonempty A := ⟨a⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans ((hg.toOpenPartialHomeomorph g).trans e),
    ⟨a, mem_univ _, rfl⟩, mem_univ _, ?_⟩
  show g ((hf.toOpenPartialHomeomorph f).symm (f a)) ∈ e.source
  rwa [hf.toOpenPartialHomeomorph_left_inv]

namespace DiscSystem

variable {X : Type} [TopologicalSpace X] (D : DiscSystem X)

/-- The system of one band. -/
abbrev single (i : Fin D.num) : DiscSystem X :=
  D.restrict (fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim _ _)

/-- The core lies in the core of one band. -/
theorem core_subset_single_core (i : Fin D.num) : D.core ⊆ (D.single i).core := by
  rintro x hx ⟨p, hp, rfl⟩
  exact hx ⟨(i, p.2), hp, rfl⟩

/-- The other bands lie in the core of one band. -/
theorem band_mem_single_core {i k : Fin D.num} (hk : k ≠ i) (z : Disc) (t : ℝ) :
    D.band (k, z, t) ∈ (D.single i).core := by
  rintro ⟨p, -, hp⟩
  exact hk (congrArg Prod.fst (D.isOpenEmbedding.injective hp)).symm

/-- A closed band of given height of some of the bands is closed. -/
theorem isClosed_band_image [T2Space X] (s : Set (Fin D.num)) (r : ℝ) :
    IsClosed (D.band '' {p | p.1 ∈ s ∧ |p.2.2| ≤ r}) := by
  refine ((isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc (a := -r) (b := r))))
    |>.of_isClosed_subset ((isClosed_discrete s).preimage continuous_fst |>.inter
      (isClosed_le (f := fun p : Fin D.num × Disc × ℝ => |p.2.2|) (by fun_prop) continuous_const))
    (fun p hp => ?_)
    |>.image D.isOpenEmbedding.continuous).isClosed
  exact ⟨trivial, trivial, abs_le.1 hp.2⟩

/-- **The core of one band is a manifold with boundary.** -/
theorem isTopologicalManifoldWithBoundary_single_core
    (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hD : IsTopologicalManifoldWithBoundary 3 D.core) (i : Fin D.num) :
    IsTopologicalManifoldWithBoundary 3 (D.single i).core := by
  have := hX.t2Space
  have := hX.secondCountable
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  by_cases hx : (x : X) ∈ D.band '' {p | p.1 ∈ ({i} : Set (Fin D.num)) ∧ |p.2.2| ≤ 1}
  · -- near an end the core of one band is the core
    obtain ⟨⟨k, z, t⟩, ⟨hk : k = i, ht⟩, hxp⟩ := hx
    subst hk
    set C := D.band '' {p | p.1 ∈ ({k} : Set (Fin D.num))ᶜ ∧ |p.2.2| ≤ 1}
    have hC : IsClosed C := D.isClosed_band_image _ _
    let A : Set (D.single k).core := Subtype.val ⁻¹' Cᶜ
    have hA : IsOpen A := hC.isOpen_compl.preimage continuous_subtype_val
    have hAcore : ∀ a : A, (a.1 : X) ∈ D.core := by
      rintro ⟨⟨y, hy⟩, hyC⟩ ⟨⟨l, w, s⟩, hs, rfl : D.band (l, w, s) = y⟩
      by_cases hl : l = k
      · subst hl
        exact hy ⟨((0 : Fin 1), w, s), hs, rfl⟩
      · exact hyC ⟨(l, w, s), ⟨hl, (show |s| < 1 from hs).le⟩, rfl⟩
    let g : A → D.core := fun a => ⟨a.1, hAcore a⟩
    have hg : IsOpenEmbedding g := by
      refine ⟨IsEmbedding.of_comp (f := g) (g := Subtype.val) (by fun_prop) continuous_subtype_val
        (show IsEmbedding fun a : A => (a.1 : X) from
          IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal), ?_⟩
      have h : range g = Subtype.val ⁻¹' Cᶜ := by
        ext y
        exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2,
          fun hy => ⟨⟨⟨y, D.core_subset_single_core k y.2⟩, hy⟩, rfl⟩⟩
      exact h ▸ hC.isOpen_compl.preimage continuous_subtype_val
    have hxA : x ∈ A := by
      rintro ⟨q, hq, hqe⟩
      exact hq.1 (congrArg Prod.fst (D.isOpenEmbedding.injective (hqe.trans hxp.symm)))
    obtain ⟨e, he⟩ := hD.exists_chart (g ⟨x, hxA⟩)
    exact exists_chart_of_isOpenEmbedding hA.isOpenEmbedding_subtypeVal hg ⟨x, hxA⟩ he
  · -- away from it it is the space
    set C := D.band '' {p | p.1 ∈ ({i} : Set (Fin D.num)) ∧ |p.2.2| ≤ 1}
    have hC : IsClosed C := D.isClosed_band_image _ _
    let A : Set (D.single i).core := Subtype.val ⁻¹' Cᶜ
    have hA : IsOpen A := hC.isOpen_compl.preimage continuous_subtype_val
    have hg : IsOpenEmbedding fun a : A => (a.1 : X) := by
      refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
      have h : range (fun a : A => (a.1 : X)) = Cᶜ := by
        ext y
        refine ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hy => ⟨⟨⟨y, ?_⟩, hy⟩, rfl⟩⟩
        rintro ⟨p, hp, rfl⟩
        exact hy ⟨(i, p.2), ⟨rfl, (show |p.2.2| < 1 from hp).le⟩, rfl⟩
      exact h ▸ hC.isOpen_compl
    obtain ⟨e, he⟩ := hX.exists_chart (x : X)
    exact exists_chart_of_isOpenEmbedding hA.isOpenEmbedding_subtypeVal hg ⟨x, hx⟩ he

end DiscSystem

namespace Blueprint

open EdgeSlides (Linked)

variable {X K V ι : Type} [TopologicalSpace X] [TopologicalSpace K] [Finite V]
  {P : Blueprint K V ι} {D : DiscSystem X} {φ : K ≃ₜ D.core}
  (hX : IsTopologicalManifoldWithBoundary 3 X)

/-- The points read at a label that are off the closed ends. -/
def labelPart (P : Blueprint K V ι) (D : DiscSystem X) (φ : K ≃ₜ D.core) (w : V) : Set X :=
  (fun x => (φ x : X)) '' P.vert w \ D.ends

omit [Finite V] in
include hX in
/-- A point off the ends of a label is in the old boundary. -/
theorem labelPart_subset_boundary (hP : P.IsProper) (w : V) :
    labelPart P D φ w ⊆ manifoldBoundary 3 X := by
  rintro _ ⟨⟨x, hx, rfl⟩, hne⟩
  have hb : φ x ∈ manifoldBoundary 3 D.core := by
    rw [← Canon.image_manifoldBoundary φ]
    exact mem_image_of_mem _ (hP.isColouring.iUnion_eq.le (mem_iUnion.2 ⟨w, hx⟩))
  exact ((D.mem_manifoldBoundary_core_iff hX).1 hb).resolve_right hne

include hX in
/-- The points of a label off the ends are connected. -/
theorem isPreconnected_labelPart (hP : P.IsProper) {g : Fin D.num → V × V}
    (hends : ∀ (k : D.Side) (z : Disc), ∃ x ∈ P.vert (if k.2 then (g k.1).1 else (g k.1).2),
      (φ x : X) = D.band (k.1, z, DiscSystem.height k.2)) (w : V) :
    IsPreconnected (labelPart P D φ w) := by
  classical
  have := hP.isManifold.t2Space
  have hvc : IsPreconnected (Subtype.val ⁻¹' P.vert w : Set (manifoldBoundary 3 K)) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset]
    · exact (hP.isConnected w).isPreconnected
    · rw [Subtype.range_coe, ← hP.isColouring.iUnion_eq]
      exact subset_iUnion P.vert w
  have hdiff := isPreconnected_diff_discs hvc (Finset.univ : Finset D.Side)
    (fun k => D.isOpenEmbedding_corePlane hX φ k)
    (fun k l ⟨x, ⟨a, ha⟩, b, hb⟩ => D.eq_of_corePlane_eq hX φ (ha.trans hb.symm))
    fun k _ => by
      have hsub := hP.range_corePlane_subset D hX φ (hends k)
      by_cases hk : (if k.2 then (g k.1).1 else (g k.1).2) = w
      · exact Or.inl (hk ▸ hsub)
      · exact Or.inr (disjoint_left.2 fun x hx hx' =>
          disjoint_left.1 (hP.isColouring.disjoint hk) (hsub hx) hx')
  convert hdiff.image (fun x => (φ (x : K) : X)) (by fun_prop) using 1
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hne⟩
    refine ⟨⟨x, hP.isColouring.iUnion_eq.le (mem_iUnion.2 ⟨w, hx⟩)⟩, ⟨hx, fun hmem => hne ?_⟩,
      rfl⟩
    simp only [mem_iUnion] at hmem
    obtain ⟨k, -, z, hz, hze⟩ := hmem
    refine ⟨(k.1, ⟨z, hz⟩, DiscSystem.height k.2), DiscSystem.abs_height _, ?_⟩
    rw [← D.coe_apply_corePlane hX φ k (mem_closedBall_zero_iff.1 hz), hze]
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, fun ⟨⟨i, z, t⟩, ht, hte⟩ => hd ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b, t = DiscSystem.height b := by
      rcases (abs_eq zero_le_one).1 ht with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ (i, b))) ⟨z, z.2, Subtype.ext
      (φ.injective (Subtype.ext ?_))⟩
    exact (D.coe_apply_corePlane hX φ (i, b) (mem_closedBall_zero_iff.1 z.2)).trans hte

include hX in
/-- **A point of a label off all bands of height two.** -/
theorem exists_point_off_bands (hP : P.IsProper) {g : Fin D.num → V × V}
    (hends : ∀ (k : D.Side) (z : Disc), ∃ x ∈ P.vert (if k.2 then (g k.1).1 else (g k.1).2),
      (φ x : X) = D.band (k.1, z, DiscSystem.height k.2)) (w : V) :
    ∃ y ∈ labelPart P D φ w, y ∉ D.band '' {p | |p.2.2| ≤ 2} := by
  by_cases hw : ∃ k : D.Side, (if k.2 then (g k.1).1 else (g k.1).2) = w
  · obtain ⟨k, rfl⟩ := hw
    refine ⟨_, ⟨⟨_, hP.range_corePlane_subset D hX φ (hends k) ⟨5, rfl⟩, rfl⟩, ?_⟩,
      ?_⟩ <;>
      rintro ⟨q, hq, hqe⟩ <;>
      replace hqe : D.band q = D.band (D.endCoord k.1 k.2 5) :=
        hqe.trans (congrArg Subtype.val (D.apply_corePlane hX φ k 5)) <;>
      have h := congrArg (fun p : Fin D.num × Disc × ℝ => |p.2.2|)
        (D.isOpenEmbedding.injective hqe) <;>
      simp [DiscSystem.endCoord, abs_mul, DiscSystem.abs_height] at h hq <;>
      rw [h] at hq <;> norm_num at hq
  · push Not at hw
    obtain ⟨x, hx⟩ := (hP.isConnected w).nonempty
    have hnot : (φ x : X) ∉ D.band '' {p | |p.2.2| ≤ 2} := by
      rintro ⟨⟨i, z, t⟩, -, hte⟩
      have h1 : 1 ≤ |t| := D.band_mem_core_iff.1 (hte ▸ (φ x).2)
      have hb : φ x ∈ manifoldBoundary 3 D.core := by
        rw [← Canon.image_manifoldBoundary φ]
        exact mem_image_of_mem _ (hP.isColouring.iUnion_eq.le (mem_iUnion.2 ⟨w, hx⟩))
      obtain ⟨b, hb0⟩ : ∃ b, 0 < DiscSystem.height b * t := by
        rcases le_or_gt 0 t with h0 | h0
        · rw [abs_of_nonneg h0] at h1
          exact ⟨true, by simp [DiscSystem.height]; linarith⟩
        · exact ⟨false, by simp [DiscSystem.height]; linarith⟩
      have hmem : (⟨φ x, hb⟩ : manifoldBoundary 3 D.core) ∈ range (D.endPlane hX i b) := by
        rw [D.range_endPlane hX i b]
        exact ⟨(i, z, t), ⟨rfl, hb0⟩, hte⟩
      obtain ⟨a, ha⟩ := hmem
      have hxa : (D.corePlane hX φ (i, b) a : K) = x := φ.injective
        ((D.apply_corePlane hX φ (i, b) a).trans (congrArg Subtype.val ha))
      have hxw := hP.range_corePlane_subset D hX φ (hends (i, b)) ⟨a, rfl⟩
      rw [mem_preimage, hxa] at hxw
      exact disjoint_left.1 (hP.isColouring.disjoint (hw (i, b))) hxw hx
    exact ⟨_, ⟨⟨x, hx, rfl⟩, fun ⟨q, hq, hqe⟩ =>
      hnot ⟨q, (show |q.2.2| ≤ 2 by rw [show |q.2.2| = 1 from hq]; norm_num), hqe⟩⟩, hnot⟩

omit [Finite V] in
include hX in
/-- The points of a label off the ends are in the boundary of the core of one band. -/
theorem labelPart_subset_single (hP : P.IsProper) (i : Fin D.num) (w : V) :
    ∀ y ∈ labelPart P D φ w, ∃ h : y ∈ (D.single i).core,
      (⟨y, h⟩ : (D.single i).core) ∈ manifoldBoundary 3 (D.single i).core := fun y hy => by
  have hb := labelPart_subset_boundary hX hP w hy
  obtain ⟨⟨x, -, hxy⟩, -⟩ := hy
  exact ⟨hxy ▸ D.core_subset_single_core i (φ x).2,
    ((D.single i).mem_manifoldBoundary_core_iff hX).2 (Or.inl hb)⟩

include hX in
/-- **Linked labels meet one component of the boundary of the core of one band.** -/
theorem mem_connectedComponentIn_of_linked (hP : P.IsProper) {g : Fin D.num → V × V}
    (hends : ∀ (k : D.Side) (z : Disc), ∃ x ∈ P.vert (if k.2 then (g k.1).1 else (g k.1).2),
      (φ x : X) = D.band (k.1, z, DiscSystem.height k.2))
    {i : Fin D.num} {G : Multiset (V × V)} (hG : ∀ e ∈ G, ∃ k, k ≠ i ∧ g k = e) {a b : V}
    (hab : Linked G a b) {y y' : manifoldBoundary 3 (D.single i).core}
    (hy : ((y : (D.single i).core) : X) ∈ labelPart P D φ a)
    (hy' : ((y' : (D.single i).core) : X) ∈ labelPart P D φ b) :
    connectedComponent y = connectedComponent y' := by
  let v : manifoldBoundary 3 (D.single i).core → X := fun y => ((y : (D.single i).core) : X)
  have hv : IsInducing v := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hlift : ∀ {S : Set X}, IsPreconnected S →
      (∀ y ∈ S, ∃ h : y ∈ (D.single i).core,
        (⟨y, h⟩ : (D.single i).core) ∈ manifoldBoundary 3 (D.single i).core) →
      ∀ {y y'}, v y ∈ S → v y' ∈ S → connectedComponent y = connectedComponent y' := by
    intro S hS hsub y y' hy hy'
    have hpre : IsPreconnected (v ⁻¹' S) := by
      refine hv.isPreconnected_image.1 ?_
      rwa [image_preimage_eq_of_subset fun s hs => ?_]
      obtain ⟨h1, h2⟩ := hsub s hs
      exact ⟨⟨⟨s, h1⟩, h2⟩, rfl⟩
    exact connectedComponent_eq (hpre.subset_connectedComponent hy hy')
  suffices ∀ y y' : manifoldBoundary 3 (D.single i).core, v y ∈ labelPart P D φ a →
      v y' ∈ labelPart P D φ b → connectedComponent y = connectedComponent y' from
    this y y' hy hy'
  clear hy hy' y y'
  induction hab with
  | refl x =>
    exact fun y y' => hlift (isPreconnected_labelPart hX hP hends x)
      (labelPart_subset_single hX hP i x)
  | symm x y _ ih => exact fun p p' hp hp' => (ih p' p hp' hp).symm
  | trans x y z _ _ ih ih' =>
    intro p p' hp hp'
    obtain ⟨m, hm, -⟩ := exists_point_off_bands hX hP hends y
    obtain ⟨h1, h2⟩ := labelPart_subset_single hX hP i y m hm
    exact (ih p ⟨⟨m, h1⟩, h2⟩ hp hm).trans (ih' _ p' hm hp')
  | rel x y hxy =>
    obtain ⟨k, hk, hkg⟩ := hG _ hxy
    intro p p' hp hp'
    -- the rim of the band joins the two labels
    let rim : Set X := range fun t : ℝ => D.band (k, DiscSystem.rimPoint, t)
    have hrimc : IsPreconnected rim :=
      isPreconnected_range (D.isOpenEmbedding.continuous.comp (by fun_prop))
    have hrim : ∀ s ∈ rim, ∃ h : s ∈ (D.single i).core,
        (⟨s, h⟩ : (D.single i).core) ∈ manifoldBoundary 3 (D.single i).core := by
      rintro _ ⟨t, rfl⟩
      exact ⟨D.band_mem_single_core hk _ _, ((D.single i).mem_manifoldBoundary_core_iff hX).2
        (Or.inl ((D.band_mem_boundary _).2 (by simp [DiscSystem.rimPoint])))⟩
    have hfar : ∀ s : Bool, D.band (k, DiscSystem.rimPoint, DiscSystem.height s * 5) ∈
        labelPart P D φ (if s then x else y) := fun s => by
      have hval : (φ (D.corePlane hX φ (k, s) 5) : X) =
          D.band (k, DiscSystem.rimPoint, DiscSystem.height s * 5) := by
        rw [D.apply_corePlane hX φ (k, s) 5]
        show D.band (D.endCoord k s 5) = _
        refine congrArg D.band (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_)) <;>
          norm_num [DiscSystem.endCoord, clampDisc, DiscSystem.rimPoint]
      have hsub := hP.range_corePlane_subset D hX φ (hends (k, s))
      simp only [hkg] at hsub
      refine ⟨⟨_, hsub ⟨5, rfl⟩, hval⟩, fun ⟨q, hq, hqe⟩ => ?_⟩
      have h := congrArg (fun p : Fin D.num × Disc × ℝ => |p.2.2|)
        (D.isOpenEmbedding.injective hqe)
      simp [abs_mul, DiscSystem.abs_height] at h hq
      rw [h] at hq
      norm_num at hq
    obtain ⟨h1, h2⟩ := hrim _ ⟨DiscSystem.height true * 5, rfl⟩
    obtain ⟨h3, h4⟩ := hrim _ ⟨DiscSystem.height false * 5, rfl⟩
    exact ((hlift (isPreconnected_labelPart hX hP hends x) (labelPart_subset_single hX hP i x)
      (y' := ⟨⟨_, h1⟩, h2⟩) hp (hfar true)).trans (hlift hrimc hrim (y' := ⟨⟨_, h3⟩, h4⟩)
        ⟨_, rfl⟩ ⟨_, rfl⟩)).trans (hlift (isPreconnected_labelPart hX hP hends y)
          (labelPart_subset_single hX hP i y) (hfar false) hp')

end Blueprint

end LowDimensionalTopology

end
