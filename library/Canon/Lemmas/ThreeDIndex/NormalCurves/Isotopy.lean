/-
Curves in normal position with equally many arcs at every corner are isotopic as sets.
-/
import Canon.Lemmas.NormalSurface.Skeleton.FaceIsotopy
import Canon.Lemmas.SpineCalculus.TruncatedSpace
import Canon.Lemmas.ThreeDIndex.NormalCurves.Curves

/-!
# Isotopies of the boundary from isotopies of its triangles

Maps of the truncation triangles that agree on glued sides give a map of the boundary of an ideal
triangulation.  If two families of curves in normal position cut off every corner equally often,
then an isotopy of the boundary that keeps all triangles and sides carries the union of the one
family onto that of the other.

## Main results

* `TuraevViro.GluedTetrahedra.exists_isSurfaceIsotopy`: isotopies of the triangles descend.
* `TuraevViro.GluedTetrahedra.NormalCurves.exists_isotopy_union`: equally many arcs.
-/

noncomputable section

open Set Equiv NormalSurface SpineCalculus

/-- The arcs of a layout miss the corners. -/
theorem NormalSurface.IsArcLayout.cornerPoint_notMem {a : Fin 4} {n : Fin 4 → ℕ}
    {L : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))} (h : IsArcLayout a n L) (v : Fin 4) :
    cornerPoint v ∉ layoutUnion n L := fun hv => by
  obtain ⟨b, i, hi, hv⟩ := mem_layoutUnion.1 hv
  have hA := h.isCornerArc b i hi
  have hva := hA.subset_faceSet hv
  obtain ⟨F, -, hF0, hFb, hFpos⟩ := hA.exists_side
  rcases eq_or_ne v b with rfl | hvb
  · exact hFb.ne ((hF0 _ hva).2 hv)
  · refine (hFpos _ hva ?_).ne' ((hF0 _ hva).2 hv)
    simp [cornerPoint_apply, Pi.single_eq_of_ne hvb.symm]

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Maps `φ t a` of the triangles, in the coordinates of the faces, agree on glued sides. -/
def IsSideCompatible (φ : T.Tet → Fin 4 → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) : Prop :=
  ∀ t a b (x : stdSimplex ℝ (Fin 4)), a ≠ b → x ∈ faceSet a → (x : Fin 4 → ℝ) b = 0 →
    φ (T.neighbourSide t b).1 (T.gluingPerm t b a) (permPoint (T.gluingPerm t b) x) =
      permPoint (T.gluingPerm t b) (φ t a x)

/-- **Compatible maps of the triangles descend to the surface.** -/
theorem IsSideCompatible.triangleChart_eq
    {φ : T.Tet → Fin 4 → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} (h : IsSideCompatible φ)
    (hφ : ∀ t a, ∀ x ∈ faceSet a, ∀ i, (x : Fin 4 → ℝ) i = 0 → (φ t a x : Fin 4 → ℝ) i = 0)
    {t t' : T.Tet} {a a' : Fin 4} {x y : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet a)
    (hy : y ∈ faceSet a') (hxy : T.triangleChart t a x = T.triangleChart t' a' y) :
    T.triangleChart t a (φ t a x) = T.triangleChart t' a' (φ t' a' y) := by
  choose r hr hrc using fun a => exists_cutPoint_eq (a := a)
  have hrx : ∀ a, ∀ x ∈ faceSet a, r a (cutPoint a x) = x := fun a x hx =>
    injOn_cutPoint a (hr _ _) hx (hrc _ _)
  have key := eq_of_surfaceMap_eq (T := T) (fun p => T.triangleChart p.1.1 p.1.2
    (φ p.1.1 p.1.2 (r p.1.2 p.2))) (fun f a u v ha h0 hv => ?_) hxy
  · simpa only [hrx _ _ hx, hrx _ _ hy] using key
  · set x := r a u with hx
    have hxa : x ∈ faceSet a := hr _ _
    have hux : cutPoint a x = u := hrc _ _
    set t := (T.side (f, false)).1
    set b := (T.side (f, false)).2
    have hxb : (x : Fin 4 → ℝ) b = 0 := by
      rw [← hux, cutPoint_apply hxa ha.symm] at h0
      linarith
    have hg := h t a b x ha hxa hxb
    have hglue := triangleChart_glue (T := T) (t := t) (x := φ t a x) ha (hφ t a x hxa a hxa)
      (hφ t a x hxa b hxb)
    rw [neighbourSide_side_false, gluingPerm_side_false] at hg hglue
    have hyv : r (T.perm f a) v = permPoint (T.perm f) x := by
      refine injOn_cutPoint _ (hr _ _) ((permPoint_mem_faceSet_iff _ _ _).2 hxa) ?_
      rw [hrc]
      exact Subtype.ext (hv.trans ((congrArg (fun w => w.1 ∘ (T.perm f).symm) hux.symm).trans
        (cutPoint_permPoint _ a x).symm))
    show _ = T.triangleChart _ _ (φ _ _ (r (T.perm f a) v))
    rw [hyv, hg]
    exact hglue.symm

/-- When all vertices are ideal, every point of the surface lies in a triangle. -/
theorem exists_triangleChart_eq (hI : ∀ t a, T.ideal t a) (y : T.truncationSurface) :
    ∃ t a, ∃ x ∈ faceSet a, T.triangleChart t a x = y := by
  obtain ⟨⟨⟨t, a⟩, u⟩, hu⟩ := (range_surfaceMap hI).superset y.2
  obtain ⟨x, hx, rfl⟩ := exists_cutPoint_eq u
  exact ⟨t, a, x, hx, hu⟩

/-- **Isotopies of the triangles that agree on glued sides descend to the surface.** -/
theorem exists_isSurfaceIsotopy (hI : ∀ t a, T.ideal t a)
    (H : T.Tet → Fin 4 → unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4))
    (hH : ∀ t a s, IsFaceMap a (H t a s))
    (hc : ∀ t a, ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => H t a p.1 p.2)
      (univ ×ˢ faceSet a))
    (h0 : ∀ t a, ∀ x ∈ faceSet a, H t a 0 x = x)
    (hs : ∀ s, IsSideCompatible fun t a => H t a s) :
    ∃ Φ : C(unitInterval × T.truncationSurface, T.truncationSurface),
      NormalCurves.IsSurfaceIsotopy Φ ∧ ∀ s t a, ∀ x ∈ faceSet a, ∀ y : T.truncationSurface,
        (y : M) = T.triangleChart t a x → (Φ (s, y) : M) = T.triangleChart t a (H t a s x) := by
  have := SpineCalculus.t2Space T
  have hcomp (a : Fin 4) : CompactSpace (faceSet a) := isCompact_iff_compactSpace.1
    (isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const).isCompact
  have hzero : ∀ s t a, ∀ x ∈ faceSet a, ∀ i, (x : Fin 4 → ℝ) i = 0 →
      (H t a s x : Fin 4 → ℝ) i = 0 := fun s t a x hx i => ((hH t a s).apply_eq_zero_iff x hx i).2
  have hmem : ∀ t a x, T.triangleChart t a x ∈ T.truncationSurface := fun t a x =>
    surfaceMap_mem _ (hI t a)
  let D := Σ z : T.Tet × Fin 4, faceSet z.2
  let q : C(D, T.truncationSurface) :=
    ⟨fun p => ⟨T.triangleChart p.1.1 p.1.2 p.2, hmem _ _ _⟩, (continuous_sigma fun z =>
      (T.triangleChart z.1 z.2).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨t, a, x, hx, h⟩ := exists_triangleChart_eq hI y
    exact ⟨⟨(t, a), x, hx⟩, Subtype.ext h⟩
  let Q : C(unitInterval × D, unitInterval × T.truncationSurface) := (ContinuousMap.id _).prodMap q
  have hQ : Topology.IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous
    (Function.surjective_id.prodMap hqs)
  let G : C(unitInterval × D, T.truncationSurface) :=
    ⟨fun p => ⟨T.triangleChart p.2.1.1 p.2.1.2 (H p.2.1.1 p.2.1.2 p.1 p.2.2), hmem _ _ _⟩, by
      refine Continuous.subtype_mk ?_ _
      rw [← (Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)).comp_continuous_iff']
      refine continuous_sigma fun z => (T.triangleChart z.1 z.2).continuous.comp ?_
      exact (hc z.1 z.2).comp_continuous
        (f := fun p : faceSet z.2 × unitInterval => (p.2, (p.1 : stdSimplex ℝ (Fin 4))))
        (by fun_prop) fun p => ⟨mem_univ _, p.1.2⟩⟩
  have hG : Function.FactorsThrough G Q := by
    rintro ⟨s, ⟨t, a⟩, x⟩ ⟨s', ⟨t', a'⟩, y⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    exact Subtype.ext ((hs s).triangleChart_eq (hzero s) x.2 y.2 (congrArg Subtype.val h))
  have hval : ∀ s t a, ∀ x ∈ faceSet a, ∀ y : T.truncationSurface,
      (y : M) = T.triangleChart t a x → (hQ.lift G hG (s, y) : M) =
        T.triangleChart t a (H t a s x) := fun s t a x hx y hy => by
    have h := DFunLike.congr_fun (hQ.lift_comp G hG) (s, ⟨(t, a), x, hx⟩)
    exact (congrArg (fun z => (hQ.lift G hG (s, z) : M)) (Subtype.ext hy)).trans
      (congrArg Subtype.val h)
  let K (s : unitInterval) (t : T.Tet) (a : Fin 4) : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) :=
    Function.invFunOn (H t a s) (faceSet a)
  have hK : ∀ s t a, ∀ x ∈ faceSet a, K s t a x ∈ faceSet a ∧ H t a s (K s t a x) = x :=
    fun s t a x hx => ⟨Function.invFunOn_mem ((hH t a s).bijOn.surjOn hx),
      Function.invFunOn_eq ((hH t a s).bijOn.surjOn hx)⟩
  have hK0 : ∀ s t a, ∀ x ∈ faceSet a, ∀ i, (x : Fin 4 → ℝ) i = 0 →
      (K s t a x : Fin 4 → ℝ) i = 0 := fun s t a x hx i hi => by
    obtain ⟨h1, h2⟩ := hK s t a x hx
    rwa [← (hH t a s).apply_eq_zero_iff _ h1, h2]
  have hKH : ∀ s t a, ∀ x ∈ faceSet a, K s t a (H t a s x) = x := fun s t a x hx => by
    have h := hK s t a _ ((hH t a s).bijOn.mapsTo hx)
    exact (hH t a s).bijOn.injOn h.1 hx h.2
  have hKs : ∀ s, IsSideCompatible (K s) := fun s t a b x hab hx hb => by
    obtain ⟨h1, h2⟩ := hK s t a x hx
    have h3 := hs s t a b _ hab h1 (hK0 s t a x hx b hb)
    dsimp only at h3
    rw [h2] at h3
    rw [← h3]
    exact hKH _ _ _ _ ((permPoint_mem_faceSet_iff _ _ _).2 h1)
  refine ⟨hQ.lift G hG, ⟨fun y => ?_, fun s => ⟨fun y y' h => ?_, fun y => ?_⟩, fun t a =>
    ⟨H t a, hH t a, h0 t a, hc t a, fun s => hval s t a⟩⟩, hval⟩
  · obtain ⟨t, a, x, hx, h⟩ := exists_triangleChart_eq hI y
    exact Subtype.ext ((hval 0 t a x hx y h.symm).trans (by rw [h0 t a x hx, h]))
  · obtain ⟨t, a, x, hx, hy⟩ := exists_triangleChart_eq hI y
    obtain ⟨t', a', x', hx', hy'⟩ := exists_triangleChart_eq hI y'
    have h1 := congrArg Subtype.val h
    rw [hval s t a x hx y hy.symm, hval s t' a' x' hx' y' hy'.symm] at h1
    have h2 := (hKs s).triangleChart_eq (hK0 s) ((hH t a s).bijOn.mapsTo hx)
      ((hH t' a' s).bijOn.mapsTo hx') h1
    rw [hKH s t a x hx, hKH s t' a' x' hx'] at h2
    exact Subtype.ext (hy.symm.trans (h2.trans hy'))
  · obtain ⟨t, a, x, hx, hy⟩ := exists_triangleChart_eq hI y
    obtain ⟨h1, h2⟩ := hK s t a x hx
    refine ⟨⟨_, hmem t a (K s t a x)⟩, Subtype.ext ?_⟩
    rw [hval s t a _ h1 _ rfl, h2, hy]

namespace NormalCurves

variable (c c' : T.NormalCurves)

/-- **Curves with equally many arcs at every corner are isotopic as sets.** -/
theorem exists_isotopy_union (hI : ∀ t a, T.ideal t a)
    (h : ∀ t a, ∃ n L L', IsArcLayout a n L ∧ layoutUnion n L = c.part t a ∧
      IsArcLayout a n L' ∧ layoutUnion n L' = c'.part t a) :
    ∃ Φ : C(unitInterval × T.truncationSurface, T.truncationSurface), IsSurfaceIsotopy Φ ∧
      ∀ x : T.truncationSurface,
        (∃ i z, (Φ (1, x) : M) = c'.curve i z) ↔ ∃ i z, (x : M) = c.curve i z := by
  have hex (t : T.Tet) (a : Fin 4) : ∃ H : unitInterval → stdSimplex ℝ (Fin 4) →
      stdSimplex ℝ (Fin 4), IsFaceFamily a
        (fun s : unitInterval => skeletonMap (c.part t a) (c'.part t a) (s : ℝ)) H ∧
          (∀ x ∈ faceSet a, H 0 x = x) ∧
            H 1 '' (c.part t a ∩ faceSet a) = c'.part t a ∩ faceSet a := by
    obtain ⟨n, L, L', hL, hu, hL', hu'⟩ := h t a
    exact exists_faceIsotopy hL hL' (hu.trans (inter_eq_self_of_subset_left fun x hx => hx.1).symm)
      (hu'.trans (inter_eq_self_of_subset_left fun x hx => hx.1).symm)
      (fun v => hu ▸ hL.cornerPoint_notMem v) fun v => hu' ▸ hL'.cornerPoint_notMem v
  choose H hH hH0 hH1 using hex
  obtain ⟨Φ, hΦ, hval⟩ := exists_isSurfaceIsotopy hI H (fun t a s => (hH t a).isFaceMap s)
    (fun t a => (hH t a).continuousOn) hH0 fun s t a b x hab hx hb => by
      obtain ⟨p, q, hpq, hpa, hqa, hpb, hqb, hall⟩ := (by decide : ∀ a b : Fin 4, a ≠ b →
        ∃ p q, p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ p ≠ b ∧ q ≠ b ∧ ∀ i, i ≠ p → i ≠ q → i = a ∨ i = b) a b hab
      have hxe : x ∈ edgeOf p q := fun i hip hiq => by
        obtain rfl | rfl := hall i hip hiq
        exacts [hx, hb]
      have hxa : x ∈ faceBoundary a := ⟨hx, b, hab.symm, hb⟩
      refine ((hH _ _).eqOn s ((permPoint_mem_faceBoundary_iff _ x a).2 hxa)).trans
        (Eq.trans ?_ (congrArg (permPoint _) ((hH t a).eqOn s hxa).symm))
      exact skeletonMap_permPoint _ _ _ hpq s.2
        (fun y hy => c.permPoint_mem_part_iff hab (hy b hpb.symm hqb.symm))
        (fun y hy => c'.permPoint_mem_part_iff hab (hy b hpb.symm hqb.symm)) hxe
  refine ⟨Φ, hΦ, fun y => ?_⟩
  obtain ⟨t, a, x, hx, hy⟩ := exists_triangleChart_eq hI y
  have hf := (hH t a).isFaceMap 1
  rw [hval 1 t a x hx y hy.symm, ← hy]
  refine ⟨fun h => ?_, fun h => ((hH1 t a).subset ⟨x, ⟨⟨hx, h⟩, hx⟩, rfl⟩).1.2⟩
  obtain ⟨u, hu, hux⟩ := (hH1 t a).superset ⟨⟨hf.bijOn.mapsTo hx, h⟩, hf.bijOn.mapsTo hx⟩
  exact hf.bijOn.injOn hu.2 hx hux ▸ hu.1.2

end NormalCurves

end TuraevViro.GluedTetrahedra

end
