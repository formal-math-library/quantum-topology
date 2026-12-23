/-
The multicurves of a marked surface, as link diagrams and as smooth relative multicurves.
-/
import Canon.Lemmas.SharedLemmasB.SmoothArcs
import Canon.Lemmas.Checks.ImmersedDiagram.Ends
import Canon.Lemmas.Checks.ImmersedDiagram.LinkDiagram
import Canon.Lemmas.Checks.SurfaceCurves.TrivialCurves
import Canon.Lemmas.Export.Skein.CompactCurve
import Canon.Lemmas.MarkedSurface.SimpleLoops
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.SurfaceDiagram.SmoothRelMulticurve

/-!
# Multicurves with arcs, as diagrams and as subsets

A multicurve on a surface `F` with boundary occurs in two forms in the library.  A class of
`Skein.MulticurveClass B` consists of link diagrams on the marked surface `(F, B)`: a diagram is
given by smooth local models, and it is a multicurve when it has no crossing and no contractible
component.  A class of `Surface.SmoothRelMulticurveClass P` consists of subsets of `F`: finite
systems of disjoint smooth closed curves and smooth proper arcs with the end points `P`.  This
file compares the two.  That the curves of a diagram without crossings have smooth parametrisations
is the classification of curves together with `SharedLemmasB.exists_smooth_parametrisation`.

## Main results

* `SharedLemmasB.isMulticurve_iff_isSmoothRelMulticurve`: a link diagram on a marked surface is a
  multicurve exactly when it has no crossing and its curves form a smooth relative multicurve.
* `SharedLemmasB.existsUnique_equiv_multicurveClass`: for the marked points `∂F ∖ P` the two sets of
  classes with the end points `P` are in bijection.
-/

open scoped Manifold ContDiff Topology
open Set

namespace SharedLemmasB

open Skein Skein.SurfaceDiagram Checks.ImmersedDiagram
open Surface hiding IsotopicB

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- The curves of a link diagram without crossings are disjoint embedded circles and intervals;
the ends of the intervals, and nothing else, lie on the boundary of the surface. -/
private theorem exists_injective_curves {D : SurfaceDiagram B} (hD : D.crossings = ∅) :
    ∃ (n m : ℕ) (φ : Curves n m → F), Continuous φ ∧ Function.Injective φ ∧ range φ = D.carrier ∧
      ∀ x, φ x ∈ (𝓡∂ 2).boundary F ↔ x ∈ ends n m := by
  obtain ⟨n, m, φ, hφ, hr⟩ := exists_isImmersed_carrier D
  have hmem : ∀ x, φ x ∈ D.carrier := fun x => hr ▸ mem_range_self x
  have hb : ∀ x, φ x ∈ (𝓡∂ 2).boundary F ↔ x ∈ ends n m := fun x =>
    ⟨fun h => (hφ.mem_iff x).1 ⟨hmem x, h⟩, fun h => ((hφ.mem_iff x).2 h).2⟩
  have hloc : ∀ x, IsArcAt D.carrier (φ x) ∨ IsEndAt D.carrier (φ x) := fun x =>
    (D.local_model _ (hmem x)).imp_right fun h => h.resolve_left fun h' =>
      (hD ▸ h' : φ x ∈ (∅ : Set F)).elim
  have hin : ∀ x y, x ∉ ends n m → φ y = φ x → y = x := fun x y hx hy => by
    by_contra hyx
    have h1 := hφ.planarAt_cross hx hyx hy
    rw [hr] at h1
    have h2 : IsArcAt D.carrier (φ x) := (hloc x).resolve_right fun h =>
      hx ((hb x).1 (isBoundaryPoint_of_isEndAt h))
    exact MarkedSurface.not_isCrossing_of_planarAt_line (M := ∅) (planarAt_of_isArcAt h2)
      ⟨hmem x, notMem_empty _, h1⟩
  refine ⟨n, m, φ, hφ.continuous, fun x y hxy => ?_, hr, hb⟩
  by_cases hx : x ∈ ends n m
  · refine (hφ.eq_of_isEndAt hx ?_ hxy.symm).symm
    rw [hr]
    exact (hloc x).resolve_left fun h => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (isInteriorPoint_of_isArcAt h) ((hb x).2 hx)
  · exact (hin x y hx hxy.symm).symm

/-- The curves of a multicurve on a marked surface form a smooth relative multicurve; its end
points are the points on the boundary. -/
theorem isSmoothRelMulticurve_carrier {D : SurfaceDiagram B} (hD : D.IsMulticurve) :
    IsSmoothRelMulticurve (D.carrier ∩ (𝓡∂ 2).boundary F) D.carrier := by
  obtain ⟨n, m, φ, hφ, hφi, hr, hb⟩ := exists_injective_curves hD.1
  have hmem : ∀ x, φ x ∈ D.carrier := fun x => hr ▸ mem_range_self x
  have hloc : ∀ x, IsArcAt D.carrier (φ x) ∨ IsEndAt D.carrier (φ x) := fun x =>
    (D.local_model _ (hmem x)).imp_right fun h => h.resolve_left fun h' =>
      (hD.1 ▸ h' : φ x ∈ (∅ : Set F)).elim
  have harc : ∀ x, x ∉ ends n m → IsArcAt D.carrier (φ x) := fun x hx =>
    (hloc x).resolve_right fun h => hx ((hb x).1 (isBoundaryPoint_of_isEndAt h))
  have hend : ∀ x, x ∈ ends n m → IsEndAt D.carrier (φ x) := fun x hx =>
    (hloc x).resolve_left fun h => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (isInteriorPoint_of_isArcAt h) ((hb x).2 hx)
  -- the closed curves and the arcs as one family
  set C : Fin n ⊕ Fin m → Set F :=
    Sum.elim (fun i => range fun z => φ (.inl (i, z))) fun j => range fun t => φ (.inr (j, t))
  have hCU : D.carrier = ⋃ k, C k := by
    rw [← hr]
    ext p
    constructor
    · rintro ⟨⟨i, z⟩ | ⟨j, t⟩, rfl⟩
      exacts [mem_iUnion.2 ⟨.inl i, z, rfl⟩, mem_iUnion.2 ⟨.inr j, t, rfl⟩]
    · rintro h
      obtain ⟨i | j, z, rfl⟩ := mem_iUnion.1 h
      exacts [mem_range_self _, mem_range_self _]
  have hCc : ∀ k, IsCompact (C k) ∧ IsConnected (C k) := by
    rintro (i | j)
    · have h1 : Continuous fun z => φ (.inl (i, z)) := by fun_prop
      exact ⟨isCompact_range h1, isConnected_range h1⟩
    · have h1 : Continuous fun t => φ (.inr (j, t)) := by fun_prop
      exact ⟨isCompact_range h1, isConnected_range h1⟩
  have hCdis : Pairwise (Function.onFun Disjoint C) := by
    rintro (i | j) (i' | j') hne <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨z, rfl⟩ ⟨w, hw⟩ <;>
      have h1 := hφi hw
    · cases h1
      exact hne rfl
    · cases h1
    · cases h1
    · cases h1
      exact hne rfl
  have hclosed : ∀ i, IsSmoothSimpleClosedCurve (C (.inl i)) := fun i =>
    Export.isSmoothSimpleClosedCurve_of_isArcAt (hCc _).1 (hCc _).2 fun p hp => by
      obtain ⟨U, hU, hpU, hUC⟩ :=
        exists_isOpen_inter_iUnion_eq (fun k => (hCc k).1.isClosed) hCdis hp
      obtain ⟨z, rfl⟩ := hp
      exact (isArcAt_congr hU hpU (hUC.trans (by rw [hCU]))).2 (harc _ (inl_notMem_ends _))
  -- smooth parametrisations of the arcs
  have hproj : ∀ t ∈ Icc (0 : ℝ) 1, ((projIcc (0 : ℝ) 1 zero_le_one t : unitInterval) : ℝ) = t :=
    fun t ht => by rw [projIcc_of_mem zero_le_one ht]
  have hinr : ∀ (j : Fin m), ∀ t ∈ Icc (0 : ℝ) 1,
      (.inr (j, projIcc 0 1 zero_le_one t) : Curves n m) ∈ ends n m ↔ t = 0 ∨ t = 1 :=
    fun j t ht => by
      rw [inr_mem_ends, projIcc_of_mem zero_le_one ht]
      simp [Subtype.ext_iff]
  have hinj : ∀ j : Fin m, InjOn (fun t => φ (.inr (j, projIcc 0 1 zero_le_one t))) (Icc 0 1) :=
    fun j s hs t ht hst => by
      have h1 := hφi hst
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h1
      rw [← hproj s hs, h1, hproj t ht]
  choose τ hτ hτ0 hτ1 hsm hvel htr using fun j : Fin m => exists_smooth_parametrisation
    (g := fun t => φ (.inr (j, projIcc 0 1 zero_le_one t))) (hφ.comp (by fun_prop)).continuousOn
    (fun t ht => ⟨D.carrier, harc _ fun h => by
      rcases (hinr j t (Ioo_subset_Icc_self ht)).1 h with rfl | rfl
      exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2], _, Icc_mem_nhds ht.1 ht.2, hinj j,
        fun _ _ => hmem _⟩)
    ⟨D.carrier, hend _ ((hinr j 0 ⟨le_rfl, zero_le_one⟩).2 (Or.inl rfl)), _,
      Icc_mem_nhdsGE zero_lt_one, hinj j, fun _ _ => hmem _⟩
    ⟨D.carrier, hend _ ((hinr j 1 ⟨zero_le_one, le_rfl⟩).2 (Or.inr rfl)), _,
      Icc_mem_nhdsLE zero_lt_one, hinj j, fun _ _ => hmem _⟩
  have hτI : ∀ j t, τ j t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := fun j t => by
    have h1 := (hτ j).le_iff_le (a := 0) (b := t)
    have h2 := (hτ j).le_iff_le (a := t) (b := 1)
    rw [hτ0] at h1
    rw [hτ1] at h2
    exact and_congr h1 h2
  have himg : ∀ j, (fun t => φ (.inr (j, projIcc 0 1 zero_le_one (τ j t)))) '' Icc 0 1 =
      C (.inr j) := fun j => by
    ext p
    constructor
    · rintro ⟨t, -, rfl⟩
      exact mem_range_self _
    · rintro ⟨t, rfl⟩
      refine ⟨(τ j).symm t, (hτI j _).1 (by
        rw [Homeomorph.apply_symm_apply]
        exact t.2), ?_⟩
      simp only [Homeomorph.apply_symm_apply, projIcc_val]
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, φ (.inr (j, projIcc 0 1 zero_le_one (τ j t))) ∈
      (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1 := fun j t ht => by
    have h1 := (τ j).injective.eq_iff (a := t) (b := 0)
    have h2 := (τ j).injective.eq_iff (a := t) (b := 1)
    rw [hτ0] at h1
    rw [hτ1] at h2
    rw [hb, hinr j _ ((hτI j t).2 ht), h1, h2]
  refine ⟨n, m, fun i => C (.inl i), fun j t => φ (.inr (j, projIcc 0 1 zero_le_one (τ j t))),
    fun i => ⟨hclosed i, fun h => ?_⟩, fun j => ⟨hsm j, hvel j, fun s hs t ht hst => ?_, hbd j,
      htr j⟩, fun i i' h => hCdis fun h' => h (Sum.inl_injective h'), fun j j' h => ?_,
    fun i j => ?_, ?_, ?_⟩
  · -- a closed curve of a multicurve is not contractible
    have hp : φ (.inl (i, 1)) ∈ C (.inl i) := ⟨1, rfl⟩
    refine hD.2 _ (hmem (.inl (i, 1))) ?_
    rw [hCU, connectedComponentIn_iUnion_of_mem (fun k => (hCc k).2.isPreconnected)
      (fun k => (hCc k).1.isClosed) hCdis hp]
    exact (Checks.boundsSmoothDisk_iff_isContractibleCurve (hclosed i)).1 h
  · have h1 := hφi hst
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h1
    refine (τ j).injective ?_
    rw [← hproj _ ((hτI j s).2 hs), h1, hproj _ ((hτI j t).2 ht)]
  · show Disjoint (_ '' _) (_ '' _)
    rw [himg, himg]
    exact hCdis fun h' => h (Sum.inr_injective h')
  · rw [himg]
    exact hCdis Sum.inl_ne_inr
  · simp only [himg, hCU, iUnion_sum]
  · have h0 : ∀ j, φ (.inr (j, projIcc 0 1 zero_le_one (τ j 0))) = φ (.inr (j, 0)) := fun j => by
      rw [hτ0, projIcc_left]
      rfl
    have h1 : ∀ j, φ (.inr (j, projIcc 0 1 zero_le_one (τ j 1))) = φ (.inr (j, 1)) := fun j => by
      rw [hτ1, projIcc_right]
      rfl
    simp only [h0, h1]
    ext p
    constructor
    · rintro ⟨hp, hpb⟩
      obtain ⟨x, rfl⟩ : p ∈ range φ := hr ▸ hp
      obtain ⟨j, rfl | rfl⟩ := (hb x).1 hpb
      exacts [⟨j, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩]
    · rintro ⟨j, rfl | rfl⟩
      exacts [⟨hmem _, (hb _).2 ⟨j, Or.inl rfl⟩⟩, ⟨hmem _, (hb _).2 ⟨j, Or.inr rfl⟩⟩]

/-- A link diagram on a marked surface is a multicurve exactly when it has no crossing and its
curves form a smooth relative multicurve. -/
theorem isMulticurve_iff_isSmoothRelMulticurve {D : SurfaceDiagram B} :
    D.IsMulticurve ↔ D.crossings = ∅ ∧
      IsSmoothRelMulticurve (D.carrier ∩ (𝓡∂ 2).boundary F) D.carrier := by
  refine ⟨fun h => ⟨h.1, isSmoothRelMulticurve_carrier h⟩, fun h => ⟨h.1, fun p hp => ?_⟩⟩
  rcases (h.2.connectedComponentIn hp).2 with hc | ⟨γ, hγ, -, hi, -, -, hK⟩
  · exact fun h' => hc.2 ((Checks.boundsSmoothDisk_iff_isContractibleCurve hc.1).2 h')
  · -- an arc is not a circle
    rintro ⟨c, hc, hcK, -⟩
    have hγ' : Topology.IsEmbedding fun t : unitInterval => γ t :=
      ((continuousOn_iff_continuous_domRestrict.1 hγ.continuousOn).isClosedEmbedding
        fun s t hst => Subtype.ext (hi s.2 t.2 hst)).isEmbedding
    have hr : range c = range fun t : unitInterval => γ t := by
      rw [hcK, hK, image_eq_range]
    exact not_nonempty_homeomorph_circle_unitInterval
      ⟨hc.toHomeomorph.trans ((Homeomorph.setCongr hr).trans hγ'.toHomeomorph.symm)⟩

/-- **Multicurves as diagrams and as subsets.**  Let `P` be a set of points of the surface `F`.
There is exactly one bijection from the isotopy classes of smooth relative multicurves with end
points `P` to the isotopy classes of multicurves with end points `P` on the surface marked by the
boundary points outside `P` such that the members of the class that belongs to `c` are the
diagrams without crossings whose underlying subsets are the members of `c`. -/
theorem existsUnique_equiv_multicurveClass (P : Set F) :
    ∃! e : SmoothRelMulticurveClass P ≃ {c : MulticurveClass ((𝓡∂ 2).boundary F \ P) //
        ∀ D ∈ c, D.carrier ∩ (𝓡∂ 2).boundary F = P},
      ∀ (c : SmoothRelMulticurveClass P) (D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P)),
        D ∈ (e c).1 ↔ D.crossings = ∅ ∧ D.carrier ∈ c := by
  have hex : ∀ c : SmoothRelMulticurveClass P, ∃ D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P),
      D.crossings = ∅ ∧ D.carrier ∈ c := fun c => by
    obtain ⟨C, hC, rfl⟩ := c.exists_mk_eq
    obtain ⟨D, rfl, h0⟩ := exists_carrier_eq_of_isSmoothRelMulticurve hC
    exact ⟨D, h0, hC, rfl⟩
  choose D₀ h0 hmem using hex
  have hiff : ∀ D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P), D.IsMulticurve ∧
      D.carrier ∩ (𝓡∂ 2).boundary F = P ↔ D.crossings = ∅ ∧ IsSmoothRelMulticurve P D.carrier :=
    fun D => by
      rw [isMulticurve_iff_isSmoothRelMulticurve]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rw [h3] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rw [h2.inter_boundary_eq]
        exact ⟨⟨h1, h2⟩, rfl⟩
  have hD₀ : ∀ c, (D₀ c).IsMulticurve := fun c => ((hiff _).2 ⟨h0 c, (hmem c).1⟩).1
  have key : ∀ (c : SmoothRelMulticurveClass P) (D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P)),
      D ∈ MulticurveClass.of (D₀ c) (hD₀ c) ↔ D.crossings = ∅ ∧ D.carrier ∈ c := fun c D => by
    obtain ⟨hC, hc⟩ := hmem c
    have hP := hC.even_ncard.1
    have h1 : D.carrier ∈ c ↔ SmoothIsotopicRelBoundary D.carrier (D₀ c).carrier := by
      rw [← SmoothRelMulticurveClass.mem_mk_iff hC, hc]
    rw [MulticurveClass.mem_of_iff]
    constructor
    · rintro ⟨hD, h⟩
      exact ⟨hD.1, h1.2 ((isotopicB_iff_smoothIsotopicRelBoundary hP hD.1 (h0 c)).1 h.symm)⟩
    · rintro ⟨hD, h⟩
      exact ⟨((hiff D).2 ⟨hD, h.1⟩).1,
        ((isotopicB_iff_smoothIsotopicRelBoundary hP hD (h0 c)).2 (h1.1 h)).symm⟩
  let f : SmoothRelMulticurveClass P → {c : MulticurveClass ((𝓡∂ 2).boundary F \ P) //
      ∀ D ∈ c, D.carrier ∩ (𝓡∂ 2).boundary F = P} := fun c =>
    ⟨MulticurveClass.of (D₀ c) (hD₀ c), fun D hD => ((key c D).1 hD).2.1.inter_boundary_eq⟩
  have hf : Function.Bijective f := by
    constructor
    · intro c c' h
      have h1 : MulticurveClass.of (D₀ c) (hD₀ c) = MulticurveClass.of (D₀ c') (hD₀ c') :=
        congrArg Subtype.val h
      have h2 := h1 ▸ (key c _).2 ⟨h0 c, hmem c⟩
      exact SmoothRelMulticurveClass.eq_of_mem (hmem c) ((key c' _).1 h2).2
    · rintro ⟨c, hc⟩
      obtain ⟨D, hD, rfl⟩ := c.exists_of_eq
      have h1 := (hiff D).1 ⟨hD, hc D ⟨hD, IsotopicB.refl D⟩⟩
      refine ⟨SmoothRelMulticurveClass.mk D.carrier h1.2, Subtype.ext ?_⟩
      exact (MulticurveClass.of_eq_of_iff (hD₀ _) hD).2 ((key _ D).2 ⟨h1.1, h1.2, rfl⟩).2
  refine ⟨Equiv.ofBijective f hf, key, fun e he => ?_⟩
  exact Equiv.ext fun c => Subtype.ext (MulticurveClass.ext fun D => (he c D).trans (key c D).symm)

end SharedLemmasB
