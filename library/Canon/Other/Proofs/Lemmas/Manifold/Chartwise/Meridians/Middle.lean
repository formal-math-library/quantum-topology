import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.OddPiece
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Topology.Plane.PunctureCuts

/-!
# A surface in a shell has a cut system read in the cut shell

For a map of a closed surface to a shell with a hole model, bijective on fundamental groups, some
piece between the slice circles has one side over each edge and side of a cut shell, and its
other sides bound discs on the surface and go to null loops. So the push reads all loops off an
odd cut system in the cut shell, the sides as side meridians.

## Main results

* `Canon.GraphThickening.nonempty_endModel`
-/

noncomputable section

open Set Function Topology
open scoped Manifold unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

open AxisPunctures

namespace GraphThickening

variable {X : Type} [TopologicalSpace X] {T : GraphThickening X} {S : ClosedOrientedManifold 2}
  {p : C(S.carrier, T.shell)} {E : Finset (Fin T.edgeCount)}

namespace SliceCircles

variable (C : SliceCircles p E) {n : ℕ} {u : Fin E.card → Fin C.count}
  (M : PlanarModel (fun k => C.band (u k)) n) [ConnectedSpace S.carrier]

/-- A side with one end has a unit exponent, one with none the exponent zero. -/
theorem natAbs_exponent (hu : Injective u) (hc : IsConnected (coreCompl fun k => C.band (u k)))
    (hlab : Bijective fun k => C.label (u k))
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (hp : ∀ x, Bijective (FundamentalGroup.map p x))
    (hS : homTwoCard S.carrier = 2 ^ (2 * E.card)) (hn : n + 1 = 2 * E.card)
    (c : Fin C.count) (s : Bool) :
    (∀ k, M.sideEnds c s = {k} → (C.exponent c s).natAbs = 1) ∧
      (M.sideEnds c s = ∅ → C.exponent c s = 0) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := M.pathConnectedSpace_complement hc
  let x : S.carrier := Classical.arbitrary _
  obtain ⟨D, hD⟩ := C.exists_roots hmodel hp x
  choose a ha using fun c => exists_isLoopClass x (cls (bandEdge (C.isAnnularBand c) 0))
  have hne : ∀ k {z}, IsLoopClass z (cls (bandEdge (C.isAnnularBand (u k)) 0)) →
      z ≠ (1 : FundamentalGroup S.carrier x) := fun k z hz h => by
    obtain ⟨ψ, hψ⟩ := exists_homTwo_coreValues (e := fun k => C.band (u k))
      (fun k => C.isAnnularBand _) (fun k l h => C.disjoint (hu.ne h)) hc hS hn x k
    have := hψ k z hz
    rw [h, map_one, if_pos rfl] at this
    exact absurd this (by decide)
  have hunit : ∀ {c s k}, IsLoopClass (a c) (cls (bandEdge (C.isAnnularBand (u k)) 0)) →
      (C.exponent c s).natAbs = 1 := fun {c s k} h => by
    obtain ⟨g, m, hm, e⟩ := hD c s (a c) (ha c)
    rw [← conj_zpow] at e
    rw [← hm]
    exact natAbs_eq_one_of_isLoopClass_zpow (C.isAnnularBand (u k)) (e ▸ h) (e ▸ hne k h)
  by_cases hcu : c ∈ range u
  · obtain ⟨k, rfl⟩ := hcu
    rw [M.sideEnds_apply hu (k, s)]
    exact ⟨fun _ _ => hunit (ha (u k)), fun h => absurd h (Finset.singleton_ne_empty _)⟩
  set f := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (M.chart (base n)) x)
  have hB := M.isAnnularBand_restBand C.isAnnularBand C.disjoint ⟨c, hcu⟩
  have hnB := M.range_restBand_subset C.disjoint ⟨c, hcu⟩
  obtain ⟨z, hz⟩ := exists_isLoopClass (base n)
    (cls (edgeLoop hB 0 fun t => hnB (mem_range_self (t, (0 : ℝ)))))
  have hzc : IsLoopClass (f (M.hom z)) (cls (bandEdge (C.isAnnularBand c) 0)) :=
    (M.isLoopClass_map_edgeLoop C.isAnnularBand C.disjoint ⟨c, hcu⟩ hz).base _
  rw [M.sideEnds_of_notMem hcu]
  refine ⟨fun k hk => ?_, fun h0 => ?_⟩
  · have hfar : farEnds n (M.restBand ⟨c, hcu⟩) s = {M.endEquiv k} := Set.ext fun l => by
      obtain ⟨k', rfl⟩ := M.endEquiv.surjective l
      rw [← PlanarModel.mem_farSides, hk]
      simp
    obtain ⟨g, hg⟩ := exists_eq_conj_of_farEnds_eq_singleton hB hnB hfar hz
    have hend : IsLoopClass (f (M.hom (endWord (M.endEquiv k))))
        (cls (bandEdge (C.isAnnularBand (u k.1)) 0)) :=
      (M.isLoopClass_endWord (fun i => C.isAnnularBand (u i)) hc k).base _
    refine hunit (k := k.1) (hzc.trans_of_common ?_ (ha c))
    exact hend.of_conj (g := f (M.hom g))
      (hg.imp (fun e => by rw [e, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv])
        fun e => by rw [e, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, map_inv])
  · have hfar : farEnds n (M.restBand ⟨c, hcu⟩) s = ∅ :=
      Set.eq_empty_of_forall_notMem fun l hl => by
      obtain ⟨k', rfl⟩ := M.endEquiv.surjective l
      rw [← PlanarModel.mem_farSides, h0] at hl
      simp at hl
    have hz1 := eq_one_of_farEnds_eq_empty hB hnB hfar hz
    rw [hz1, map_one, map_one] at hzc
    obtain ⟨g, hg⟩ := hzc.exists_conj (ha c)
    have hac : a c = 1 := hg.elim (fun e => by rw [e, mul_one, mul_inv_cancel])
      fun e => by rw [e, inv_one, mul_one, mul_inv_cancel]
    obtain ⟨k, hk⟩ := hlab.2 (C.label c)
    obtain ⟨g₁, m, hm, e⟩ := hD c s (a c) (ha c)
    obtain ⟨g₀, m₀, hm₀, e₀⟩ := hD (u k) s (a (u k)) (ha (u k))
    rw [show C.label (u k) = C.label c from hk] at e₀
    have hDm : D (C.label c) ^ m = 1 := by
      rw [hac] at e
      simpa using (conj_eq_one_iff.1 e.symm)
    have h1 : m₀.natAbs = 1 := hm₀.trans (hunit (ha (u k)))
    have key : ∀ j : ℕ, (m₀ + j * m).natAbs = 1 := fun j => by
      have he : (g₀ * D (C.label c) * g₀⁻¹) ^ (m₀ + j * m) = a (u k) := by
        rw [conj_zpow, zpow_add, mul_comm ((j : ℕ) : ℤ) m, zpow_mul, hDm, one_zpow, mul_one, e₀]
      exact natAbs_eq_one_of_isLoopClass_zpow (C.isAnnularBand (u k)) (he ▸ ha (u k))
        (he ▸ hne k (ha (u k)))
    have h2 := key 1
    have h3 := key 2
    omega

end SliceCircles

variable [ConnectedSpace S.carrier]

/-- A map of a surface to a shell with a hole model that is bijective on fundamental groups has a
cut system read in the cut shell. -/
theorem nonempty_endModel
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (hp : ∀ x, Bijective (FundamentalGroup.map p x)) {n : ℕ} (hn : n + 1 = 2 * E.card) :
    Nonempty (EndModel p E) := by
  classical
  obtain ⟨C⟩ := nonempty_sliceCircles p E
  obtain ⟨hS, -⟩ := C.exists_cutSystem hmodel.1 hp (homTwoCard_le hmodel p hp)
  obtain ⟨u, hu, hc, hlab, hodd⟩ := C.exists_oddSystem hmodel hp hn
  obtain ⟨M, -⟩ := exists_planarModel (e := fun k => C.band (u k)) (fun k => C.isAnnularBand _)
    (fun k l h => C.disjoint (hu.ne h)) hc hS
    (Fintype.equivOfCardEq (by simp [hn, mul_comm]) : Fin E.card × Bool ≃ Option (Fin n))
  obtain ⟨y, hy, item, j, hj, hitem, hrest⟩ :=
    C.exists_oddPiece M hu hc hlab hodd hmodel hp hS hn (by omega)
  have hexp := C.natAbs_exponent M hu hc hlab hmodel hp hS hn
  have := M.pathConnectedSpace_complement hc
  set Y := connectedComponentIn M.planeCompl y
  have hYsub : Y ⊆ M.planeCompl := connectedComponentIn_subset _ _
  have hYc : Y ⊆ complement n := hYsub.trans inter_subset_left
  have hB := M.isAnnularBand_restBand C.isAnnularBand C.disjoint
  have hnB := M.range_restBand_subset C.disjoint
  have hBd := M.disjoint_restBand C.disjoint
  have : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.1
    ((isOpen_complement_inter_coreCompl hB).connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hy))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, Y = connectedComponentIn M.planeCompl y₀ :=
    ⟨⟨y, mem_connectedComponentIn hy⟩, rfl⟩
  set q := C.pushPlane M hYsub
  set y₁ : complement n := setInclusion hYc y₀
  have hfar : ∀ k : {c // c ∉ range u} × Bool, M.restBand k.1 (0, coreSide k.2) ∈ Y →
      (farEnds n (M.restBand k.1) k.2).Subsingleton := fun k hk l hl l' hl' => by
    obtain ⟨v, rfl⟩ := M.endEquiv.surjective l
    obtain ⟨v', rfl⟩ := M.endEquiv.surjective l'
    rw [← PlanarModel.mem_farSides, ← M.sideEnds_of_notMem k.1.2] at hl hl'
    rcases hrest k.1 k.2 hk with ⟨e, h1, h2⟩ | h0
    · rw [h1, h2, (hitem e).2.1, Finset.mem_singleton] at hl hl'
      rw [hl, hl']
    · rw [h0] at hl
      exact absurd hl (Finset.notMem_empty _)
  have hside : ∀ {k : {c // c ∉ range u} × Bool}, M.restBand k.1 (0, coreSide k.2) ∈ Y →
      ∀ t, M.restBand k.1 (t, coreSide k.2) ∈ Y := fun hk t =>
    apply_mem_component hB hBd hnB hk t (by simp [coreSide_mul_self])
  obtain ⟨hsurj, χ, hχ⟩ := surjective_and_exists_comp_of_subsingleton_farEnds hB hBd hnB hy₀ hYc
    hfar (FundamentalGroup.map q y₀) fun k hk h0 => by
    obtain ⟨a, ha⟩ := exists_isLoopClass y₀ (cls (edgeLoop (hB k.1) (coreSide k.2) (hside hk)))
    refine ⟨coreSide k.2, hside hk, a, by simp [coreSide_mul_self], ha, ?_⟩
    have h := C.isLoopClass_push_rest M hYsub k.1 (s := k.2) (v := coreSide k.2)
      (by simp [coreSide_mul_self]) ha
    have h00 : M.sideEnds k.1 k.2 = ∅ := by
      rw [M.sideEnds_of_notMem k.1.2]
      exact Finset.eq_empty_of_forall_notMem fun v hv => by
        rw [PlanarModel.mem_farSides, h0] at hv
        exact hv
    rw [(hexp k.1 k.2).2 h00, zpow_zero] at h
    obtain ⟨r, hr⟩ := h
    rw [show FundamentalGroup.toPath (1 : FundamentalGroup _ _) = Quotient.refl _ from rfl,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm,
      show FundamentalGroup.fromPath (Quotient.refl (q y₀)) = 1 from rfl, inv_eq_one, or_self] at hr
    exact hr
  -- each end has a small circle with a side meridian
  have hends : ∀ e : E × Bool, ∃ (r : ℝ) (h : ∀ t, endPoint (M.endEquiv (j e)) r t ∈ complement n)
      (w : FundamentalGroup (complement n) y₁), 0 < r ∧ r < M.radius ∧
      IsLoopClass w (cls (endLoop (M.endEquiv (j e)) r h)) ∧
      T.IsEndClass (χ w) (e.1.1, e.2) := by
    intro e
    obtain ⟨hY, hjs, hle, hlu⟩ := hitem e
    have hm : (C.exponent (item e) e.2).natAbs = 1 := (hexp _ _).1 _ hjs
    by_cases hcu : item e ∈ range u
    · obtain ⟨k, hk⟩ := hcu
      rw [← hk, M.sideEnds_apply hu (k, e.2), Finset.singleton_inj] at hjs
      rw [← hk] at hY hle hm
      rw [← hjs]
      obtain ⟨r₁, hr₁, hrY⟩ := (M.isEndIn_connectedComponentIn_iff
        (fun i => C.isAnnularBand (u i)) (fun i i' h => C.disjoint (hu.ne h)) (k, e.2) (y := y)
        fun v hv => M.mapsTo_coreCompl C.disjoint
          (apply_mem_coreCompl C.isAnnularBand C.disjoint _ (right_ne_zero_of_mul hv.ne'))).2 hY
      set r := min r₁ (M.radius / 2)
      have hr : 0 < r := lt_min hr₁ (half_pos M.radius_pos)
      have hr2 : r < M.radius := (min_le_right _ _).trans_lt (half_lt_self M.radius_pos)
      have hrY' := hrY r ⟨hr, min_le_left _ _⟩
      obtain ⟨a, ha⟩ := exists_isLoopClass y₀ (cls (endLoop (M.endEquiv (k, e.2)) r hrY'))
      refine ⟨r, fun t => hYc (hrY' t), FundamentalGroup.map (setInclusion hYc) y₀ a, hr, hr2,
        ha.map (setInclusion hYc), ?_⟩
      rw [← MonoidHom.comp_apply, ← hχ, ← hle]
      exact isEndClass_of_natAbs_eq_one hm (C.isLoopClass_push_end M hYsub (k, e.2) hr hr2 ha)
    · set r := M.radius / 2
      have hr : 0 < r := half_pos M.radius_pos
      have hr2 : r < M.radius := half_lt_self M.radius_pos
      have hrc := endPoint_mem_complement (M.endEquiv (j e)) hr (M.radius_mul_le hr2)
      obtain ⟨a, ha⟩ := exists_isLoopClass y₀
        (cls (edgeLoop (hB ⟨item e, hcu⟩) (coreSide e.2) (hside (k := (⟨item e, hcu⟩, e.2)) hY)))
      obtain ⟨w, hw⟩ := exists_isLoopClass y₁ (cls (endLoop (M.endEquiv (j e)) r hrc))
      set w₀ := FundamentalGroup.map (setInclusion hYc) y₀ a
      have hw₀ : IsLoopClass w₀ (cls (edgeLoop (hB ⟨item e, hcu⟩) (coreSide e.2)
          fun t => hnB _ (mem_range_self (t, coreSide e.2)))) := ha.map (setInclusion hYc)
      let qf := PathConnectedSpace.somePath y₁ (base n)
      let f := FundamentalGroup.fundamentalGroupMulEquivOfPath qf
      have hfar' : farEnds n (M.restBand ⟨item e, hcu⟩) e.2 = {M.endEquiv (j e)} :=
        Set.ext fun l => by
          obtain ⟨v, rfl⟩ := M.endEquiv.surjective l
          rw [← PlanarModel.mem_farSides, ← M.sideEnds_of_notMem hcu, hjs]
          simp
      obtain ⟨g, hg⟩ := exists_eq_conj_of_farEnds_eq_singleton (hB _) (hnB _) hfar' (hw₀.base qf)
      obtain ⟨g', hg'⟩ := exists_eq_conj_endWord hr (M.radius_mul_le hr2) (h := hrc) (hw.base qf)
      have hword : IsLoopClass (endWord (M.endEquiv (j e)))
          (cls (endLoop (M.endEquiv (j e)) r hrc)) :=
        (hw.base qf).of_conj (g := g'⁻¹) (hg'.imp (fun e => by rw [e]; group)
          fun e => by rw [e]; group)
      obtain ⟨g'', hg''⟩ := (hw.base qf).exists_conj (hword.of_conj hg)
      refine ⟨r, hrc, w₀, hr, hr2, hw.of_conj (g := f.symm g'') (hg''.imp
        (fun e => f.injective (by rw [e, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]))
        fun e => f.injective 
          (by rw [e, map_mul, map_mul, map_inv, map_inv, MulEquiv.apply_symm_apply])),
        ?_⟩
      rw [← MonoidHom.comp_apply, ← hχ, ← hle]
      exact isEndClass_of_natAbs_eq_one hm (C.isLoopClass_push_rest M hYsub ⟨item e, hcu⟩
        (s := e.2) (v := coreSide e.2) (by simp [coreSide_mul_self]) ha)
  -- turn the bands
  let J := Equiv.ofBijective j hj
  have hJl : ∀ v : Fin E.card × Bool, (J.symm v).1 = C.label (u v.1) := fun v => by
    obtain ⟨e, rfl⟩ := J.surjective v
    rw [J.symm_apply_apply]
    exact (hitem e).2.2.2.symm
  let fl : Fin E.card → Bool := fun k => !(J.symm (k, true)).2
  have hfl : ∀ k b, (J.symm (k, xor b (fl k))).2 = b := fun k b => by
    have hne : (J.symm (k, true)).2 ≠ (J.symm (k, false)).2 := fun h => by
      have := J.symm.injective (Prod.ext ((hJl (k, true)).trans (hJl (k, false)).symm) h)
      simp at this
    revert hne
    cases b <;> cases ht : (J.symm (k, true)).2 <;> cases hf : (J.symm (k, false)).2 <;>
      simp [fl, ht, hf]
  let band : Fin E.card → ℝ × ℝ → S.carrier := fun k =>
    bif fl k then (fun v => C.band (u k) (v.1, -v.2)) else C.band (u k)
  have hband : ∀ k, IsAnnularBand (𝓡 2) (band k) := fun k => by
    cases h : fl k <;> simp only [band, h, cond_true, cond_false]
    exacts [C.isAnnularBand _, (C.isAnnularBand _).flip]
  have hbd : Pairwise (Disjoint on fun k => range (band k)) := fun k l hkl => by
    refine (C.disjoint (hu.ne hkl)).mono ?_ ?_ <;> rintro _ ⟨v, rfl⟩
    · cases h : fl k <;> simp only [band, h, cond_true, cond_false] <;> exact mem_range_self _
    · cases h : fl l <;> simp only [band, h, cond_true, cond_false] <;> exact mem_range_self _
  have hband0 : ∀ k t, band k (t, 0) = C.band (u k) (t, 0) := fun k t => by
    cases h : fl k <;> simp [band, h]
  have hcc : coreCompl band = coreCompl fun k => C.band (u k) := by
    ext z; simp [coreCompl, hband0]
  have hbandv : ∀ k b t (r : ℝ), band k (t, coreSide b * r) =
      C.band (u k) (t, coreSide (xor b (fl k)) * r) := fun k b t r => by
    cases h : fl k <;> cases b <;> simp [band, h, coreSide]
  let out : C(complement n, coreCompl band) :=
    ⟨fun z => ⟨M.toFun z, hcc.symm ▸ M.mapsTo_toFun z.2⟩, M.chart.continuous.subtype_mk _⟩
  let back : C(coreCompl band, complement n) :=
    ⟨fun z => ⟨M.invFun z, M.mapsTo_invFun (hcc ▸ z.2)⟩,
      (M.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtype_val
        fun z => hcc ▸ z.2).subtype_mk _⟩
  have hback : back (out y₁) = y₁ := Subtype.ext (M.leftInvOn y₁.2)
  have hid : ∀ w, FundamentalGroup.mapOfEq back hback (FundamentalGroup.map out y₁ w) = w :=
    fun w => by
    induction w using Path.Homotopic.Quotient.ind with | mk w => ?_
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg cls (Path.ext (funext fun t => Subtype.ext (M.leftInvOn (w t).2)))
  have hout : ∀ a, FundamentalGroup.map out y₁ (FundamentalGroup.mapOfEq back hback a) = a :=
    fun a => by
    induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg cls (Path.ext (funext fun t => Subtype.ext (M.rightInvOn (hcc ▸ (a t).2))))
  let toCircles : C(Y, coreCompl C.band) := M.pieceMap.comp (setInclusion hYsub)
  let H : (p.comp (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ toCircles)).Homotopy
      ((setInclusion (B := T.shell) sdiff_subset).comp q) :=
    { toFun := fun v => C.motion (v.1, toCircles v.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => C.motion_zero _
      map_one_left := fun z => Subtype.ext (C.motion_one _) }
  refine ⟨{
    band := band
    edge := Equiv.ofBijective _ hlab
    isAnnularBand := hband
    disjoint := hbd
    isConnected := hcc ▸ hc
    base := out y₁
    target := q y₀
    track := H.evalAt y₀
    hom := χ.comp (FundamentalGroup.mapOfEq back hback)
    hom_eq := fun a => ?_
    isEndClass := fun k b v hv a ha => ?_ }⟩
  · obtain ⟨b, hb⟩ := hsurj (FundamentalGroup.mapOfEq back hback a)
    rw [MonoidHom.comp_apply, ← hb, ← MonoidHom.comp_apply, ← hχ]
    rw [← hout a, ← hb]
    induction b using Path.Homotopic.Quotient.ind with | mk b => ?_
    have hnat : cls ((b.map (map_continuous (p.comp (ContinuousMap.comp
        ⟨Subtype.val, continuous_subtype_val⟩ toCircles)))).trans (H.evalAt y₀)) =
        cls ((H.evalAt y₀).trans (b.map (map_continuous
          ((setInclusion (B := T.shell) sdiff_subset).comp q)))) :=
      Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H b)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at hnat
    refine Eq.trans ?_ (Eq.trans
      (congrArg (Quotient.trans (cls (H.evalAt y₀)).symm) hnat.symm) ?_)
    · rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
      rfl
    · rfl
  · set e := J.symm (k, xor b (fl k))
    have hje : j e = (k, xor b (fl k)) := J.apply_symm_apply _
    obtain ⟨r, hr, w, hr0, hrr, hw, hend⟩ := hends e
    rw [show e.1 = C.label (u k) from hJl _, show e.2 = b from hfl k b] at hend
    have hvr : 0 < coreSide b * (coreSide b * r) := by
      rwa [← mul_assoc, coreSide_mul_self, one_mul]
    have hM : ∀ t : ℝ, M.toFun (endPoint (M.endEquiv (j e)) r t) =
        band k ((M.sign (j e) : ℤ) * t, coreSide b * r) := fun t => by
      rw [M.toFun_endPoint_eq (j e) hr0 hrr, hbandv, hje]
    have h0 : IsLoopClass (FundamentalGroup.map out y₁ w)
        (cls (coreEdge hband hbd k (right_ne_zero_of_mul hvr.ne'))) := by
      refine (hw.map out).congr ?_
      rcases Int.units_eq_one_or (M.sign (j e)) with hs | hs
      · exact .inl fun t => Subtype.ext (by
          change band k ((t : ℝ), _) = M.toFun (endPoint _ r (t : ℝ))
          rw [hM]; simp [hs])
      · exact .inr fun t => Subtype.ext (by
          change band k ((t : ℝ), _) = M.toFun (endPoint _ r ((unitInterval.symm t : I) : ℝ))
          rw [hM, unitInterval.coe_symm_eq, hs,
            ← (hband k).periodic ((((-1 : ℤˣ) : ℤ) : ℝ) * (1 - (t : ℝ))) _]
          simp)
    obtain ⟨g, hg⟩ := (isLoopClass_coreEdge_height hband hbd hvr hv h0).exists_conj ha
    refine ⟨hend.1, hend.2.of_conj (g := (χ.comp (FundamentalGroup.mapOfEq back hback)) g) ?_⟩
    rcases hg with hg | hg
    · refine .inl ?_
      rw [hg, map_mul, map_mul, map_inv]
      simp only [MonoidHom.comp_apply]
      rw [hid]
    · refine .inr ?_
      rw [hg, map_mul, map_mul, map_inv, map_inv]
      simp only [MonoidHom.comp_apply]
      rw [hid]

end GraphThickening

end Canon
