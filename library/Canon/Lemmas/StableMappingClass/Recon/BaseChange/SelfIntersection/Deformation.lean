/-
Two spheres in a node deform to one sphere with four points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GraphCut.Basic
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.Lifted
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.Preimage
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.SameComponent
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetLifts
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.Preimage

/-!
# Two spheres in a node deform to one

Two branches of a curve can be joined by a sphere with four points, the new points among them.
For one nodal such sphere these are the two spheres in the node, and the space of four-pointed
spheres is connected, so all these maps are homotopic.  Near the cut between the two spheres,
with either order of the branches, only that sphere and that cut glue to one of them.

Route: the new points share components with the branches there, an open condition; it puts both
branches on the four-pointed sphere, which then has a node, and fixes that sphere and the cut.

## Main definitions

* `StableMappingClass.Recon.sphereBridge`: the branches joined by a four-pointed sphere.
* `StableMappingClass.Recon.nearMiddle`: each new point shares the component of its branch.

## Main results

* `exists_twoSphere`: the two spheres are one of the bridges.
* `exists_presented_of_loopGlue_eq_sphereBridge`, `eq_of_loopGlue_eq_sphereBridge`.
* `exists_deformation`: the deformation, isolated at the two spheres.
-/

open Function Set Topology AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1}) {g g' n : ℕ}

/-- **The branches joined by a four-pointed sphere** carrying the two new points. -/
def sphereBridge (h : g' + 1 = g) :
    C(M.space g' (n + 2) × M.space 0 4, M.space g (n + 2)) :=
  (loopGlue M h).comp
    (M.glueSep (g₁ := g') (n₁ := n + 1) (g₂ := 0) (n₂ := 3) (n := n + 4) (Nat.add_zero g') rfl).hom

/-- **Each new point shares the component of its branch.** -/
def nearMiddle (g' n : ℕ) : Set (StableNodalCurve.Moduli g' (n + 4)) :=
  sameComponentSet g' (Fin.last (n + 2)).castSucc (Fin.last n).castSucc.castSucc.castSucc ∩
    sameComponentSet g' (Fin.last (n + 3)) (Fin.last (n + 1)).castSucc.castSucc

section FourPointed

variable {T T' : StableNodalCurve 0 4}

/-- A component of a nodal four-pointed sphere is a three-pointed sphere, and the node is one. -/
theorem component_of_nodal_zero_four (hT : T.nodes ≠ 0) (x : T.carrier) :
    Surface.genus (connectedComponent x) = 0 ∧
      (specialPoints T.nodePairs T.mark ∩ connectedComponent x).ncard = 3 ∧ T.nodes = 1 := by
  have h0 := Nat.le_zero.1 (genus_component_le (C := T) x)
  have h1 := three_le_genus_add_ncard T x
  have h2 := dim_component_add_nodes_le (C := T) x
  have hs : specialPoints T.nodePairs T.mark = range T.mark ∪ T.branchSet :=
    congrArg (range T.mark ∪ ·) (Set.ext fun _ => mem_branchSet_iff.symm)
  rw [hs]
  exact ⟨h0, by omega, by omega⟩

/-- **The nodal four-pointed sphere** with the first two points on one component is one. -/
theorem mk_eq_of_nodal_zero_four (hT : T.nodes ≠ 0) (hT' : T'.nodes ≠ 0)
    (h : StableNodalCurve.Moduli.mk T ∈ sameComponentSet 0 1 0)
    (h' : StableNodalCurve.Moduli.mk T' ∈ sameComponentSet 0 1 0) :
    StableNodalCurve.Moduli.mk T = StableNodalCurve.Moduli.mk T' := by
  obtain ⟨S, -, -, -⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  have key : ∀ {D : StableNodalCurve 0 4}, D.nodes ≠ 0 →
      StableNodalCurve.Moduli.mk D ∈ sameComponentSet 0 1 0 →
      relabelMap 0 (Equiv.swap (1 : Fin 4) 3) (.mk D) =
        moduliSection 0 (m := 2) 0 (.mk S) (.mk S) := by
    intro D hD hm
    obtain ⟨D', k, p⟩ := exists_presented_relabelMap (isPresented_self D) (Equiv.swap (1 : Fin 4) 3)
    have hD' : D'.nodes ≠ 0 := by
      obtain ⟨e, he, -⟩ := p
      rwa [← ncard_nodePairs, ← he,
        ncard_image_of_injective _ (Sym2.map.injective e.toEquiv.injective), ncard_nodePairs]
    obtain ⟨y, hy⟩ : StableNodalCurve.Moduli.mk D' ∈
        range (moduliSection 0 (m := 2) 0 (.mk S)) := by
      rw [mk_mem_range_moduliSection_iff (by norm_num)]
      refine ⟨?_, (component_of_nodal_zero_four hD' _).1, (component_of_nodal_zero_four hD' _).2.1⟩
      refine (mk_mem_sameComponentSet_iff (isPresented_self D')).1 ?_
      rw [mk_mem_sameComponentSet_iff p]
      exact (mk_mem_sameComponentSet_iff (isPresented_self D)).1 hm
    rw [k, ← hy, Subsingleton.elim y (.mk S)]
  have := (key hT h).trans (key hT' h').symm
  simpa [← relabelMap_mul, relabelMap_one] using
    congrArg (relabelMap 0 (Equiv.swap (1 : Fin 4) 3)) this

/-- The node is read in one order only from the second and the third point. -/
theorem eq_of_node_sides (h01 : T.mark 0 ∈ connectedComponent (T.mark 1)) {u v u' v' : T.carrier}
    (h : s(u, v) ∈ T.nodePairs) (h' : s(u', v') ∈ T.nodePairs)
    (hu : u ∈ connectedComponent (T.mark 1)) (hu' : u' ∈ connectedComponent (T.mark 1))
    (hv' : v' ∈ connectedComponent (T.mark 2)) : u = u' ∧ v = v' := by
  have hT : T.nodes ≠ 0 := by
    rw [← ncard_nodePairs]
    exact (ncard_ne_zero_of_mem h ((finite_range _)))
  obtain ⟨z, hz⟩ := ncard_eq_one.1
    ((ncard_nodePairs T).trans (component_of_nodal_zero_four hT u).2.2)
  rcases Sym2.eq_iff.1 ((hz ▸ h : _ ∈ ({z} : Set _)).trans
    (hz ▸ h' : _ ∈ ({z} : Set _)).symm) with hh | ⟨rfl, rfl⟩
  · exact hh
  · refine absurd (component_of_nodal_zero_four hT (T.mark 1)).2.1
      (ncard_ne_three T (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide) h01
        mem_connectedComponent ?_ hu (mem_branchSet_iff.2 ⟨_, h, Sym2.mem_mk_left _ _⟩))
    rw [connectedComponent_eq hu, ← connectedComponent_eq hv']
    exact mem_connectedComponent

end FourPointed

variable {M}

/-- A curve and a four-pointed sphere, presented as glued. -/
theorem exists_presented_bridge {C : StableNodalCurve g' (n + 2)} {T : StableNodalCurve 0 4}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {Q : Set (Sym2 Y)}
    {m : Fin 4 → Y} (hT : IsPresented T Q m) :
    ∃ D, glueSepMap (g₁ := g') (n₁ := n + 1) (g₂ := 0) (n₂ := 3) (n := n + 4) (Nat.add_zero g')
        rfl (.mk C, .mk T) = .mk D ∧
      IsPresented D (Sym2.map Sum.inl '' C.nodePairs ∪ Sym2.map Sum.inr '' Q ∪
          {s(Sum.inl (C.mark (Fin.last (n + 1))), Sum.inr (m 3))})
        (liftMarks (fun k => Sum.inl (C.mark k.castSucc.castSucc))
          (Sum.inl (C.mark (Fin.last n).castSucc)) (Sum.inr (m 0)) (Sum.inr (m 1))
          (Sum.inr (m 2))) := by
  obtain ⟨D, hD, f, hf, hm⟩ := exists_presented_glueSepMap (g := g') (n := n + 4) (n₁ := n + 1)
    (n₂ := 3) (isPresented_self C) hT (Nat.add_zero g') rfl
  refine ⟨D, hD, f, hf, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := n + 1) (n := 3)).surjective j
  rw [hm]
  refine congrArg f.toEquiv
    ((congrArg (Sum.elim _ _) (finSumFinEquiv.symm_apply_apply i)).trans ?_)
  rcases i with i | i
  · induction i using Fin.lastCases with
    | last =>
      rw [show finSumFinEquiv (Sum.inl (Fin.last n) : Fin (n + 1) ⊕ Fin 3) =
        (Fin.last n).castSucc.castSucc.castSucc from Fin.ext rfl]
      simp [liftMarks]
    | cast i =>
      rw [show finSumFinEquiv (Sum.inl i.castSucc : Fin (n + 1) ⊕ Fin 3) =
        i.castSucc.castSucc.castSucc.castSucc from Fin.ext rfl]
      simp [liftMarks]
  · obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    · rw [show finSumFinEquiv (Sum.inr 0 : Fin (n + 1) ⊕ Fin 3) =
        (Fin.last (n + 1)).castSucc.castSucc from Fin.ext rfl]
      simp [liftMarks]
    · rw [show finSumFinEquiv (Sum.inr 1 : Fin (n + 1) ⊕ Fin 3) =
        (Fin.last (n + 2)).castSucc from Fin.ext rfl]
      simp [liftMarks]
    · rw [show finSumFinEquiv (Sum.inr 2 : Fin (n + 1) ⊕ Fin 3) =
        Fin.last (n + 3) from Fin.ext rfl]
      simp [liftMarks]

/-- Two spheres in the node are one of these, at a nodal sphere with the first two points on one
component. -/
theorem exists_twoSphere (h : g' + 1 = g)
    {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hr : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel σ x) = relabelMap g σ (e g n x))
    (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      e g n (M.glueSep h h' (x, y)) = glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
    (hn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
      e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x))
    (hsec : ∀ (g m : ℕ) (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)),
      e g (m + 2) (sectionMap M i pt x) = moduliSection g i (e 0 3 pt) (e g (m + 1) x))
    (pt : M.space 0 3) :
    ∃ t₀ : M.space 0 4, e 0 4 t₀ ∈ sameComponentSet 0 1 0 ∧
      (∀ x : M.space g' (n + 2), sphereBridge M h (x, t₀) = doubleSphere M h pt x) ∧
      ∀ T : StableNodalCurve 0 4, e 0 4 t₀ = .mk T → T.nodes ≠ 0 := by
  obtain ⟨S, hS, hSc, -⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  have hq : e 0 3 pt = .mk S := Subsingleton.elim _ _
  obtain ⟨D, hD, pD⟩ := exists_presented_moduliSection (m := 2) (isPresented_self S)
    (isPresented_self S) 0
  obtain ⟨T₀, hT₀, pT⟩ := exists_presented_relabelMap pD
    (extendPerm (Equiv.swap (1 : Fin 3) 2) * Equiv.swap (2 : Fin 4) 3)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, e 0 4 t₀ = .mk T₀ := (e 0 4).surjective _
  simp only [hS, image_empty, empty_union] at pT
  set q : Fin 4 → S.carrier ⊕ S.carrier :=
    ![Sum.inr (S.mark 0), Sum.inr (S.mark 1), Sum.inl (S.mark 1), Sum.inl (S.mark 2)] with hq'
  have pT₀ : IsPresented T₀ {s(Sum.inl (S.mark 0), Sum.inr (S.mark 2))} q := by
    obtain ⟨f, hf, hm⟩ := pT
    refine ⟨f, hf, fun j => (hm j).trans (congrArg f.toEquiv ?_)⟩
    dsimp only
    rw [show ∀ j : Fin 4, (extendPerm (Equiv.swap (1 : Fin 3) 2) *
      Equiv.swap (2 : Fin 4) 3).symm j = ![0, 3, 1, 2] j by decide]
    fin_cases j <;> rfl
  refine ⟨t₀, ?_, fun x => (e g (n + 2)).injective ?_, fun T hT => ?_⟩
  · rw [ht₀, mk_mem_sameComponentSet_iff pT₀]
    exact (isPreconnected_range continuous_inr).subset_connectedComponent
      ⟨S.mark 1, rfl⟩ ⟨S.mark 0, rfl⟩
  · obtain ⟨C, hC⟩ := exists_mk_eq (e g' (n + 2) x)
    obtain ⟨B, lB, pB⟩ := exists_presented_bridge (g' := g') (C := C) pT₀
    obtain ⟨R, lR, pR⟩ := exists_presented_loop pB h
    obtain ⟨L, lL, pL⟩ := exists_presented_lift_middle (C := C) hS
    obtain ⟨R', lR', pR'⟩ := exists_presented_loop pL h
    show e g (n + 2) (M.glueNonsep (g' := g') (n := n + 2) h (M.relabel _
        (M.glueSep (g₁ := g') (n₁ := n + 1) (g₂ := 0) (n₂ := 3) (n := n + 4) (Nat.add_zero g')
          rfl (x, t₀)))) =
      e g (n + 2) (M.glueNonsep (g' := g') (n := n + 2) h
        (M.relabel _ (sectionMap M _ pt (sectionMap M _ pt x))))
    rw [hn, hn, hr, hr, hs, hsec, hsec, hq, ht₀, ← hC, lB, lR, lL, lR']
    obtain ⟨φ, hφ⟩ := exists_biholomorph_mark_perm S (Equiv.swap 0 2)
    obtain ⟨u, hu⟩ := exists_biholomorph_sumCongr (biholRefl S.carrier) φ
    obtain ⟨w, hw⟩ := exists_biholomorph_sumSwap S.carrier S.carrier
    obtain ⟨v, hv⟩ := exists_biholomorph_sumCongr (biholRefl C.carrier) (biholTrans u w)
    obtain ⟨a, ha⟩ := exists_biholomorph_sumAssoc C.carrier S.carrier S.carrier
    have h0 : φ.toEquiv (S.mark 0) = S.mark 2 := hφ 0
    have h1 : φ.toEquiv (S.mark 1) = S.mark 1 := hφ 1
    have h2 : φ.toEquiv (S.mark 2) = S.mark 0 := hφ 2
    refine (pR.map v).mk_eq (pR'.map a) ?_ fun j => ?_
    · simp [hq', hu, hw, hv, ha, h0, h2, biholRefl, biholTrans, ← image_comp, comp_def,
        Sym2.map_map, image_union, image_insert_eq, Sym2.eq_swap]
      grind
    · induction j using Fin.lastCases with
      | last => simp [hq', hu, hw, hv, ha, biholRefl, biholTrans]
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp [hq', hu, hw, hv, ha, h1, biholRefl, biholTrans]
        | cast j => simp [hv, ha, biholRefl]
  · obtain ⟨f, hf, -⟩ := pT₀.of_mk_eq (ht₀.symm.trans hT)
    rw [← ncard_nodePairs, ← hf, image_singleton, ncard_singleton]
    exact one_ne_zero

/-- Any two four-pointed spheres are joined. -/
theorem joined_space_zero_four (hM : M.IsDeligneMumford) (t t' : M.space 0 4) : Joined t t' := by
  have := locallyPathConnectedSpace_moduli (g := 0) (n := 4) (by norm_num)
  obtain ⟨e, -⟩ := exists_moduliHomeomorph hM
  have := connectedSpace_space hM (g := 0) (n := 4) (by norm_num)
  have : LocallyPathConnectedSpace (M.space 0 4) :=
    (e 0 4).isOpenEmbedding.locallyPathConnectedSpace
  have := (pathConnectedSpace_iff_connectedSpace (X := M.space 0 4)).2 inferInstance
  exact PathConnectedSpace.joined t t'

/-- **A cut near the middle gluing to a bridge** is presented on the curve and a nodal sphere, cut
at the node of the sphere. -/
theorem exists_presented_of_loopGlue_eq_sphereBridge
    {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hr : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel σ x) = relabelMap g σ (e g n x))
    (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      e g n (M.glueSep h h' (x, y)) = glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
    (hn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
      e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x))
    (h : g' + 1 = g) {p : M.space g' (n + 4)} {x : M.space g' (n + 2)} {t : M.space 0 4}
    (hp : loopGlue M h p = sphereBridge M h (x, t)) {C : StableNodalCurve g' (n + 2)}
    (hx : e g' (n + 2) x = .mk C) {T : StableNodalCurve 0 4} (ht : e 0 4 t = .mk T)
    (hO : e g' (n + 4) p ∈ nearMiddle g' n) :
    ∃ u v : T.carrier, s(u, v) ∈ T.nodePairs ∧ u ∈ connectedComponent (T.mark 1) ∧
      v ∈ connectedComponent (T.mark 2) ∧ ∃ A, e g' (n + 4) p = .mk A ∧ IsPresented A
        ((Sym2.map Sum.inl '' C.nodePairs ∪ Sym2.map Sum.inr '' T.nodePairs ∪
          {s(Sum.inl (C.mark (Fin.last (n + 1))), Sum.inr (T.mark 3))} ∪
          {s(Sum.inl (C.mark (Fin.last n).castSucc), Sum.inr (T.mark 0))}) \
            {s(Sum.inr u, Sum.inr v)})
        (liftMarks (fun k => Sum.inl (C.mark k.castSucc.castSucc)) (Sum.inr u) (Sum.inr v)
          (Sum.inr (T.mark 1)) (Sum.inr (T.mark 2))) := by
  obtain ⟨D, hD, pD'⟩ := exists_presented_bridge (g' := g') (C := C) (isPresented_self T)
  obtain ⟨A, hA⟩ := exists_mk_eq (e g' (n + 4) p)
  have heq : glueNonsepMap (n := n + 2) h (relabelMap g' (pairExchange n) (.mk A)) =
      glueNonsepMap (n := n + 2) h (relabelMap g' (pairExchange n) (.mk D)) := by
    refine Eq.trans ?_ ((congrArg (e g (n + 2)) hp).trans ?_)
    · show _ = e g (n + 2) (M.glueNonsep (g' := g') (n := n + 2) h (M.relabel _ p))
      rw [hn, hr, ← hA]
    · show e g (n + 2) (M.glueNonsep (g' := g') (n := n + 2) h
        (M.relabel _ (M.glueSep (g₁ := g') (n₁ := n + 1) (g₂ := 0) (n₂ := 3) (n := n + 4)
          (Nat.add_zero g') rfl (x, t)))) = _
      rw [hn, hr, hs, hx, ht, hD]
  obtain ⟨u, v, huv, pA⟩ := exists_presented_of_loop_eq pD' h heq
  rw [← hA] at hO
  obtain ⟨hu, hv⟩ := hO
  rw [mk_mem_sameComponentSet_iff pA] at hu hv
  simp only [liftMarks, Fin.snoc_castSucc, Fin.snoc_last] at hu hv
  rw [← image_connectedComponent_eq IsOpenEmbedding.inr isClosed_range_inr] at hu hv
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨v, hv, rfl⟩ := hv
  refine ⟨u, v, ?_, hu, hv, A, hA.symm, pA⟩
  rcases huv with ((⟨w, -, hw⟩ | ⟨w, hw, hwe⟩) | hw) | hw
  · obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 (hw.symm ▸ Sym2.mem_mk_left (Sum.inr u) (Sum.inr v) :
      (Sum.inr u : C.carrier ⊕ T.carrier) ∈ Sym2.map Sum.inl w)
    exact absurd ha Sum.inl_ne_inr
  · rw [← Sym2.map_mk, (Sym2.map.injective Sum.inr_injective).eq_iff] at hwe
    exact hwe ▸ hw
  all_goals simp at hw

/-- **Cuts near the middle gluing to one bridge are equal.** -/
theorem eq_of_loopGlue_eq_sphereBridge (h : g' + 1 = g)
    {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hr : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel σ x) = relabelMap g σ (e g n x))
    (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      e g n (M.glueSep h h' (x, y)) = glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
    (hn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
      e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x))
    {p p' : M.space g' (n + 4)} {x : M.space g' (n + 2)} {t : M.space 0 4}
    (hp : loopGlue M h p = sphereBridge M h (x, t))
    (hp' : loopGlue M h p' = sphereBridge M h (x, t))
    (ht : e 0 4 t ∈ sameComponentSet 0 1 0) (hO : e g' (n + 4) p ∈ nearMiddle g' n)
    (hO' : e g' (n + 4) p' ∈ nearMiddle g' n) : p = p' := by
  obtain ⟨C, hC⟩ := exists_mk_eq (e g' (n + 2) x)
  obtain ⟨T, hT⟩ := exists_mk_eq (e 0 4 t)
  rw [← hT] at ht
  obtain ⟨u, v, huv, hu, -, A, hA, pA⟩ :=
    exists_presented_of_loopGlue_eq_sphereBridge hr hs hn h hp hC.symm hT.symm hO
  obtain ⟨u', v', huv', hu', hv', A', hA', pA'⟩ :=
    exists_presented_of_loopGlue_eq_sphereBridge hr hs hn h hp' hC.symm hT.symm hO'
  obtain ⟨rfl, rfl⟩ := eq_of_node_sides
    ((mk_mem_sameComponentSet_iff (isPresented_self T)).1 ht) huv huv' hu hu' hv'
  exact (e g' (n + 4)).injective (hA.trans ((pA.mk_eq pA' rfl fun _ => rfl).trans hA'.symm))

/-- The exchange of the pairs is an involution. -/
theorem relabel_pairExchange_pairExchange (p : M.space g' (n + 4)) :
    M.relabel (pairExchange n) (M.relabel (pairExchange n) p) = p := by
  rw [relabel_relabel, show pairExchange n * pairExchange n = 1 from Equiv.ext fun j => by
    simp only [pairExchange, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def,
      Fin.ext_iff]
    split_ifs <;> simp_all, relabel_one_apply]

/-- The exchange of the branches, labelled last. -/
theorem relabel_swap_pairExchange (p : M.space g' (n + 4)) :
    M.relabel (Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 3)))
        (M.relabel (pairExchange n) p) =
      M.relabel (pairExchange n) (branchExchangeMap M p) := by
  show _ = M.relabel (pairExchange n) (M.relabel _ p)
  rw [relabel_relabel, relabel_relabel, Equiv.mul_swap_eq_swap_mul]
  refine congrArg (fun σ => M.relabel (σ * pairExchange n) p) ?_
  congr 1 <;> simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff]

/-- The order of the branches does not matter for gluing them. -/
theorem loopGlue_branchExchange (h : g' + 1 = g) (p : M.space g' (n + 4)) :
    loopGlue M h (branchExchangeMap M p) = loopGlue M h p := by
  show M.glueNonsep h (M.relabel _ (branchExchangeMap M p)) = M.glueNonsep h (M.relabel _ p)
  rw [← relabel_swap_pairExchange]
  exact DFunLike.congr_fun (congrArg TopCat.Hom.hom (M.glueNonsep_swap (n := n + 2) h))
    (M.relabel (pairExchange n) p)

/-- The exchange of the branches is an involution. -/
theorem branchExchange_branchExchange (p : M.space g' (n + 4)) :
    branchExchangeMap M (branchExchangeMap M p) = p := by
  show M.relabel _ (M.relabel _ p) = p
  rw [relabel_relabel, Equiv.swap_mul_self, relabel_one_apply]

/-- The cut between the spheres is near the middle. -/
theorem middleCut_mem_nearMiddle
    {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hsec : ∀ (g m : ℕ) (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)),
      e g (m + 2) (sectionMap M i pt x) = moduliSection g i (e 0 3 pt) (e g (m + 1) x))
    (pt : M.space 0 3) (x : M.space g' (n + 2)) :
    e g' (n + 4) (middleCut M pt x) ∈ nearMiddle g' n := by
  obtain ⟨S, hS, hSc, -⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  have hq : e 0 3 pt = .mk S := Subsingleton.elim _ _
  obtain ⟨C, hC⟩ := exists_mk_eq (e g' (n + 2) x)
  obtain ⟨D, l, p⟩ := exists_presented_lift_middle (C := C) hS
  rw [show e g' (n + 4) (middleCut M pt x) = .mk D by
    show e g' (n + 4) (sectionMap M _ pt (sectionMap M _ pt x)) = _
    rw [hsec, hsec, hq, ← hC, l]]
  refine ⟨?_, ?_⟩ <;> rw [mk_mem_sameComponentSet_iff p] <;>
    simp only [liftMarks, Fin.snoc_castSucc, Fin.snoc_last]
  · exact (isPreconnected_range (continuous_inl.comp continuous_inr)).subset_connectedComponent
      (mem_range_self (S.mark 1)) (mem_range_self (S.mark 0))
  · exact (isPreconnected_range continuous_inr).subset_connectedComponent
      (mem_range_self (S.mark 1)) (mem_range_self (S.mark 0))

/-- **The deformation of the two spheres into one**: near the two graphs of the cut between the
spheres the only solutions of the gluing equation are these graphs. -/
theorem exists_deformation (hM : M.IsDeligneMumford) (h : g' + 1 = g) (pt : M.space 0 3) :
    ∃ (Lam : Type 1) (_ : TopologicalSpace Lam) (_ : T2Space Lam) (_ : CompactSpace Lam)
      (Φ : C(M.space g' (n + 2) × Lam, M.space g (n + 2))) (t₀ t₁ : Lam),
      t₁ ≠ t₀ ∧ Joined t₀ t₁ ∧
      (∀ x, Φ (x, t₀) = M.glueNonsep (n := n + 2) h (middleLift M pt x)) ∧
      ∃ O : Set (M.space g' (n + 2 + 2) × (M.space g' (n + 2) × Lam)), IsOpen O ∧
        (∀ x, (middleLift M pt x, (x, t₀)) ∈ O ∧
          (M.relabel (Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 2 + 1)))
            (middleLift M pt x), (x, t₀)) ∈ O) ∧
        ∀ w ∈ O, M.glueNonsep (n := n + 2) h w.1 = Φ w.2 → w.2.2 = t₀ ∧
          (w.1 = middleLift M pt w.2.1 ∨ w.1 = M.relabel
            (Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 2 + 1)))
              (middleLift M pt w.2.1)) := by
  obtain ⟨e, hr, hs, hn, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  obtain ⟨t₀, ht₀, hΦ, hnode⟩ := exists_twoSphere (n := n) h hr hs hn hsec pt
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : M.space 0 4, ∃ T : StableNodalCurve 0 4,
      T.nodes = 0 ∧ StableNodalCurve.Moduli.mk T = e 0 4 t₁ := by
    obtain ⟨y, T, hT, rfl⟩ : ({x : StableNodalCurve.Moduli 0 4 |
        ∃ C : StableNodalCurve 0 4, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x}).Nonempty :=
      (dense_smooth exists_modelFamily).nonempty_iff.2 ⟨e 0 4 t₀⟩
    exact ⟨(e 0 4).symm (.mk T), T, hT, ((e 0 4).apply_symm_apply _).symm⟩
  have := compactSpace_moduli 0 4
  have := t2Space 0 4
  have := (e 0 4).symm.compactSpace
  have := (e 0 4).symm.t2Space
  refine ⟨M.space 0 4, inferInstance, inferInstance, inferInstance, sphereBridge M h, t₀, t₁,
    ?_, joined_space_zero_four hM _ _, hΦ, ?_⟩
  · rintro rfl
    obtain ⟨T, hT, hTe⟩ := ht₁
    exact hnode T hTe.symm hT
  have hmid := middleCut_mem_nearMiddle (n := n) (g' := g') hsec pt
  -- near the cut the sphere is nodal, so it is the two spheres
  have main : ∀ {p x t}, loopGlue M h p = sphereBridge M h (x, t) →
      e 0 4 t ∈ sameComponentSet 0 1 0 → e g' (n + 4) p ∈ nearMiddle g' n →
      t = t₀ ∧ p = middleCut M pt x := by
    intro p x t hp ht hO
    obtain ⟨C, hC⟩ := exists_mk_eq (e g' (n + 2) x)
    obtain ⟨T, hT⟩ := exists_mk_eq (e 0 4 t)
    obtain ⟨T₀, hT₀⟩ := exists_mk_eq (e 0 4 t₀)
    obtain ⟨u, v, huv, -⟩ :=
      exists_presented_of_loopGlue_eq_sphereBridge hr hs hn h hp hC.symm hT.symm hO
    have hne : T.nodes ≠ 0 := by
      rw [← ncard_nodePairs]
      exact ncard_ne_zero_of_mem huv (finite_range _)
    obtain rfl : t = t₀ := (e 0 4).injective <| by
      rw [← hT, ← hT₀]
      exact mk_eq_of_nodal_zero_four hne (hnode T₀ hT₀.symm) (hT ▸ ht) (hT₀ ▸ ht₀)
    exact ⟨rfl, eq_of_loopGlue_eq_sphereBridge h hr hs hn hp
      (hΦ x).symm ht hO (hmid x)⟩
  refine ⟨{w | e 0 4 w.2.2 ∈ sameComponentSet 0 1 0 ∧
      (e g' (n + 4) (M.relabel (pairExchange n) w.1) ∈ nearMiddle g' n ∨
        e g' (n + 4) (branchExchangeMap M (M.relabel (pairExchange n) w.1)) ∈ nearMiddle g' n)},
    ?_, fun x => ⟨⟨ht₀, Or.inl ?_⟩, ht₀, Or.inr ?_⟩, ?_⟩
  · have hN : IsOpen (nearMiddle g' n) :=
      (isOpen_sameComponentSet _ _).inter (isOpen_sameComponentSet _ _)
    have hR : Continuous fun w : M.space g' (n + 2 + 2) × (M.space g' (n + 2) × M.space 0 4) =>
        M.relabel (g := g') (pairExchange n) w.1 :=
      (M.relabel (g := g') (pairExchange n)).hom.continuous.comp continuous_fst
    exact ((isOpen_sameComponentSet _ _).preimage
        ((e 0 4).continuous.comp (continuous_snd.comp continuous_snd))).inter
      ((hN.preimage ((e g' (n + 4)).continuous.comp hR)).union
        (hN.preimage ((e g' (n + 4)).continuous.comp ((branchExchangeMap M).continuous.comp hR))))
  · show e g' (n + 4) (M.relabel _ (M.relabel _ (middleCut M pt x))) ∈ _
    rw [relabel_pairExchange_pairExchange]
    exact hmid x
  · show e g' (n + 4) (branchExchangeMap M (M.relabel _
      (M.relabel _ (M.relabel (pairExchange n) (middleCut M pt x))))) ∈ _
    rw [relabel_swap_pairExchange, relabel_pairExchange_pairExchange, branchExchange_branchExchange]
    exact hmid x
  rintro ⟨p, x, t⟩ ⟨ht, hO⟩ hp
  have hp' : loopGlue M h (M.relabel (pairExchange n) p) = sphereBridge M h (x, t) := by
    show M.glueNonsep h (M.relabel _ (M.relabel _ p)) = _
    rw [relabel_pairExchange_pairExchange]
    exact hp
  rcases hO with hO | hO
  · obtain ⟨htt, hpp⟩ := main hp' ht hO
    exact ⟨htt, Or.inl ((relabel_pairExchange_pairExchange p).symm.trans
      (congrArg (M.relabel (pairExchange n)) hpp))⟩
  · obtain ⟨htt, hpp⟩ := main ((loopGlue_branchExchange h _).trans hp') ht hO
    refine ⟨htt, Or.inr ?_⟩
    show p = M.relabel _ (M.relabel (pairExchange n) (middleCut M pt x))
    rw [← hpp, relabel_swap_pairExchange, branchExchange_branchExchange,
      relabel_pairExchange_pairExchange]

end StableMappingClass.Recon
