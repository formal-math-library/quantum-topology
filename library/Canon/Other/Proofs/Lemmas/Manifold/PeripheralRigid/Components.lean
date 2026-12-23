import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Outside
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Rigidity by components

Every component of a proper compact side in a connected manifold meets its edge, and paths between
points of a component stay in it. So a side is peripherally rigid when the sides that its
components are, are rigid.

## Main results

* `Canon.Chartwise.IsPeripherallyRigid.of_components`
* `Canon.Chartwise.IsCompactSide.isPreconnected_of_boundaryPathIso`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)

namespace Canon

namespace Chartwise

section

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {h k : M → ℝ} {h' k' : N → ℝ}

/-- The structure along the edges of two sides restricts to parts of them that are clopen; paths
that correspond in the parts correspond in the sides. -/
theorem exists_boundaryPathIso_restrict {b : {x // h x = 0} ≃ₜ {x // h' x = 0}}
    (Θ : BoundaryPathIso (edgeIncl h) (edgeIncl h') (b : C(_, _)))
    (hk : ∀ x, 0 ≤ k x → 0 ≤ h x) (hk' : ∀ x, 0 ≤ k' x → 0 ≤ h' x)
    (hk₀ : ∀ x, k x = 0 → h x = 0) (hk₀' : ∀ x, k' x = 0 → h' x = 0)
    (hc : IsClopen {x : {x // 0 ≤ h x} | 0 ≤ k x.1})
    (hc' : IsClopen {x : {x // 0 ≤ h' x} | 0 ≤ k' x.1})
    (hb : ∀ x : {x // h x = 0}, k x.1 = 0 ↔ k' (b x).1 = 0) :
    ∃ b₀ : {x // k x = 0} ≃ₜ {x // k' x = 0},
      (∀ x, (b₀ x).1 = (b ⟨x.1, hk₀ _ x.2⟩).1) ∧
        ∃ Θ₀ : BoundaryPathIso (edgeIncl k) (edgeIncl k') (b₀ : C(_, _)),
          ∀ x y (p : Path (edgeIncl k x) (edgeIncl k y))
            (q : Path (edgeIncl k' (b₀ x)) (edgeIncl k' (b₀ y))),
            Θ₀.toEquiv x y (.mk p) = .mk q →
              ∀ (p' : Path (edgeIncl h ⟨x.1, hk₀ _ x.2⟩) (edgeIncl h ⟨y.1, hk₀ _ y.2⟩))
                (q' : Path (edgeIncl h' (b ⟨x.1, hk₀ _ x.2⟩)) (edgeIncl h' (b ⟨y.1, hk₀ _ y.2⟩))),
                (∀ t, (p' t).1 = (p t).1) → (∀ t, (q' t).1 = (q t).1) →
                  Θ.toEquiv _ _ (.mk p') = .mk q' := by
  have h1 : ∀ y : {x // k' x = 0}, k (b.symm ⟨y.1, hk₀' _ y.2⟩).1 = 0 := fun y =>
    (hb _).2 (by rw [b.apply_symm_apply]; exact y.2)
  let b₀ : {x // k x = 0} ≃ₜ {x // k' x = 0} :=
    { toFun := fun x => ⟨(b ⟨x.1, hk₀ _ x.2⟩).1, (hb _).1 x.2⟩
      invFun := fun y => ⟨(b.symm ⟨y.1, hk₀' _ y.2⟩).1, h1 y⟩
      left_inv := fun x => Subtype.ext ((congrArg (fun w => (b.symm w).1) (Subtype.ext rfl)).trans
        (congrArg Subtype.val (b.symm_apply_apply ⟨x.1, hk₀ _ x.2⟩)))
      right_inv := fun y => Subtype.ext ((congrArg (fun w => (b w).1) (Subtype.ext rfl)).trans
        (congrArg Subtype.val (b.apply_symm_apply ⟨y.1, hk₀' _ y.2⟩)))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let j : C({x // 0 ≤ k x}, {x // 0 ≤ h x}) := ⟨fun x => ⟨x.1, hk _ x.2⟩, by fun_prop⟩
  let j' : C({x // 0 ≤ k' x}, {x // 0 ≤ h' x}) := ⟨fun x => ⟨x.1, hk' _ x.2⟩, by fun_prop⟩
  let a : C({x // k x = 0}, {x // h x = 0}) := ⟨fun x => ⟨x.1, hk₀ _ x.2⟩, by fun_prop⟩
  have hje : IsEmbedding j := IsEmbedding.inclusion (fun x hx => hk x hx)
  have hje' : IsEmbedding j' := IsEmbedding.inclusion (fun x hx => hk' x hx)
  have hjr : IsClopen (range j) := by
    convert hc using 1
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
  have hjr' : IsClopen (range j') := by
    convert hc' using 1
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
  let E := fun x y => Equiv.ofBijective _ (bijective_quotient_map_of_isClopen_range hje hjr x y)
  let E' := fun x y => Equiv.ofBijective _ (bijective_quotient_map_of_isClopen_range hje' hjr' x y)
  refine ⟨b₀, fun x => rfl, ⟨
    { toEquiv := fun x y => (E (edgeIncl k x) (edgeIncl k y)).trans
        ((Θ.toEquiv (a x) (a y)).trans (E' (edgeIncl k' (b₀ x)) (edgeIncl k' (b₀ y))).symm)
      map_trans := fun x y z γ δ => ?_
      map_boundary := fun x y α => ?_ }, fun x y p q hpq p' q' hp' hq' => ?_⟩⟩
  · refine (E' _ _).symm_apply_eq.2 ?_
    show Θ.toEquiv (a x) (a z) ((γ.trans δ).map j) =
      (Quotient.trans
        ((E' (edgeIncl k' (b₀ x)) (edgeIncl k' (b₀ y))).symm
          (Θ.toEquiv (a x) (a y) (γ.map j)))
        ((E' (edgeIncl k' (b₀ y)) (edgeIncl k' (b₀ z))).symm
          (Θ.toEquiv (a y) (a z) (δ.map j)))).map j'
    induction γ using Path.Homotopic.Quotient.ind with | mk c => ?_
    induction δ using Path.Homotopic.Quotient.ind with | mk d => ?_
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
      Path.Homotopic.Quotient.mk_trans]
    refine (Θ.map_trans (a x) (a y) (a z) _ _).trans ?_
    generalize hu : (E' (edgeIncl k' (b₀ x)) (edgeIncl k' (b₀ y))).symm
      (Θ.toEquiv (a x) (a y) ((Path.Homotopic.Quotient.mk c).map j)) = u
    generalize hv : (E' (edgeIncl k' (b₀ y)) (edgeIncl k' (b₀ z))).symm
      (Θ.toEquiv (a y) (a z) ((Path.Homotopic.Quotient.mk d).map j)) = v
    have hu' := (Equiv.symm_apply_eq _).1 hu
    have hv' := (Equiv.symm_apply_eq _).1 hv
    refine (congrArg₂ Quotient.trans hu' hv').trans ?_
    clear hu hv hu' hv'
    induction u using Path.Homotopic.Quotient.ind with | mk u' => ?_
    induction v using Path.Homotopic.Quotient.ind with | mk v' => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans u' v' j'.continuous).symm
  · refine (E' _ _).symm_apply_eq.2 ?_
    induction α using Path.Homotopic.Quotient.ind with | mk c => ?_
    exact (Θ.map_boundary (a x) (a y) (.mk (c.map a.continuous))).trans rfl
  · have hm := (E' _ _).symm_apply_eq.1 hpq
    rw [show p' = p.map j.continuous from Path.ext (funext fun t => Subtype.ext (hp' t)),
      show q' = q.map j'.continuous from Path.ext (funext fun t => Subtype.ext (hq' t))]
    exact hm

end

section

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {h : M → ℝ}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A compact side of a noncompact manifold is proper. -/
theorem IsCompactSide.ne_univ [NoncompactSpace M] (hh : IsCompactSide h) :
    {x | 0 ≤ h x} ≠ univ :=
  hh.isCompact.ne_univ

variable [ConnectedSpace M]

/-- A compact side with the boundary path structure of a path connected one is connected. -/
theorem IsCompactSide.isPreconnected_of_boundaryPathIso {N : Type*} [TopologicalSpace N]
    {h' : N → ℝ} [PathConnectedSpace {x // 0 ≤ h' x}] (hh : IsCompactSide h)
    (hne : {x | 0 ≤ h x} ≠ univ)
    {b : {x // h x = 0} ≃ₜ {x // h' x = 0}}
    (Θ : BoundaryPathIso (edgeIncl h) (edgeIncl h') (b : C(_, _))) :
    IsPreconnected {x | 0 ≤ h x} := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨z, hz, hz0⟩ := hh.exists_zero_mem_component hne hx
  obtain ⟨w, hw, hw0⟩ := hh.exists_zero_mem_component hne hy
  let γ := (Θ.toEquiv ⟨z, hz0⟩ ⟨w, hw0⟩).symm (.mk (PathConnectedSpace.somePath _ _))
  obtain ⟨p, -⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have hwz : w ∈ connectedComponentIn {x | 0 ≤ h x} z :=
    (isPreconnected_range (continuous_subtype_val.comp p.continuous)).subset_connectedComponentIn
      ⟨0, congrArg Subtype.val p.source⟩ (range_subset_iff.2 fun t => (p t).2)
      ⟨1, congrArg Subtype.val p.target⟩
  refine ⟨connectedComponentIn {x | 0 ≤ h x} x, connectedComponentIn_subset _ _,
    mem_connectedComponentIn (F := {x | 0 ≤ h x}) hx, ?_, isPreconnected_connectedComponentIn⟩
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hwz, ← connectedComponentIn_eq hw]
  exact mem_connectedComponentIn (F := {x | 0 ≤ h x}) hy

/-- A proper compact side is rigid when the sides that its components are, are rigid. -/
theorem IsPeripherallyRigid.of_components [SigmaCompactSpace M] {N : Type} [TopologicalSpace N]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [ConnectedSpace N] {h' : N → ℝ} (hh' : IsCompactSide h') (hne' : {x | 0 ≤ h' x} ≠ univ)
    (hc : ∀ x, 0 ≤ h' x → ∃ k : N → ℝ,
      {y | 0 ≤ k y} = connectedComponentIn {y | 0 ≤ h' y} x ∧
      {y | k y = 0} = connectedComponentIn {y | 0 ≤ h' y} x ∩ {y | h' y = 0} ∧
      IsPeripherallyRigid M k) : IsPeripherallyRigid M h' := by
  intro h hh hb hne b Θ
  classical
  have := hh.locallyPathConnectedSpace
  have := hh'.locallyPathConnectedSpace
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  set X := {y | 0 ≤ h y}
  set X' := {y | 0 ≤ h' y}
  have hcl : ∀ {L : Type} [TopologicalSpace L] {f : L → ℝ}
      [LocallyPathConnectedSpace {y | 0 ≤ f y}] (x),
      0 ≤ f x → IsClopen {y : {y // 0 ≤ f y} | y.1 ∈ connectedComponentIn {y | 0 ≤ f y} x} :=
    fun {L} _ {f} _ x hx => by
      show IsClopen {y : {y | 0 ≤ f y} | y.1 ∈ connectedComponentIn {y | 0 ≤ f y} x}
      convert isClopen_connectedComponent (x := (⟨x, hx⟩ : {y | 0 ≤ f y})) using 1
      ext y
      rw [mem_ofPred_eq, connectedComponentIn_eq_image (show x ∈ {y | 0 ≤ f y} from hx)]
      exact ⟨fun ⟨z, hz, hzy⟩ => Subtype.ext hzy ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
  -- edge points lie in one component together with their images
  have hcomp : ∀ z w : {x // h x = 0}, w.1 ∈ connectedComponentIn X z.1 ↔
      (b w).1 ∈ connectedComponentIn X' (b z).1 := by
    have join : ∀ {L : Type} [TopologicalSpace L] {f : L → ℝ}
        [LocallyPathConnectedSpace {y | 0 ≤ f y}] (z w : {y | 0 ≤ f y}),
        w.1 ∈ connectedComponentIn {y | 0 ≤ f y} z.1 ↔
          Nonempty (Quotient z w) := fun {L} _ {f} _ z w => by
      rw [connectedComponentIn_eq_image z.2, mem_image]
      refine ⟨fun ⟨v, hv, hvw⟩ => ?_, fun ⟨γ⟩ => ⟨w, ?_, rfl⟩⟩
      · have : v ∈ pathComponent (⟨z.1, z.2⟩ : {y | 0 ≤ f y}) := by
          rwa [pathComponent_eq_connectedComponent]
        rw [Subtype.ext hvw] at this
        exact ⟨.mk this.somePath⟩
      · induction γ using Path.Homotopic.Quotient.ind with | mk c => ?_
        exact pathComponent_subset_component _ ⟨c⟩
    exact fun z w => (join (edgeIncl h z) (edgeIncl h w)).trans
      ((Θ.toEquiv z w).nonempty_congr.trans (join (edgeIncl h' (b z)) (edgeIncl h' (b w))).symm)
  -- the pieces
  have hpiece : ∀ z : {x // h x = 0}, ∃ H : connectedComponentIn X z.1 →
      connectedComponentIn X' (b z).1, Continuous H ∧ Bijective H ∧
        (∀ w : {x // h x = 0}, ∀ hw : w.1 ∈ connectedComponentIn X z.1,
          (H ⟨w.1, hw⟩).1 = (b w).1) ∧
        ∀ (w w' : {x // h x = 0}) (p : Path (edgeIncl h w) (edgeIncl h w'))
          (hp : ∀ t, (p t).1 ∈ connectedComponentIn X z.1)
          (q : Path (edgeIncl h' (b w)) (edgeIncl h' (b w'))),
          (∀ t, (q t).1 = (H ⟨(p t).1, hp t⟩).1) → Θ.toEquiv w w' (.mk p) = .mk q := by
    intro z
    obtain ⟨k', hk', hk₀', hrig⟩ := hc (b z).1 (edgeIncl h' (b z)).2
    obtain ⟨k, hk, hkX, hkp, hk₀⟩ := hh.exists_component (edgeIncl h z).2
    have hkb : SpheresBoundBalls {y | 0 < k y} := hkp ▸ hb.component ⟨z.1, rfl⟩
    have hsub : ∀ x, 0 ≤ k x → 0 ≤ h x := fun x hx =>
      connectedComponentIn_subset X z.1 (hkX.le hx)
    have hsub' : ∀ x, 0 ≤ k' x → 0 ≤ h' x := fun x hx =>
      connectedComponentIn_subset X' (b z).1 (hk'.le hx)
    obtain ⟨b₀, hb₀, Θ₀, hΘ₀⟩ := exists_boundaryPathIso_restrict Θ hsub hsub'
      (fun x hx => (hk₀.le hx).2) (fun x hx => (hk₀'.le hx).2)
      ((congrArg (fun s => {y : {y // 0 ≤ h y} | y.1 ∈ s}) hkX) ▸ hcl z.1 (edgeIncl h z).2)
      ((congrArg (fun s => {y : {y // 0 ≤ h' y} | y.1 ∈ s}) hk') ▸ hcl (b z).1
        (edgeIncl h' (b z)).2)
      (fun w => ⟨fun hw => hk₀'.ge ⟨(hcomp z w).1 (hk₀.le hw).1, (b w).2⟩,
        fun hw => hk₀.ge ⟨(hcomp z w).2 (hk₀'.le hw).1, w.2⟩⟩)
    obtain ⟨H, hH, hHΘ⟩ := hrig k hk hkb (fun he => hne (univ_subset_iff.1
      (he.ge.trans (hkX.le.trans (connectedComponentIn_subset _ _))))) b₀ Θ₀
    let e := ((Homeomorph.setCongr hkX).symm.trans H).trans (Homeomorph.setCongr hk')
    refine ⟨e, e.continuous, e.bijective, fun w hw => ?_, fun w w' p hp q hq => ?_⟩
    · show (H ⟨w.1, hkX.ge hw⟩).1 = (b w).1
      have hw₀ : k w.1 = 0 := hk₀.ge ⟨hw, w.2⟩
      exact ((congrArg Subtype.val (hH ⟨w.1, hw₀⟩)).trans (hb₀ ⟨w.1, hw₀⟩))
    have hw₀ : ∀ v : {x // h x = 0}, ∀ t, (p t).1 = v.1 → k v.1 = 0 := fun v t ht =>
      hk₀.ge ⟨ht ▸ hp t, v.2⟩
    let p₀ : Path (edgeIncl k ⟨w.1, hw₀ w 0 (congrArg Subtype.val p.source)⟩)
        (edgeIncl k ⟨w'.1, hw₀ w' 1 (congrArg Subtype.val p.target)⟩) :=
      ⟨⟨fun t => ⟨(p t).1, hkX.ge (hp t)⟩, by fun_prop⟩, Subtype.ext (by simp; rfl),
        Subtype.ext (by simp; rfl)⟩
    refine hΘ₀ _ _ p₀ ((p₀.map H.continuous).cast (hH _).symm (hH _).symm)
      ((hHΘ _ _ _).trans (quotientHomeomorphEquiv_mk H _ _ p₀ fun t => rfl)) p q (fun t => rfl)
      fun t => ?_
    exact hq t
  choose P hPc hPb hP hPΘ using hpiece
  -- a point of the edge in each component, that depends on the component alone
  let sel : Set M → {x // h x = 0} → {x // h x = 0} := fun C z₀ =>
    if hC : ∃ z : {x // h x = 0}, z.1 ∈ C then hC.choose else z₀
  have hzero : ∀ x : X, ∃ z : {x // h x = 0}, z.1 ∈ connectedComponentIn X x.1 := fun x =>
    let ⟨z, hz, hz0⟩ := hh.exists_zero_mem_component hne x.2
    ⟨⟨z, hz0⟩, hz⟩
  let zc : X → {x // h x = 0} := fun x => sel (connectedComponentIn X x.1) (hzero x).choose
  have hzc : ∀ x, connectedComponentIn X (zc x).1 = connectedComponentIn X x.1 := fun x => by
    refine (connectedComponentIn_eq ?_).symm
    simp only [zc, sel, dif_pos (hzero x)]
    exact (hzero x).choose_spec
  have hsame : ∀ x y, connectedComponentIn X x.1 = connectedComponentIn X y.1 → zc x = zc y :=
    fun x y hxy => by
      simp only [zc, sel, dif_pos (hzero x), dif_pos (hzero y)]
      congr 2
      exact funext fun z => by rw [hxy]
  have hmem : ∀ x : X, x.1 ∈ connectedComponentIn X (zc x).1 := fun x =>
    (hzc x).ge (mem_connectedComponentIn x.2)
  let Hv : X → N := fun x => (P (zc x) ⟨x.1, hmem x⟩).1
  have hP' : ∀ (x : X) (w : {x // h x = 0}), zc x = w → ∀ hx : x.1 ∈ connectedComponentIn X w.1,
      Hv x = (P w ⟨x.1, hx⟩).1 := fun x w e hx => by
    subst e
    rfl
  let H : X → {x // 0 ≤ h' x} := fun x =>
    ⟨Hv x, connectedComponentIn_subset X' _ (P (zc x) ⟨x.1, hmem x⟩).2⟩
  have hcX : ∀ x y : X, y.1 ∈ connectedComponentIn X (zc x).1 → zc y = zc x := fun x y hy =>
    hsame y x ((connectedComponentIn_eq hy).symm.trans (hzc x))
  have hHc : Continuous H := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
      ((hcl (zc x).1 (edgeIncl h (zc x)).2).isOpen.mem_nhds (hmem x))
    exact ((continuous_subtype_val.comp (hPc (zc x))).comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y => y.2)).congr
        fun y => (hP' y.1 _ (hcX x y.1 y.2) y.2).symm
  have hHb : Bijective H := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have hv : Hv x = Hv y := congrArg Subtype.val hxy
      have h1 := connectedComponentIn_eq (P (zc x) ⟨x.1, hmem x⟩).2
      have h2 := connectedComponentIn_eq (P (zc y) ⟨y.1, hmem y⟩).2
      have hzw : (zc x).1 ∈ connectedComponentIn X (zc y).1 := (hcomp (zc y) (zc x)).2 (by
        rw [h2, show (P (zc y) ⟨y.1, hmem y⟩).1 = (P (zc x) ⟨x.1, hmem x⟩).1 from hv.symm, ← h1]
        exact mem_connectedComponentIn (edgeIncl h' (b (zc x))).2)
      have hx : x.1 ∈ connectedComponentIn X (zc y).1 := by
        rw [connectedComponentIn_eq hzw]
        exact hmem x
      exact Subtype.ext (congrArg (fun w : connectedComponentIn X (zc y).1 => w.1)
        ((hPb (zc y)).1 (Subtype.ext ((hP' x _ (hcX y x hx) hx).symm.trans hv))))
    · obtain ⟨u, hu, hu0⟩ := hh'.exists_zero_mem_component hne' y.2
      set z := edgeIncl h (b.symm ⟨u, hu0⟩)
      have hwz : (zc z).1 ∈ connectedComponentIn X z.1 := by
        rw [← hzc z]
        exact mem_connectedComponentIn (edgeIncl h (zc z)).2
      have hy : y.1 ∈ connectedComponentIn X' (b (zc z)).1 := by
        rw [← connectedComponentIn_eq ((hcomp (b.symm ⟨u, hu0⟩) (zc z)).1 hwz),
          b.apply_symm_apply]
        rw [← connectedComponentIn_eq hu]
        exact mem_connectedComponentIn y.2
      obtain ⟨⟨x, hx⟩, hxy⟩ := (hPb (zc z)).2 ⟨y.1, hy⟩
      let x' : X := ⟨x, connectedComponentIn_subset _ _ hx⟩
      exact ⟨x', Subtype.ext ((hP' x' _ (hcX z x' hx) hx).trans (congrArg Subtype.val hxy))⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H hHb) hHc,
    fun z => Subtype.ext (hP _ z (hmem (edgeIncl h z))), fun z w γ => ?_⟩
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  -- a path between edge points stays in one component
  have hp : ∀ t, (p t).1 ∈ connectedComponentIn X (zc (edgeIncl h z)).1 := fun t => by
    rw [hzc]
    exact (isPreconnected_range
      (continuous_subtype_val.comp p.continuous)).subset_connectedComponentIn
      ⟨0, congrArg Subtype.val p.source⟩ (range_subset_iff.2 fun s => (p s).2) (mem_range_self t)
  exact hPΘ (zc (edgeIncl h z)) z w p hp _ fun t => hP' (p t) _ (hcX (edgeIncl h z) (p t) (hp t))
    (hp t)

end

end Chartwise

end Canon
