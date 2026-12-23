/-
Transversal points of two gluing maps at a curve with two nodes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.GluingLift
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GraphCut.Existence
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.ChartOf
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.General
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingSide
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.NodeData
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.NodeStrata

/-!
# Transversal points of gluing maps

Let `f`, `p` be maps gluing along one join and `f ∘ q = p ∘ η` glue along two.  At a general point
`z` over a curve with two nodes, met once, near which the fibre product of `f` and `p` has two
nodes, each map sees one node of the curve, a different one, and the charts of the curve and of
the curves glued make `z` a transversal point, the orders of the groups agreeing.

## Main definitions

* `StableMappingClass.Recon.GluingPresentation`: a map is gluing of the curves its points stand
  for.

## Main results

* `StableMappingClass.Recon.exists_transversalPoint_of_gluingPresentations`.
-/

open Set Filter Topology Function Module
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ}

/-- **A presentation of `f` as gluing along `joins`**: the points of `X` stand for families of
curves of the types `(gs v, ns v)`, products of charts with families being charts of `X`. -/
structure GluingPresentation {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {e : ℕ}
    (eY : Y ≃ₜ StableNodalCurve.Moduli g n) (wX : X → ℕ) (chartX : X → OrbifoldChart e X)
    (f : C(X, Y)) where
  /-- The curves glued. -/
  ι : Type
  /-- They are finitely many. -/
  [fintype : Fintype ι]
  /-- Their genera. -/
  gs : ι → ℕ
  /-- Their marks. -/
  ns : ι → ℕ
  /-- The marks joined. -/
  joins : Set (Sym2 (Σ v, Fin (ns v)))
  /-- The marks left. -/
  leg : Fin n → Σ v, Fin (ns v)
  /-- The point standing for classes of curves. -/
  point : (∀ v, StableNodalCurve.Moduli (gs v) (ns v)) → X
  /-- The map takes it to the glued curve. -/
  apply_eq : ∀ (C : StableNodalCurve g n) (Cs : ∀ v, StableNodalCurve (gs v) (ns v)),
    C.IsGluing Cs joins leg →
      eY (f (point fun v => StableNodalCurve.Moduli.mk (Cs v))) = StableNodalCurve.Moduli.mk C
  /-- Every point stands for curves with a gluing. -/
  exists_eq : ∀ x, ∃ (C : StableNodalCurve g n) (Cs : ∀ v, StableNodalCurve (gs v) (ns v)),
    C.IsGluing Cs joins leg ∧ point (fun v => StableNodalCurve.Moduli.mk (Cs v)) = x
  /-- The product of charts with families is a chart. -/
  exists_chart : ∀ c' : ∀ v, OrbifoldChart (3 * gs v + ns v - 3)
      (StableNodalCurve.Moduli (gs v) (ns v)), (∀ v, IsFamilyChart (c' v)) →
    ∃ (cX : OrbifoldChart e X)
      (lX : (∀ v, Fin (3 * gs v + ns v - 3) → ℂ) ≃L[ℂ] (Fin e → ℂ)),
      cX.IsChartOf wX chartX ∧ ∀ w, (∀ v, w v ∈ (c' v).source) →
        lX w ∈ cX.source ∧ cX.toFun (lX w) = point fun v => (c' v).toFun (w v)
  /-- The weight is the product of the orders of the automorphism groups. -/
  weight_point : ∀ Cs : ∀ v, StableNodalCurve (gs v) (ns v),
    wX (point fun v => StableNodalCurve.Moduli.mk (Cs v)) =
      ∏ v, Nat.card (automorphisms (Cs v))

/-- The joins and the nodes of the curves glued are the nodes of the glued curve. -/
private theorem ncard_range_add_ncard_joins {ι : Type} [Finite ι] {gs ns : ι → ℕ}
    {C : StableNodalCurve g n} {Cs : ∀ v, StableNodalCurve (gs v) (ns v)}
    {joins : Set (Sym2 (Σ v, Fin (ns v)))} {leg : Fin n → Σ v, Fin (ns v)}
    {i : ∀ v, (Cs v).carrier → C.carrier} (hG : IsGluingVia C Cs joins leg i)
    {κ : (Σ v, Fin (Cs v).nodes) → Fin C.nodes}
    (hκ : ∀ v j, s((C.node (κ ⟨v, j⟩)).1, (C.node (κ ⟨v, j⟩)).2) =
      Sym2.map (i v) s(((Cs v).node j).1, ((Cs v).node j).2)) :
    (range κ).ncard + joins.ncard = C.nodes := by
  set m := fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)
  have hm : Injective m := hG.bijective.1.comp (injective_markOf Cs)
  have hpieces : (fun k => s((C.node k).1, (C.node k).2)) '' range κ =
      ⋃ v, Sym2.map (i v) '' (Cs v).nodePairs := by
    rw [← range_comp]
    refine Subset.antisymm ?_ (iUnion_subset fun v => ?_)
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      exact mem_iUnion.2 ⟨v, _, ⟨j, rfl⟩, (hκ v j).symm⟩
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨v, j⟩, hκ v j⟩
  refine Eq.trans ?_ (ncard_nodePairs C)
  rw [hG.nodePairs_eq, ← hpieces,
    ncard_union_eq (disjoint_left.2 ?_) ((finite_range κ).image _) ((toFinite joins).image _),
    ncard_image_of_injective _ (nodePair_injective C),
    ncard_image_of_injective _ (Sym2.map.injective hm)]
  rintro _ ⟨_, ⟨⟨v, j⟩, rfl⟩, rfl⟩ ⟨w, -, hw⟩
  simp only [hκ, Sym2.map_mk] at hw
  have hmem : i v ((Cs v).node j).1 ∈ Sym2.map m w := hw ▸ Sym2.mem_mk_left _ _
  obtain ⟨p, -, hp⟩ := Sym2.mem_map.1 hmem
  obtain ⟨u, b⟩ := p
  obtain rfl := hG.eq_of_apply_eq hp
  exact (Cs u).mark_ne_branch b (j, false) ((hG.isOpenEmbedding u).injective hp)

/-- A map into a chart gives a map into the space continuous at the centre. -/
private theorem continuousAt_toFun_comp {d e : ℕ} {X : Type u} [TopologicalSpace X]
    (c : OrbifoldChart e X) {t : (Fin d → ℂ) → Fin e → ℂ} (ht : ContinuousAt t 0)
    (t0 : t 0 = 0) : ContinuousAt (fun v => c.toFun (t v)) 0 :=
  (c.continuousOn.continuousAt (c.isOpen_source.mem_nhds c.zero_mem)).comp_of_eq ht t0

/-- The weight at the centre of a chart of an atlas. -/
private theorem weight_eq_card {d : ℕ} {X : Type u} [TopologicalSpace X]
    {c : OrbifoldChart d X} {w : X → ℕ} {ch : X → OrbifoldChart d X} (h : c.IsChartOf w ch)
    {x : X} (hx : c.toFun 0 = x) : w x = Nat.card c.G := by
  rw [← hx, h.weight_eq 0 c.zero_mem, stabilizerCard_zero]

/-- If two of two things have a property, all have. -/
private theorem forall_of_two_le_card {N : ℕ} (hN : N = 2) {R : Fin N → Prop}
    (h : 2 ≤ Nat.card {k // R k}) (k : Fin N) : R k := by
  by_contra hk
  have := Finite.card_subtype_lt hk
  rw [Nat.card_fin] at this
  omega

variable {X Y P Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Z]

omit [TopologicalSpace Z] in
/-- A chart of a presentation at a point, from charts of the curves it stands for. -/
theorem GluingPresentation.exists_centred_chart {eY : Y ≃ₜ StableNodalCurve.Moduli g n} {e : ℕ}
    {wX : X → ℕ} {chartX : X → OrbifoldChart e X} {f : C(X, Y)}
    (F : GluingPresentation eY wX chartX f) {Cs : ∀ v, StableNodalCurve (F.gs v) (F.ns v)}
    {x : X} (hCs : F.point (fun v => StableNodalCurve.Moduli.mk (Cs v)) = x)
    (c' : ∀ v, OrbifoldChart (3 * F.gs v + F.ns v - 3)
      (StableNodalCurve.Moduli (F.gs v) (F.ns v)))
    (hc' : ∀ v, IsFamilyChart (c' v))
    (h0 : ∀ v, (c' v).toFun 0 = StableNodalCurve.Moduli.mk (Cs v)) :
    ∃ (cX : OrbifoldChart e X)
      (lX : (∀ v, Fin (3 * F.gs v + F.ns v - 3) → ℂ) ≃L[ℂ] (Fin e → ℂ)),
      cX.IsChartOf wX chartX ∧ cX.toFun 0 = x ∧ ∀ w, (∀ v, w v ∈ (c' v).source) →
        lX w ∈ cX.source ∧ cX.toFun (lX w) = F.point fun v => (c' v).toFun (w v) := by
  obtain ⟨cX, lX, hcX, hX⟩ := F.exists_chart c' hc'
  refine ⟨cX, lX, hcX, ?_, hX⟩
  rw [← map_zero lX, (hX 0 fun v => (c' v).zero_mem).2, ← hCs]
  exact congrArg F.point (funext h0)

/-- The kernel of one of surjective forms is a hyperplane. -/
private theorem finrank_ker_add_one {d N : ℕ} {ℓ : Fin N → (Fin d → ℂ) →L[ℂ] ℂ}
    (hℓ : Surjective fun x k => ℓ k x) (k : Fin N) :
    finrank ℂ (LinearMap.ker (ℓ k).toLinearMap) + 1 = d := by
  have hs : LinearMap.range (ℓ k).toLinearMap = ⊤ := LinearMap.range_eq_top.2 fun t => by
    obtain ⟨v, hv⟩ := hℓ fun _ => t
    exact ⟨v, congrFun hv k⟩
  have h := LinearMap.finrank_range_add_finrank_ker (ℓ k).toLinearMap
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- Two forms jointly surjective have different kernels. -/
private theorem ker_ne_ker {d : ℕ} {l l' : (Fin d → ℂ) →L[ℂ] ℂ}
    (h : Surjective fun v => (l v, l' v)) :
    LinearMap.ker l.toLinearMap ≠ LinearMap.ker l'.toLinearMap := fun he => by
  obtain ⟨v, hv⟩ := h (0, 1)
  simp only [Prod.mk.injEq] at hv
  have hvb : v ∈ LinearMap.ker l'.toLinearMap := he ▸ LinearMap.mem_ker.2 hv.1
  exact one_ne_zero (hv.2.symm.trans (LinearMap.mem_ker.1 hvb))

/-- Two jointly surjective forms with different indices are all the forms. -/
private theorem two_forms {d N : ℕ} (hN : N = 2) {ℓ : Fin N → (Fin d → ℂ) →L[ℂ] ℂ}
    (hℓ : Surjective fun x k => ℓ k x) {a b : Fin N} (hne : a ≠ b) :
    (∀ k, k = a ∨ k = b) ∧ (∀ k, k = b ∨ k = a) ∧ (Surjective fun v => (ℓ a v, ℓ b v)) ∧
      (∀ v, ℓ a v = 0 → ∀ k, k ≠ b → ℓ k v = 0) ∧ (∀ v, ℓ b v = 0 → ∀ k, k ≠ a → ℓ k v = 0) ∧
      ∀ v, ℓ a v = 0 → ℓ b v = 0 → ∀ k, ℓ k v = 0 := by
  have hab : ∀ k, k = a ∨ k = b := fun k => by
    have := k.2; have := a.2; have := b.2
    rw [ne_eq, Fin.ext_iff] at hne
    rw [Fin.ext_iff, Fin.ext_iff]
    omega
  refine ⟨hab, fun k => (hab k).symm, fun x => ?_, fun v hv k hk =>
    ((hab k).resolve_right hk).symm ▸ hv, fun v hv k hk =>
    ((hab k).resolve_left hk).symm ▸ hv, fun v hva hvb k => ?_⟩
  · obtain ⟨v, hv⟩ := hℓ fun k => if k = a then x.1 else x.2
    exact ⟨v, Prod.ext ((congrFun hv a).trans (if_pos rfl))
      ((congrFun hv b).trans (if_neg hne.symm))⟩
  · rcases hab k with rfl | rfl <;> assumption

/-- If near the origin the hyperplanes of all forms but the `a`-th and all but the `b`-th meet
only where both forms vanish, and there are two forms, then `a` is not `b`. -/
private theorem ne_of_eventually {d N : ℕ} (hN : N = 2) {ℓ : Fin N → (Fin d → ℂ) →L[ℂ] ℂ}
    (hℓ : Surjective fun x k => ℓ k x) {a b : Fin N}
    (h : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), (∀ k, k ≠ a → ℓ k w = 0) → (∀ k, k ≠ b → ℓ k w = 0) →
      ∀ k, ℓ k w = 0) : a ≠ b := by
  rintro rfl
  obtain ⟨a', ha'⟩ : ∃ a' : Fin N, a' ≠ a := by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN.ge
    exact exists_ne a
  obtain ⟨v, hv⟩ := hℓ fun k => if k = a then 1 else 0
  have hker : v ∈ LinearMap.ker (ℓ a').toLinearMap := by
    have := congrFun hv a'
    simpa [ha'] using this
  have hz := forall_mem_of_eventually (P := fun w => ℓ a w = 0)
    (L := LinearMap.ker (ℓ a').toLinearMap) ?_
    (fun t ht w h => by simpa [ht] using h) hker
  · have := congrFun hv a
    simp [hz] at this
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with w hw hwA
  have hzero : ∀ k, k ≠ a → ℓ k w = 0 := fun k hk => by
    obtain rfl : k = a' := by
      have := k.2; have := a.2; have := a'.2
      rw [ne_eq, Fin.ext_iff] at hk ha'
      exact Fin.ext (by omega)
    exact hwA
  exact hw hzero hzero a

/-- **A transversal point of two gluing maps** at a general point over a curve with two nodes. -/
theorem exists_transversalPoint_of_gluingPresentations (hg : 2 < 2 * g + n) {dX dP m : ℕ}
    (hdX : dX + 1 = 3 * g + n - 3) (hdP : dP + 1 = 3 * g + n - 3) (hdm : m + 2 = 3 * g + n - 3)
    {eY : Y ≃ₜ StableNodalCurve.Moduli g n} {wY : Y → ℕ}
    {chartY : Y → OrbifoldChart (3 * g + n - 3) Y}
    (hY : ∀ c, IsFamilyChart c → (c.mapHomeomorph eY.symm).IsChartOf wY chartY)
    {wX : X → ℕ} {chartX : X → OrbifoldChart dX X} {wP : P → ℕ}
    {chartP : P → OrbifoldChart dP P} {wZ : Z → ℕ} {chartZ : Z → OrbifoldChart m Z}
    {f : C(X, Y)} {p : C(P, Y)} {q : C(Z, X)} {η : C(Z, P)}
    (F : GluingPresentation eY wX chartX f) (G : GluingPresentation eY wP chartP p)
    (Q : GluingPresentation eY wZ chartZ (f.comp q)) (hF : F.joins.ncard = 1)
    (hG : G.joins.ncard = 1) (hQ : Q.joins.ncard = 2) (hcomm : ∀ z, p (η z) = f (q z)) {z : Z}
    (h2 : moduliNodes (eY (f (q z))) = 2)
    (hconst : ∀ᶠ z' in 𝓝 z, wY (f (q z')) = wY (f (q z)))
    (hfib : ∀ᶠ w : X × P in 𝓝 (q z, η z), f w.1 = p w.2 → 2 ≤ moduliNodes (eY (f w.1)))
    (heq : ∀ z', q z' = q z → η z' = η z → z' = z)
    (hcard : wY (f (q z)) * wZ z = wX (q z) * wP (η z)) :
    Nonempty (TransversalPoint wX chartX wY chartY wP chartP wZ chartZ f p q η z) := by
  have := F.fintype
  have := G.fintype
  have := Q.fintype
  obtain ⟨C, hC⟩ := exists_mk_eq (eY (f (q z)))
  have hN : C.nodes = 2 := by rw [← moduliNodes_mk C, hC, h2]
  obtain ⟨c, ℓ, hc0, hcard', hfam, hlift, hℓ, -, hnodes, hglue⟩ :=
    exists_nodeChart_gluingLift hg C
  have hcY := hY c ⟨hcard', hfam, hlift⟩
  -- the three gluings of the curve
  obtain ⟨C₁, Cs, hC₁, hCs⟩ := F.exists_eq (q z)
  obtain ⟨C₂, Ds, hC₂, hDs⟩ := G.exists_eq (η z)
  obtain ⟨C₃, Es, hC₃, hEs⟩ := Q.exists_eq z
  obtain ⟨iF, hiF⟩ := isGluing_iff_exists_isGluingVia.1 (isGluing_of_isomorphic hC₁
    (mk_eq_mk_iff.1 (((F.apply_eq C₁ Cs hC₁).symm.trans (by rw [hCs])).trans hC.symm)))
  obtain ⟨iG, hiG⟩ := isGluing_iff_exists_isGluingVia.1 (isGluing_of_isomorphic hC₂
    (mk_eq_mk_iff.1 (((G.apply_eq C₂ Ds hC₂).symm.trans (by rw [hDs, hcomm])).trans hC.symm)))
  obtain ⟨iQ, hiQ⟩ := isGluing_iff_exists_isGluingVia.1 (isGluing_of_isomorphic hC₃
    (mk_eq_mk_iff.1 (((Q.apply_eq C₃ Es hC₃).symm.trans (by rw [hEs]; rfl)).trans hC.symm)))
  obtain ⟨cF, ℓF, κF, WF, ψF, hcF, hinjF, hκF, hWF, h0F, hWFs, hψF0, hdF, hmF, hlF, hderF⟩ :=
    hglue Cs iF hiF
  obtain ⟨cG, ℓG, κG, WG, ψG, hcG, hinjG, hκG, hWG, h0G, hWGs, hψG0, hdG, hmG, hlG, hderG⟩ :=
    hglue Ds iG hiG
  obtain ⟨cQ, ℓQ, κQ, WQ, ψQ, hcQ, -, hκQ, hWQ, h0Q, hWQs, hψQ0, hdQ, hmQ, hlQ, -⟩ :=
    hglue Es iQ hiQ
  obtain ⟨cX, lX, hcX, hX0, hX⟩ := F.exists_centred_chart hCs cF
    (fun v => ⟨(hcF v).2.1, (hcF v).2.2.1, (hcF v).2.2.2.1⟩) fun v => (hcF v).1
  obtain ⟨cP, lP, hcP, hP0, hP⟩ := G.exists_centred_chart hDs cG
    (fun v => ⟨(hcG v).2.1, (hcG v).2.2.1, (hcG v).2.2.2.1⟩) fun v => (hcG v).1
  obtain ⟨cZ, lZ, hcZ, hZ0, hZ⟩ := Q.exists_centred_chart hEs cQ
    (fun v => ⟨(hcQ v).2.1, (hcQ v).2.2.1, (hcQ v).2.2.2.1⟩) fun v => (hcQ v).1
  have hY0 : (c.mapHomeomorph eY.symm).toFun 0 = f (q z) := by
    change eY.symm (c.toFun 0) = _
    rw [hc0, hC, Homeomorph.symm_apply_apply]
  -- the node kept by each side
  have hnF : (range κF).ncard = 1 := by
    have := ncard_range_add_ncard_joins hiF hκF
    omega
  have hnG : (range κG).ncard = 1 := by
    have := ncard_range_add_ncard_joins hiG hκG
    omega
  have hκQ0 : range κQ = ∅ := (ncard_eq_zero (finite_range κQ)).1 (by
    have := ncard_range_add_ncard_joins hiQ hκQ
    omega)
  obtain ⟨b, hb⟩ := ncard_eq_one.1 hnF
  obtain ⟨a, ha⟩ := ncard_eq_one.1 hnG
  set toX := fun v => lX (ψF v) with htoX
  set toP := fun v => lP (ψG v) with htoP
  set toZ := fun v => lZ (ψQ v) with htoZ
  have fX : ∀ v ∈ WF, (∀ k, k ≠ b → ℓ k v = 0) →
      f (cX.toFun (toX v)) = eY.symm (c.toFun v) := fun v hv hk =>
    apply_eq_of_gluingLift hmF hlF (fun w hw => (hX w hw).2)
      (fun C' Cs' h => eY.eq_symm_apply.2 (F.apply_eq C' Cs' h)) hv
      fun k hk' => hk k fun h => hk' (by rw [hb, h]; rfl)
  have gP : ∀ v ∈ WG, (∀ k, k ≠ a → ℓ k v = 0) →
      p (cP.toFun (toP v)) = eY.symm (c.toFun v) := fun v hv hk =>
    apply_eq_of_gluingLift hmG hlG (fun w hw => (hP w hw).2)
      (fun C' Cs' h => eY.eq_symm_apply.2 (G.apply_eq C' Cs' h)) hv
      fun k hk' => hk k fun h => hk' (by rw [ha, h]; rfl)
  have qZ : ∀ v ∈ WQ, (∀ k, ℓ k v = 0) →
      f (q (cZ.toFun (toZ v))) = eY.symm (c.toFun v) := fun v hv hk =>
    apply_eq_of_gluingLift (f := f.comp q) hmQ hlQ (fun w hw => (hZ w hw).2)
      (fun C' Cs' h => eY.eq_symm_apply.2 (Q.apply_eq C' Cs' h)) hv fun k _ => hk k
  have dtX : DifferentiableOn ℂ toX WF := lX.differentiable.comp_differentiableOn hdF
  have dtP : DifferentiableOn ℂ toP WG := lP.differentiable.comp_differentiableOn hdG
  have dtZ : DifferentiableOn ℂ toZ WQ := lZ.differentiable.comp_differentiableOn hdQ
  have hX00 : toX 0 = 0 := by simp [toX, hψF0]
  have hP00 : toP 0 = 0 := by simp [toP, hψG0]
  have hZ00 : toZ 0 = 0 := by simp [toZ, hψQ0]
  have contX := continuousAt_toFun_comp cX (dtX.continuousOn.continuousAt (hWF.mem_nhds h0F)) hX00
  have contP := continuousAt_toFun_comp cP (dtP.continuousOn.continuousAt (hWG.mem_nhds h0G)) hP00
  have contZ := continuousAt_toFun_comp cZ (dtZ.continuousOn.continuousAt (hWQ.mem_nhds h0Q)) hZ00
  have hpair : Tendsto (fun v => (cX.toFun (toX v), cP.toFun (toP v))) (𝓝 0)
      (𝓝 (q z, η z)) := by
    refine (contX.prodMk contP).tendsto.trans_eq ?_
    simp only [hX00, hP00, hX0, hP0]
  have hall : ∀ v ∈ c.source, 2 ≤ moduliNodes (c.toFun v) → ∀ k, ℓ k v = 0 := fun v hv h k => by
    obtain ⟨C', hC'⟩ := exists_mk_eq (c.toFun v)
    rw [← hC', moduliNodes_mk, hnodes v hv C' hC'] at h
    exact forall_of_two_le_card hN h k
  -- the two sides join different nodes
  have hne : a ≠ b := ne_of_eventually hN hℓ (by
    filter_upwards [inter_mem (hWF.mem_nhds h0F) (hWG.mem_nhds h0G), hpair.eventually hfib]
      with w hw hwfib hza hzb
    have h := hwfib ((fX w hw.1 hzb).trans (gP w hw.2 hza).symm)
    rw [fX w hw.1 hzb, Homeomorph.apply_symm_apply] at h
    exact hall w (hWFs hw.1) h)
  obtain ⟨hab, hab', hsurj, onA, onB, onI⟩ := two_forms hN hℓ hne
  obtain ⟨bX, zX, derX⟩ := exists_form_of_gluingLift hnodes
    (fun v => (hcF v).2.2.2.2.2.2) hne hinjF hb hF.le hWF h0F hWFs hdF hmF hlF hderF hab lX
  obtain ⟨aP, zP, derP⟩ := exists_form_of_gluingLift hnodes
    (fun v => (hcG v).2.2.2.2.2.2) hne.symm hinjG ha hG.le hWG h0G hWGs hdG hmG hlG hderG hab' lP
  -- the subspaces
  have hrank := finrank_ker_add_one hℓ
  have hAB := ker_ne_ker hsurj
  set W := WF ∩ WG ∩ WQ
  have hW : IsOpen W := (hWF.inter hWG).inter hWQ
  have h0 : (0 : Fin (3 * g + n - 3) → ℂ) ∈ W := ⟨⟨h0F, h0G⟩, h0Q⟩
  refine nonempty_transversalPoint_of_forms (cY := c.mapHomeomorph eY.symm) (cX := cX)
    (cP := cP) (cZ := cZ) (la := ℓ a) (lb := ℓ b) (toX := toX) (toP := toP) (toZ := toZ)
    (bX := bX) (aP := aP) hdX hdP hdm f p q η hcY hcX hcP hcZ hX0 hP0 hZ0 hsurj ?_ ?_
    hW h0 (fun v hv => hWFs hv.1.1) (dtX.mono fun v hv => hv.1.1) (dtP.mono fun v hv => hv.1.2)
    (dtZ.mono fun v hv => hv.2) hX00 hP00 hZ00 (fun v hv => (hX _ (hmF v hv.1.1)).1)
    (fun v hv => (hP _ (hmG v hv.1.2)).1) (fun v hv => (hZ _ (hmQ v hv.2)).1)
    (fun v hv hva => fX v hv.1.1 (onA v hva)) (fun v hv hvb => gP v hv.1.2 (onB v hvb))
    (fun v hv hva hvb => qZ v hv.2 (onI v hva hvb))
    (fun v hv hva hvb => (hcomm _).trans (qZ v hv.2 (onI v hva hvb)))
    (fun v hv hva hvb => zX v hv.1.1 hva hvb) (fun v hv hva hvb => zP v hv.1.2 hvb hva)
    (fun u _ => derX u) (fun u _ => derP u) heq ?_
  · -- the group fixes the curves with both nodes
    intro γ v hva hvb
    refine act_eq_self_of_eventually_weight_eq (c := c.mapHomeomorph eY.symm)
      (L := LinearMap.ker (ℓ a).toLinearMap ⊓ LinearMap.ker (ℓ b).toLinearMap)
      (r := fun z' => f (q z')) hcY.weight_eq contZ.continuousWithinAt
      (by simp only [hZ00, hZ0]) ?_ hconst γ v ⟨hva, hvb⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hWQ.mem_nhds h0Q), self_mem_nhdsWithin]
      with w hw hwL
    exact qZ w hw (onI w hwL.1 hwL.2)
  · -- transversal translates
    refine fun γ => sup_map_act_eq_top (c := c.mapHomeomorph eY.symm) (hrank a) (hrank b) hAB
      (f := f) (g := p) (T := eY ⁻¹' {y | 2 ≤ moduliNodes y}) contX.continuousWithinAt
      contP.continuousWithinAt ?_ ?_ ?_ ?_ γ
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hWF.mem_nhds h0F), self_mem_nhdsWithin]
        with w hw hwA
      exact fX w hw (onA w hwA)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hWG.mem_nhds h0G), self_mem_nhdsWithin]
        with w hw hwB
      exact gP w hw (onB w hwB)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (c.isOpen_source.mem_nhds c.zero_mem)]
        with w hw hwT
      exact hall w hw (by simpa [OrbifoldChart.mapHomeomorph] using hwT) b
    · simpa only [hX00, hP00, hX0, hP0, mem_preimage, mem_ofPred_eq] using hfib
  · rw [← weight_eq_card hcY hY0, ← weight_eq_card hcZ hZ0, ← weight_eq_card hcX hX0,
      ← weight_eq_card hcP hP0, hcard]

end StableMappingClass.Recon
