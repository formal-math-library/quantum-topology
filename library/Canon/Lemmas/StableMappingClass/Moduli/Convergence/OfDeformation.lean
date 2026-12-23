/-
Deformations of a stable curve are nearly within it.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NeckOfCircle
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe

/-!
# Deformations are nearly within

Let coordinates at the branches and marks of a stable curve `C` be given.  A deformation within
`(core z r, ε)` onto `C` makes a curve nearly within `C`: the lift of the inverse of the collapse
embeds the core, what lies over the disc of a mark is a marked disc, and what lies over the two
discs of a node is a neck.

## Main results

* `StableMappingClass.Moduli.exists_section_of_collapse`: the inverse off the branches.
* `StableMappingClass.Moduli.isNearlyWithin_of_isDeformationWithin`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C D : StableNodalCurve g n}

/-- Branches with one image in the nodal curve belong to one node. -/
theorem eq_node_of_toGlued_branch_eq {p q : Fin C.nodes × Bool}
    (h : C.toGlued ((toNodalCurve C).branch p) = C.toGlued ((toNodalCurve C).branch q)) :
    p.1 = q.1 := by
  have hmem : ∀ (j : Fin C.nodes) (p : Fin C.nodes × Bool),
      (toNodalCurve C).branch p ∈ s((C.node j).1, (C.node j).2) → p.1 = j := fun j p hp => by
    rcases Sym2.mem_iff.1 hp with hp | hp
    · exact congrArg Prod.fst ((toNodalCurve C).injective_branch (a₁ := p) (a₂ := (j, false)) hp)
    · exact congrArg Prod.fst ((toNodalCurve C).injective_branch (a₁ := p) (a₂ := (j, true)) hp)
  rcases toGlued_eq_iff.1 h with h | ⟨j, hj⟩
  · exact congrArg Prod.fst ((toNodalCurve C).injective_branch h)
  · simp only at hj
    exact (hmem j p (by rw [hj]; exact Sym2.mem_mk_left _ _)).trans
      (hmem j q (by rw [hj]; exact Sym2.mem_mk_right _ _)).symm

/-- **The inverse of a collapse off the branches**: one to one and continuous, and the only lift
of its values. -/
theorem exists_section_of_collapse [Nonempty D.carrier] (f : C(D.Glued, C.Glued))
    (hsurj : Surjective f) (hnode : MapsTo f D.nodeSet C.nodeSet)
    (hinj : InjOn f (f ⁻¹' C.nodeSetᶜ)) :
    ∃ s : C.carrier → D.carrier, ContinuousOn s C.branchSetᶜ ∧
      ∀ x ∉ C.branchSet, ∀ y, f (D.toGlued y) = C.toGlued x ↔ y = s x := by
  have := D.compactSpace
  have := t2Space_glued C
  let π : D.carrier → C.Glued := f ∘ D.toGlued
  have hπ : Continuous π := f.continuous.comp (continuous_toGlued D)
  have huniq : ∀ x ∉ C.branchSet, ∀ y y', π y = C.toGlued x → π y' = C.toGlued x → y = y' :=
    fun x hx y y' hy hy' => by
    have hnd : ∀ y, π y = C.toGlued x → f (D.toGlued y) ∉ C.nodeSet := fun y hy h =>
      hx (toGlued_mem_nodeSet_iff.1 (hy ▸ h : C.toGlued x ∈ C.nodeSet))
    exact eq_of_toGlued_eq (fun h => hnd y hy (hnode (toGlued_mem_nodeSet_iff.2 h)))
      (hinj (hnd y hy) (hnd y' hy') (hy.trans hy'.symm))
  let s : C.carrier → D.carrier := fun x => invFun π (C.toGlued x)
  have hs : ∀ x, π (s x) = C.toGlued x := fun x =>
    invFun_eq ((hsurj.comp (surjective_toGlued D)) (C.toGlued x))
  refine ⟨s, ?_, fun x hx y => ⟨fun hy => huniq x hx y (s x) hy (hs x), fun hy => hy ▸ hs x⟩⟩
  rw [continuousOn_iff_isClosed]
  refine fun F hF => ⟨C.toGlued ⁻¹' (π '' F),
    ((hF.isCompact.image hπ).isClosed).preimage (continuous_toGlued C), ?_⟩
  ext x
  refine ⟨fun ⟨h1, h2⟩ => ⟨⟨s x, h1, hs x⟩, h2⟩, fun ⟨⟨y, hy, he⟩, h2⟩ => ⟨?_, h2⟩⟩
  exact (huniq x h2 y (s x) he (hs x) ▸ hy :)

/-- Scaling by a positive number takes the unit discs and circle to those of that radius. -/
theorem image_ofReal_mul {r : ℝ} (hr : 0 < r) :
    (fun v : ℂ => (r : ℂ) * v) '' closedBall 0 1 = closedBall 0 r ∧
      (fun v : ℂ => (r : ℂ) * v) '' ball 0 1 = ball 0 r ∧
      (fun v : ℂ => (r : ℂ) * v) '' sphere 0 1 = sphere 0 r := by
  have h : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have e1 := smul_closedBall' h (0 : ℂ) 1
  have e2 := smul_ball h (0 : ℂ) 1
  have e3 := smul_sphere' h (0 : ℂ) 1
  simp only [smul_zero, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

/-- **The pieces of a deformation.**  A deformation within a set `K` of smooth points that holds
the core, marked points allowed, gives the data of being nearly within: the lift `h`, which is
the only one on `K`, the necks, and as cap of a mark all that lies over its closed disc. -/
theorem exists_pieces_of_isDeformationWithin
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z) {r ε : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) {K : Set C.carrier} (hK : core z r ⊆ K) (hd : Disjoint K C.branchSet)
    (hD : C.IsDeformationWithin K ε D) :
    ∃ (f : C(D.Glued, C.Glued)) (U : Set C.carrier) (h : C.carrier → D.carrier)
      (neck : Fin C.nodes → Set D.carrier) (cap : Fin n → Set D.carrier),
      (IsOpen U ∧ K ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U ∧ InjOn h U ∧
        HasDilatationLE h K ε ∧ MapsTo f D.nodeSet C.nodeSet ∧
        (∀ i, f (D.toGlued (D.mark i)) = C.toGlued (C.mark i)) ∧
        (∀ x ∈ U, ∀ y, f (D.toGlued y) = C.toGlued x ↔ y = h x) ∧
        ∀ i, cap i = (fun y => f (D.toGlued y)) ⁻¹'
          (C.toGlued '' ((z (.inr i)).symm '' closedBall 0 r))) ∧
      Disjoint (h '' core z r) (D.branchSet ∪ range D.mark) ∧
      (∀ k, IsNeck D (h '' rim (z (.inl (k, false))) r) (h '' rim (z (.inl (k, true))) r) (neck k) ∧
        neck k ∩ h '' core z r =
          h '' rim (z (.inl (k, false))) r ∪ h '' rim (z (.inl (k, true))) r) ∧
      (∀ i, IsMarkedDisc D (h '' rim (z (.inr i)) r) (D.mark i) (cap i) ∧
        cap i ∩ h '' core z r = h '' rim (z (.inr i)) r) ∧
      Pairwise (Disjoint on Sum.elim neck cap) ∧
      h '' core z r ∪ (⋃ k, neck k) ∪ (⋃ i, cap i) = univ := by
  classical
  have := t2Space_glued C
  have := D.connected
  have : Nonempty D.carrier := by
    obtain ⟨q⟩ := (inferInstance : Nonempty (Quot fun x y => ∃ k, D.node k = (x, y)))
    obtain ⟨y, -⟩ := Quot.exists_rep q
    exact ⟨y⟩
  obtain ⟨f, hsurj, hmark, hnode, hinj, hfib, U, h, hU, hKU, hh, hfh, hdil⟩ := hD
  obtain ⟨s, hs, hlift⟩ := exists_section_of_collapse f hsurj hnode hinj
  let π : C(D.carrier, C.Glued) := f.comp ⟨D.toGlued, continuous_toGlued D⟩
  let pt : (Fin C.nodes × Bool) ⊕ Fin n → ℂ → C.carrier := fun t v => (z t).symm ((r : ℂ) * v)
  have hnorm : ∀ v ∈ closedBall (0 : ℂ) 1, ‖(r : ℂ) * v‖ ≤ r := fun v hv => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hv)
  have hptc : ∀ t, ContinuousOn (pt t) (closedBall 0 1) := fun t =>
    (z t).continuousOn_symm.comp (by fun_prop) fun v hv =>
      (hz.1 t).2.2.2 (mem_closedBall_zero_iff.2 ((hnorm v hv).trans hr1))
  have hinj' : ∀ t u v w, v ∈ closedBall (0 : ℂ) 1 → w ∈ closedBall (0 : ℂ) 1 →
      pt t v = pt u w → t = u ∧ v = w := fun t u v w hv hw he => by
    obtain ⟨h1, h2⟩ := hz.eq_of_symm_eq ((hnorm v hv).trans hr1) ((hnorm w hw).trans hr1) he
    exact ⟨h1, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h2⟩
  have hzero : ∀ t, pt t 0 = Sum.elim (toNodalCurve C).branch C.mark t := fun t => by
    show (z t).symm ((r : ℂ) * 0) = _
    rw [mul_zero, ← (hz.1 t).2.2.1, (z t).left_inv (hz.1 t).2.1]
  have hbset : C.branchSet = range (toNodalCurve C).branch := by
    rw [← toNodalCurve_branchSet C]
    rfl
  -- only the centres at branches are branches
  have hbr : ∀ t, ∀ v ∈ closedBall (0 : ℂ) 1, pt t v ∈ C.branchSet →
      v = 0 ∧ ∃ p, t = .inl p := fun t v hv hb => by
    rw [hbset] at hb
    obtain ⟨p, hp⟩ := hb
    obtain ⟨rfl, rfl⟩ := hinj' t (.inl p) v 0 hv (mem_closedBall_self zero_le_one)
      (hp.symm.trans (hzero (.inl p)).symm)
    exact ⟨rfl, p, rfl⟩
  let idx : (Fin C.nodes × Bool) ⊕ Fin n → Fin C.nodes ⊕ Fin n := Sum.map Prod.fst id
  have hkey : ∀ t u v w, v ∈ closedBall (0 : ℂ) 1 → w ∈ closedBall (0 : ℂ) 1 →
      C.toGlued (pt t v) = C.toGlued (pt u w) →
        t = u ∧ v = w ∨ v = 0 ∧ w = 0 ∧ idx t = idx u := fun t u v w hv hw he => by
    by_cases hb : pt t v ∈ C.branchSet
    · obtain ⟨rfl, p, rfl⟩ := hbr t v hv hb
      by_cases hb' : pt u w ∈ C.branchSet
      · obtain ⟨rfl, q, rfl⟩ := hbr u w hw hb'
        rw [hzero, hzero] at he
        exact .inr ⟨rfl, rfl, congrArg Sum.inl (eq_node_of_toGlued_branch_eq he)⟩
      · exact .inl (hinj' _ _ _ _ hv hw (eq_of_toGlued_eq hb' he.symm).symm)
    · exact .inl (hinj' _ _ _ _ hv hw (eq_of_toGlued_eq hb he))
  obtain ⟨hcb, hob, hsb⟩ := image_ofReal_mul hr
  have hdiscs : ∀ t, pt t '' closedBall 0 1 = (z t).symm '' closedBall 0 r ∧
      pt t '' ball 0 1 = (z t).symm '' ball 0 r ∧ pt t '' sphere 0 1 = rim (z t) r := fun t => by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hcb, image_image]
    · rw [← hob, image_image]
    · rw [rim, ← hsb, image_image]
  -- the core
  have hcore : ∀ x ∈ core z r, x ∉ C.branchSet ∪ range C.mark := fun x hx hs' => by
    obtain ⟨t, rfl⟩ : ∃ t, x = pt t 0 := by
      rw [hbset] at hs'
      obtain ⟨p, rfl⟩ | ⟨i, rfl⟩ := hs'
      exacts [⟨.inl p, (hzero (.inl p)).symm⟩, ⟨.inr i, (hzero (.inr i)).symm⟩]
    exact hx t ((hdiscs t).2.1 ▸ mem_image_of_mem _ (mem_ball_self one_pos))
  have hout : ∀ x ∈ core z r, ∀ t, ∀ v ∈ closedBall (0 : ℂ) 1,
      C.toGlued x = C.toGlued (pt t v) → x = pt t v ∧ v ∈ sphere (0 : ℂ) 1 :=
    fun x hx t v hv he => by
    have hxe := eq_of_toGlued_eq (fun hb => hcore x hx (.inl hb)) he
    refine ⟨hxe, mem_sphere_zero_iff_norm.2
      (le_antisymm (mem_closedBall_zero_iff.1 hv) (not_lt.1 fun hlt => hx t ?_))⟩
    exact (hdiscs t).2.1 ▸ ⟨v, mem_ball_zero_iff.2 hlt, hxe.symm⟩
  let V := U \ C.branchSet
  have hV : IsOpen V :=
    hU.sdiff (finite_branchSet C).isClosed
  have hKV' : K ⊆ V := fun x hx => ⟨hKU hx, Set.disjoint_left.1 hd hx⟩
  have hKV : core z r ⊆ V := hK.trans hKV'
  have hsh : ∀ x ∈ V, h x = s x := fun x hx => (hlift x hx.2 _).1 (hfh x hx.1)
  have hπh : ∀ x ∈ core z r, π (h x) = C.toGlued x := fun x hx => hfh x (hKU (hK hx))
  have hrim : ∀ t, rim (z t) r ⊆ core z r := fun t => hz.rim_subset_core hr1 t
  have hψrim : ∀ t, (fun v => s (pt t v)) '' sphere 0 1 = h '' rim (z t) r := fun t => by
    rw [← (hdiscs t).2.2, image_image]
    exact image_congr fun v hv => (hsh _ (hKV (hrim t
      ((hdiscs t).2.2 ▸ mem_image_of_mem _ hv)))).symm
  -- special points of `D` lie over special points of `C`
  have hspecial : ∀ y ∈ D.branchSet ∪ range D.mark, ∀ x, π y = C.toGlued x →
      x ∈ C.branchSet ∪ range C.mark := fun y hy x he => by
    by_cases hx : x ∈ C.branchSet
    · exact .inl hx
    obtain hy | ⟨i, rfl⟩ := hy
    · exact .inl (toGlued_mem_nodeSet_iff.1
        (he ▸ hnode (toGlued_mem_nodeSet_iff.2 hy) : C.toGlued x ∈ C.nodeSet))
    · exact .inr ⟨i, (eq_of_toGlued_eq hx (he.symm.trans (hmark i)))
        |>.symm⟩
  let Dset : Fin C.nodes ⊕ Fin n → Set C.Glued :=
    Sum.elim (fun k => (C.toGlued ∘ pt (.inl (k, false))) '' closedBall 0 1 ∪
        (C.toGlued ∘ pt (.inl (k, true))) '' closedBall 0 1)
      fun i => (C.toGlued ∘ pt (.inr i)) '' closedBall 0 1
  have hDset : ∀ j G, G ∈ Dset j → ∃ t v, idx t = j ∧ v ∈ closedBall (0 : ℂ) 1 ∧
      C.toGlued (pt t v) = G := by
    rintro (k | i) G hG
    · obtain ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ := hG
      exacts [⟨_, v, rfl, hv, rfl⟩, ⟨_, v, rfl, hv, rfl⟩]
    · obtain ⟨v, hv, rfl⟩ := hG
      exact ⟨_, v, rfl, hv, rfl⟩
  have hDset' : ∀ t, ∀ v ∈ closedBall (0 : ℂ) 1, C.toGlued (pt t v) ∈ Dset (idx t) := by
    rintro (⟨k, _ | _⟩ | i) v hv
    exacts [.inl ⟨v, hv, rfl⟩, .inr ⟨v, hv, rfl⟩, ⟨v, hv, rfl⟩]
  refine ⟨f, V, h, fun k => π ⁻¹' Dset (.inl k), fun i => π ⁻¹' Dset (.inr i),
    ⟨hV, hKV', hh.mono sdiff_subset, fun x hx y hy he => ?_, hdil, hnode, hmark,
      fun x hx y => by rw [hlift x hx.2, hsh x hx], fun i => ?_⟩,
    ?_, fun k => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact eq_of_toGlued_eq hx.2
      ((hfh x hx.1).symm.trans ((congrArg (fun y => f (D.toGlued y)) he).trans (hfh y hy.1)))
  · show π ⁻¹' ((C.toGlued ∘ pt (.inr i)) '' closedBall 0 1) = _
    rw [image_comp, (hdiscs _).1]
    rfl
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hy
    exact hcore x hx (hspecial _ hy x (hπh x hx))
  · -- the neck
    let τ : Bool → ℂ → C.Glued := fun b v => C.toGlued (pt (.inl (k, b)) v)
    let P : C.Glued := C.toGlued (C.node k).1
    have hP : ∀ b, τ b 0 = P := fun b => by
      show C.toGlued (pt _ 0) = _
      rw [hzero]
      cases b
      exacts [rfl, (Quot.sound ⟨k, rfl⟩).symm]
    have hnb : ∀ b, ∀ v ∈ closedBall (0 : ℂ) 1 \ {0}, pt (.inl (k, b)) v ∉ C.branchSet :=
      fun b v hv hb => hv.2 (hbr _ v hv.1 hb).1
    have hdp : DiscPair π τ (fun b v => s (pt (.inl (k, b)) v)) P :=
      { continuousOn_τ := fun b => (continuous_toGlued C).comp_continuousOn (hptc _)
        map_zero := hP
        inj := fun b b' v w hv hw hv0 he => by
          obtain ⟨h1, h2⟩ | ⟨h1, -, -⟩ := hkey _ _ v w hv hw he
          · exact ⟨congrArg Prod.snd (Sum.inl.inj h1), h2⟩
          · exact absurd h1 hv0
        isOpen := by
          show IsOpen ((C.toGlued ∘ pt (.inl (k, false))) '' ball 0 1 ∪
            (C.toGlued ∘ pt (.inl (k, true))) '' ball 0 1)
          rw [image_comp, image_comp, ← image_union, ← isQuotientMap_quot_mk.isOpen_preimage]
          have : C.toGlued ⁻¹' (C.toGlued '' (pt (.inl (k, false)) '' ball 0 1 ∪
              pt (.inl (k, true)) '' ball 0 1)) =
              pt (.inl (k, false)) '' ball 0 1 ∪ pt (.inl (k, true)) '' ball 0 1 := by
            refine Subset.antisymm ?_ (subset_preimage_image _ _)
            rintro y ⟨x, hx, he⟩
            have hcentre : ∀ b, pt (.inl (k, b)) 0 ∈ pt (.inl (k, false)) '' ball 0 1 ∪
                pt (.inl (k, true)) '' ball 0 1 := fun b => by
              cases b
              exacts [.inl ⟨0, mem_ball_self one_pos, rfl⟩, .inr ⟨0, mem_ball_self one_pos, rfl⟩]
            by_cases hb : y ∈ C.branchSet
            swap
            · rwa [eq_of_toGlued_eq hb he.symm]
            rw [hbset] at hb
            obtain ⟨⟨l, b⟩, rfl⟩ := hb
            obtain ⟨b', v, hv, rfl⟩ : ∃ b', ∃ v ∈ ball (0 : ℂ) 1, pt (.inl (k, b')) v = x := by
              obtain ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ := hx
              exacts [⟨_, v, hv, rfl⟩, ⟨_, v, hv, rfl⟩]
            obtain rfl : l = k := by
              obtain ⟨h1, -⟩ | ⟨-, -, h3⟩ := hkey (.inl (l, b)) (.inl (k, b')) 0 v
                (mem_closedBall_self zero_le_one) (ball_subset_closedBall hv)
                ((congrArg C.toGlued (hzero (.inl (l, b)))).trans he.symm)
              · exact congrArg Prod.fst (Sum.inl.inj h1)
              · exact Sum.inl.inj h3
            have h0 := hcentre b
            rw [hzero] at h0
            exact h0
          rw [show Quot.mk _ ⁻¹' _ = C.toGlued ⁻¹' _ from rfl, this, (hdiscs _).2.1, (hdiscs _).2.1]
          exact ((z _).isOpen_image_symm_of_subset_target isOpen_ball ((ball_subset_closedBall.trans
              (closedBall_subset_closedBall hr1)).trans (hz.1 _).2.2.2)).union
            ((z _).isOpen_image_symm_of_subset_target isOpen_ball ((ball_subset_closedBall.trans
              (closedBall_subset_closedBall hr1)).trans (hz.1 _).2.2.2))
        continuousOn_ψ := fun b => hs.comp ((hptc _).mono sdiff_subset) (hnb b)
        lift := fun b v hv y => hlift _ (hnb b v hv) y
        notMem_special := fun b v hv hy => by
          have he : π (s (pt (.inl (k, b)) v)) = C.toGlued (pt (.inl (k, b)) v) :=
            (hlift _ (hnb b v hv) _).2 rfl
          obtain hb | ⟨i, hi⟩ := hspecial _ hy _ he
          · exact hnb b v hv hb
          · exact Sum.inl_ne_inr (hinj' (.inl (k, b)) (.inr i) v 0 hv.1
              (mem_closedBall_self zero_le_one) (hi.symm.trans (hzero (.inr i)).symm)).1 }
    have hPnode : P ∈ C.nodeSet := ⟨k, rfl⟩
    rw [← hψrim, ← hψrim]
    obtain ⟨Q, ⟨j, rfl⟩, hQ⟩ | ⟨c, hc, hcd, hQ⟩ := hfib P hPnode
    · refine hdp.isNeck_preimage_node (p := (D.node j).1) (q := (D.node j).2) ⟨j, rfl⟩ ?_
      ext y
      have : y ∈ π ⁻¹' {P} ↔ D.toGlued y = D.toGlued (D.node j).1 :=
        (Set.ext_iff.1 hQ (D.toGlued y)).trans mem_singleton_iff
      rw [this, toGlued_eq_iff, mem_insert_iff, mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro (h1 | h1)
        · exact .inl h1
        · rw [Sym2.eq_swap] at h1
          have := eq_of_mem_nodePairs h1 ⟨j, rfl⟩ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          exact .inr (Sym2.congr_right.1 this)
      · rintro (rfl | rfl)
        exacts [.inl rfl, .inr ⟨j, Sym2.eq_swap⟩]
    · -- the circle lifts to the normalisation
      have hoffc : ∀ u, ∀ y, D.toGlued y = c u → y ∉ D.branchSet := fun u y he hy =>
        Set.disjoint_left.1 hcd ⟨u, he.symm⟩ (toGlued_mem_nodeSet_iff.2 hy)
      choose γ hγ using fun u => surjective_toGlued D (c u)
      have := t2Space_glued D
      have := D.compactSpace
      have hγc : Continuous γ := by
        rw [continuous_iff_isClosed]
        intro F hF
        have he : γ ⁻¹' F = c ⁻¹' (D.toGlued '' F) := by
          ext u
          refine ⟨fun hu => ⟨γ u, hu, hγ u⟩, fun ⟨y, hy, he⟩ => ?_⟩
          show γ u ∈ F
          rwa [← eq_of_toGlued_eq (hoffc u y he) (he.trans (hγ u).symm)]
        rw [he]
        exact (isClosedMap_toGlued D F hF).preimage c.continuous
      refine hdp.isNeck_preimage_circle (γ := ⟨γ, hγc⟩)
        (fun u v he => hc (by rw [← hγ u, ← hγ v]; exact congrArg D.toGlued he)) ?_ ?_
      · ext y
        refine (Set.ext_iff.1 hQ (D.toGlued y)).trans ⟨fun ⟨u, hu⟩ => ⟨u, ?_⟩, ?_⟩
        · exact (eq_of_toGlued_eq (hoffc u y hu.symm) (hu.symm.trans (hγ u).symm)).symm
        · rintro ⟨u, rfl⟩
          exact ⟨u, (hγ u).symm⟩
      · refine Set.disjoint_left.2 ?_
        rintro _ ⟨u, rfl⟩ hy
        obtain hy | ⟨i, hi⟩ := hy
        · exact hoffc u _ (hγ u) hy
        · have he : π (γ u) = P := (Set.ext_iff.1 hQ (D.toGlued (γ u))).2 ⟨u, (hγ u).symm⟩
          have hbr' : C.mark i ∈ C.branchSet := toGlued_mem_nodeSet_iff.1
            ((hmark i).symm ▸ (show f (D.toGlued (D.mark i)) ∈ C.nodeSet by
              rw [show D.mark i = γ u from hi]
              exact (show π (γ u) = P from he).symm ▸ hPnode))
          rw [hbset] at hbr'
          obtain ⟨p, hp⟩ := hbr'
          exact C.mark_ne_branch i p hp.symm
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨hy, x, hx, rfl⟩
      obtain ⟨t, v, ht, hv, he⟩ := hDset (.inl k) (π (h x)) hy
      obtain ⟨rfl, hv'⟩ := hout x hx t v hv ((hπh x hx).symm.trans he.symm)
      obtain ⟨l, b⟩ | i := t
      · obtain rfl : l = k := Sum.inl.inj ht
        cases b
        exacts [.inl ⟨_, (hdiscs _).2.2 ▸ mem_image_of_mem _ hv', rfl⟩,
          .inr ⟨_, (hdiscs _).2.2 ▸ mem_image_of_mem _ hv', rfl⟩]
      · exact absurd ht Sum.inr_ne_inl
    all_goals
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, x, hrim _ hx, rfl⟩
      obtain ⟨v, hv, rfl⟩ := (hdiscs _).2.2.symm.subset hx
      show π _ ∈ Dset (.inl k)
      rw [hπh _ (hrim _ hx)]
      first
        | exact hDset' (.inl (k, false)) v (sphere_subset_closedBall hv)
        | exact hDset' (.inl (k, true)) v (sphere_subset_closedBall hv)
  · -- the marked disc
    have hnb : ∀ v ∈ closedBall (0 : ℂ) 1, pt (.inr i) v ∉ C.branchSet := fun v hv hb => by
      obtain ⟨-, p, hp⟩ := hbr _ v hv hb
      exact Sum.inr_ne_inl hp
    have ha : Continuous fun v : closedBall (0 : ℂ) 1 => s (pt (.inr i) v) :=
      hs.comp_continuous ((hptc _).comp_continuous continuous_subtype_val fun v => v.2)
        fun v => hnb v v.2
    refine ⟨⟨_, ha⟩, fun v w he => ?_, ?_, ?_, ?_, ?_⟩
    · have e1 := (hlift _ (hnb v v.2) _).2 rfl
      have e2 := (hlift _ (hnb w w.2) (s (pt (.inr i) v))).2 he
      exact Subtype.ext
        ((hkey _ _ _ _ v.2 w.2 (e1.symm.trans e2)).elim (·.2) fun h' => h'.1.trans h'.2.1.symm)
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        show π (s (pt (.inr i) v)) ∈ Dset (.inr i)
        rw [show π (s (pt (.inr i) v)) = _ from (hlift _ (hnb v v.2) _).2 rfl]
        exact hDset' (.inr i) v v.2
      · rintro y ⟨v, hv, he⟩
        exact ⟨⟨v, hv⟩, ((hlift _ (hnb v hv) y).1 he.symm).symm⟩
    · rw [← hψrim]
      ext y
      exact ⟨fun ⟨v, hv, he⟩ => ⟨v, mem_sphere_zero_iff_norm.2 hv, he⟩, fun ⟨v, hv, he⟩ =>
        ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, he⟩⟩
    · refine ((hlift _ (hnb 0 (mem_closedBall_self zero_le_one)) _).1 ?_).symm
      rw [hzero]
      exact hmark i
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, .inr ⟨i, rfl⟩⟩)
      · rintro y ⟨⟨v, hv, he⟩, hy⟩
        have he' : π y = C.toGlued (pt (.inr i) v) := he.symm
        obtain hb | ⟨j, hj⟩ := hspecial y hy _ he'
        · exact absurd hb (hnb v hv)
        obtain ⟨h1, h2⟩ := hinj' (.inr i) (.inr j) v 0 hv (mem_closedBall_self zero_le_one)
          (hj.symm.trans (hzero (.inr j)).symm)
        subst h2
        rw [mem_singleton_iff, (hlift _ (hnb 0 hv) y).1 he']
        refine ((hlift _ (hnb 0 hv) _).1 ?_).symm
        rw [hzero]
        exact hmark i
      · exact ⟨0, mem_closedBall_self zero_le_one,
          (congrArg C.toGlued (hzero (.inr i))).trans (hmark i).symm⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hy, x, hx, rfl⟩
      obtain ⟨t, v, ht, hv, he⟩ := hDset (.inr i) (π (h x)) hy
      obtain ⟨rfl, hv'⟩ := hout x hx t v hv ((hπh x hx).symm.trans he.symm)
      obtain ⟨l, b⟩ | j := t
      · exact absurd ht Sum.inl_ne_inr
      · obtain rfl : j = i := Sum.inr.inj ht
        exact ⟨_, (hdiscs _).2.2 ▸ mem_image_of_mem _ hv', rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, x, hrim _ hx, rfl⟩
      obtain ⟨v, hv, rfl⟩ := (hdiscs _).2.2.symm.subset hx
      show π _ ∈ Dset (.inr i)
      rw [hπh _ (hrim _ hx)]
      exact hDset' (.inr i) v (sphere_subset_closedBall hv)
  · intro j j' hne
    refine Set.disjoint_left.2 fun y hy hy' => hne ?_
    have hy1 : π y ∈ Dset j := by cases j <;> exact hy
    have hy2 : π y ∈ Dset j' := by cases j' <;> exact hy'
    obtain ⟨t, v, rfl, hv, he⟩ := hDset j _ hy1
    obtain ⟨u, w, rfl, hw, he'⟩ := hDset j' _ hy2
    obtain ⟨rfl, -⟩ | ⟨-, -, h3⟩ := hkey t u v w hv hw (he.trans he'.symm)
    exacts [rfl, h3]
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, hx⟩ := surjective_toGlued C (π y)
    by_cases hc : x ∈ core z r
    · exact .inl (.inl ⟨x, hc,
        ((hsh x (hKV hc)).trans ((hlift x (hKV hc).2 y).1 hx.symm).symm)⟩)
    obtain ⟨t, ht⟩ : ∃ t, x ∈ (z t).symm '' ball 0 r := by
      simpa only [core, mem_ofPred_eq, not_forall, not_not] using hc
    obtain ⟨v, hv, rfl⟩ := (hdiscs t).2.1.symm.subset ht
    have hy : π y ∈ Dset (idx t) := hx ▸ hDset' t v (ball_subset_closedBall hv)
    obtain ⟨k, b⟩ | i := t
    · exact .inl (.inr (mem_iUnion.2 ⟨k, hy⟩))
    · exact .inr (mem_iUnion.2 ⟨i, hy⟩)

/-- **Deformations of a stable curve are nearly within it.** -/
theorem isNearlyWithin_of_isDeformationWithin
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z) {r ε : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hD : C.IsDeformationWithin (core z r) ε D) : IsNearlyWithin z r ε D := by
  have hd : Disjoint (core z r) C.branchSet := Set.disjoint_left.2 fun x hx hb => by
    rw [← toNodalCurve_branchSet] at hb
    obtain ⟨p, rfl⟩ := hb
    refine hx (.inl p) ⟨0, mem_ball_self hr, ?_⟩
    rw [← (hz.1 (.inl p)).2.2.1, (z (.inl p)).left_inv (hz.1 (.inl p)).2.1]
    rfl
  obtain ⟨-, U, h, neck, cap, ⟨hU, hKU, hh, hinj, hdil, -⟩, hrest⟩ :=
    exists_pieces_of_isDeformationWithin hz hr hr1 Subset.rfl hd hD
  exact ⟨h, U, neck, cap, hU, hKU, hh, hinj, hdil, hrest⟩

end StableMappingClass.Moduli
