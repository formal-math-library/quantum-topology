/-
Nearly within when the last mark is forgotten, and under renaming of the pairs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Bridge
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfDeformation
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Transport

/-!
# Forgetting a mark and renaming the data

A curve deformed onto a stable curve within a set that holds the disc of the last mark is, once
that mark is forgotten, nearly within the data of the curve without the mark: the lift maps the
disc onto the cap of the mark.  Being nearly within data is also kept when the surface of the data
is replaced by a biholomorphic one and the pairs are renamed.

## Main results

* `exists_isNearlyWithinBy_forget`, `isNearlyWithin_forget`: forgetting the last mark, by a map
  that sends the forgotten mark to the forgotten mark.
* `exists_renamed_coordinates`: renaming.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g g' n n' : ℕ}

/-- A marked disc stays one for a curve with fewer special points that keeps its centre. -/
theorem IsMarkedDisc.of_special_subset {D : StableNodalCurve g n} {D' : StableNodalCurve g' n'}
    {d : RiemannSurface.Biholomorph D.carrier D'.carrier}
    (hsub : d.toEquiv '' (D.branchSet ∪ range D.mark) ⊆ D'.branchSet ∪ range D'.mark)
    {A N : Set D'.carrier} {p : D.carrier} (hp : p ∈ D.branchSet ∪ range D.mark)
    (h : IsMarkedDisc D' A (d.toEquiv p) N) :
    IsMarkedDisc D (d.toEquiv ⁻¹' A) p (d.toEquiv ⁻¹' N) := by
  obtain ⟨a, ha, rfl, rfl, hap, hN⟩ := h
  refine ⟨(ContinuousMap.mk d.toEquiv.symm d.mdifferentiable_invFun.continuous).comp a,
    d.toEquiv.symm.injective.comp ha, ?_, ?_, ?_, ?_⟩
  · rw [← d.toEquiv.image_symm_eq_preimage, ← range_comp]
    rfl
  · rw [← d.toEquiv.image_symm_eq_preimage, ← image_comp]
    rfl
  · exact d.toEquiv.symm_apply_eq.2 hap
  · refine Subset.antisymm (fun x hx => d.toEquiv.injective ?_) (singleton_subset_iff.2 ⟨?_, hp⟩)
    · exact hN.subset ⟨hx.1, hsub (mem_image_of_mem _ hx.2)⟩
    · exact (hN.symm.subset (mem_singleton _)).1

/-- A neck stays one for a curve with the same node pairs and fewer special points. -/
theorem IsNeck.of_special_subset {D : StableNodalCurve g n} {D' : StableNodalCurve g' n'}
    {d : RiemannSurface.Biholomorph D.carrier D'.carrier}
    (hsub : d.toEquiv '' (D.branchSet ∪ range D.mark) ⊆ D'.branchSet ∪ range D'.mark)
    (hd : Sym2.map d.toEquiv '' D.nodePairs = D'.nodePairs) {A B N : Set D'.carrier}
    (h : IsNeck D' A B N) :
    IsNeck D (d.toEquiv ⁻¹' A) (d.toEquiv ⁻¹' B) (d.toEquiv ⁻¹' N) := by
  rcases h with ⟨a, ha, rfl, rfl, rfl, hfree⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩
  · refine .inl ⟨(ContinuousMap.mk d.toEquiv.symm d.mdifferentiable_invFun.continuous).comp a,
      d.toEquiv.symm.injective.comp ha, ?_, ?_, ?_, ?_⟩
    · rw [← d.toEquiv.image_symm_eq_preimage, ← range_comp]
      rfl
    · rw [← d.toEquiv.image_symm_eq_preimage, ← image_comp]
      rfl
    · rw [← d.toEquiv.image_symm_eq_preimage, ← image_comp]
      rfl
    · exact Set.disjoint_left.2 fun x hx hx' =>
        Set.disjoint_left.1 hfree hx (hsub (mem_image_of_mem _ hx'))
  · obtain ⟨p, rfl⟩ := d.toEquiv.surjective p
    obtain ⟨q, rfl⟩ := d.toEquiv.surjective q
    rw [← hd, ← Sym2.map_mk, (Sym2.map.injective d.toEquiv.injective).mem_set_image] at hpq
    exact .inr ⟨p, q, _, _, hpq, hPQ.preimage _, preimage_union.symm,
      hP.of_special_subset hsub (.inl (mem_branchSet_iff.2 ⟨_, hpq, Sym2.mem_mk_left _ _⟩)),
      hQ.of_special_subset hsub (.inl (mem_branchSet_iff.2 ⟨_, hpq, Sym2.mem_mk_right _ _⟩))⟩

/-- **Forgetting the last mark.**  When `D'` deforms onto `C'` within the core of the data of `C'`
without the last mark, it is nearly within the data of `C'` by a map that carries the last mark to
the last mark, and by this map the curve `D` that is `D'` without that mark is nearly within the
data of `C'` without it. -/
theorem exists_isNearlyWithinBy_forget {C' D' : StableNodalCurve g (n + 1)}
    {D : StableNodalCurve g n}
    (d : RiemannSurface.Biholomorph D.carrier D'.carrier)
    (hd : Sym2.map d.toEquiv '' D.nodePairs = D'.nodePairs)
    (hdm : ∀ i, D'.mark (Fin.castSucc i) = d.toEquiv (D.mark i))
    {z : (Fin C'.nodes × Bool) ⊕ Fin (n + 1) → OpenPartialHomeomorph C'.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C').branch C'.mark) z) {r ε : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hD : C'.IsDeformationWithin (core (fun s => z (Sum.map id Fin.castSucc s)) r) ε D') :
    ∃ h, IsNearlyWithinBy z r ε D' h ∧
      IsNearlyWithinBy (fun s => z (Sum.map id Fin.castSucc s)) r ε D (d.toEquiv.symm ∘ h) ∧
      h (C'.mark (Fin.last n)) = D'.mark (Fin.last n) := by
  set w : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ :=
    fun s => z (Sum.map id Fin.castSucc s)
  have hcore : core z r ⊆ core w r := fun x hx s => hx _
  have hcentre : ∀ s, Sum.elim (toNodalCurve C').branch C'.mark s ∈ (z s).symm '' ball 0 r :=
    fun s => ⟨0, mem_ball_self hr, by rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]⟩
  have hwd : Disjoint (core w r) C'.branchSet := Set.disjoint_left.2 fun x hx hb => by
    rw [← toNodalCurve_branchSet] at hb
    obtain ⟨p, rfl⟩ := hb
    exact hx (.inl p) (hcentre (.inl p))
  obtain ⟨f, U, h, neck, cap, ⟨hU, hKU, hh, hinj, hdil, hnode, hmark, hlift, hcapeq⟩, hfree,
    hneck, hcap, hdisj, hcov⟩ := exists_pieces_of_isDeformationWithin hz hr hr1 hcore hwd hD
  have hsub : d.toEquiv '' (D.branchSet ∪ range D.mark) ⊆ D'.branchSet ∪ range D'.mark := by
    rintro _ ⟨x, hx | ⟨i, rfl⟩, rfl⟩
    · obtain ⟨e, he, hxe⟩ := mem_branchSet_iff.1 hx
      exact .inl (mem_branchSet_iff.2
        ⟨_, hd.subset (mem_image_of_mem _ he), Sym2.mem_map.2 ⟨x, hxe, rfl⟩⟩)
    · exact .inr ⟨_, hdm i⟩
  set disc := (z (.inr (Fin.last n))).symm '' closedBall 0 r
  -- a point of the core off the old one lies in the disc of the last mark
  have hnew : ∀ x ∈ core w r, x ∉ core z r → x ∈ disc := fun x hx hx' => by
    obtain ⟨s, hs⟩ := not_forall_not.1 hx'
    rcases s with p | i
    · exact absurd hs (hx (.inl p))
    · induction i using Fin.lastCases with
      | last => exact image_mono ball_subset_closedBall hs
      | cast j => exact absurd hs (hx (.inr j))
  have hdisc : disc ⊆ core w r := by
    rintro _ ⟨v, hv, rfl⟩ s ⟨u, hu, he⟩
    have := (hz.eq_of_symm_eq ((mem_ball_zero_iff.1 hu).le.trans hr1)
      ((mem_closedBall_zero_iff.1 hv).trans hr1) he).1
    rcases s with p | i
    · exact Sum.inl_ne_inr this
    · exact (Fin.castSucc_lt_last i).ne (Sum.inr.inj this)
  have hlast : ∀ x ∈ core w r, x ∉ core z r → h x ∈ cap (Fin.last n) := fun x hx hx' => by
    rw [hcapeq]
    exact ⟨x, hnew x hx hx', ((hlift x (hKU hx) _).2 rfl).symm⟩
  have hmeet : ∀ (N A : Set D'.carrier), N ∩ h '' core z r = A → Disjoint N (cap (Fin.last n)) →
      N ∩ h '' core w r = A := fun N A hN hd' => by
    refine Subset.antisymm ?_ (hN ▸ inter_subset_inter_right _ (image_mono hcore))
    rintro _ ⟨hy, x, hx, rfl⟩
    by_cases hx' : x ∈ core z r
    · exact hN.subset ⟨hy, x, hx', rfl⟩
    · exact absurd (hlast x hx hx') (Set.disjoint_left.1 hd' hy)
  have himg : ∀ S : Set C'.carrier,
      (d.toEquiv.symm ∘ h) '' S = d.toEquiv ⁻¹' (h '' S) := fun S => by
    rw [image_comp, d.toEquiv.image_symm_eq_preimage]
  have hd' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 d.toEquiv.symm :=
    contMDiff_real_of_mdifferentiable d.mdifferentiable_invFun
  refine ⟨h, ⟨U, neck, cap, hU, hcore.trans hKU, hh, hinj, hdil.mono hcore le_rfl, hfree, hneck,
    hcap, hdisj, hcov⟩, ⟨U, fun k => d.toEquiv ⁻¹' neck k,
    fun i => d.toEquiv ⁻¹' cap i.castSucc, hU, hKU, hd'.comp_contMDiffOn hh,
    d.toEquiv.symm.injective.comp_injOn hinj, ?_, ?_, fun k => ?_, fun i => ?_, ?_, ?_⟩, ?_⟩
  · simpa using HasDilatationLE.comp (δ := 0) (hasDilatationLE_of_isOpenEmbedding
      d.mdifferentiable_invFun (biholHomeomorph d).symm.isOpenEmbedding (h '' core w r) le_rfl) hdil
      (fun x hx => (hh.contMDiffAt (hU.mem_nhds (hKU hx))).mdifferentiableAt one_ne_zero)
      (fun x _ => hd'.contMDiffAt.mdifferentiableAt one_ne_zero) (by simp)
  · rw [himg, Set.disjoint_left]
    rintro y ⟨x, hx, he⟩ (hy | ⟨i, rfl⟩)
    · obtain ⟨e, he', hye⟩ := mem_branchSet_iff.1 hy
      have hb : h x ∈ D'.branchSet := by
        rw [he]
        exact mem_branchSet_iff.2
          ⟨_, hd.subset (mem_image_of_mem _ he'), Sym2.mem_map.2 ⟨y, hye, rfl⟩⟩
      have hn := hnode (toGlued_mem_nodeSet_iff.2 hb)
      rw [(hlift x (hKU hx) _).2 rfl, toGlued_mem_nodeSet_iff] at hn
      exact Set.disjoint_left.1 hwd hx hn
    · have hm : C'.toGlued x = C'.toGlued (C'.mark i.castSucc) := by
        rw [← hmark, hdm, ← he, (hlift x (hKU hx) _).2 rfl]
      rcases toGlued_eq_iff.1 hm with rfl | hp
      · exact hx (.inr i) (hcentre (.inr i.castSucc))
      · exact mark_notMem_branchSet C' _ (mem_branchSet_iff.2 ⟨_, hp, Sym2.mem_mk_right _ _⟩)
  · simp only [himg, ← preimage_inter, ← preimage_union]
    exact ⟨(hneck k).1.of_special_subset hsub hd,
      congrArg _ (hmeet _ _ (hneck k).2 (hdisj (show Sum.inl k ≠ Sum.inr (Fin.last n) by simp)))⟩
  · simp only [himg, ← preimage_inter]
    exact ⟨(hdm i ▸ (hcap i.castSucc).1).of_special_subset hsub (.inr ⟨i, rfl⟩),
      congrArg _ (hmeet _ _ (hcap i.castSucc).2
        (hdisj (show Sum.inr i.castSucc ≠ Sum.inr (Fin.last n) by simp [Fin.castSucc_ne_last])))⟩
  · have heq : (Sum.elim (fun k => d.toEquiv ⁻¹' neck k) fun i => d.toEquiv ⁻¹' cap i.castSucc) =
        fun s => d.toEquiv ⁻¹' Sum.elim neck cap (Sum.map id Fin.castSucc s) :=
      funext fun s => by cases s <;> rfl
    rw [heq]
    exact fun s t hst => (hdisj (show Sum.map id Fin.castSucc s ≠ Sum.map id Fin.castSucc t from
      (injective_id.sumMap (Fin.castSucc_injective n)).ne hst)).preimage _
  · refine eq_univ_of_forall fun y => ?_
    rw [himg]
    rcases hcov.symm.subset (mem_univ (d.toEquiv y)) with (⟨x, hx, hxy⟩ | hy) | hy
    · exact .inl (.inl ⟨x, hcore hx, hxy⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact .inl (.inr (mem_iUnion.2 ⟨k, hk⟩))
    · obtain ⟨i, hy⟩ := mem_iUnion.1 hy
      induction i using Fin.lastCases with
      | last =>
        rw [hcapeq] at hy
        obtain ⟨x, hx, hxy⟩ := hy
        exact .inl (.inl ⟨x, hdisc hx, ((hlift x (hKU (hdisc hx)) _).1 hxy.symm).symm⟩)
      | cast j => exact .inr (mem_iUnion.2 ⟨j, hy⟩)
  · exact ((hlift _ (hKU (hdisc ⟨0, mem_closedBall_self hr.le, by
      rw [← (hz.1 (.inr (Fin.last n))).2.2.1, (z _).left_inv (hz.1 (.inr (Fin.last n))).2.1]
      rfl⟩)) _).1 (hmark _)).symm

/-- A curve `D` that is `D'` without its last mark is nearly within the data of `C'` without that
mark when `D'` deforms onto `C'` within their core. -/
theorem isNearlyWithin_forget {C' D' : StableNodalCurve g (n + 1)} {D : StableNodalCurve g n}
    (d : RiemannSurface.Biholomorph D.carrier D'.carrier)
    (hd : Sym2.map d.toEquiv '' D.nodePairs = D'.nodePairs)
    (hdm : ∀ i, D'.mark (Fin.castSucc i) = d.toEquiv (D.mark i))
    {z : (Fin C'.nodes × Bool) ⊕ Fin (n + 1) → OpenPartialHomeomorph C'.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C').branch C'.mark) z) {r ε : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hD : C'.IsDeformationWithin (core (fun s => z (Sum.map id Fin.castSucc s)) r) ε D') :
    IsNearlyWithin (fun s => z (Sum.map id Fin.castSucc s)) r ε D :=
  let ⟨_, _, hh, _⟩ := exists_isNearlyWithinBy_forget d hd hdm hz hr hr1 hD
  ⟨_, hh⟩

/-- A coordinate system read on a biholomorphic surface, at some of the points. -/
theorem exists_comap_coordinates {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {σ σ' : Type*}
    {p : σ → X} {z : σ → OpenPartialHomeomorph X ℂ} (hz : IsCoordinateSystem p z)
    (e : RiemannSurface.Biholomorph Y X) {τ : σ' → σ} (hτ : Injective τ) {p₁ : σ' → Y}
    (hp : ∀ s, e.toEquiv (p₁ s) = p (τ s)) :
    ∃ z₁ : σ' → OpenPartialHomeomorph Y ℂ, IsCoordinateSystem p₁ z₁ ∧
      ∀ s v, e.toEquiv ((z₁ s).symm v) = (z (τ s)).symm v := by
  let z₁ : σ' → OpenPartialHomeomorph Y ℂ := fun s =>
    (biholHomeomorph e).toOpenPartialHomeomorph.trans (z (τ s))
  have hsymm : ∀ s v, (z₁ s).symm v = e.toEquiv.symm ((z (τ s)).symm v) := fun _ _ => rfl
  have happly : ∀ s y, z₁ s y = z (τ s) (e.toEquiv y) := fun _ _ => rfl
  have hsrc : ∀ s y, y ∈ (z₁ s).source ↔ e.toEquiv y ∈ (z (τ s)).source := fun s y => by
    simp [z₁, biholHomeomorph]
  have htgt : ∀ s, (z₁ s).target = (z (τ s)).target := fun s => by
    simp [z₁, biholHomeomorph]
  refine ⟨z₁, ⟨fun s => ⟨?_, ?_, ?_, ?_⟩, fun s t hst => ?_⟩, fun s v => ?_⟩
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      (contMDiffOn_omega_of_mdifferentiableOn (z₁ s).open_source ?_)
      (contMDiffOn_omega_of_mdifferentiableOn (z₁ s).open_target ?_)
    · exact (((contMDiffOn_of_mem_maximalAtlas (hz.1 (τ s)).1).mdifferentiableOn (n := ω)
        (by simp)).comp e.mdifferentiable_toFun.mdifferentiableOn fun y hy => (hsrc s y).1 hy)
    · rw [htgt]
      exact e.mdifferentiable_invFun.comp_mdifferentiableOn
        ((contMDiffOn_symm_of_mem_maximalAtlas (hz.1 (τ s)).1).mdifferentiableOn (n := ω)
          (by simp))
  · rw [hsrc, hp]
    exact (hz.1 _).2.1
  · rw [happly, hp]
    exact (hz.1 _).2.2.1
  · rw [htgt]
    exact (hz.1 _).2.2.2
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, he⟩
    simp only [hsymm, EmbeddingLike.apply_eq_iff_eq] at he
    exact Set.disjoint_left.1 (hz.2 (hτ.ne hst)) ⟨v, hv, rfl⟩ ⟨u, hu, he⟩
  · rw [hsymm, e.toEquiv.apply_symm_apply]

/-- **Renaming the data.**  Data on a biholomorphic surface with the same pairs of points and the
same marks have coordinates for which curves are nearly within by the composite maps. -/
theorem exists_renamed_coordinates {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {ι κ : Type*}
    {p : (ι × Bool) ⊕ Fin n → X} {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ}
    (hz : IsCoordinateSystem p z) (hp : Injective p) (e : RiemannSurface.Biholomorph Y X)
    {q : (κ × Bool) ⊕ Fin n → Y} (hq : Injective q)
    (hpairs : (range fun k => s(e.toEquiv (q (.inl (k, false))), e.toEquiv (q (.inl (k, true))))) =
      range fun l => s(p (.inl (l, false)), p (.inl (l, true))))
    (hmarks : ∀ i, e.toEquiv (q (.inr i)) = p (.inr i)) :
    ∃ z₁ : (κ × Bool) ⊕ Fin n → OpenPartialHomeomorph Y ℂ, IsCoordinateSystem q z₁ ∧
      ∀ (r ε : ℝ) (D : StableNodalCurve g n) (h : X → D.carrier),
        IsNearlyWithinBy z r ε D h → IsNearlyWithinBy z₁ r ε D (h ∘ e.toEquiv) := by
  classical
  have heq : Injective (e.toEquiv ∘ q) := e.toEquiv.injective.comp hq
  choose σ hσ using fun k => (hpairs.subset (mem_range_self k) :
    ∃ l, s(p (.inl (l, false)), p (.inl (l, true))) =
      s(e.toEquiv (q (.inl (k, false))), e.toEquiv (q (.inl (k, true)))))
  let flip : κ → Bool := fun k => decide (p (.inl (σ k, false)) ≠ e.toEquiv (q (.inl (k, false))))
  have hσb : ∀ k β, e.toEquiv (q (.inl (k, β))) = p (.inl (σ k, xor β (flip k))) := fun k β => by
    rcases Sym2.eq_iff.1 (hσ k) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : flip k = false := decide_eq_false (not_not.2 h1)
      cases β <;> simp [this, h1, h2]
    · have : flip k = true := decide_eq_true fun h => by
        have := heq (a₁ := .inl (k, true)) (a₂ := .inl (k, false)) (h1.symm.trans h)
        simp at this
      cases β <;> simp [this, h1, h2]
  have hσi : Injective σ := fun k k' h => by
    have h1 := hσb k false
    have h2 := hσb k' (xor (flip k) (flip k'))
    rw [h] at h1
    simp only [Bool.false_bne, Bool.bne_assoc, bne_self_eq_false, Bool.bne_false] at h1 h2
    exact congrArg Prod.fst (Sum.inl.inj (heq (h1.trans h2.symm)))
  have hσs : Surjective σ := fun l => by
    obtain ⟨k, hk⟩ := hpairs.superset (mem_range_self l)
    refine ⟨k, ?_⟩
    simp only [hσb] at hk
    rcases Sym2.eq_iff.1 hk with ⟨h, -⟩ | ⟨h, -⟩ <;> exact congrArg Prod.fst (Sum.inl.inj (hp h))
  let τ : (κ × Bool) ⊕ Fin n → (ι × Bool) ⊕ Fin n :=
    Sum.map (fun a => (σ a.1, xor a.2 (flip a.1))) id
  have hτp : ∀ s, e.toEquiv (q s) = p (τ s) := by
    rintro (⟨k, β⟩ | i)
    exacts [hσb k β, hmarks i]
  have hτi : Injective τ := fun s t h => heq (by simp only [comp_apply, hτp, h])
  have hτs : Surjective τ := by
    rintro (⟨l, β⟩ | i)
    · obtain ⟨k, rfl⟩ := hσs l
      exact ⟨.inl (k, xor β (flip k)), by simp [τ]⟩
    · exact ⟨.inr i, rfl⟩
  obtain ⟨z₁, hz₁, hsymm⟩ := exists_comap_coordinates hz e hτi hτp
  refine ⟨z₁, hz₁, fun r ε D h hD => ?_⟩
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hfree, hneck, hcap, hdisj, hcov⟩ := hD
  have hball : ∀ s (S : Set ℂ), e.toEquiv '' ((z₁ s).symm '' S) = (z (τ s)).symm '' S :=
    fun s S => by rw [image_image]; exact image_congr' (hsymm s)
  have hcore : e.toEquiv '' core z₁ r = core z r := by
    ext x
    obtain ⟨y, rfl⟩ := e.toEquiv.surjective x
    rw [e.toEquiv.injective.mem_set_image]
    refine ⟨fun hy t => ?_, fun hy s hs => hy (τ s) (hball s _ ▸ mem_image_of_mem _ hs)⟩
    obtain ⟨s, rfl⟩ := hτs t
    rw [← hball, e.toEquiv.injective.mem_set_image]
    exact hy s
  have himg : (h ∘ e.toEquiv) '' core z₁ r = h '' core z r := by rw [image_comp, hcore]
  have hrim : ∀ s, (h ∘ e.toEquiv) '' rim (z₁ s) r = h '' rim (z (τ s)) r := fun s => by
    rw [image_comp, rim, hball, rim]
  have he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.toEquiv :=
    contMDiff_real_of_mdifferentiable e.mdifferentiable_toFun
  have hK₁ : ∀ y ∈ core z₁ r, e.toEquiv y ∈ core z r := fun y hy =>
    hcore.subset (mem_image_of_mem _ hy)
  refine ⟨e.toEquiv ⁻¹' U, neck ∘ σ, cap, hU.preimage e.mdifferentiable_toFun.continuous,
    fun y hy => hKU (hK₁ y hy), hh.comp he.contMDiffOn fun y hy => hy,
    hinj.comp e.toEquiv.injective.injOn fun y hy => hy, ?_, by rwa [himg], fun k => ?_,
    fun i => ?_, ?_, ?_⟩
  · simpa using HasDilatationLE.comp (ε := 0) (hdil.mono hcore.subset le_rfl)
      (hasDilatationLE_of_isOpenEmbedding e.mdifferentiable_toFun
        (biholHomeomorph e).isOpenEmbedding (core z₁ r) le_rfl)
      (fun y _ => he.contMDiffAt.mdifferentiableAt one_ne_zero)
      (fun y hy => (hh.contMDiffAt (hU.mem_nhds (hKU (hK₁ y hy)))).mdifferentiableAt one_ne_zero)
      (by simp)
  · rw [himg, hrim, hrim]
    obtain ⟨h1, h2⟩ := hneck (σ k)
    simp only [τ, Sum.map_inl, comp_apply]
    cases flip k
    · exact ⟨h1, h2⟩
    · exact ⟨h1.symm, h2.trans (union_comm _ _)⟩
  · rw [himg, hrim]
    exact hcap i
  · have : Sum.elim (neck ∘ σ) cap = Sum.elim neck cap ∘ Sum.map σ id := by
      rw [Sum.elim_comp_map, comp_id]
    rw [this]
    exact hdisj.comp_of_injective (hσi.sumMap injective_id)
  · rw [himg, ← hcov]
    simp only [comp_apply, hσs.iUnion_comp neck]

end StableMappingClass.Moduli
