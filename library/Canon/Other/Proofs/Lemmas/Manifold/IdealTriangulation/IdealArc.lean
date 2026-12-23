import Canon.Other.Proofs.Manifold.Surface.IdealArc
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interior and boundary ideal arcs

Every ideal arc is interior or boundary, and none is both. Isotopy of arcs is an equivalence
relation, ambient isotopy implies it, and isotopic arcs have the same ends.
-/

noncomputable section

open scoped Manifold unitInterval Topology
open Set

namespace Canon.IdealArc

variable {S : MarkedSurface}

lemma isInterior_or_isBoundary (a : IdealArc S) : a.IsInterior ∨ a.IsBoundary :=
  a.interior_or_boundary.imp (fun h => h.image_subset) fun h => h.image_subset

lemma inner_nonempty (a : IdealArc S) : a.inner.Nonempty :=
  (nonempty_Ioo.2 zero_lt_one).image _

lemma not_isInterior_and_isBoundary (a : IdealArc S) : ¬(a.IsInterior ∧ a.IsBoundary) := by
  rintro ⟨h, h'⟩
  obtain ⟨x, hx⟩ := a.inner_nonempty
  exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h hx) (h' hx)

/-! ### Isotopy -/

/-- Two parametrisations of one open arc differ by a homeomorphism of the parameter interval. -/
lemma exists_reparam {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X} {p q : ℝ → X}
    (hp : ContinuousOn p (Icc 0 1)) (hpi : InjOn p (Ioo 0 1)) (hp₀ : p 0 ∈ M) (hp₁ : p 1 ∈ M)
    (hq : ContinuousOn q (Icc 0 1)) (hqi : InjOn q (Ioo 0 1))
    (hpM : MapsTo p (Ioo 0 1) Mᶜ) (he : p '' Ioo 0 1 = q '' Ioo 0 1) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧
      g '' Ioo 0 1 = Ioo 0 1 ∧ InjOn g (Ioo 0 1) ∧
      (g 0 = 0 ∧ g 1 = 1 ∨ g 0 = 1 ∧ g 1 = 0) ∧ ∀ s ∈ Icc (0 : ℝ) 1, p (g s) = q s := by
  classical
  let g₀ : ℝ → ℝ := fun s => Function.invFunOn p (Ioo 0 1) (q s)
  have hex : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1, p u = q s :=
    fun s hs => he.symm.subset (mem_image_of_mem q hs)
  have hg : MapsTo g₀ (Ioo 0 1) (Ioo 0 1) := fun s hs => Function.invFunOn_mem (hex s hs)
  have hpg : ∀ s ∈ Ioo (0 : ℝ) 1, p (g₀ s) = q s := fun s hs => Function.invFunOn_eq (hex s hs)
  have hgi : InjOn g₀ (Ioo 0 1) := fun s hs u hu e =>
    hqi hs hu ((hpg s hs).symm.trans ((congrArg p e).trans (hpg u hu)))
  have hgs : SurjOn g₀ (Ioo 0 1) (Ioo 0 1) := fun u hu => by
    obtain ⟨s, hs, hsu⟩ := he.subset (mem_image_of_mem p hu)
    exact ⟨s, hs, hpi (hg hs) hu ((hpg s hs).trans hsu)⟩
  have hgc : ContinuousOn g₀ (Ioo 0 1) := by
    intro s hs
    rw [ContinuousWithinAt, Filter.tendsto_def]
    intro U hU
    obtain ⟨V, hVU, hV, hsV⟩ := mem_nhds_iff.1 hU
    have hK : IsClosed (p '' (Icc 0 1 \ V)) :=
      ((isCompact_Icc.diff hV).image_of_continuousOn (hp.mono sdiff_subset)).isClosed
    have hne : q s ∉ p '' (Icc 0 1 \ V) := by
      rintro ⟨k, ⟨hk, hkV⟩, hks⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hk with rfl | rfl | hk'
      · exact hpM (hg hs) ((hpg s hs).trans hks.symm ▸ hp₀)
      · exact hpM (hg hs) ((hpg s hs).trans hks.symm ▸ hp₁)
      · exact hkV (hpi hk' (hg hs) (hks.trans (hpg s hs).symm) ▸ hsV)
    filter_upwards
      [((hq s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self).preimage_mem_nhdsWithin
      (hK.isOpen_compl.mem_nhds hne), self_mem_nhdsWithin] with u hu hu'
    exact hVU <| by_contra fun h => hu ⟨g₀ u, ⟨Ioo_subset_Icc_self (hg hu'), h⟩, hpg u hu'⟩
  -- with the values `v` at `0` and `w` at `1` the map is continuous on the closed interval
  obtain ⟨v, w, hvw, hc⟩ : ∃ v w : ℝ, (v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 0) ∧ ContinuousOn
      (fun s => if s ≤ 0 then v else if 1 ≤ s then w else g₀ s) (Icc 0 1) := by
    have key : ∀ f : ℝ → ℝ, StrictMonoOn f (Ioo 0 1) → MapsTo f (Ioo 0 1) (Ioo 0 1) →
        SurjOn f (Ioo 0 1) (Ioo 0 1) →
        ContinuousOn (fun s => if s ≤ 0 then 0 else if 1 ≤ s then 1 else f s) (Icc 0 1) := by
      intro f hf hfm hfs
      let F : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun s =>
        ⟨if s.1 ≤ 0 then 0 else if 1 ≤ s.1 then 1 else f s.1, by
          split_ifs with h h'
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨zero_le_one, le_rfl⟩
          · exact Ioo_subset_Icc_self (hfm ⟨not_le.1 h, not_le.1 h'⟩)⟩
      have hmono : Monotone F := fun a b hab => by
        have hab' : a.1 ≤ b.1 := hab
        show (if a.1 ≤ 0 then 0 else if 1 ≤ a.1 then 1 else f a.1) ≤
          if b.1 ≤ 0 then 0 else if 1 ≤ b.1 then 1 else f b.1
        split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ <;> try linarith
        · exact (hfm ⟨not_le.1 h₂, not_le.1 h₃⟩).1.le
        · exact (hfm ⟨not_le.1 h₁, not_le.1 h₄⟩).2.le
        · exact hf.monotoneOn ⟨not_le.1 h₁, not_le.1 h₄⟩ ⟨by linarith, by linarith⟩ hab'
      have hsurj : Function.Surjective F := by
        rintro ⟨y, hy⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy with rfl | rfl | hy'
        · exact ⟨⟨0, hy⟩, by simp [F]⟩
        · exact ⟨⟨1, hy⟩, by norm_num [F]⟩
        · obtain ⟨s, hs, rfl⟩ := hfs hy'
          exact ⟨⟨s, Ioo_subset_Icc_self hs⟩, Subtype.ext <| by
            simp [F, not_le.2 hs.1, not_le.2 hs.2]⟩
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_subtype_val.comp (hmono.continuous_of_surjective hsurj)
    rcases hgc.strictMonoOn_of_injOn_Ioo zero_lt_one hgi with hm | hm
    · exact ⟨0, 1, .inl ⟨rfl, rfl⟩, key g₀ hm hg hgs⟩
    · have h := key (fun s => 1 - g₀ s)
        (fun a ha b hb hab => by have := hm ha hb hab; linarith)
        (fun s hs => ⟨by linarith [(hg hs).2], by linarith [(hg hs).1]⟩)
        (fun u hu => by
          obtain ⟨s, hs, hsu⟩ := hgs (show 1 - u ∈ Ioo (0 : ℝ) 1 from
            ⟨by linarith [hu.2], by linarith [hu.1]⟩)
          exact ⟨s, hs, by simp [hsu]⟩)
      refine ⟨1, 0, .inr ⟨rfl, rfl⟩, (continuousOn_const (c := (1 : ℝ)).sub h).congr fun s _ => ?_⟩
      simp only [Pi.sub_apply]
      split_ifs <;> ring
  set g : ℝ → ℝ := fun s => if s ≤ 0 then v else if 1 ≤ s then w else g₀ s with hgdef
  have hgg : EqOn g g₀ (Ioo 0 1) := fun s hs => by
    simp [hgdef, not_le.2 hs.1, not_le.2 hs.2]
  have h0 : g 0 = v := if_pos le_rfl
  have h1 : g 1 = w := by simp [hgdef]
  have hm : MapsTo g (Icc 0 1) (Icc 0 1) := fun s hs => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · rw [h0]; rcases hvw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    · rw [h1]; rcases hvw with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    · exact (hgg hs').symm ▸ Ioo_subset_Icc_self (hg hs')
  refine ⟨g, hc, hm, hgg.image_eq.trans (hgs.image_eq_of_mapsTo hg), hgi.congr hgg.symm,
    by rwa [h0, h1], ?_⟩
  exact EqOn.of_subset_closure (fun s hs => (congrArg p (hgg hs)).trans (hpg s hs))
    (hp.comp hc hm) hq Ioo_subset_Icc_self (closure_Ioo zero_ne_one).symm.subset

lemma image_eq_closure_inner (a : IdealArc S) : a.image = closure a.inner := by
  refine Subset.antisymm ?_ (closure_minimal (image_mono Ioo_subset_Icc_self)
    (isCompact_Icc.image_of_continuousOn a.continuousOn).isClosed)
  refine (image_mono (closure_Ioo (zero_ne_one' ℝ)).symm.subset).trans ?_
  exact (a.continuousOn.mono (closure_Ioo (zero_ne_one' ℝ)).subset).image_closure

namespace IsIsotopic

variable {a b c : IdealArc S}

protected lemma refl (a : IdealArc S) : a.IsIsotopic a :=
  ⟨fun p => a p.2, a.continuousOn.comp continuousOn_snd fun _ hp => hp.2,
    fun _ => ⟨a.zero_mem, a.one_mem, a.injOn, fun s hs => a.notMem_marked s hs⟩, rfl, rfl⟩

protected lemma symm (h : a.IsIsotopic b) : b.IsIsotopic a := by
  obtain ⟨H, hH, hP, h₀, h₁⟩ := h
  refine ⟨fun p => H (σ p.1, p.2), hH.comp ?_ fun p hp => ⟨mem_univ _, hp.2⟩,
    fun t => hP (σ t), ?_, ?_⟩
  · exact ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd).continuousOn
  · simpa using h₁
  · simpa using h₀

/-- A family joining two arcs, its first path reparametrised by a given parametrisation. -/
lemma exists_family (h : a.IsIsotopic b) {q : ℝ → S.carrier} (hq : ContinuousOn q (Icc 0 1))
    (hqi : InjOn q (Ioo 0 1)) (he : q '' Ioo 0 1 = a.inner) :
    ∃ H : I × ℝ → S.carrier, ContinuousOn H (univ ×ˢ Icc 0 1) ∧
      (∀ t, H (t, 0) ∈ S.marked ∧ H (t, 1) ∈ S.marked ∧ InjOn (fun s => H (t, s)) (Ioo 0 1) ∧
        MapsTo (fun s => H (t, s)) (Ioo 0 1) (S.marked : Set S.carrier)ᶜ) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H (0, s) = q s) ∧ (fun s => H (1, s)) '' Ioo 0 1 = b.inner ∧
      ∀ t, H (t, 0) = q 0 ∧ H (t, 1) = q 1 := by
  obtain ⟨H, hH, hP, h₀, h₁⟩ := h
  have hp : ∀ t, ContinuousOn (fun s => H (t, s)) (Icc 0 1) := fun t =>
    hH.comp (Continuous.prodMk_right t).continuousOn fun _ hs => ⟨mem_univ _, hs⟩
  obtain ⟨hz, ho, hi, hm⟩ := hP 0
  obtain ⟨g, hg, hgm, hgI, hgi, hend, hgq⟩ :=
    exists_reparam (hp 0) hi hz ho hq hqi hm (h₀.trans he.symm)
  have hP' : ∀ t, H (t, g 0) ∈ S.marked ∧ H (t, g 1) ∈ S.marked := fun t => by
    rcases hend with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁]
    exacts [⟨(hP t).1, (hP t).2.1⟩, ⟨(hP t).2.1, (hP t).1⟩]
  have hconst : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 → (∀ t, H (t, u) ∈ S.marked) →
      ∀ t, H (t, u) = H (0, u) := fun u hu hmem t => by
    have hc : Continuous fun t => (⟨H (t, u), hmem t⟩ : (S.marked : Set S.carrier)) :=
      (hH.comp_continuous (Continuous.prodMk_left u) fun _ => ⟨mem_univ _, hu⟩).subtype_mk _
    exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance hc (x := t) (y := 0))
  refine ⟨fun p => H (p.1, g p.2), hH.comp (continuousOn_fst.prodMk
    (hg.comp continuousOn_snd fun _ hp => hp.2)) fun _ hp => ⟨mem_univ _, hgm hp.2⟩,
    fun t => ⟨(hP' t).1, (hP' t).2, ?_, fun s hs => (hP t).2.2.2
      (hgI.subset (mem_image_of_mem g hs))⟩,
    hgq, ?_, fun t => ⟨?_, ?_⟩⟩
  · exact fun s hs u hu e => hgi hs hu
      ((hP t).2.2.1 (hgI.subset (mem_image_of_mem g hs)) (hgI.subset (mem_image_of_mem g hu)) e)
  · rw [← image_image (fun s => H (1, s)) g, hgI, h₁]
  · exact (hconst _ (hgm (left_mem_Icc.2 zero_le_one)) (fun t => (hP' t).1) t).trans
      (hgq 0 (left_mem_Icc.2 zero_le_one))
  · exact (hconst _ (hgm (right_mem_Icc.2 zero_le_one)) (fun t => (hP' t).2) t).trans
      (hgq 1 (right_mem_Icc.2 zero_le_one))

protected lemma trans (h : a.IsIsotopic b) (h' : b.IsIsotopic c) : a.IsIsotopic c := by
  obtain ⟨H, hH, hP, h₀, h₁⟩ := h
  obtain ⟨G, hG, hGP, hG₀, hG₁, -⟩ := h'.exists_family
    (hH.comp (Continuous.prodMk_right 1).continuousOn fun _ hs => ⟨mem_univ _, hs⟩) (hP 1).2.2.1 h₁
  let u : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let v : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have hu : Continuous u := continuous_projIcc.comp (by fun_prop)
  have hv : Continuous v := continuous_projIcc.comp (by fun_prop)
  refine ⟨fun p => if (p.1 : ℝ) ≤ 1 / 2 then H (u p.1, p.2) else G (v p.1, p.2), ?_, fun t => ?_,
    ?_, ?_⟩
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro p ⟨hp, hp'⟩
      have e : (p.1 : ℝ) = 1 / 2 := frontier_le_subset_eq
        (continuous_subtype_val.comp continuous_fst) continuous_const hp'
      have hu' : u p.1 = 1 := by simp [u, e]
      have hv' : v p.1 = 0 := by simp [v, e]
      simp only [hu', hv', hG₀ p.2 hp.2]
      rfl
    · exact (hH.comp ((hu.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨mem_univ _, hp.2⟩).mono inter_subset_left
    · exact (hG.comp ((hv.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨mem_univ _, hp.2⟩).mono inter_subset_left
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [if_pos ht]
      exact hP (u t)
    · simp only [if_neg ht]
      exact hGP (v t)
  · simpa [u] using h₀
  · have : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [if_neg this]
    have hv1 : v 1 = 1 := by norm_num [v]
    rw [hv1]
    exact hG₁

/-- An isotopy of the surface relative to the marked points gives an isotopy of arcs. -/
lemma of_isotopicToId {φ : S.carrier ≃ₜ S.carrier} (hφ : MarkedSurface.IsIsotopicToId φ)
    (hab : φ '' a.inner = b.inner) : a.IsIsotopic b := by
  obtain ⟨F, hF, h₀, h₁, hfix⟩ := hφ
  have hinj : ∀ t x y, (F (t, x)).2 = (F (t, y)).2 → x = y := fun t x y e =>
    congrArg Prod.snd (F.injective (a₁ := (t, x)) (a₂ := (t, y))
      (Prod.ext ((hF (t, x)).trans (hF (t, y)).symm) e))
  refine ⟨fun p => (F (p.1, a p.2)).2, ?_, fun t => ⟨?_, ?_, fun s hs u hu e =>
    a.injOn hs hu (hinj t _ _ e), fun s hs hm => a.notMem_marked s hs ?_⟩, ?_, ?_⟩
  · exact (continuous_snd.comp F.continuous).comp_continuousOn
      (continuous_fst.continuousOn.prodMk
        (a.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2))
  · show (F (t, a 0)).2 ∈ S.marked
    rw [hfix t _ a.zero_mem]
    exact a.zero_mem
  · show (F (t, a 1)).2 ∈ S.marked
    rw [hfix t _ a.one_mem]
    exact a.one_mem
  · have hm' : (F (t, a s)).2 ∈ S.marked := hm
    have h2 := congrArg Prod.snd (hfix t _ hm')
    have he : (F (t, a s)).2 = a s := hinj t _ _ h2
    exact he ▸ hm'
  · exact image_congr fun s _ => congrArg Prod.snd (h₀ _)
  · rw [← hab, IdealArc.inner, image_image]
    exact image_congr fun s _ => congrArg Prod.snd (h₁ _)

/-- Isotopic arcs have the same ends. -/
lemma ends_eq (h : a.IsIsotopic b) : ({a 0, a 1} : Set S.carrier) = {b 0, b 1} := by
  suffices key : ∀ a b : IdealArc S, a.IsIsotopic b →
      ({a 0, a 1} : Set S.carrier) ⊆ {b 0, b 1} from
    Subset.antisymm (key a b h) (key b a h.symm)
  rintro a b h p hp
  obtain ⟨H, hH, hP, -, hb, hend⟩ := h.exists_family a.continuousOn a.injOn rfl
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (0 : ℝ) 1, H (1, u) = p := by
    rcases hp with rfl | rfl
    exacts [⟨0, left_mem_Icc.2 zero_le_one, (hend 1).1⟩,
      ⟨1, right_mem_Icc.2 zero_le_one, (hend 1).2⟩]
  have hi : H (1, u) ∈ b.image := by
    rw [image_eq_closure_inner, ← hb]
    exact ((hH.comp (Continuous.prodMk_right 1).continuousOn
      fun _ hs => ⟨mem_univ _, hs⟩).mono (closure_Ioo zero_ne_one).subset).image_closure
      ⟨u, by rwa [closure_Ioo zero_ne_one], rfl⟩
  have hm : H (1, u) ∈ S.marked := by
    rcases hp with hp | hp <;> rw [hp]
    exacts [a.zero_mem, a.one_mem]
  obtain ⟨s, hs, e⟩ := hi
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
  exacts [.inl e.symm, .inr e.symm, (b.notMem_marked s hs' (e ▸ hm)).elim]

end IsIsotopic

end Canon.IdealArc

end
