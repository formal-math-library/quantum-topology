/-
Contractible curves on surfaces covered by convex sets of the plane.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Topology.DiscCone
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Surfaces covered by convex sets of the plane

Let `Y` be covered by a convex subset `P` of the plane: the whole plane for the torus and for the
open Möbius band, a closed strip for the compact annulus.

## Main results

* `Surface.IsContractibleCurve.boundsDisk_of_covering`: in a Hausdorff space that covers `Y`,
  every contractible simple closed curve bounds a disc.  A lift of the curve to `P` is a Jordan
  curve; a translate of its disc that met the disc would give a deck transformation with a fixed
  point, by Brouwer's theorem.
* `Surface.not_isLocalHomeomorph_of_covering`: if `P` is not compact, no compact
  simply connected space maps to `Y` by a local homeomorphism.
-/

open Set Metric Topology

namespace Jordan

/-- The cell of the boundary circle of an embedded disc of the plane is the disc. -/
theorem cell_image_rim {f : closedBall (0 : ℂ) 1 → ℂ} (hf : Continuous f)
    (hinj : Function.Injective f) : cell (f '' {z | ‖(z : ℂ)‖ = 1}) = range f := by
  classical
  let F : ℂ → ℂ := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else 0
  have hF : ∀ z : closedBall (0 : ℂ) 1, F z = f z := fun z => dif_pos z.2
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr fun z => (hF z).symm
  have hFi : InjOn F (closedBall 0 1) := fun z hz w hw h =>
    congrArg Subtype.val (hinj (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) (by rwa [← hF, ← hF]))
  have hrim : f '' {z | ‖(z : ℂ)‖ = 1} = F '' sphere 0 1 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, hF z⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, (hF _).symm⟩
  have hrange : range f = F '' closedBall 0 1 := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, hF z⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hF _).symm⟩
  rw [hrim, hrange, cell, inside_image_sphere hFc hFi, ← image_union, ball_union_sphere]

/-- The inside of a compact subset of a convex set of the plane lies in the convex set: from a
point off a convex set some ray never meets it. -/
theorem inside_subset_of_convex {K P : Set ℂ} (hP : Convex ℝ P) (hK : IsCompact K) (hKP : K ⊆ P) :
    inside K ⊆ P := by
  intro a ha
  by_contra haP
  obtain ⟨e, he, hray⟩ : ∃ e : ℝ, |e| = 1 ∧ ∀ t : ℝ, 0 ≤ t → a + ((e * t : ℝ) : ℂ) ∉ P := by
    by_contra hno
    push Not at hno
    obtain ⟨s, hs, h1⟩ := hno 1 abs_one
    obtain ⟨t, ht, h2⟩ := hno (-1) (by norm_num)
    rcases (add_nonneg hs ht).eq_or_lt with h0 | h0
    · have : s = 0 := by linarith
      subst this
      simp at h1
      exact haP h1
    have key := hP h1 h2 (div_nonneg ht h0.le) (div_nonneg hs h0.le)
      (by rw [← add_div, add_comm, div_self h0.ne'])
    refine haP ?_
    convert key using 1
    simp only [Complex.real_smul]
    push_cast
    have : (s : ℂ) + t ≠ 0 := by exact_mod_cast h0.ne'
    field_simp
    ring
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hR' : inside K ⊆ closedBall 0 R := by
    intro z hz
    by_contra hcon
    exact (disjoint_inside_outside K).le_bot ⟨hz, compl_closedBall_subset_outside hR hcon⟩
  let ρ : ℝ → ℂ := fun t => a + ((e * t : ℝ) : ℂ)
  have hpre : IsPreconnected (ρ '' Ici 0) := isPreconnected_Ici.image ρ (by fun_prop)
  have hin : ρ '' Ici 0 ⊆ inside K := by
    refine ((hpre.subset_connectedComponentIn (x := a) ⟨0, mem_Ici.2 le_rfl, by simp [ρ]⟩ ?_)).trans
      (connectedComponentIn_subset_inside ha)
    rintro _ ⟨t, ht, rfl⟩ h
    exact hray t ht (hKP h)
  have hT : 0 ≤ |R| + ‖a‖ + 1 := by positivity
  have := mem_closedBall_zero_iff.1 (hR' (hin (mem_image_of_mem ρ (mem_Ici.2 hT))))
  have h3 : ‖((e * (|R| + ‖a‖ + 1) : ℝ) : ℂ)‖ = |R| + ‖a‖ + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, he, one_mul, abs_of_nonneg hT]
  have h4 := norm_sub_le (ρ (|R| + ‖a‖ + 1)) a
  simp only [ρ, add_sub_cancel_left] at h4 this
  linarith [le_abs_self R]

end Jordan

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {P : Set ℂ}

/-- **Contractible curves bound discs on the surfaces covered by convex sets of the plane**, and
on the Hausdorff spaces that cover them. -/
theorem IsContractibleCurve.boundsDisk_of_covering [T2Space X] (hP : Convex ℝ P) {q : P → Y}
    (hq : IsCoveringMap q) (hqs : Function.Surjective q) {p : X → Y} (hp : IsCoveringMap p)
    {C : Set X} (hC : IsContractibleCurve C) : BoundsDisk C := by
  obtain ⟨γ, hγ, rfl, hn⟩ := hC
  obtain ⟨G, hG⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hn
  have : LocallyPathConnectedSpace P := hP.locallyPathConnectedSpace
  have hPne : P.Nonempty := let ⟨a, _⟩ := hqs (p (γ 1)); ⟨a, a.2⟩
  have : ContractibleSpace P := hP.contractibleSpace hPne
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := Circle.contractibleSpace_closedBall
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  -- the lift of the null-homotopy to `P`, and the lift of `q` to `X`
  let z₁ : closedBall (0 : ℂ) 1 := Circle.toClosedBall 1
  obtain ⟨a₀, ha₀⟩ := hqs (p (G z₁))
  obtain ⟨Γ, ⟨hΓ1, hΓ⟩, -⟩ :=
    hq.existsUnique_continuousMap_lifts ⟨fun z => p (G z), hp.continuous.comp G.continuous⟩ z₁
        a₀ ha₀
  obtain ⟨ψ, ⟨hψ1, hψ⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ a₀ (G z₁) ha₀.symm
  have hψΓ : ∀ z, ψ (Γ z) = G z := congrFun <| hp.eq_of_comp_eq (g₁ := fun z => ψ (Γ z)) (g₂ := G)
    (ψ.continuous.comp Γ.continuous) G.continuous
    (funext fun z => (congrFun hψ (Γ z)).trans (congrFun hΓ z)) z₁
    (show ψ (Γ z₁) = G z₁ by rw [hΓ1, hψ1])
  let c : Circle → ℂ := fun u => (Γ (Circle.toClosedBall u) : ℂ)
  have hcc : Continuous c := by fun_prop
  have hψc : ∀ u, ψ (Γ (Circle.toClosedBall u)) = γ u := fun u => by rw [hψΓ, hG]
  have hci : Function.Injective c := fun u v h =>
    hγ.injective (by rw [← hψc u, ← hψc v, Subtype.ext h])
  -- the disc of the lifted curve
  obtain ⟨f, hf, hfrim, hfrange⟩ := Jordan.exists_isEmbedding_closedBall hcc hci
  have hcP : range c ⊆ P := range_subset_iff.2 fun u => (Γ _).2
  have hfP : range f ⊆ P := by
    rw [hfrange]
    exact union_subset (Jordan.inside_subset_of_convex hP (isCompact_range hcc) hcP) hcP
  let F : closedBall (0 : ℂ) 1 → P := fun z => ⟨f z, hfP (mem_range_self z)⟩
  have hF : Continuous F := hf.continuous.subtype_mk _
  -- `ψ` is injective on the disc
  have key : ∀ z w, ψ (F z) = ψ (F w) → F z = F w := by
    intro z w hzw
    have hqzw : q (F z) = q (F w) :=
      (congrFun hψ (F z)).symm.trans ((congrArg p hzw).trans (congrFun hψ (F w)))
    obtain ⟨g, ⟨hg1, hg⟩, -⟩ :=
      hq.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ (F z) (F w) hqzw.symm
    obtain ⟨g', ⟨hg'1, hg'⟩, -⟩ :=
      hq.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ (F w) (F z) hqzw
    have hinv : (fun a => g' (g a)) = id := hq.eq_of_comp_eq
      (g'.continuous.comp g.continuous) continuous_id
      (funext fun a => (congrFun hg' (g a)).trans (congrFun hg a)) (F z)
      (show g' (g (F z)) = F z by rw [hg1, hg'1])
    have hgψ : ∀ a, ψ (g a) = ψ a := congrFun <| hp.eq_of_comp_eq (g₁ := fun a => ψ (g a))
      (g₂ := ψ) (ψ.continuous.comp g.continuous) ψ.continuous
      (funext fun a => ((congrFun hψ (g a)).trans (congrFun hg a)).trans (congrFun hψ a).symm) (F z)
      (show ψ (g (F z)) = ψ (F z) by rw [hg1]; exact hzw.symm)
    by_contra hne
    have hfix : ∀ a, g a ≠ a := fun a ha => hne <| by
      have : (fun b => g b) = id :=
        hq.eq_of_comp_eq g.continuous continuous_id (funext (congrFun hg)) a ha
      exact (congrFun this (F z)).symm.trans hg1
    let f' : closedBall (0 : ℂ) 1 → ℂ := fun u => (g (F u) : ℂ)
    have hf'c : Continuous f' := by fun_prop
    have hf'i : Function.Injective f' := fun u v h => by
      have := congrArg g' (Subtype.ext h : g (F u) = g (F v))
      exact hf.injective (congrArg Subtype.val
        ((congrFun hinv (F u)).symm.trans (this.trans (congrFun hinv (F v)))))
    set K := range c
    set K' := f' '' {u | ‖(u : ℂ)‖ = 1}
    have hcell' : Jordan.cell K' = range f' := Jordan.cell_image_rim hf'c hf'i
    have hK'c : IsCompact K' := by
      have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      exact (isClosed_eq (by fun_prop) continuous_const).isCompact.image hf'c
    have hK'mem : ∀ x ∈ K', ∃ v, x = (g (Γ (Circle.toClosedBall v)) : ℂ) := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨v, hv⟩ := hfrim.subset (mem_image_of_mem f hu)
      exact ⟨v, congrArg (fun b => (g b : ℂ)) (Subtype.ext hv.symm : F u = Γ
          (Circle.toClosedBall v))⟩
    have hKK' : Disjoint K K' := disjoint_left.2 fun x hx hx' => by
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, hv⟩ := hK'mem _ hx'
      have hv' : Γ (Circle.toClosedBall u) = g (Γ (Circle.toClosedBall v)) := Subtype.ext hv
      obtain rfl : u = v := hγ.injective (by rw [← hψc u, hv', hgψ, hψc])
      exact hfix _ hv'.symm
    have hK' : IsPreconnected K' := by
      have : K' = range fun v => (g (Γ (Circle.toClosedBall v)) : ℂ) := by
        refine Subset.antisymm (fun x hx => (hK'mem x hx).imp fun v h => h.symm) ?_
        rintro _ ⟨v, rfl⟩
        obtain ⟨u, hu, hfu⟩ := hfrim.superset (mem_range_self v)
        exact ⟨u, hu, congrArg (fun b => (g b : ℂ)) (Subtype.ext hfu : F u = _)⟩
      rw [this]
      exact isPreconnected_range (by fun_prop)
    have hKp : IsPreconnected K := isPreconnected_range hcc
    have hKK'' : K ⊆ Jordan.inside K' ∨ K ⊆ Jordan.outside K' :=
      hKp.subset_or_subset (Jordan.isOpen_inside hK'c.isClosed) (Jordan.isOpen_outside
          hK'c.isClosed)
        (Jordan.disjoint_inside_outside _) fun x hx =>
          Jordan.mem_inside_or_mem_outside (disjoint_left.1 hKK' hx)
    have hK'K : K' ⊆ Jordan.inside K ∨ K' ⊆ Jordan.outside K :=
      hK'.subset_or_subset (Jordan.isOpen_inside (isCompact_range hcc).isClosed)
        (Jordan.isOpen_outside (isCompact_range hcc).isClosed)
        (Jordan.disjoint_inside_outside _) fun x hx =>
          Jordan.mem_inside_or_mem_outside (disjoint_right.1 hKK' hx)
    -- one disc is never inside the other
    have hnest : ¬ range f' ⊆ range f ∧ ¬ range f ⊆ range f' := by
      constructor
      · intro hsub
        obtain ⟨u, hu⟩ := exists_fixed_of_disc hf fun u => ⟨hsub (mem_range_self u), hf'c⟩
        exact hfix _ (Subtype.ext hu)
      · intro hsub
        have he' : IsEmbedding f' := by
          have : CompactSpace (closedBall (0 : ℂ) 1) :=
            isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
          exact (hf'c.isClosedEmbedding hf'i).isEmbedding
        obtain ⟨u, hu⟩ := exists_fixed_of_disc he' fun u => ⟨hsub (mem_range_self u), hf.continuous⟩
        exact hfix _ (Subtype.ext hu.symm)
    have hsub_of_inside : ∀ {A B : Set ℂ}, IsCompact A → IsCompact B → B ⊆ Jordan.inside A →
        Jordan.cell B ⊆ Jordan.cell A := by
      intro A B hA hB h x hx
      rcases hx with hx | hx
      · by_contra hxA
        rw [Jordan.cell, mem_union, not_or] at hxA
        have hxo := (Jordan.mem_inside_or_mem_outside hxA.2).resolve_left hxA.1
        obtain ⟨R, hR⟩ := (hA.union hB).isBounded.subset_closedBall (0 : ℂ)
        obtain ⟨y, hy⟩ := Jordan.nonempty_compl_closedBall (0 : ℂ) R
        have := Jordan.subset_outside_of_isPreconnected (Jordan.isPreconnected_outside hA)
          (disjoint_left.2 fun z hz hzB => (Jordan.disjoint_inside_outside A).le_bot ⟨h hzB, hz⟩)
          (Jordan.compl_closedBall_subset_outside (subset_union_left.trans hR) hy)
          (Jordan.compl_closedBall_subset_outside (subset_union_right.trans hR) hy)
        exact (Jordan.disjoint_inside_outside B).le_bot ⟨hx, this hxo⟩
      · exact Or.inl (h hx)
    rcases hK'K with h1 | h1
    · exact hnest.1 (by
        rw [← hcell', hfrange]; exact hsub_of_inside (isCompact_range hcc) hK'c h1)
    rcases hKK'' with h2 | h2
    · exact hnest.2 (by
        rw [← hcell', hfrange]; exact hsub_of_inside hK'c (isCompact_range hcc) h2)
    -- two discs outside each other are disjoint
    have hb : f w ∈ range f' ∧ f w ∈ range f :=
      ⟨⟨z, congrArg Subtype.val hg1⟩, mem_range_self w⟩
    have hJ : Jordan.IsJordanCurve K := ⟨c, hcc, hci, rfl⟩
    have hI : Jordan.inside K ⊆ Jordan.outside K' := by
      have := hJ.isConnected_inside.isPreconnected.subset_or_subset
        (Jordan.isOpen_inside hK'c.isClosed) (Jordan.isOpen_outside hK'c.isClosed)
        (Jordan.disjoint_inside_outside _) fun x hx => Jordan.mem_inside_or_mem_outside
          fun hxK' => (Jordan.disjoint_inside_outside K).le_bot ⟨hx, h1 hxK'⟩
      refine this.resolve_left fun h => ?_
      have hcl : IsClosed (Jordan.cell K') := by
        rw [hcell']
        have : CompactSpace (closedBall (0 : ℂ) 1) :=
          isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
        exact (isCompact_range hf'c).isClosed
      have hKcl : c 1 ∈ closure (Jordan.inside K) := by
        rw [hJ.closure_inside]
        exact Or.inr (mem_range_self 1)
      rcases closure_minimal (h.trans subset_union_left) hcl hKcl with hx | hx
      · exact (Jordan.disjoint_inside_outside K').le_bot ⟨hx, h2 (mem_range_self 1)⟩
      · exact disjoint_left.1 hKK' (mem_range_self 1) hx
    rw [← hcell', hfrange] at hb
    rcases hb.2 with hx | hx <;> rcases hb.1 with hy | hy
    · exact (Jordan.disjoint_inside_outside K').le_bot ⟨hy, hI hx⟩
    · exact (Jordan.disjoint_inside_outside K).le_bot ⟨hx, h1 hy⟩
    · exact (Jordan.disjoint_inside_outside K').le_bot ⟨hy, h2 hx⟩
    · exact disjoint_left.1 hKK' hx hy
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨fun z => ψ (F z), ((ψ.continuous.comp hF).isClosedEmbedding fun z w h =>
    hf.injective (congrArg Subtype.val (key z w h))).isEmbedding, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv⟩ := hfrim.subset (mem_image_of_mem f hz)
    exact ⟨v, by rw [← hψc v]; exact congrArg ψ (Subtype.ext hv)⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨z, hz, hzv⟩ := hfrim.superset (mem_range_self v)
    exact ⟨z, hz, by rw [← hψc v]; exact congrArg ψ (Subtype.ext hzv)⟩
where
  /-- A disc that a continuous map carries into itself has a fixed point. -/
  exists_fixed_of_disc {f f' : closedBall (0 : ℂ) 1 → ℂ} (hf : IsEmbedding f)
      (h : ∀ u, f' u ∈ range f ∧ Continuous f') : ∃ u, f' u = f u := by
    have hf' : Continuous f' := (h ⟨0, by simp⟩).2
    let e := hf.toHomeomorph
    classical
    let k : ℂ → ℂ := fun u => if hu : u ∈ closedBall (0 : ℂ) 1 then
      (e.symm ⟨f' ⟨u, hu⟩, (h _).1⟩ : ℂ) else 0
    have hk : ∀ u : closedBall (0 : ℂ) 1, k u = e.symm ⟨f' u, (h u).1⟩ := fun u => dif_pos u.2
    have hkc : ContinuousOn k (closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (e.symm.continuous.comp (hf'.subtype_mk _))).congr
        fun u => (hk u).symm
    obtain ⟨u, hu, hfix⟩ := Brouwer.exists_fixedPoint_closedBall hkc fun u hu => by
      rw [hk ⟨u, hu⟩]
      exact (e.symm _).2
    rw [hk ⟨u, hu⟩] at hfix
    refine ⟨⟨u, hu⟩, ?_⟩
    have := congrArg (fun x => (e x : ℂ)) (Subtype.ext hfix : e.symm _ = (⟨u, hu⟩ : closedBall
        (0 : ℂ) 1))
    simpa [e] using this

/-- A compact simply connected space has no local homeomorphism to a space covered by a noncompact
convex set of the plane. -/
theorem not_isLocalHomeomorph_of_covering (hP : Convex ℝ P) (hPc : ¬ IsCompact P)
    {q : P → Y} (hq : IsCoveringMap q) (hqs : Function.Surjective q) {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (r : Z → Y) : ¬ IsLocalHomeomorph r := by
  intro hr
  obtain ⟨z⟩ : Nonempty Z := inferInstance
  obtain ⟨a, ha⟩ := hqs (r z)
  obtain ⟨φ, ⟨hφz, hφ⟩, -⟩ := hq.existsUnique_continuousMap_lifts ⟨r, hr.continuous⟩ z a ha
  have hφl : IsLocalHomeomorph φ :=
    IsLocalHomeomorph.of_comp (show IsLocalHomeomorph (q ∘ φ) by rw [hφ]; exact hr)
      hq.isLocalHomeomorph φ.continuous
  have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.1 hP.isPreconnected
  have huniv : range φ = univ := IsClopen.eq_univ
    ⟨(isCompact_range φ.continuous).isClosed, hφl.isOpenMap.isOpen_range⟩ ⟨a, z, hφz⟩
  have : IsCompact (univ : Set P) := huniv ▸ isCompact_range φ.continuous
  exact hPc (by simpa using this.image continuous_subtype_val)

end Surface
