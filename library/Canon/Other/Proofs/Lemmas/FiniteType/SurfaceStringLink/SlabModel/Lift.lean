import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.Images
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.Box
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse

/-!
# Lifting string links through a slab map

A string link that is straight near its ends and lies between them in the image of the slab under a
slab map is the image of a tangle. A family of such links, straight uniformly in the time, is the
image of a family of tangles, so its two ends come from isotopic tangles.

## Main results

* `Canon.SlabMap.eq_of_apply_eq`: tangles meet only where their images meet;
* `Canon.SlabMap.exists_tangleFamily`, `Canon.SlabMap.exists_tangle`
* `Canon.SlabMap.isIsotopic_of_family`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

open SurfaceStringLink (cylinderPoint cylinderPoint_height cylinderPoint_fst IsLinkFamily
  StraightBottom StraightTop)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n h : ℕ}
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {x : Fin n → S}

namespace SlabMap

variable (F : SlabMap o x h)

omit [T2Space S] in
/-- The inverse of a slab map is smooth on the image of the slab. -/
theorem contMDiffAt_symm {y : S × unitInterval} (hy : y ∈ F.toFun '' slabDomain n h) :
    ContMDiffAt (surfaceCylinderModel I) (𝓡 3) ∞ (invFunOn F.toFun (slabDomain n h)) y := by
  obtain ⟨p, hp, rfl⟩ := hy
  exact (contMDiffAt_invFunOn_of_injOn (isOpen_slabDomain n h) F.isOpenPush.injOn hp
    (F.isOpenPush.isLocalDiffeomorphAt p hp)).1

/-- Points of tangles with the same image agree. -/
theorem eq_of_apply_eq {γ γ' : SlabTangle n h} {i j : Fin n} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (he : F.toFun (γ.toFun i s) = F.toFun (γ'.toFun j t)) :
    γ.toFun i s = γ'.toFun j t := by
  obtain ⟨L, hL⟩ := F.exists_isImage γ
  by_cases htI : t ∈ Ioo (0 : ℝ) 1
  · exact hL.eq_of_apply_eq hs (γ'.mem_slabDomain j htI) he
  by_cases hsI : s ∈ Ioo (0 : ℝ) 1
  · obtain ⟨L', hL'⟩ := F.exists_isImage γ'
    exact (hL'.eq_of_apply_eq ht (γ.mem_slabDomain i hsI) he.symm).symm
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  obtain ⟨δ', hδ', hv'⟩ := γ'.vertical
  obtain ⟨ε, hε, hF⟩ := F.straight
  have key : ∀ a ∈ Icc (0 : ℝ) 1, a ∉ Ioo (0 : ℝ) 1 → a = 0 ∨ a = 1 := fun a ha hne => by
    simp only [mem_Ioo, not_and_or, not_lt] at hne
    exact hne.imp (fun b => le_antisymm b ha.1) fun b => le_antisymm ha.2 b
  have hend : ∀ (η : ℝ), 0 < η → ∀ a : ℝ, a = 0 ∨ a = 1 → a < η ∨ 1 - η < a := by
    rintro η hη a (rfl | rfl)
    exacts [Or.inl hη, Or.inr (by linarith)]
  rw [hv i s (hend δ hδ s (key s hs hsI)), hv' j t (hend δ' hδ' t (key t ht htI))] at he ⊢
  rw [hF i s hs (hend ε hε s (key s hs hsI)), hF j t ht (hend ε hε t (key t ht htI)),
    Prod.mk.injEq] at he
  obtain rfl := F.injective_end he.1
  rw [show s = t from congrArg Subtype.val ((projIcc_of_mem zero_le_one hs).symm.trans
    (he.2.trans (projIcc_of_mem zero_le_one ht)))]

/-- A family of string links, straight near the ends uniformly and between the ends in the image
of the slab, is the image of a family of tangles. -/
theorem exists_tangleFamily {Ψ : Fin n → ℝ × ℝ → S × unitInterval} (hΨ : IsLinkFamily I x Ψ)
    {η : ℝ} (hη : 0 < η)
    (hs : ∀ u, StraightBottom x (fun i t => Ψ i (u, t)) η ∧
      StraightTop x (fun i t => Ψ i (u, t)) η)
    (hT : ∀ i u, ∀ t ∈ Ioo (0 : ℝ) 1, Ψ i (u, t) ∈ F.toFun '' slabDomain n h) :
    ∃ Γ : ℝ → SlabTangle n h, (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Γ q.1).toFun i q.2) ∧
      (∃ δ > (0 : ℝ), ∀ u i t, t < δ ∨ 1 - δ < t → (Γ u).toFun i t = !₂[(i : ℝ) + 1, 0, t]) ∧
      ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, F.toFun ((Γ u).toFun i t) = Ψ i (u, t) := by
  classical
  set U := slabDomain n h
  set G := invFunOn F.toFun U
  obtain ⟨ε, hε, hF⟩ := F.straight
  set δ := min ε η
  have hδ : 0 < δ := lt_min hε hη
  let v : Fin n → ℝ → V := fun i t => !₂[(i : ℝ) + 1, 0, t]
  have hv : ∀ i, ContDiff ℝ ∞ (v i) := fun i => by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp [v] <;> fun_prop
  let f : Fin n → ℝ × ℝ → V := fun i q =>
    if q.2 ∈ Ioo (0 : ℝ) 1 then G (Ψ i q) else v i q.2
  have hfin : ∀ i u t, t ∈ Ioo (0 : ℝ) 1 →
      f i (u, t) ∈ U ∧ F.toFun (f i (u, t)) = Ψ i (u, t) := fun i u t ht => by
    simp only [f, if_pos ht]
    exact ⟨invFunOn_mem (hT i u t ht), invFunOn_eq (hT i u t ht)⟩
  have hline : ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t →
      Ψ i (u, t) = F.toFun (v i t) := fun i u t ht hte => by
    rw [hF i t ht (hte.imp (fun a => a.trans_le (min_le_left _ _))
      fun a => by linarith [min_le_left ε η])]
    rcases hte with a | a
    · exact (hs u).1 i t ⟨ht.1, a.le.trans (min_le_right _ _)⟩
    · exact (hs u).2 i t ⟨by linarith [min_le_right ε η], ht.2⟩
  have hvert : ∀ i u t, t < δ ∨ 1 - δ < t → f i (u, t) = v i t := fun i u t hte => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact F.isOpenPush.injOn (hfin i u t ht).1 (line_mem_slabDomain i ht)
        ((hfin i u t ht).2.trans (hline i u t (Ioo_subset_Icc_self ht) hte))
    · exact if_neg ht
  have himg : ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, F.toFun (f i (u, t)) = Ψ i (u, t) := fun i u t ht => by
    by_cases htI : t ∈ Ioo (0 : ℝ) 1
    · exact (hfin i u t htI).2
    · refine (congrArg F.toFun (if_neg htI)).trans (hline i u t ht ?_).symm
      simp only [mem_Ioo, not_and_or, not_lt] at htI
      exact htI.imp (fun a => a.trans_lt hδ) fun a => by linarith
  have hsm : ∀ i, ContDiff ℝ ∞ (f i) := fun i => contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q.2 ∈ Ioo (0 : ℝ) 1
    · have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (surfaceCylinderModel I) ∞ (Ψ i) q :=
        (hΨ.smooth i).contMDiffAt (prod_mem_nhds univ_mem (Icc_mem_nhds hq.1 hq.2))
      refine ((F.contMDiffAt_symm (hT i q.1 q.2 hq)).comp q h1).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hq)]
        with p hp using if_pos hp
    · refine ((hv i).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      have hN : ∀ᶠ t in 𝓝 q.2, t < δ ∨ 1 - δ < t := by
        simp only [mem_Ioo, not_and_or, not_lt] at hq
        rcases hq with a | a
        · exact (eventually_lt_nhds (a.trans_lt hδ)).mono fun t b => Or.inl b
        · exact (eventually_gt_nhds (show 1 - δ < q.2 by linarith)).mono fun t b => Or.inr b
      filter_upwards [continuous_snd.continuousAt.eventually hN] with p hp
      exact hvert i p.1 p.2 hp
  have hslice : ∀ i u, ContDiff ℝ ∞ fun t => f i (u, t) := fun i u =>
    (hsm i).comp (contDiff_const.prodMk contDiff_id)
  have hder : ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun s => f i (u, s)) t ≠ 0 := by
    intro i u t ht h0
    by_cases htI : t ∈ Ioo (0 : ℝ) 1
    · have hnh : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds htI.1 htI.2
      refine (hΨ.link u).arc_velocity i t ht ?_
      rw [mfderivWithin_of_mem_nhds hnh]
      have he : (fun s => Ψ i (u, s)) =ᶠ[𝓝 t] F.toFun ∘ fun s => f i (u, s) := by
        filter_upwards [isOpen_Ioo.mem_nhds htI] with s hs using ((hfin i u s hs).2).symm
      have hd := ((hslice i u).differentiable (by simp) t)
      rw [he.mfderiv_eq, mfderiv_comp t
        ((F.isPositiveEmbeddingOn.contMDiffAt (isOpen_slabDomain n h)
          (hfin i u t htI).1).mdifferentiableAt (by simp)) hd.mdifferentiableAt]
      rw [mfderiv_eq_fderiv]
      refine (congrArg (mfderiv (𝓡 3) _ F.toFun _) (show fderiv ℝ (fun s => f i (u, s)) t (1 : ℝ) =
        0 from h0)).trans (map_zero _)
    · have hN : (fun s => f i (u, s)) =ᶠ[𝓝 t] v i := by
        simp only [mem_Ioo, not_and_or, not_lt] at htI
        rcases htI with a | a
        · exact (eventually_lt_nhds (a.trans_lt hδ)).mono fun s b => hvert i u s (Or.inl b)
        · exact (eventually_gt_nhds (show 1 - δ < t by linarith)).mono
            fun s b => hvert i u s (Or.inr b)
      rw [hN.deriv_eq] at h0
      have h2 : HasDerivAt (fun s => v i s 2) (deriv (v i) t 2) t :=
        ((EuclideanSpace.proj (2 : Fin 3) : V →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt t
          ((hv i).differentiable (by simp) t).hasDerivAt
      rw [h0, show (fun s => v i s 2) = id by funext s; simp [v]] at h2
      simpa using (hasDerivAt_id t).unique h2
  let Γ : ℝ → SlabTangle n h := fun u =>
    { toFun := fun i t => f i (u, t)
      smooth := fun i => hslice i u
      deriv_ne_zero := fun i t ht => hder i u t ht
      vertical := ⟨δ, hδ, fun i t hte => hvert i u t hte⟩
      mem_slab := fun i t ht => (hfin i u t ht).1.1
      injective := fun i j s hs' t ht e => (hΨ.link u).arc_injective i j s hs' t ht
        (by rw [← himg i u s hs', ← himg j u t ht, e])
      avoids := fun i t ht => by
        by_cases htI : t ∈ Ioo (0 : ℝ) 1
        · exact (hfin i u t htI).1.2
        · show f i (u, t) ∉ _
          simp only [f, if_neg htI]
          rintro ⟨j, hj, -⟩
          have : (i : ℕ) = n + j := by exact_mod_cast (by simpa [v] using hj :
            (i : ℝ) = (n + j : ℕ))
          omega }
  exact ⟨Γ, hsm, ⟨δ, hδ, fun u i t hte => hvert i u t hte⟩, fun u i t ht => himg i u t ht⟩

/-- A string link that is straight near its ends and between them in the image of the slab is the
image of a tangle. -/
theorem exists_tangle (g : SurfaceStringLink I x) (hg : g.IsStraightNearEnds)
    (hT : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, g.arcs i t ∈ F.toFun '' slabDomain n h) :
    ∃ γ, F.IsImage γ g := by
  obtain ⟨η, hη, -, hb, ht⟩ :=
    SurfaceStringLink.exists_straight_of_isStraightNearEnds (γ := g.arcs) hg
  obtain ⟨Γ, -, -, hΓ⟩ := F.exists_tangleFamily (SurfaceStringLink.isLinkFamily_const g) hη
    (fun _ => ⟨hb, ht⟩) fun i _ t ht => hT i t ht
  exact ⟨Γ 0, fun i t ht => (hΓ 0 i t ht).symm⟩

/-- The ends of a family of links in the image of the slab come from isotopic tangles. -/
theorem isIsotopic_of_family {Ψ : Fin n → ℝ × ℝ → S × unitInterval} (hΨ : IsLinkFamily I x Ψ)
    {η : ℝ} (hη : 0 < η)
    (hs : ∀ u, StraightBottom x (fun i t => Ψ i (u, t)) η ∧
      StraightTop x (fun i t => Ψ i (u, t)) η)
    (hT : ∀ i u, ∀ t ∈ Ioo (0 : ℝ) 1, Ψ i (u, t) ∈ F.toFun '' slabDomain n h)
    {γ γ' : SlabTangle n h} (h0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, F.toFun (γ.toFun i t) = Ψ i (0, t))
    (h1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, F.toFun (γ'.toFun i t) = Ψ i (1, t)) :
    γ.IsIsotopic γ' := by
  obtain ⟨Γ, hsm, hv, hΓ⟩ := F.exists_tangleFamily hΨ hη hs hT
  exact .rel _ _ ⟨Γ, hsm, hv, fun i t ht =>
    ⟨F.eq_of_apply_eq ht ht ((hΓ 0 i t ht).trans (h0 i t ht).symm),
      F.eq_of_apply_eq ht ht ((hΓ 1 i t ht).trans (h1 i t ht).symm)⟩⟩

end SlabMap

end Canon
