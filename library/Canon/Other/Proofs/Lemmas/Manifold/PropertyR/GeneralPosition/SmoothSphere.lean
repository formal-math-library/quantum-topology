import Canon.Other.Proofs.Lemmas.Manifold.DisjointUnion
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SphereCollar
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# A smooth essential sphere in a reducible manifold

Inside the collar of a tame sphere of an oriented smooth 3-manifold which bounds no ball there is
a smooth one separating its two ends, and a ball bounded by it would contain a level of the collar,
so it bounds no ball. In particular a closed oriented smooth 3-manifold that is not irreducible
contains a smoothly collared sphere which bounds no ball.

## Main results

* `Canon.exists_homeomorph_collar_level`
* `Canon.exists_smooth_sphere_of_not_boundsBall`
* `Canon.exists_smooth_sphere_of_not_isIrreducible`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon

section Ends

variable {A : Type*} [TopologicalSpace A] {d : A × ℝ → A × ℝ} {G : A × ℝ → ℝ} {R : ℝ}
  {D D' : Set (A × ℝ)}

/-- An open set that is closed off the middle level of a collar and meets the upper side of the
collar contains the upper end of the product. -/
theorem mem_of_collar_side_meets [ConnectedSpace A] (hd : IsOpenEmbedding d) (hG : Continuous G)
    (hend : ∀ a t, (t ≤ -R → G (a, t) = -1) ∧ (R ≤ t → G (a, t) = 1))
    (hzero : {x | G x = 0} = range fun u => d (u, 0)) (hpos : ∀ u t, 0 < G (d (u, t)) ↔ 0 < t)
    (hD : IsOpen D) (hD' : IsOpen D') (hDD' : Disjoint D D')
    (hcov : ∀ x, G x ≠ 0 → x ∈ D ∪ D') (hmeet : ∃ u t, 0 < t ∧ d (u, t) ∈ D) :
    ∀ a t, R ≤ t → (a, t) ∈ D := by
  obtain ⟨u, v, hv, huv⟩ := hmeet
  have hside : d '' (univ ×ˢ Ioi 0) ⊆ D := by
    refine ((isPreconnected_univ.prod isPreconnected_Ioi).image _
      hd.continuous.continuousOn).subset_left_of_subset_union hD hD' hDD' ?_
      ⟨d (u, v), mem_image_of_mem d ⟨trivial, hv⟩, huv⟩
    rintro _ ⟨⟨w, s⟩, ⟨-, hs⟩, rfl⟩
    exact hcov _ ((hpos w s).2 hs).ne'
  intro a t hRt
  -- the last zero on the line over `a`
  set Z := {s : ℝ | G (a, s) = 0}
  have hg : Continuous fun s => G (a, s) := hG.comp (Continuous.prodMk_right a)
  have hne : Z.Nonempty := by
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := min (-R) R) (b := max (-R) R)
      hg.continuousOn (show (0 : ℝ) ∈ uIcc _ _ from by
        rcases le_total (-R) R with h | h <;> simp [h, (hend a (-R)).1 le_rfl, (hend a R).2 le_rfl])
    exact ⟨s, hs⟩
  have hbd : ∀ s ∈ Z, -R < s ∧ s < R := fun s (hs : G (a, s) = 0) =>
    ⟨lt_of_not_ge fun h => by simp [(hend a s).1 h] at hs,
      lt_of_not_ge fun h => by simp [(hend a s).2 h] at hs⟩
  have hba : BddAbove Z := ⟨R, fun s hs => (hbd s hs).2.le⟩
  have hclosed : IsClosed Z := isClosed_eq hg continuous_const
  set s₀ := sSup Z
  have hs₀ : G (a, s₀) = 0 := hclosed.csSup_mem hne hba
  have hgt : ∀ s, s₀ < s → 0 < G (a, s) := fun s hs => by
    by_contra! h
    have hR : s < R := lt_of_not_ge fun hR => by
      rw [(hend a s).2 hR] at h
      norm_num at h
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hR.le hg.continuousOn
      (show (0 : ℝ) ∈ Icc (G (a, s)) (G (a, R)) from ⟨h, by simp [(hend a R).2 le_rfl]⟩)
    exact absurd (le_csSup hba hw0) (not_le.2 (hs.trans_le hw.1))
  -- just above it the line is in the collar
  obtain ⟨w, hw⟩ := hzero.subset hs₀
  have hnear : ∀ᶠ s in 𝓝[>] s₀, (a, s) ∈ range d :=
    mem_nhdsWithin_of_mem_nhds ((Continuous.prodMk_right a).continuousAt.preimage_mem_nhds
      (hd.isOpen_range.mem_nhds ⟨_, hw⟩))
  obtain ⟨s, ⟨⟨w', s'⟩, hws⟩, hs⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hsD : (a, s) ∈ D := by
    refine hws ▸ hside ⟨(w', s'), ⟨trivial, (hpos w' s').1 ?_⟩, rfl⟩
    rw [hws]
    exact hgt s hs
  refine (((isPreconnected_Ioi (a := s₀)).image _
    (Continuous.prodMk_right a).continuousOn).subset_left_of_subset_union hD hD' hDD' ?_
    ⟨(a, s), mem_image_of_mem _ hs, hsD⟩) ⟨t, (hbd s₀ hs₀).2.trans_le hRt, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact hcov _ (hgt r hr).ne'

/-- An open set that is closed off the middle level of a collar and meets the collar off that
level contains a slab of the product at one of its ends. -/
theorem exists_slab_of_collar_meets [ConnectedSpace A] (hd : IsOpenEmbedding d) (hG : Continuous G)
    (hend : ∀ a t, (t ≤ -R → G (a, t) = -1) ∧ (R ≤ t → G (a, t) = 1))
    (hzero : {x | G x = 0} = range fun u => d (u, 0)) (hpos : ∀ u t, 0 < G (d (u, t)) ↔ 0 < t)
    (hz : ∀ u t, G (d (u, t)) = 0 ↔ t = 0)
    (hD : IsOpen D) (hD' : IsOpen D') (hDD' : Disjoint D D')
    (hcov : ∀ x, G x ≠ 0 → x ∈ D ∪ D') {u : A} {t : ℝ} (ht : t ≠ 0) (hmeet : d (u, t) ∈ D) :
    ∃ a₀ : ℝ, ∀ a s, |s - a₀| < 1 → (a, s) ∈ D := by
  rcases ht.lt_or_gt with ht | ht
  · let ν : A × ℝ ≃ₜ A × ℝ := (Homeomorph.refl A).prodCongr (Homeomorph.neg ℝ)
    have hν : ∀ a s, ν (a, s) = (a, -s) := fun _ _ => rfl
    have hν' : ∀ x, ν (ν x) = x := fun x => Prod.ext rfl (neg_neg x.2)
    have hneg : ∀ w s, G (d (w, s)) < 0 ↔ s < 0 := fun w s => by
      rw [lt_iff_not_ge, le_iff_lt_or_eq, hpos w s, eq_comm, hz w s]
      exact ⟨fun h => lt_of_le_of_ne (not_lt.1 fun hs => h (.inl hs)) fun hs => h (.inr hs),
        fun hs h => h.elim (fun h => lt_asymm hs h) fun h => hs.ne h⟩
    have key := mem_of_collar_side_meets (d := ν ∘ d ∘ ν) (G := fun x => -G (ν x)) (R := R)
      (D := ν ⁻¹' D) (D' := ν ⁻¹' D') (ν.isOpenEmbedding.comp (hd.comp ν.isOpenEmbedding))
      (hG.comp ν.continuous).neg
      (fun a s => ⟨fun hs => by simp [hν, (hend a (-s)).2 (by linarith)],
        fun hs => by simp [hν, (hend a (-s)).1 (by linarith)]⟩)
      (by
        ext x
        refine ⟨fun hx => ?_, ?_⟩
        · obtain ⟨w, hw⟩ := hzero.subset (show G (ν x) = 0 from neg_eq_zero.1 hx)
          exact ⟨w, by simp [hν, show d (w, 0) = ν x from hw]⟩
        · rintro ⟨w, rfl⟩
          simp [hν, (hz w 0).2 rfl])
      (fun w s => by simp [hν, hneg])
      (hD.preimage ν.continuous) (hD'.preimage ν.continuous) (hDD'.preimage ν)
      (fun x hx => hcov _ (neg_ne_zero.1 hx)) ⟨u, -t, by linarith, by simpa [hν, hν'] using hmeet⟩
    refine ⟨-(R + 1), fun a s hs => ?_⟩
    simpa [hν] using key a (-s) (by linarith [(abs_lt.1 hs).2])
  · exact ⟨R + 1, fun a s hs => mem_of_collar_side_meets hd hG hend hzero hpos hD hD' hDD' hcov
      ⟨u, t, ht, hmeet⟩ a s (by linarith [(abs_lt.1 hs).1])⟩

end Ends

/-- The line has a compactly supported homeomorphism that moves a given point to the origin. -/
private theorem exists_homeomorph_line (a : ℝ) :
    ∃ (g : ℝ ≃ₜ ℝ) (L : ℝ), g a = 0 ∧ ∀ t ∉ Icc (a - L) (a + L), g t = t := by
  set L := |a| + 1
  have hL : 0 < L := by positivity
  let θ : ℝ → ℝ := fun t => t - a * max 0 (1 - |t - a| / L)
  have hc : Continuous θ := by fun_prop
  have hm : StrictMono θ := fun s t hst => by
    have h : |max 0 (1 - |s - a| / L) - max 0 (1 - |t - a| / L)| ≤ (t - s) / L := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
        show (1 - |s - a| / L) - (1 - |t - a| / L) = (|t - a| - |s - a|) / L by ring, abs_div,
        abs_of_pos hL]
      gcongr
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
      rw [sub_sub_sub_cancel_right, abs_of_pos (sub_pos.2 hst)]
    have h' : |a * (max 0 (1 - |s - a| / L) - max 0 (1 - |t - a| / L))| < t - s := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left h (abs_nonneg a)).trans_lt ?_
      rw [← mul_div_assoc, div_lt_iff₀ hL]
      nlinarith [abs_nonneg a]
    show s - _ < t - _
    nlinarith [abs_lt.1 h']
  have hfix : ∀ t ∉ Icc (a - L) (a + L), θ t = t := fun t ht => by
    have : L < |t - a| := by
      by_contra! h
      exact ht ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
    simp [θ, max_eq_left (sub_nonpos.2 ((one_le_div hL).2 this.le))]
  have hsurj : Surjective θ := by
    refine hc.surjective ?_ ?_
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_gt_atTop (a + L)] with t ht
      exact (hfix t fun h => h.2.not_gt ht).symm
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_lt_atBot (a - L)] with t ht
      exact (hfix t fun h => h.1.not_gt ht).symm
  exact ⟨(hm.orderIsoOfSurjective θ hsurj).toHomeomorph, L, by simp [θ],
    fun t ht => hfix t ht⟩

/-- A homeomorphism of the space moves any level of a collar over a compact space to the middle
one. -/
theorem exists_homeomorph_collar_level {A Y : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace Y] [T2Space Y] {c : A × ℝ → Y} (hc : IsOpenEmbedding c) (a : ℝ) :
    ∃ Ψ : Y ≃ₜ Y, ∀ u, Ψ (c (u, a)) = c (u, 0) := by
  obtain ⟨g, L, hg0, hg⟩ := exists_homeomorph_line a
  obtain ⟨Ψ, hΨ, -⟩ := exists_homeomorph_extend hc ((Homeomorph.refl A).prodCongr g)
    (isCompact_univ.prod (isCompact_Icc (a := a - L) (b := a + L)))
    (fun x hx => Prod.ext rfl (hg x.2 fun hs => hx ⟨trivial, hs⟩))
  exact ⟨Ψ, fun u => by simp [hΨ, hg0]⟩

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

omit [T2Space N] in
/-- An embedded closed ball in a 3-manifold, without its boundary, is an open piece
homeomorphic to space. -/
private theorem exists_openPiece_ball
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} (hf : IsEmbedding f) :
    ∃ i : EuclideanSpace ℝ (Fin 3) → N, IsOpenEmbedding i ∧
      range i = f '' {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
  let j : EuclideanSpace ℝ (Fin 3) → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun v =>
    ⟨(Homeomorph.unitBall v : EuclideanSpace ℝ (Fin 3)),
      ball_subset_closedBall (Homeomorph.unitBall v).2⟩
  have hj : Continuous j := (continuous_subtype_val.comp Homeomorph.unitBall.continuous).subtype_mk _
  have hji : Injective j := fun v w h =>
    Homeomorph.unitBall.injective (Subtype.ext (congrArg Subtype.val h :))
  have hri : range j = {p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(p : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨v, rfl⟩
      exact mem_ball_zero_iff.1 (Homeomorph.unitBall v).2
    · exact ⟨Homeomorph.unitBall.symm ⟨p, mem_ball_zero_iff.2 hp⟩, Subtype.ext (by simp [j])⟩
  refine ⟨f ∘ j, .of_continuous_injective_isOpenMap (hf.continuous.comp hj)
    (hf.injective.comp hji) (isOpenMap_of_injective_interior (n := 3)
      (fun x => (manifoldInterior_eq_univ_of_chartedSpace (n := 3)
        (M := EuclideanSpace ℝ (Fin 3))).symm ▸ mem_univ x)
      (fun y => (manifoldInterior_eq_univ_of_chartedSpace (n := 3)
        (M := N)).symm ▸ mem_univ y)
      (hf.continuous.comp hj) (hf.injective.comp hji)), ?_⟩
  rw [range_comp, hri]

/-- In an oriented smooth 3-manifold a tame sphere that bounds no ball has near it a smoothly
collared sphere that bounds no ball. -/
theorem exists_smooth_sphere_of_not_boundsBall [IsManifold (𝓡 3) ∞ N] [SecondCountableTopology N]
    (o : ManifoldOrientation (𝓡 3) N) {S : Set N}
    (φ : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (h2 : IsTwoSided S) (hS : ¬ BoundsBall S) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N, IsOpenEmbedding c ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c ∧
        ¬ BoundsBall (range fun u => c (u, 0)) := by
  obtain ⟨c₀, hc₀, hc₀'⟩ := h2
  let line : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    Homeomorph.unitBall.trans (Homeomorph.setCongr (by simp [Real.ball_eq_Ioo]))
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N :=
    c₀ ∘ φ.symm.prodCongr line
  have he : IsOpenEmbedding e := hc₀.comp (Homeomorph.isOpenEmbedding _)
  have he₀ : range (fun a => e (a, 0)) = S := by
    have hz : line 0 = ⟨0, by simp⟩ := Subtype.ext (Homeomorph.coe_unitBall_apply_zero (E := ℝ))
    have hv : ∀ a, e (a, 0) = (φ.symm a : N) := fun a => by
      show c₀ (φ.symm a, line 0) = _
      rw [hz]
      exact hc₀' _
    rw [funext hv]
    exact (φ.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  let U : TopologicalSpace.Opens N := ⟨range e, he.isOpen_range⟩
  let eU : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ≃ₜ U := he.isEmbedding.toHomeomorph
  have : SigmaCompactSpace U := eU.symm.isClosedEmbedding.sigmaCompactSpace
  obtain ⟨H, c, R, hH, hend, hcl, hci, hzero, hpos, hc0⟩ :=
    Smoothing.exists_sphereCollar (o.restrict U) eU
  have hco : IsOpenEmbedding c :=
    IsLocalHomeomorph.isOpenEmbedding_of_injective hcl.isLocalHomeomorph hci
  refine ⟨Subtype.val ∘ c, U.isOpen.isOpenEmbedding_subtypeVal.comp hco,
    fun p => (hcl p).comp (K := 𝓡 3) (P := N) (U.isLocalDiffeomorph_val _), ?_⟩
  rintro ⟨f, hf, hfS⟩
  obtain ⟨i, hio, hir⟩ := exists_openPiece_ball hf
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set D := e ⁻¹' range i
  set D' := e ⁻¹' (range f)ᶜ
  have hD : IsOpen D := hio.isOpen_range.preimage he.continuous
  have hD' : IsOpen D' := (isCompact_range hf.continuous).isClosed.isOpen_compl.preimage he.continuous
  have hDD' : Disjoint D D' := by
    refine disjoint_left.2 fun x hx hx' => hx' ?_
    obtain ⟨p, -, hp⟩ := hir.subset hx
    exact ⟨p, hp⟩
  let G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → ℝ := fun p => H (eU p)
  let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ := eU.symm ∘ c
  have hd : IsOpenEmbedding d := eU.symm.isOpenEmbedding.comp hco
  have hGd : ∀ u t, G (d (u, t)) = H (c (u, t)) := fun u t => by simp [G, d]
  have hed : ∀ p, e (d p) = (c p : N) := fun p => by
    show ((eU (eU.symm (c p)) : U) : N) = _
    rw [Homeomorph.apply_symm_apply]
  have hGz : {x | G x = 0} = range fun u => d (u, 0) := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hzero.subset (show eU x ∈ {y | H y = 0} from hx)
      exact ⟨u, by simp [d, hu]⟩
    · rintro ⟨u, rfl⟩
      exact (hGd u 0).trans ((hc0 u 0).2 rfl)
  have hcov : ∀ x, G x ≠ 0 → x ∈ D ∪ D' := fun x hx => by
    by_cases hxf : e x ∈ range f
    · obtain ⟨p, hp⟩ := hxf
      refine Or.inl ?_
      show e x ∈ range i
      rw [hir]
      refine ⟨p, lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2) fun hp1 => hx ?_, hp⟩
      obtain ⟨u, hu⟩ := hfS.subset ⟨p, hp1, rfl⟩
      have hcu : c (u, 0) = eU x := Subtype.ext (hu.trans hp)
      show H (eU x) = 0
      rw [← hcu]
      exact (hc0 u 0).2 rfl
    · exact Or.inr hxf
  -- one side of the collar meets the ball
  obtain ⟨u, t, ht, hmeet⟩ : ∃ u t, t ≠ 0 ∧ d (u, t) ∈ D := by
    obtain ⟨u₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    obtain ⟨p, hp1, hp⟩ := hfS.symm.subset (mem_range_self u₀)
    have hcl' : p ∈ closure {q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
      rw [closure_subtype]
      have : Subtype.val '' {q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} = ball 0 1 := by
        ext v
        exact ⟨fun ⟨q, hq, hqv⟩ => hqv ▸ mem_ball_zero_iff.2 hq,
          fun hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩⟩
      rw [this, closure_ball 0 one_ne_zero]
      exact p.2
    obtain ⟨_, ⟨⟨u, t⟩, rfl⟩, q, hq, hqy⟩ := mem_closure_iff_nhds.1
      (image_closure_subset_closure_image hf.continuous ⟨p, hcl', hp⟩)
      _ ((U.isOpen.isOpenEmbedding_subtypeVal.comp hco).isOpen_range.mem_nhds
        (mem_range_self (u₀, 0)))
    refine ⟨u, t, ?_, ?_⟩
    · rintro rfl
      obtain ⟨q', hq', hq'y⟩ := hfS.symm.subset (mem_range_self u)
      rw [hf.injective (hqy.trans hq'y.symm)] at hq
      exact hq.ne hq'
    · show e (d (u, t)) ∈ range i
      rw [hed, hir]
      exact ⟨q, hq, hqy⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  -- a level of the collar lies in the ball, so it and the sphere bound balls
  obtain ⟨a₀, ha₀⟩ := exists_slab_of_collar_meets hd (hH.comp eU.continuous) (R := R) hend hGz
    (fun w s => by show 0 < G _ ↔ _; rw [hGd]; exact hpos w s)
    (fun w s => by show G _ = 0 ↔ _; rw [hGd]; exact hc0 w s)
    hD hD' hDD' hcov ht hmeet
  let T : Set N := range fun a => e (a, a₀)
  let ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ T :=
    ((he.isEmbedding.comp (isEmbedding_prodMkLeft a₀)).toHomeomorph)
  let cT : T × Ioo (-1 : ℝ) 1 → N := e ∘ fun q => (ψ.symm q.1, a₀ + q.2)
  have hcT : IsOpenEmbedding cT := he.comp
    (ψ.symm.isOpenEmbedding.prodMap
      ((Homeomorph.addLeft a₀).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal))
  have hT : BoundsBall T := boundsBall_of_collar_subset_range hio isIrreducible_euclideanSpace
    ψ.symm hcT (fun x => by
      show e (ψ.symm x, a₀ + 0) = x
      rw [add_zero]
      exact congrArg Subtype.val (ψ.apply_symm_apply x))
    (by
      rintro _ ⟨⟨x, v, hv⟩, rfl⟩
      exact ha₀ (ψ.symm x) (a₀ + v) (by simpa [abs_lt] using hv))
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_collar_level he a₀
  refine hS ?_
  have := hT.image Ψ
  rwa [show Ψ '' T = S from by
    rw [← range_comp, ← he₀]
    exact congrArg range (funext fun a => hΨ a)] at this

/-- A closed oriented smooth 3-manifold that is not irreducible has a smooth collar of a sphere
whose middle level bounds no ball. -/
theorem exists_smooth_sphere_of_not_isIrreducible {N : ClosedOrientedManifold 3}
    (h : ¬ IsIrreducible N.carrier) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N.carrier, IsOpenEmbedding c ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c ∧
        ¬ BoundsBall (range fun u => c (u, 0)) := by
  have : SecondCountableTopology N.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  obtain ⟨S, ⟨φ⟩, h2, hS⟩ : ∃ S : Set N.carrier,
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ IsTwoSided S ∧ ¬ BoundsBall S := by
    by_contra! hne
    exact h ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace, hne⟩
  exact exists_smooth_sphere_of_not_boundsBall N.orientation φ h2 hS

end Canon

end
