import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.BandRegion

/-!
# A surface cut along a band

The closed band of height one and the exterior of the open band cover the surface. The exterior is
a domain bordered by two bands, it has the path classes of the complement of the core, and it maps
injectively on fundamental groups into the surface when the core has infinite order.

## Main definitions

* `Canon.IsAnnularBand.closedBand`, `Canon.IsAnnularBand.exterior`

## Main results

* `Canon.IsAnnularBand.bandDomain_exterior`
* `Canon.IsAnnularBand.injective_exterior`
* `Canon.IsAnnularBand.exists_class_exterior_iff`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.IsAnnularBand

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {e : ℝ × ℝ → M}

/-- The closed band of height one about the core. -/
def closedBand (e : ℝ × ℝ → M) : Set M := e '' (univ ×ˢ Icc (-1) 1)

/-- What is left of the surface without the open band of height one. -/
def exterior (e : ℝ × ℝ → M) : Set M := (e '' (univ ×ˢ Ioo (-1) 1))ᶜ

/-- The height of the bands bordering the exterior: it runs from the core through the edge at zero
to twice the height of the edge. -/
def edgeHeight (s : ℝ) : ℝ := 1 + 2 / Real.pi * Real.arctan s

/-- The two bands bordering the exterior. -/
def edgeBand (e : ℝ × ℝ → M) (b : Bool) (q : ℝ × ℝ) : M :=
  e (q.1, cond b (edgeHeight q.2) (-edgeHeight q.2))

private theorem edgeHeight_pos (s : ℝ) : 0 < edgeHeight s := by
  have h := Real.neg_pi_div_two_lt_arctan s
  have : -1 < 2 / Real.pi * Real.arctan s := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
    linarith
  unfold edgeHeight
  linarith

private theorem edgeHeight_zero : edgeHeight 0 = 1 := by simp [edgeHeight]

private theorem one_le_edgeHeight (s : ℝ) : 1 ≤ edgeHeight s ↔ 0 ≤ s := by
  have : 0 < 2 / Real.pi := by positivity
  rw [edgeHeight, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left this]
  simp

omit [IsManifold (𝓡 2) ∞ M] in
theorem mem_image_iff (he : IsAnnularBand (𝓡 2) e) {P : Set ℝ} (q : ℝ × ℝ) :
    e q ∈ e '' (univ ×ˢ P) ↔ q.2 ∈ P :=
  ⟨fun ⟨p, hp, h⟩ => (he.injective_mod p q h).1 ▸ hp.2, fun h => ⟨q, ⟨trivial, h⟩, rfl⟩⟩

omit [IsManifold (𝓡 2) ∞ M] in
theorem mem_exterior_iff (he : IsAnnularBand (𝓡 2) e) (q : ℝ × ℝ) :
    e q ∈ exterior e ↔ 1 ≤ |q.2| := by
  rw [exterior, mem_compl_iff, he.mem_image_iff, mem_Ioo, ← abs_lt, not_lt]

omit [IsManifold (𝓡 2) ∞ M] in
theorem edge_mem_exterior (he : IsAnnularBand (𝓡 2) e) (θ : ℝ) {s : ℝ} (hs : |s| = 1) :
    e (θ, s) ∈ exterior e :=
  (he.mem_exterior_iff _).2 hs.ge

omit [IsManifold (𝓡 2) ∞ M] in
theorem mem_compl_core_iff (he : IsAnnularBand (𝓡 2) e) (q : ℝ × ℝ) :
    e q ∈ (range fun t : ℝ => e (t, 0))ᶜ ↔ q.2 ≠ 0 :=
  not_congr ⟨fun ⟨t, ht⟩ => ((he.injective_mod _ _ ht).1).symm, fun h => ⟨q.1, by
    rw [← h]⟩⟩

omit [IsManifold (𝓡 2) ∞ M] in
theorem exterior_subset_compl_core (he : IsAnnularBand (𝓡 2) e) :
    exterior e ⊆ (range fun t : ℝ => e (t, 0))ᶜ := by
  rintro _ h ⟨t, rfl⟩
  exact absurd ((he.mem_exterior_iff _).1 h) (by simp)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] in
theorem closedBand_union_exterior (e : ℝ × ℝ → M) : closedBand e ∪ exterior e = univ :=
  eq_univ_of_forall fun _ => (em _).imp (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) ·) id

omit [IsManifold (𝓡 2) ∞ M] in
theorem isClosed_exterior (he : IsAnnularBand (𝓡 2) e) : IsClosed (exterior e) :=
  (he.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl

omit [IsManifold (𝓡 2) ∞ M] in
theorem isCompact_closedBand (he : IsAnnularBand (𝓡 2) e) : IsCompact (closedBand e) := by
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  convert (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image hb.continuous
  ext z
  constructor
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩
    exact ⟨_, ⟨trivial, hq⟩, hbe q.1 q.2⟩
  · rintro ⟨⟨w, u⟩, ⟨-, hu⟩, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    exact ⟨(θ / (2 * Real.pi), u), ⟨trivial, hu⟩, by
      rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩

omit [IsManifold (𝓡 2) ∞ M] in
theorem isAnnularBand_edgeBand (he : IsAnnularBand (𝓡 2) e) (b : Bool) :
    IsAnnularBand (𝓡 2) (edgeBand e b) := by
  have hc : ContDiff ℝ ∞ edgeHeight :=
    contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  have hd : ∀ s, 0 < deriv edgeHeight s := fun s => by
    have h : HasDerivAt edgeHeight (2 / Real.pi * (1 / (1 + s ^ 2))) s :=
      ((Real.hasDerivAt_arctan s).const_mul _).const_add 1
    rw [h.deriv]
    positivity
  cases b
  · exact Band.isAnnularBand_comp_prod he.flip contDiff_id (fun _ => rfl)
      (fun x => by simp) hc hd
  · exact Band.isAnnularBand_comp_prod he contDiff_id (fun _ => rfl) (fun x => by simp) hc hd

omit [IsManifold (𝓡 2) ∞ M] in
theorem pairwise_disjoint_edgeBand (he : IsAnnularBand (𝓡 2) e) :
    Pairwise (Disjoint on fun b => range (edgeBand e b)) := by
  intro b b' hb
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h := (he.injective_mod _ _ hq).1
  cases b <;> cases b' <;> simp only [cond_true, cond_false] at h hb
  exacts [hb rfl, by linarith [edgeHeight_pos p.2, edgeHeight_pos q.2],
    by linarith [edgeHeight_pos p.2, edgeHeight_pos q.2], hb rfl]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The exterior is bordered by the two bands. -/
theorem bandDomain_exterior [T2Space M] (he : IsAnnularBand (𝓡 2) e) :
    BandDomain (edgeBand e) (exterior e) where
  isBand := he.isAnnularBand_edgeBand
  mem_iff b q := by
    refine (he.mem_exterior_iff _).trans ?_
    cases b <;> simp [abs_of_pos (edgeHeight_pos q.2), one_le_edgeHeight]
  mem_or x hx := by
    by_cases hB : x ∈ closedBand e
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hB
      have h1 : |q.2| = 1 := le_antisymm (abs_le.2 hq) ((he.mem_exterior_iff q).1 hx)
      right
      rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h
      · exact ⟨true, q.1, by simp [edgeBand, edgeHeight_zero, ← h]⟩
      · exact ⟨false, q.1, by simp [edgeBand, edgeHeight_zero, ← h]⟩
    · exact Or.inl (mem_interior.2 ⟨(closedBand e)ᶜ, fun y hy =>
        ((closedBand_union_exterior e).ge (mem_univ y)).resolve_left hy,
        he.isCompact_closedBand.isClosed.isOpen_compl, hB⟩)

/-- The boundary of the exterior is the pair of edges of the closed band. -/
theorem mem_manifoldBoundary_exterior_iff [T2Space M] [SecondCountableTopology M]
    (he : IsAnnularBand (𝓡 2) e) (x : exterior e) :
    x ∈ manifoldBoundary 2 (exterior e) ↔ ∃ θ s : ℝ, |s| = 1 ∧ e (θ, s) = x := by
  rw [he.bandDomain_exterior.mem_manifoldBoundary_iff]
  constructor
  · rintro ⟨b, θ, h⟩
    exact ⟨θ, cond b 1 (-1), by cases b <;> simp, by simpa [edgeBand, edgeHeight_zero] using h⟩
  · rintro ⟨θ, s, hs, h⟩
    rcases abs_eq (zero_le_one' ℝ) |>.1 hs with rfl | rfl
    exacts [⟨true, θ, by simpa [edgeBand, edgeHeight_zero] using h⟩,
      ⟨false, θ, by simpa [edgeBand, edgeHeight_zero] using h⟩]

omit [IsManifold (𝓡 2) ∞ M] in
/-- When the core has infinite order the exterior maps injectively on fundamental groups. -/
theorem injective_exterior [T2Space M] (he : IsAnnularBand (𝓡 2) e)
    (ℓ : Path (e (0, 0)) (e (0, 0))) (hℓ : ∀ t : I, ℓ t = e (t, 0))
    (hinf : ¬ IsOfFinOrder (FundamentalGroup.fromPath (.mk ℓ))) (x : exterior e) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(exterior e, M)) x) := by
  refine he.bandDomain_exterior.injective_fundamentalGroup_map he.isClosed_exterior
    he.pairwise_disjoint_edgeBand (fun b ℓ' hℓ' hfin => hinf ?_) x
  set c := cond b (edgeHeight 0) (-edgeHeight 0)
  let τ : Path (e (0, 0)) (edgeBand e b (0, 0)) :=
    ((Path.segment ((0 : ℝ), (0 : ℝ)) (0, c)).map he.contMDiff.continuous).cast rfl rfl
  let turn : Path ((0 : ℝ), c) (1, c) := Path.segment _ _
  let C : Path ((0 : ℝ), (0 : ℝ)) (((1 : ℤ) : ℝ), 0) :=
    (((Path.segment ((0 : ℝ), (0 : ℝ)) (0, c)).trans turn).trans
      (Path.segment ((1 : ℝ), (0 : ℝ)) (1, c)).symm).cast rfl (by simp)
  have hconj : FundamentalGroup.fromPath (.mk ((τ.trans ℓ').trans τ.symm)) =
      FundamentalGroup.fromPath (.mk ℓ) ^ (1 : ℤ) :=
    he.fromPath_eq_zpow_of_lift ℓ hℓ _ C.toContinuousMap 1 C.source C.target fun t => by
      show _ = e (C t)
      simp only [C, τ, turn, Path.trans_apply, Path.symm_apply, Path.cast_coe,
        comp_apply]
      split_ifs
      · rfl
      · rw [hℓ']
        simp [edgeBand, c, Path.segment_apply, AffineMap.lineMap_apply_module]
        ring_nf
      · simp only [Path.segment_apply, AffineMap.lineMap_apply_module, unitInterval.coe_symm_eq]
        refine (he.apply_add_int _ _ 1).symm.trans (congrArg e ?_)
        ext <;> simp
  rw [zpow_one] at hconj
  rw [← hconj, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  have := (FundamentalGroup.fundamentalGroupMulEquivOfPath τ.symm).toMonoidHom.isOfFinOrder hfin
  rw [Path.Homotopic.Quotient.trans_assoc]
  convert this using 1
  show _ = (Path.Homotopic.Quotient.mk τ.symm).symm.trans
    ((Path.Homotopic.Quotient.mk ℓ').trans (Path.Homotopic.Quotient.mk τ.symm))
  simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The complement of the core slides onto the exterior, which is kept fixed. -/
theorem exists_slide [T2Space M] (he : IsAnnularBand (𝓡 2) e) :
    ∃ H : C(I × ((range fun t : ℝ => e (t, 0))ᶜ : Set M), M),
      (∀ z, H (0, z) = z) ∧ (∀ z, H (1, z) ∈ exterior e) ∧
      (∀ s z, H (s, z) ∈ (range fun t : ℝ => e (t, 0))ᶜ) ∧
      ∀ (s : I) (z : ((range fun t : ℝ => e (t, 0))ᶜ : Set M)),
        (z : M) ∈ exterior e → H (s, z) = z := by
  classical
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  have hr : ∀ w u, b (w, u) ∈ range e ∧ ∀ x s, e (x, s) = b (w, u) → s = u := fun w u => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    refine ⟨⟨(θ / (2 * Real.pi), u), ?_⟩, fun x s h => ?_⟩
    · rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    · rw [← hbe] at h
      exact congrArg Prod.snd (hb.injective h)
  let C : Set M := (range fun t : ℝ => e (t, 0))ᶜ
  let O := {p : I × C | (p.2 : M) ∈ range b}
  let co : O → Circle × ℝ := fun p => hb.isEmbedding.toHomeomorph.symm ⟨p.1.2, p.2⟩
  have hco : ∀ p : O, b (co p) = p.1.2 := fun p =>
    congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply ⟨(p.1.2 : M), p.2⟩)
  have hcoc : Continuous co := hb.isEmbedding.toHomeomorph.symm.continuous.comp (by fun_prop)
  have hne : ∀ p : O, (co p).2 ≠ 0 := fun p h => p.1.2.2 <| by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (co p).1
    refine ⟨θ / (2 * Real.pi), ?_⟩
    show e (_, 0) = _
    rw [← hco, ← h, ← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ]
  let v : O → ℝ := fun p => (1 - (p.1.1 : ℝ)) * (co p).2 + p.1.1 * ((co p).2 / |(co p).2|)
  let F : I × C → M := fun p => if (p.2 : M) ∈ exterior e then p.2 else
    if h : (p.2 : M) ∈ range b then b ((co ⟨p, h⟩).1, v ⟨p, h⟩) else p.2
  have hA : ∀ z : M, z ∈ closedBand e → z ∈ range b := by
    rintro _ ⟨q, -, rfl⟩
    exact ⟨_, hbe q.1 q.2⟩
  have habs : ∀ p : O, (p.1.2 : M) ∈ exterior e ↔ 1 ≤ |(co p).2| := fun p => by
    obtain ⟨q, hq⟩ := (hr (co p).1 (co p).2).1
    rw [← hco, ← hq, he.mem_exterior_iff, (hr _ _).2 q.1 q.2 hq]
  have hband : ∀ p : O, (p.1.2 : M) ∈ closedBand e → F p.1 = b ((co p).1, v p) := fun p hp => by
    by_cases hK : (p.1.2 : M) ∈ exterior e
    · have h1 : |(co p).2| = 1 := by
        refine le_antisymm ?_ ((habs p).1 hK)
        obtain ⟨q, ⟨-, hq⟩, hqp⟩ := hp
        rw [← (hr (co p).1 (co p).2).2 q.1 q.2 (hqp.trans (hco p).symm)]
        exact abs_le.2 hq
      simp only [F, if_pos hK, v, h1, div_one]
      rw [show (1 - (p.1.1 : ℝ)) * (co p).2 + p.1.1 * (co p).2 = (co p).2 by ring]
      exact (hco p).symm
    · simp only [F, if_neg hK]
      exact dif_pos p.2
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← (eq_univ_of_forall fun p =>
      (closedBand_union_exterior e).ge (mem_univ (p.2 : M)) :
        {p : I × C | (p.2 : M) ∈ closedBand e} ∪ {p | (p.2 : M) ∈ exterior e} = univ)]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (he.isCompact_closedBand.isClosed.preimage (by fun_prop))
      (he.isClosed_exterior.preimage (by fun_prop))
    · rw [continuousOn_iff_continuous_domRestrict]
      have hg : Continuous fun p : O => b ((co p).1, v p) := by
        refine hb.continuous.comp ((continuous_fst.comp hcoc).prodMk ?_)
        exact ((continuous_const.sub (by fun_prop)).mul (continuous_snd.comp hcoc)).add
          ((by fun_prop : Continuous fun p : O => (p.1.1 : ℝ)).mul
            ((continuous_snd.comp hcoc).div (continuous_abs.comp (continuous_snd.comp hcoc))
              fun p => abs_ne_zero.2 (hne p)))
      have hsub : Continuous fun p : {p : I × C | (p.2 : M) ∈ closedBand e} =>
          (⟨p.1, hA _ p.2⟩ : O) := continuous_subtype_val.subtype_mk _
      exact (hg.comp hsub).congr fun p =>
        (hband ⟨p.1, hA _ p.2⟩ p.2).symm
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => if_pos hp
  have hval : ∀ p, (p.2 : M) ∈ exterior e → F p = p.2 := fun p hp => if_pos hp
  have hin : ∀ p : I × C, (p.2 : M) ∉ exterior e → ∃ h : p ∈ O,
      F p = b ((co ⟨p, h⟩).1, v ⟨p, h⟩) ∧ |(co ⟨p, h⟩).2| < 1 := fun p hp => by
    have hB := ((closedBand_union_exterior e).ge (mem_univ (p.2 : M))).resolve_right hp
    exact ⟨hA _ hB, hband ⟨p, hA _ hB⟩ hB, not_le.1 ((habs ⟨p, hA _ hB⟩).not.1 hp)⟩
  refine ⟨⟨F, hFc⟩, fun z => ?_, fun z => ?_, fun s z => ?_, fun s z hz => hval _ hz⟩
  · by_cases hz : (z : M) ∈ exterior e
    · exact hval _ hz
    · obtain ⟨h, hF, -⟩ := hin (0, z) hz
      simp only [ContinuousMap.coe_mk, hF, v]
      simpa using hco ⟨(0, z), h⟩
  · by_cases hz : (z : M) ∈ exterior e
    · show F _ ∈ _
      rwa [hval _ hz]
    · obtain ⟨h, hF, -⟩ := hin (1, z) hz
      obtain ⟨q, hq⟩ := (hr (co ⟨_, h⟩).1 (v ⟨_, h⟩)).1
      show F _ ∈ _
      rw [hF, ← hq, he.mem_exterior_iff, (hr _ _).2 q.1 q.2 hq]
      simp [v, abs_div, abs_ne_zero.2 (hne ⟨_, h⟩)]
  · by_cases hz : (z : M) ∈ exterior e
    · show F _ ∈ _
      rw [hval _ hz]
      exact z.2
    · obtain ⟨h, hF, -⟩ := hin (s, z) hz
      obtain ⟨q, hq⟩ := (hr (co ⟨_, h⟩).1 (v ⟨_, h⟩)).1
      show F _ ∈ C
      rw [hF, ← hq]
      refine (he.mem_compl_core_iff q).2 ?_
      rw [(hr _ _).2 q.1 q.2 hq]
      show (1 - (s : ℝ)) * _ + s * _ ≠ 0
      set u := (co ⟨(s, z), h⟩).2 with hu
      have hu0 : u ≠ 0 := hne _
      rw [show (1 - (s : ℝ)) * u + s * (u / |u|) = u * ((1 - s) + s / |u|) by ring]
      refine mul_ne_zero hu0 (ne_of_gt ?_)
      rcases s.2.2.eq_or_lt with h1 | h1
      · rw [h1]
        simp [hu0]
      · exact add_pos_of_pos_of_nonneg (sub_pos.2 h1) (div_nonneg s.2.1 (abs_nonneg u))

omit [IsManifold (𝓡 2) ∞ M] in
/-- A class between points of the exterior comes from it exactly when it comes from the complement
of the core. -/
theorem exists_class_exterior_iff [T2Space M] (he : IsAnnularBand (𝓡 2) e) (x y : exterior e)
    (γ : Path.Homotopic.Quotient (x : M) y) :
    (∃ δ : Path.Homotopic.Quotient x y, δ.map ⟨Subtype.val, continuous_subtype_val⟩ = γ) ↔
      ∃ η : Path (x : M) y, (∀ t, η t ∈ (range fun t : ℝ => e (t, 0))ᶜ) ∧ γ = .mk η := by
  constructor
  · rintro ⟨δ, rfl⟩
    induction δ using Path.Homotopic.Quotient.ind with | mk η => ?_
    exact ⟨η.map continuous_subtype_val, fun t => he.exterior_subset_compl_core (η t).2, rfl⟩
  · rintro ⟨η, hη, rfl⟩
    obtain ⟨H, H0, H1, -, Hfix⟩ := he.exists_slide
    let η' : I → ((range fun t : ℝ => e (t, 0))ᶜ : Set M) := fun t => ⟨η t, hη t⟩
    have hc : Continuous η' := η.continuous.subtype_mk hη
    have hends : ∀ s t, t = 0 ∨ t = 1 → H (s, η' t) = η t := fun s t ht => by
      refine Hfix s _ ?_
      rcases ht with rfl | rfl
      · show η 0 ∈ _
        rw [η.source]
        exact x.2
      · show η 1 ∈ _
        rw [η.target]
        exact y.2
    let δ : Path x y := ⟨⟨fun t => ⟨H (1, η' t), H1 _⟩, by fun_prop⟩,
      Subtype.ext ((hends 1 0 (Or.inl rfl)).trans η.source),
      Subtype.ext ((hends 1 1 (Or.inr rfl)).trans η.target)⟩
    exact ⟨.mk δ, Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun p => H (σ p.1, η' p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp [δ]
      map_one_left := fun t => by simp [H0, η']
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · simpa [δ, hends 1 0 (Or.inl rfl)] using hends (σ s) 0 (Or.inl rfl)
        · simpa [δ, hends 1 1 (Or.inr rfl)] using hends (σ s) 1 (Or.inr rfl) }⟩⟩

omit [IsManifold (𝓡 2) ∞ M] in
/-- The exterior is connected when the complement of the core is. -/
theorem isConnected_exterior [T2Space M] (he : IsAnnularBand (𝓡 2) e)
    (hC : IsPreconnected ((range fun t : ℝ => e (t, 0))ᶜ : Set M)) :
    IsConnected (exterior e) := by
  obtain ⟨H, -, H1, -, Hfix⟩ := he.exists_slide
  refine ⟨⟨e (0, 1), he.edge_mem_exterior 0 (by simp)⟩, ?_⟩
  have : PreconnectedSpace ((range fun t : ℝ => e (t, 0))ᶜ : Set M) :=
    isPreconnected_iff_preconnectedSpace.1 hC
  convert isPreconnected_range (f := fun z => H (1, z)) (by fun_prop)
  ext z
  exact ⟨fun hz => ⟨⟨z, he.exterior_subset_compl_core hz⟩, Hfix _ _ hz⟩,
    fun ⟨w, hw⟩ => hw ▸ H1 w⟩

omit [IsManifold (𝓡 2) ∞ M] in
/-- The parts of two bands over the same heights correspond. -/
theorem exists_homeomorph_image {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] {f : ℝ × ℝ → N} (he : IsAnnularBand (𝓡 2) e)
    (hf : IsAnnularBand (𝓡 2) f) (P : Set ℝ) :
    ∃ h : ↥(e '' (univ ×ˢ P)) ≃ₜ ↥(f '' (univ ×ˢ P)),
      ∀ q (hq : e q ∈ e '' (univ ×ˢ P)), (h ⟨e q, hq⟩ : N) = f q := by
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  obtain ⟨c, hc, hcf⟩ := hf.exists_isOpenEmbedding_circle
  let Q : Set (Circle × ℝ) := univ ×ˢ P
  have himage : ∀ {X : Type} (g : ℝ × ℝ → X) (d : Circle × ℝ → X),
      (∀ x s, d (Circle.exp (2 * Real.pi * x), s) = g (x, s)) → d '' Q = g '' (univ ×ˢ P) :=
    fun {X} g d hd => by
      ext z
      constructor
      · rintro ⟨⟨w, u⟩, ⟨-, hu⟩, rfl⟩
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
        exact ⟨(θ / (2 * Real.pi), u), ⟨trivial, hu⟩, by
          rw [← hd, mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
      · rintro ⟨q, ⟨-, hq⟩, rfl⟩
        exact ⟨_, ⟨trivial, hq⟩, hd q.1 q.2⟩
  let jb := hb.isEmbedding.homeomorphImage Q
  let jc := hc.isEmbedding.homeomorphImage Q
  refine ⟨(Homeomorph.setCongr (himage e b hbe).symm).trans ((jb.symm.trans jc).trans
    (Homeomorph.setCongr (himage f c hcf))), fun q hq => ?_⟩
  have hqP := (he.mem_image_iff q).1 hq
  let z : Q := ⟨(Circle.exp (2 * Real.pi * q.1), q.2), trivial, hqP⟩
  show (jc (jb.symm _) : N) = _
  rw [show jb.symm _ = z from jb.symm_apply_eq.2 (Subtype.ext (hbe q.1 q.2).symm)]
  exact hcf q.1 q.2

end Canon.IsAnnularBand
