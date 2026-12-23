import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendMap
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductFamily

/-!
# The slabs of a family are diffeomorphic

The slabs between the times `0` and `1` of two subsets of `F × ℝ` are diffeomorphic here when a
diffeomorphism of open sets carries one to the other and fixes their points at times near the two
ends. The members of a fibrewise submanifold whose slab is compact and whose members agree near the
two ends have diffeomorphic slabs over a connected space of parameters: the retraction onto the
submanifold moves a member onto each nearby one and fixes the common points.

## Main definitions

* `Canon.Bordism.AreSlabDiffeomorphic`: the relation.

## Main results

* `Canon.Bordism.IsFibrewiseSubmanifold.exists_retraction_fibre`: retractions onto the members.
* `Canon.Bordism.IsFibrewiseSubmanifold.areSlabDiffeomorphic`: the slabs of a family are related.
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type*} [MetricSpace P] {n : ℕ}

/-- Near each compact part of a fibrewise submanifold there is a retraction onto its members. -/
theorem IsFibrewiseSubmanifold.exists_retraction_fibre {S : Set (E × P)}
    (hS : IsFibrewiseSubmanifold n S) {K : Set (E × P)} (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ (U : Set (E × P)) (r : E × P → E), IsRetractionPreserving S 0 U r ∧ K ⊆ U := by
  let ι : E × P → (E × ℝ) × P := fun q ↦ ((q.1, 0), q.2)
  have hι : Continuous ι := by fun_prop
  obtain ⟨U, r, ⟨hU, hrs, hrS, hrid⟩, hKU⟩ := (hS.prod_univ (F := ℝ)).exists_retraction
    (hK.image hι) (by rintro _ ⟨q, hq, rfl⟩; exact hKS hq) (ContinuousLinearMap.snd ℝ E ℝ) <| by
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨(0, 1), Submodule.subset_span ?_, one_ne_zero⟩
      refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t ↦ t⁻¹) (fun t ↦ t • (0, (1 : ℝ)))
        ?_ ?_ ?_
      · have hc : Continuous fun t : ℝ ↦ t • ((0 : E), (1 : ℝ)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      · exact Eventually.of_forall fun t ↦ show (q.1 + t • (0 : E), q.2) ∈ S by
          rw [smul_zero, add_zero]; exact hKS hq
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
  refine ⟨ι ⁻¹' U, fun q ↦ (r (ι q)).1, ⟨hU.preimage hι, ?_, fun q hq ↦ ⟨(hrS _ hq).1, by simp⟩,
    fun q hq hqS ↦ congrArg Prod.fst (hrid _ hq hqS)⟩, fun q hq ↦ hKU ⟨q, hq, rfl⟩⟩
  exact (hrs.comp_right hU (ContinuousLinearMap.inl ℝ E ℝ)).comp_left
    (ContinuousLinearMap.fst ℝ E ℝ)

/-- Some diffeomorphism of open sets carries the points of `X` at times in the unit interval onto
those of `Y` and fixes those of either at times near `0` and `1`. -/
def AreSlabDiffeomorphic (X Y : Set (F × (Fin 1 → ℝ))) : Prop :=
  ∃ (Θ : OpenPartialHomeomorph (F × (Fin 1 → ℝ)) (F × (Fin 1 → ℝ))) (δ : ℝ), 0 < δ ∧
    ContDiffOn ℝ ∞ Θ Θ.source ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target ∧
    X ∩ {e | e.2 0 ∈ Icc (0 : ℝ) 1} ⊆ Θ.source ∧
    Θ '' (X ∩ {e | e.2 0 ∈ Icc (0 : ℝ) 1}) = Y ∩ {e | e.2 0 ∈ Icc (0 : ℝ) 1} ∧
    (∀ e ∈ X ∩ {e | e.2 0 ∈ Icc (0 : ℝ) 1}, e.2 0 ≤ δ ∨ 1 - δ ≤ e.2 0 → Θ e = e) ∧
    ∀ e ∈ Y ∩ {e | e.2 0 ∈ Icc (0 : ℝ) 1}, e.2 0 ≤ δ ∨ 1 - δ ≤ e.2 0 → Θ.symm e = e

namespace AreSlabDiffeomorphic

variable {X Y Z : Set (F × (Fin 1 → ℝ))}

/-- The relation of diffeomorphic slabs is symmetric. -/
theorem symm (h : AreSlabDiffeomorphic X Y) : AreSlabDiffeomorphic Y X := by
  obtain ⟨Θ, δ, hδ, hs, hs', hsub, himage, hX, hY⟩ := h
  refine ⟨Θ.symm, δ, hδ, hs', by simpa using hs, ?_, ?_, hY, by simpa using hX⟩
  · rw [← himage]
    exact image_subset_iff.2 fun e he ↦ Θ.map_source (hsub he)
  · rw [← himage, image_image]
    exact (EqOn.image_eq fun e he ↦ Θ.left_inv (hsub he)).trans (image_id _)

/-- The relation of diffeomorphic slabs is transitive. -/
theorem trans (h : AreSlabDiffeomorphic X Y) (h' : AreSlabDiffeomorphic Y Z) :
    AreSlabDiffeomorphic X Z := by
  obtain ⟨Θ, δ, hδ, hs, hs', hsub, himage, hX, hY⟩ := h
  obtain ⟨Ψ, ε, hε, ht, ht', hsub', himage', hY', hZ⟩ := h'
  have hmem : ∀ e ∈ X ∩ {e | e.2 0 ∈ Icc (0 : ℝ) 1}, Θ e ∈ Y ∩ {e | e.2 0 ∈ Icc (0 : ℝ) 1} :=
    fun e he ↦ himage.le ⟨e, he, rfl⟩
  refine ⟨Θ.trans Ψ, min δ ε, lt_min hδ hε,
    ht.comp (hs.mono inter_subset_left) fun e he ↦ he.2,
    hs'.comp (ht'.mono inter_subset_left) fun e he ↦ he.2,
    fun e he ↦ ⟨hsub he, hsub' (hmem e he)⟩, ?_, fun e he hband ↦ ?_, fun e he hband ↦ ?_⟩
  · rw [OpenPartialHomeomorph.coe_trans, image_comp, himage, himage']
  · have h₁ := hX e he
      (hband.imp (·.trans (min_le_left _ _)) fun h ↦ by linarith [min_le_left δ ε])
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, h₁]
    exact hY' e (h₁ ▸ hmem e he)
      (hband.imp (·.trans (min_le_right _ _)) fun h ↦ by linarith [min_le_right δ ε])
  · have h₁ := hZ e he
      (hband.imp (·.trans (min_le_right _ _)) fun h ↦ by linarith [min_le_right δ ε])
    have heY : e ∈ Y ∩ {e | e.2 0 ∈ Icc (0 : ℝ) 1} := by
      obtain ⟨y, hy, rfl⟩ := himage'.ge he
      rw [Ψ.left_inv (hsub' hy)] at h₁
      rwa [← h₁]
    rw [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, h₁]
    exact hY e heY (hband.imp (·.trans (min_le_left _ _)) fun h ↦ by linarith [min_le_left δ ε])

end AreSlabDiffeomorphic

variable [FiniteDimensional ℝ F]

/-- The members over nearby parameters of a family with compact slab and common ends have
diffeomorphic slabs. -/
theorem IsFibrewiseSubmanifold.exists_pos_areSlabDiffeomorphic
    {S : Set ((F × (Fin 1 → ℝ)) × P)} (hS : IsFibrewiseSubmanifold n S)
    (hK : IsCompact (S ∩ {q | q.1.2 0 ∈ Icc (0 : ℝ) 1})) {δ : ℝ} (hδ : 0 < δ)
    (hends : ∀ (e : F × (Fin 1 → ℝ)) (s s' : P),
      e.2 0 ∈ Ioo (-δ) δ ∪ Ioo (1 - δ) (1 + δ) → (e, s) ∈ S → (e, s') ∈ S) :
    ∃ ε > 0, ∀ a b : P, dist a b < ε →
      AreSlabDiffeomorphic {e | (e, a) ∈ S} {e | (e, b) ∈ S} := by
  set K := S ∩ {q : (F × (Fin 1 → ℝ)) × P | q.1.2 0 ∈ Icc (0 : ℝ) 1}
  obtain ⟨U, r, hr, hKU⟩ := hS.exists_retraction_fibre hK fun q hq ↦ hq.1
  obtain ⟨G, hdiag, hdom, hG, hGs, hGs'⟩ := exists_blendHomeomorph hr hK (fun q hq ↦ hq.1) hKU
  have hτ : ∀ x ∈ G.source, (0 : F × (Fin 1 → ℝ) →L[ℝ] ℝ) (blendPoint r x).1 =
      (0 : F × (Fin 1 → ℝ) →L[ℝ] ℝ) x.1.1 := fun _ _ ↦ rfl
  let α : C(P × P, P) := ⟨Prod.fst, continuous_fst⟩
  let β : C(P × P, P) := ⟨Prod.snd, continuous_snd⟩
  let Θ := blendMap hG hτ α β (ContinuousMap.const ℝ 1)
  obtain ⟨hΘs, hΘs'⟩ := isSmoothAlongFibres_blendMap (hG := hG) (hτ := hτ) (α := α) (β := β)
    (χ := ContinuousMap.const ℝ 1) contDiff_const hGs hGs'
  have happly : ∀ (e : F × (Fin 1 → ℝ)) (p : P × P),
      Θ (e, p) = (e + (r (r (e, p.1), p.2) - r (e, p.1)), p) := fun e p ↦ by
    simp [Θ, blendMap_apply, α, β]
  let Sa : Set ((F × (Fin 1 → ℝ)) × (P × P)) := {q | (q.1, q.2.1) ∈ S}
  let Sb : Set ((F × (Fin 1 → ℝ)) × (P × P)) := {q | (q.1, q.2.2) ∈ S}
  have hdom' : ∀ q ∈ Θ.source, (q.1, q.2.1) ∈ U ∧ (r (q.1, q.2.1), q.2.2) ∈ U := fun q hq ↦
    hdom _ hq
  have hval : ∀ q ∈ Θ.source, (q.1, q.2.1) ∈ S → (Θ q).1 = r (q.1, q.2.2) := fun q hq hqS ↦ by
    obtain ⟨hqU, -⟩ := hdom' q hq
    rw [show q = (q.1, q.2) from rfl, happly, hr.2.2.2 _ hqU hqS]
    simp
  have himage : Θ '' (Sa ∩ Θ.source) ⊆ Sb := by
    rintro _ ⟨q, ⟨hqS, hq⟩, rfl⟩
    obtain ⟨hqU, hqU'⟩ := hdom' q hq
    rw [hr.2.2.2 _ hqU hqS] at hqU'
    show ((Θ q).1, q.2.2) ∈ S
    rw [hval q hq hqS]
    exact (hr.2.2.1 _ hqU').1
  have himagefam : IsFibrewiseSubmanifold n (Θ '' (Sa ∩ Θ.source)) :=
    IsFibrewiseSubmanifold.image_inter_source (hS.preimage (f := Prod.fst) continuous_fst) Θ
      (fun _ _ ↦ rfl) hΘs hΘs'
  -- what holds near the diagonal over the slab
  let good : (F × (Fin 1 → ℝ)) × (P × P) → Prop := fun q ↦ q ∈ Θ.source ∧
    (q ∈ Sb → q ∈ Θ '' (Sa ∩ Θ.source)) ∧
    (q.1.2 0 ∈ Icc (δ / 2) (1 - δ / 2) →
      (Θ q).1.2 0 ∈ Ioo (0 : ℝ) 1 ∧ (Θ.symm q).1.2 0 ∈ Ioo (0 : ℝ) 1)
  have hgood : ∀ p ∈ K, ∀ᶠ q in 𝓝 ((p.1, (p.2, p.2)) : _ × (P × P)), good q := fun p hp ↦ by
    set q₀ : (F × (Fin 1 → ℝ)) × (P × P) := (p.1, (p.2, p.2))
    have hsrc : q₀ ∈ Θ.source := hdiag p hp 1 ⟨zero_le_one, le_rfl⟩
    have hfix : Θ q₀ = q₀ := by
      refine Prod.ext ?_ rfl
      rw [hval q₀ hsrc hp.1]
      exact hr.2.2.2 _ (hKU hp) hp.1
    have htgt : q₀ ∈ Θ.target := hfix ▸ Θ.map_source hsrc
    have hsymm : Θ.symm q₀ = q₀ := (congrArg Θ.symm hfix).symm.trans (Θ.left_inv hsrc)
    refine (Θ.open_source.eventually_mem hsrc).and
      ((IsFibrewiseSubmanifold.eventually_mem_of_subset
        (hS.preimage (f := Prod.snd) continuous_snd) himagefam himage
        ⟨q₀, ⟨hp.1, hsrc⟩, hfix⟩).and ?_)
    have hcont : Continuous fun q : (F × (Fin 1 → ℝ)) × (P × P) ↦ q.1.2 0 := by fun_prop
    by_cases hmid : q₀.1.2 0 ∈ Ioo (0 : ℝ) 1
    · filter_upwards [(Θ.continuousAt hsrc).eventually ((isOpen_Ioo.preimage hcont).mem_nhds
          (show Θ q₀ ∈ _ by rw [hfix]; exact hmid)),
        (Θ.continuousAt_symm htgt).eventually ((isOpen_Ioo.preimage hcont).mem_nhds
          (show Θ.symm q₀ ∈ _ by rw [hsymm]; exact hmid))] with q h₁ h₂ _ using ⟨h₁, h₂⟩
    · refine ((isClosed_Icc.preimage hcont).isOpen_compl.eventually_mem fun h ↦ hmid
        ⟨(half_pos hδ).trans_le h.1, h.2.trans_lt (by linarith)⟩).mono fun q hq h ↦ absurd h hq
  obtain ⟨ε, hε, hthick⟩ : ∃ ε > 0, ∀ p ∈ K, ∀ c : P × P,
      dist c (p.2, p.2) < ε → good (p.1, c) := by
    obtain ⟨ε, hε, hthick⟩ := (hK.image (f := fun p ↦ ((p.1, (p.2, p.2)) : _ × (P × P)))
      (by fun_prop)).exists_thickening_subset_open (t := interior {q | good q}) isOpen_interior
      (by rintro _ ⟨p, hp, rfl⟩; exact mem_interior_iff_mem_nhds.2 (hgood p hp))
    refine ⟨ε, hε, fun p hp c hc ↦ interior_subset (s := {q | good q}) (hthick
      (Metric.mem_thickening_iff.2 ⟨_, ⟨p, hp, rfl⟩, ?_⟩))⟩
    simpa [Prod.dist_eq] using hc
  refine ⟨ε, hε, fun a b hab ↦ ?_⟩
  -- the slice of the blend at the two parameters
  let θ : OpenPartialHomeomorph (F × (Fin 1 → ℝ)) (F × (Fin 1 → ℝ)) :=
    { toFun := fun e ↦ (Θ (e, (a, b))).1
      invFun := fun e ↦ (Θ.symm (e, (a, b))).1
      source := {e | (e, (a, b)) ∈ Θ.source}
      target := {e | (e, (a, b)) ∈ Θ.target}
      map_source' := fun e he ↦ Θ.map_source he
      map_target' := fun e he ↦ Θ.map_target he
      left_inv' := fun e he ↦ congrArg Prod.fst (Θ.left_inv he)
      right_inv' := fun e he ↦ congrArg Prod.fst (Θ.right_inv he)
      open_source := Θ.open_source.preimage (by fun_prop)
      open_target := Θ.open_target.preimage (by fun_prop)
      continuousOn_toFun := (continuous_fst.comp_continuousOn Θ.continuousOn).comp
        (by fun_prop : Continuous fun e : F × (Fin 1 → ℝ) ↦ (e, (a, b))).continuousOn fun _ h ↦ h
      continuousOn_invFun := (continuous_fst.comp_continuousOn Θ.continuousOn_symm).comp
        (by fun_prop : Continuous fun e : F × (Fin 1 → ℝ) ↦ (e, (a, b))).continuousOn fun _ h ↦ h }
  have hgoodA : ∀ e, (e, a) ∈ K → good (e, (a, b)) := fun e he ↦ hthick _ he _ (by
    simp [Prod.dist_eq, dist_comm b a, hab])
  have hgoodB : ∀ e, (e, b) ∈ K → good (e, (a, b)) := fun e he ↦ hthick _ he _ (by
    simp [Prod.dist_eq, hab])
  have hband : ∀ e : F × (Fin 1 → ℝ), e.2 0 ∈ Icc (0 : ℝ) 1 →
      e.2 0 ≤ δ / 2 ∨ 1 - δ / 2 ≤ e.2 0 → e.2 0 ∈ Ioo (-δ) δ ∪ Ioo (1 - δ) (1 + δ) :=
    fun e he h ↦ h.imp (fun h ↦ ⟨by linarith [he.1], by linarith⟩)
      fun h ↦ ⟨by linarith, by linarith [he.2]⟩
  have hfix : ∀ e : F × (Fin 1 → ℝ), (e, a) ∈ K → e.2 0 ≤ δ / 2 ∨ 1 - δ / 2 ≤ e.2 0 →
      θ e = e := fun e he h ↦ by
    have hsrc := (hgoodA e he).1
    have heb : (e, b) ∈ S := hends e a b (hband e he.2 h) he.1
    show (Θ (e, (a, b))).1 = e
    rw [hval _ hsrc he.1]
    refine hr.2.2.2 _ ?_ heb
    have := (hdom' _ hsrc).2
    rwa [hr.2.2.2 _ (hdom' _ hsrc).1 he.1] at this
  refine ⟨θ, δ / 2, half_pos hδ, fun e he ↦ (hΘs.1 (e, (a, b)) he).contDiffWithinAt,
    fun e he ↦ (hΘs'.1 (e, (a, b)) he).contDiffWithinAt,
    fun e he ↦ (hgoodA e he).1, subset_antisymm ?_ fun y hy ↦ ?_, fun e he h ↦ hfix e he h,
    fun e he h ↦ ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨hsrc, -, hmid⟩ := hgoodA e he
    refine ⟨himage ⟨(e, (a, b)), ⟨he.1, hsrc⟩, rfl⟩, ?_⟩
    by_cases h : e.2 0 ≤ δ / 2 ∨ 1 - δ / 2 ≤ e.2 0
    · rw [hfix e he h]
      exact he.2
    · exact Ioo_subset_Icc_self (hmid ⟨by linarith [not_le.1 fun h' ↦ h (.inl h')],
        by linarith [not_le.1 fun h' ↦ h (.inr h')]⟩).1
  · by_cases h : y.2 0 ≤ δ / 2 ∨ 1 - δ / 2 ≤ y.2 0
    · have hya : (y, a) ∈ K := ⟨hends y b a (hband y hy.2 h) hy.1, hy.2⟩
      exact ⟨y, hya, hfix y hya h⟩
    · obtain ⟨-, himg, hmid⟩ := hgoodB y hy
      obtain ⟨⟨x, c⟩, ⟨hxS, hxsrc⟩, hx⟩ := himg hy.1
      obtain rfl : c = (a, b) := by simpa [happly] using congrArg Prod.snd hx
      have hsymm : Θ.symm (y, (a, b)) = (x, (a, b)) := by rw [← hx, Θ.left_inv hxsrc]
      refine ⟨x, ⟨hxS, ?_⟩, congrArg Prod.fst hx⟩
      have h' := (hmid ⟨by linarith [not_le.1 fun h' ↦ h (.inl h')],
        by linarith [not_le.1 fun h' ↦ h (.inr h')]⟩).2
      rw [hsymm] at h'
      exact Ioo_subset_Icc_self h'
  · have hea : (e, a) ∈ K := ⟨hends e b a (hband e he.2 h) he.1, he.2⟩
    exact (congrArg θ.symm (hfix e hea h)).symm.trans (θ.left_inv (hgoodA e hea).1)

/-- All members of a family with compact slab and common ends over a connected space of parameters
have diffeomorphic slabs. -/
theorem IsFibrewiseSubmanifold.areSlabDiffeomorphic [PreconnectedSpace P]
    {S : Set ((F × (Fin 1 → ℝ)) × P)} (hS : IsFibrewiseSubmanifold n S)
    (hK : IsCompact (S ∩ {q | q.1.2 0 ∈ Icc (0 : ℝ) 1})) {δ : ℝ} (hδ : 0 < δ)
    (hends : ∀ (e : F × (Fin 1 → ℝ)) (s s' : P),
      e.2 0 ∈ Ioo (-δ) δ ∪ Ioo (1 - δ) (1 + δ) → (e, s) ∈ S → (e, s') ∈ S) (a b : P) :
    AreSlabDiffeomorphic {e | (e, a) ∈ S} {e | (e, b) ∈ S} := by
  obtain ⟨ε, hε, h⟩ := hS.exists_pos_areSlabDiffeomorphic hK hδ hends
  exact @PreconnectedSpace.induction₂ _ _ _
    (fun a b ↦ AreSlabDiffeomorphic {e | (e, a) ∈ S} {e | (e, b) ∈ S})
    ⟨fun _ _ ↦ AreSlabDiffeomorphic.symm⟩
    (fun x ↦ by
      filter_upwards [Metric.ball_mem_nhds x hε] with y hy
      exact h x y (by rwa [dist_comm]))
    ⟨fun _ _ _ ↦ AreSlabDiffeomorphic.trans⟩ a b

end Canon.Bordism
