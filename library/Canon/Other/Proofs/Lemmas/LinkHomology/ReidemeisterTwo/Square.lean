import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Differential

/-!
# The bracket at a second Reidemeister move as a cancellable square

The four resolutions of the two new crossings cut the bracket into four parts, and tensoring with
`1` on the small circle and its counterpart for `x` make it a cancellable square.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

variable {R : Type*} [CommRing R] {η τ : R}

theorem linearMap_ext_single {D : UnorientedDiagram} {M : Type*} [AddCommGroup M] [Module R M]
    {T T' : (KhovanovGenerator D → R) →ₗ[R] M}
    (h : ∀ g, T (Pi.single g 1) = T' (Pi.single g 1)) : T = T' :=
  LinearMap.ext fun _ => eqOn_supportedChains (P := fun _ => True) (fun g _ => h g)
    fun _ hg => absurd trivial hg

namespace ReidemeisterTwoData

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

variable (R) in
/-- The projection to the part of one resolution of the new crossings. -/
def project (i : Bool × Bool) :
    (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  supportProjection R D'.toUnorientedDiagram fun g => M.resolution g = i

theorem project_apply (i : Bool × Bool) (v : KhovanovGenerator D'.toUnorientedDiagram → R)
    (g : KhovanovGenerator D'.toUnorientedDiagram) :
    M.project R i v g = if M.resolution g = i then v g else 0 :=
  supportProjection_apply v g

theorem project_single (i : Bool × Bool) (g : KhovanovGenerator D'.toUnorientedDiagram) :
    M.project R i (Pi.single g 1) = if M.resolution g = i then Pi.single g 1 else 0 :=
  supportProjection_single g 1

variable (R) in
open Classical in
/-- Reads off, for each generator of `00`, the value at its lift with `x` on the small circle. -/
noncomputable def retraction :
    (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  Matrix.mulVecLin (Matrix.of fun g k =>
    if M.resolution g = (false, false) ∧ M.IsSmallLift .x g k then 1 else 0)

open Classical in
theorem retraction_single_apply (g k : KhovanovGenerator D'.toUnorientedDiagram) :
    M.retraction R (Pi.single k 1) g =
      if M.resolution g = (false, false) ∧ M.IsSmallLift .x g k then 1 else 0 :=
  mulVecLin_single _ _ _

theorem retraction_apply (v : KhovanovGenerator D'.toUnorientedDiagram → R)
    {g k : KhovanovGenerator D'.toUnorientedDiagram} (hg : M.resolution g = (false, false))
    (hk : M.IsSmallLift .x g k) : M.retraction R v g = v k := by
  classical
  refine apply_eq_of_single ?_ (fun k' hk' => ?_) v
  · rw [M.retraction_single_apply, if_pos ⟨hg, hk⟩]
  · rw [M.retraction_single_apply, if_neg fun h => hk' (h.2.eq hk)]

theorem retraction_apply_eq_zero (v : KhovanovGenerator D'.toUnorientedDiagram → R)
    {g : KhovanovGenerator D'.toUnorientedDiagram} (hg : M.resolution g ≠ (false, false)) :
    M.retraction R v g = 0 := by
  classical
  refine apply_eq_zero_of_single (fun k => ?_) v
  rw [M.retraction_single_apply, if_neg fun h => hg h.1]

theorem onSmallCircle_single_eq_zero (ℓ : KhovanovLabel)
    {g : KhovanovGenerator D'.toUnorientedDiagram} (hg : M.resolution g ≠ (true, true)) :
    M.onSmallCircle R ℓ (Pi.single g 1) = 0 := by
  funext k
  rw [onSmallCircle, adjoinCircle, mulVecLin_single, if_neg, Pi.zero_apply]
  exact fun h => hg ((M.inter_eq_resolved_iff g _).1 (by rw [M.resolved_tt]; exact h.1))

variable (hD' : D'.IsPlanar)
include hD'

theorem exists_onSmallCircle_single (ℓ : KhovanovLabel)
    {g : KhovanovGenerator D'.toUnorientedDiagram} (hg : M.resolution g = (true, true)) :
    ∃ k, M.IsSmallLift ℓ g k ∧ M.onSmallCircle R ℓ (Pi.single g 1) = Pi.single k 1 := by
  obtain ⟨k, hk, hT⟩ := M.exists_isSmallLift (R := R) hD' ℓ g (Or.inr hg)
  rw [hg, M.resolved_tt] at hT
  exact ⟨k, hk, hT⟩

theorem onSmallCircle_apply (v : KhovanovGenerator D'.toUnorientedDiagram → R)
    {ℓ : KhovanovLabel} {g k : KhovanovGenerator D'.toUnorientedDiagram}
    (hg : M.resolution g = (true, true)) (hk : M.IsSmallLift ℓ g k) :
    M.onSmallCircle R ℓ v k = v g := by
  refine apply_eq_of_single ?_ (fun g' hg' => ?_) v
  · obtain ⟨k', hk', hT⟩ := M.exists_onSmallCircle_single (R := R) hD' ℓ hg
    rw [hT, hk'.eq hk, Pi.single_eq_same]
  · by_cases h' : M.resolution g' = (true, true)
    · obtain ⟨k', hk', hT⟩ := M.exists_onSmallCircle_single (R := R) hD' ℓ h'
      rw [hT, Pi.single_eq_of_ne]
      rintro rfl
      exact hg' (hk'.eq_left hk (Or.inr h') (hg.trans h'.symm))
    · rw [M.onSmallCircle_single_eq_zero ℓ h', Pi.zero_apply]

theorem onSmallCircle_apply_eq_zero (v : KhovanovGenerator D'.toUnorientedDiagram → R)
    {ℓ : KhovanovLabel} {k : KhovanovGenerator D'.toUnorientedDiagram}
    (hk : ¬(M.resolution k = (true, false) ∧
      k.label (markedCircle (.inl (M.crossingA, M.s)) k.state) = ℓ)) :
    M.onSmallCircle R ℓ v k = 0 := by
  refine apply_eq_zero_of_single (fun g => ?_) v
  by_cases hg : M.resolution g = (true, true)
  · obtain ⟨k', hk', hT⟩ := M.exists_onSmallCircle_single (R := R) hD' ℓ hg
    rw [hT, Pi.single_eq_of_ne]
    rintro rfl
    exact hk ⟨hk'.resolution_eq, hk'.label_small⟩
  · rw [M.onSmallCircle_single_eq_zero ℓ hg, Pi.zero_apply]

/-- The bracket at a second Reidemeister move is a cancellable square. -/
theorem isCancellableSquare :
    IsCancellableSquare (bracketDifferential R D'.toUnorientedDiagram η τ)
      (M.onSmallCircle R .one) (M.retraction R) (M.project R) where
  d_d v := congr($(bracketDifferential_comp_self η τ hD') v)
  pr_pr i j v := by
    funext g
    by_cases hij : i = j
    · subst hij
      simp only [if_true, project_apply]
      split_ifs <;> rfl
    · simp only [if_neg hij, project_apply, Pi.zero_apply]
      split_ifs with h₁ h₂
      · exact absurd (h₁.symm.trans h₂) hij
      · rfl
      · rfl
  pr_sum v := by
    funext g
    simp only [Pi.add_apply, project_apply]
    obtain ⟨a, b⟩ := M.resolution g
    cases a <;> cases b <;> simp
  pr_d_pr i j hij v := by
    suffices h : M.project R j ∘ₗ bracketDifferential R D'.toUnorientedDiagram η τ ∘ₗ M.project R i
        = 0 from congr($h v)
    refine linearMap_ext_single fun g => funext fun k => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, project_single]
    split_ifs with hg
    · rw [project_apply]
      split_ifs with hk
      · rw [bracketDifferential_single]
        by_contra hne
        exact hij (hg ▸ hk ▸ M.resolution_le_of_differentialCoeff_ne_zero hne)
      · rfl
    · rw [map_zero, map_zero, Pi.zero_apply]
  pr_u v := by
    funext k
    rw [project_apply]
    split_ifs with h
    · rfl
    · exact (M.onSmallCircle_apply_eq_zero hD' v fun hk => h hk.1).symm
  u_pr v := by
    funext k
    by_cases hk : M.resolution k = (true, false) ∧
        k.label (markedCircle (.inl (M.crossingA, M.s)) k.state) = .one
    · obtain ⟨g, hg, hgk⟩ := M.exists_isSmallLift_of_resolution hD' (Or.inr rfl) k hk.1
      rw [hk.2] at hgk
      rw [M.onSmallCircle_apply hD' _ hg hgk, M.onSmallCircle_apply hD' _ hg hgk, project_apply,
        if_pos hg]
    · rw [M.onSmallCircle_apply_eq_zero hD' _ hk, M.onSmallCircle_apply_eq_zero hD' _ hk]
  d_u₁₁ v := by
    suffices h : M.project R (true, true) ∘ₗ bracketDifferential R D'.toUnorientedDiagram η τ ∘ₗ
        M.onSmallCircle R .one = M.project R (true, true) from congr($h v)
    refine linearMap_ext_single fun g => ?_
    simp only [LinearMap.comp_apply, project_single]
    split_ifs with hg
    · obtain ⟨k, hk, hT⟩ := M.exists_onSmallCircle_single (R := R) hD' .one hg
      funext m
      rw [hT, project_apply]
      split_ifs with hm
      · rw [bracketDifferential_single, M.differentialCoeff_lift_one hD' hg hk hm, Pi.single_apply]
      · rw [Pi.single_eq_of_ne]
        rintro rfl
        exact hm hg
    · rw [M.onSmallCircle_single_eq_zero _ hg, map_zero, map_zero]
  d_u₁₀ v := by
    suffices h : M.project R (true, false) ∘ₗ bracketDifferential R D'.toUnorientedDiagram η τ ∘ₗ
        M.onSmallCircle R .one = -(M.onSmallCircle R .one ∘ₗ
          bracketDifferential R D'.toUnorientedDiagram η τ ∘ₗ M.project R (true, true))
      from congr($h v)
    refine linearMap_ext_single fun g => ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, project_single]
    split_ifs with hg
    · obtain ⟨k, hk, hT⟩ := M.exists_onSmallCircle_single (R := R) hD' .one hg
      funext k₁
      rw [hT, project_apply, Pi.neg_apply]
      split_ifs with hk₁
      · obtain ⟨g₁, hg₁, hgk₁⟩ := M.exists_isSmallLift_of_resolution hD' (Or.inr rfl) k₁ hk₁
        rw [bracketDifferential_single,
          M.differentialCoeff_lift_lift hD' hg hk hg₁ hgk₁]
        split_ifs with hl
        · rw [hl] at hgk₁
          rw [M.onSmallCircle_apply hD' _ hg₁ hgk₁, bracketDifferential_single]
        · rw [M.onSmallCircle_apply_eq_zero hD' _ fun h => hl h.2]
      · rw [M.onSmallCircle_apply_eq_zero hD' _ fun h => hk₁ h.1, neg_zero]
    · rw [M.onSmallCircle_single_eq_zero _ hg, map_zero, map_zero, map_zero, neg_zero]
  pr_r v := by
    funext g
    rw [project_apply]
    split_ifs with h
    · rfl
    · exact (M.retraction_apply_eq_zero v h).symm
  r_pr v := by
    funext g
    by_cases hg : M.resolution g = (false, false)
    · obtain ⟨k, hk, -⟩ := M.exists_isSmallLift (R := R) hD' .x g (Or.inl hg)
      rw [M.retraction_apply _ hg hk, M.retraction_apply _ hg hk, project_apply,
        if_pos hk.resolution_eq]
    · rw [M.retraction_apply_eq_zero _ hg, M.retraction_apply_eq_zero _ hg]
  r_d v := by
    suffices h : M.retraction R ∘ₗ M.project R (true, false) ∘ₗ
        bracketDifferential R D'.toUnorientedDiagram η τ ∘ₗ M.project R (false, false) =
          M.project R (false, false) from congr($h v)
    refine linearMap_ext_single fun g => ?_
    simp only [LinearMap.comp_apply, project_single]
    split_ifs with hg
    · funext h
      by_cases hh : M.resolution h = (false, false)
      · obtain ⟨k, hk, -⟩ := M.exists_isSmallLift (R := R) hD' .x h (Or.inl hh)
        classical
        rw [M.retraction_apply _ hh hk, project_apply, if_pos hk.resolution_eq,
          bracketDifferential_single, M.differentialCoeff_lift_x hD' hg hh hk, Pi.single_apply]
        exact if_congr eq_comm rfl rfl
      · rw [M.retraction_apply_eq_zero _ hh, Pi.single_eq_of_ne]
        rintro rfl
        exact hh hg
    · simp
  r_u v := by
    funext g
    by_cases hg : M.resolution g = (false, false)
    · obtain ⟨k, hk, -⟩ := M.exists_isSmallLift (R := R) hD' .x g (Or.inl hg)
      rw [M.retraction_apply _ hg hk, M.onSmallCircle_apply_eq_zero hD' _ fun h => by
        rw [hk.label_small] at h
        exact absurd h.2 (by decide)]
      rfl
    · exact M.retraction_apply_eq_zero _ hg
  mem_range_u v hv := by
    classical
    choose L hL _hT using fun g : {g // M.resolution g = (true, true)} =>
      M.exists_onSmallCircle_single (R := R) hD' .one g.2
    refine ⟨fun g => if h : M.resolution g = (true, true) then v (L ⟨g, h⟩) else 0,
      funext fun k => ?_⟩
    rw [project_apply]
    by_cases hk : M.resolution k = (true, false)
    · rw [if_pos hk]
      by_cases hl : k.label (markedCircle (.inl (M.crossingA, M.s)) k.state) = .one
      · obtain ⟨g, hg, hgk⟩ := M.exists_isSmallLift_of_resolution hD' (Or.inr rfl) k hk
        rw [hl] at hgk
        rw [M.onSmallCircle_apply hD' _ hg hgk, dif_pos hg, (hL ⟨g, hg⟩).eq hgk]
      · obtain ⟨g, hg, hgk⟩ := M.exists_isSmallLift_of_resolution hD' (Or.inl rfl) k hk
        have hx : k.label (markedCircle (.inl (M.crossingA, M.s)) k.state) = .x := by
          cases h : k.label (markedCircle (.inl (M.crossingA, M.s)) k.state)
          · exact absurd h hl
          · rfl
        rw [hx] at hgk
        rw [M.onSmallCircle_apply_eq_zero hD' _ fun h => hl h.2, ← M.retraction_apply v hg hgk, hv,
          Pi.zero_apply]
    · rw [if_neg hk, M.onSmallCircle_apply_eq_zero hD' _ fun h => hk h.1]

theorem raisesBidegree_onSmallCircle_one :
    RaisesBidegree R (M.onSmallCircle R .one) (-1, 0) := fun g => by
  by_cases hg : M.resolution g = (true, true)
  · obtain ⟨k, hk, hT⟩ := M.exists_onSmallCircle_single (R := R) hD' .one hg
    rw [hT]
    obtain ⟨h₁, h₂⟩ := degree_of_differentialCoeff_ne_zero (R := ℤ) hD' (g := k) (g' := g) (by
      rw [M.differentialCoeff_lift_one hD' hg hk hg, if_pos rfl]
      exact one_ne_zero)
    refine single_mem_supportedChains ⟨?_, ?_⟩ 1
    · simp [h₁]
    · simp [h₂]
  · rw [M.onSmallCircle_single_eq_zero _ hg]
    exact Submodule.zero_mem _

/-- Tensoring with `ℓ` on the small circle lowers the height by one and shifts the degree by that
of `ℓ`, less one for the height. -/
theorem raisesBidegree_onSmallCircle (ℓ : KhovanovLabel) :
    RaisesBidegree R (M.onSmallCircle R ℓ) (-1, ℓ.degree - 1) := fun g => by
  classical
  by_cases hg : M.resolution g = (true, true)
  · obtain ⟨k, hk, hT⟩ := M.exists_onSmallCircle_single (R := R) hD' ℓ hg
    obtain ⟨k₁, hk₁, hT₁⟩ := M.exists_onSmallCircle_single (R := R) hD' .one hg
    let C := markedCircle (.inl (M.crossingA, M.s)) k₁.state
    have hu : M.IsSmallLift ℓ g ⟨k₁.state, Function.update k₁.label C ℓ⟩ :=
      ⟨hk₁.resolution_eq, hk₁.sdiff_eq, Function.update_self ..,
        fun q hq => (Function.update_of_ne
          (fun h => hq ((M.markedCircle_small hk₁.mem.1 hk₁.mem.2).1 h)) _ _).trans
          (hk₁.label_eq q hq)⟩
    cases hk.eq hu
    rw [hT]
    obtain ⟨h₁, h₂⟩ := degree_of_differentialCoeff_ne_zero (R := ℤ) hD' (g := k₁) (g' := g) (by
      rw [M.differentialCoeff_lift_one hD' hg hk₁ hg, if_pos rfl]
      exact one_ne_zero)
    refine single_mem_supportedChains ⟨?_, ?_⟩ 1
    · simp only [bracketHeight] at h₁ ⊢
      simp [h₁]
    · have hsum := Finset.sum_update_of_mem (Finset.mem_univ C)
        (fun C => (k₁.label C).degree) ℓ.degree
      have hlab : ∀ C', (Function.update k₁.label C ℓ C').degree =
          Function.update (fun C => (k₁.label C).degree) C ℓ.degree C' := fun C' =>
        Function.apply_update (fun _ => KhovanovLabel.degree) _ _ _ C'
      have hone : (k₁.label C).degree = 1 := by rw [hk₁.label_small]; rfl
      simp only [bracketDegree] at h₂ ⊢
      rw [Finset.sum_congr rfl fun C' _ => hlab C', hsum, h₂,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ C), hone, Finset.sdiff_singleton_eq_erase,
        Prod.snd_add]
      ring
  · rw [M.onSmallCircle_single_eq_zero _ hg]
    exact Submodule.zero_mem _

end ReidemeisterTwoData

end Canon.LinkHomology
