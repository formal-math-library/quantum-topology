import Canon.Other.Proofs.Lemmas.LinkHomology.BracketComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.Kink.Coordinates

/-!
# The differential of a diagram with a curl in coordinates

With `y`, `z` for the parts where the small circle is labelled `1` and `x`, and `w` for the part
where the curl has the `1`-smoothing, the differential is `(y, z, w) ↦ (d y, d z, y + μ z - d w)`,
`μ` being the merge of the small circle labelled `x` into the arc.
-/

namespace Canon

namespace UnorientedDiagram.IsSplitKink

open LinkHomology KhovanovGenerator Matrix

variable {R : Type*} [CommRing R] {D D' : UnorientedDiagram}
  {e : Fin D.numCrossings → Fin D'.numCrossings} {a : Fin D'.numCrossings} {s : Fin 4}

theorem differentialCoeff_lift (h : D'.IsSplitKink D e a s) {hh t : R}
    (g₀ g₁ : KhovanovGenerator D) :
    (∀ m n : KhovanovLabel, differentialCoeff hh t (h.lift g₀ (some m)) (h.lift g₁ (some n)) =
      if m = n then differentialCoeff hh t g₀ g₁ else 0) ∧
    differentialCoeff hh t (h.lift g₀ none) (h.lift g₁ none) = -differentialCoeff hh t g₀ g₁ ∧
    (∀ n, differentialCoeff hh t (h.lift g₀ none) (h.lift g₁ (some n)) = 0) ∧
    differentialCoeff hh t (h.lift g₀ (some .one)) (h.lift g₁ none) =
      if g₀ = g₁ then 1 else 0 := by
  have hn : ∀ g, a ∈ (h.lift g none).state := fun g => (h.mem_state_lift_iff g none).2 rfl
  have hs : ∀ g m, a ∉ (h.lift g (some m)).state := fun g m hm =>
    Option.some_ne_none m ((h.mem_state_lift_iff g (some m)).1 hm)
  refine ⟨fun m n => ?_, ?_, fun n => differentialCoeff_eq_zero (hn _) (hs _ _) hh t, ?_⟩
  · rw [h.differentialCoeff_map (h.lift_spec g₀ _).2 (h.lift_spec g₁ _).2
      (iff_of_false (hs _ _) (hs _ _)), if_neg (hs _ _),
      (curlLabel_eq_some.1 (h.lift_spec g₀ (some m)).1).2,
      (curlLabel_eq_some.1 (h.lift_spec g₁ (some n)).1).2]
  · rw [h.differentialCoeff_map (h.lift_spec g₀ _).2 (h.lift_spec g₁ _).2
      (iff_of_true (hn _) (hn _)), if_pos (hn _)]
  · rw [h.differentialCoeff_curl (hs _ _) (hn _)]
    obtain ⟨ho, hr⟩ := h.lift_spec g₀ (some .one)
    have hr₁ := (h.lift_spec g₁ none).2
    split_ifs with hst hg hg
    · subst hg
      rw [h.edgeCoeff_curl_one hr hr₁ (hs _ _) hst (curlLabel_eq_some.1 ho).2, if_pos rfl]
    · rw [h.edgeCoeff_curl_one hr hr₁ (hs _ _) hst (curlLabel_eq_some.1 ho).2, if_neg hg]
    · subst hg
      refine absurd ?_ hst
      ext c
      by_cases hc : c = a
      · subst hc; simp [hn]
      · obtain ⟨c, rfl⟩ := h.mem_range_iff.2 hc
        simp [← hr₁.1, ← hr.1, hc]
    · rfl

/-- The coordinate of a chain where the curl is smoothed and labelled as `o` says. -/
noncomputable def coord (h : D'.IsSplitKink D e a s) (o : Option KhovanovLabel) :
    (KhovanovGenerator D' → R) →ₗ[R] (KhovanovGenerator D → R) :=
  LinearMap.funLeft R R fun g => h.lift g o

theorem coord_apply (h : D'.IsSplitKink D e a s) (o : Option KhovanovLabel)
    (v : KhovanovGenerator D' → R) (g : KhovanovGenerator D) : h.coord o v g = v (h.lift g o) :=
  rfl

theorem coord_ext (h : D'.IsSplitKink D e a s) {v w : KhovanovGenerator D' → R}
    (H : ∀ o, h.coord o v = h.coord o w) : v = w := funext fun g' => by
  obtain ⟨g, o, rfl⟩ := h.lift_cases g'
  exact congrFun (H o) g

theorem coord_kinkMerged (h : D'.IsSplitKink D e a s) (o : Option KhovanovLabel)
    (v : KhovanovGenerator D → R) :
    h.coord o (kinkMerged R e a s v) = if o = none then v else 0 := by
  ext g
  rw [coord_apply, h.kinkMerged_apply]
  split_ifs <;> rfl

theorem coord_kinkTensor (h : D'.IsSplitKink D e a s) (o : Option KhovanovLabel)
    (ℓ : KhovanovLabel) (v : KhovanovGenerator D → R) :
    h.coord o (kinkTensor R e a s ℓ v) = if o = some ℓ then v else 0 := by
  ext g
  rw [coord_apply, h.kinkTensor_apply]
  split_ifs <;> rfl

theorem sum_option_label {M : Type*} [AddCommMonoid M] (f : Option KhovanovLabel → M) :
    ∑ o, f o = f none + (f (some .one) + f (some .x)) := by
  rw [Fintype.sum_option, show (Finset.univ : Finset KhovanovLabel) = {.one, .x} from rfl,
    Finset.sum_pair (by decide)]

theorem bracketDifferential_apply {E : UnorientedDiagram} {hh t : R} (v : KhovanovGenerator E → R)
    (g' : KhovanovGenerator E) :
    bracketDifferential R E hh t v g' = ∑ g, differentialCoeff hh t g g' * v g :=
  rfl

theorem differential_coord_apply (h : D'.IsSplitKink D e a s) {hh t : R}
    (v : KhovanovGenerator D' → R)
    (g : KhovanovGenerator D) (o : Option KhovanovLabel) :
    h.coord o (bracketDifferential R D' hh t v) g =
      ∑ g₀, (differentialCoeff hh t (h.lift g₀ none) (h.lift g o) * h.coord none v g₀ +
        (differentialCoeff hh t (h.lift g₀ (some .one)) (h.lift g o) *
            h.coord (some .one) v g₀ +
          differentialCoeff hh t (h.lift g₀ (some .x)) (h.lift g o) *
            h.coord (some .x) v g₀)) := by
  rw [coord_apply, bracketDifferential_apply, ← h.coordinates.symm.sum_comp,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun g₀ _ => sum_option_label _

/-- Where the curl has the `0`-smoothing the differential is that of the old diagram. -/
theorem coord_some_differential (h : D'.IsSplitKink D e a s) {hh t : R} (n : KhovanovLabel)
    (v : KhovanovGenerator D' → R) :
    h.coord (some n) (bracketDifferential R D' hh t v) =
      bracketDifferential R D hh t (h.coord (some n) v) := by
  ext g
  rw [h.differential_coord_apply, bracketDifferential_apply]
  refine Finset.sum_congr rfl fun g₀ _ => ?_
  obtain ⟨h1, -, h3, -⟩ := h.differentialCoeff_lift (R := R) g₀ g
  rw [h3, h1, h1]
  cases n <;> simp

/-- The merge of the small circle labelled `x` into the arc, in coordinates. -/
noncomputable def mergeX (h : D'.IsSplitKink D e a s) (hh t : R) :
    (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R) :=
  h.coord none ∘ₗ bracketDifferential R D' hh t ∘ₗ kinkTensor R e a s .x

theorem coord_none_differential (h : D'.IsSplitKink D e a s) {hh t : R}
    (v : KhovanovGenerator D' → R) :
    h.coord none (bracketDifferential R D' hh t v) =
      h.coord (some .one) v + h.mergeX hh t (h.coord (some .x) v) -
        bracketDifferential R D hh t (h.coord none v) := by
  ext g
  rw [Pi.sub_apply, Pi.add_apply]
  simp only [mergeX, LinearMap.comp_apply]
  rw [h.differential_coord_apply, h.differential_coord_apply, bracketDifferential_apply]
  simp only [h.coord_kinkTensor, (h.differentialCoeff_lift (R := R) (hh := hh) (t := t) _ g).2.1,
    (h.differentialCoeff_lift (R := R) (hh := hh) (t := t) _ g).2.2.2, if_true,
    show ¬ (none : Option KhovanovLabel) = some .x from nofun,
    show ¬ (some KhovanovLabel.one = some KhovanovLabel.x) from by simp, if_false, Pi.zero_apply,
    mul_zero, zero_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  ring

/-- The height of a generator in coordinates: one more where the curl has the `1`-smoothing. -/
theorem bracketHeight_lift (h : D'.IsSplitKink D e a s) (g : KhovanovGenerator D)
    (o : Option KhovanovLabel) :
    (h.lift g o).bracketHeight = g.bracketHeight + if o = none then 1 else 0 := by
  have h1 := h.sdiff_singleton (h.lift_spec g o).2
  have h2 := Finset.card_sdiff_add_card_inter (h.lift g o).state {a}
  rw [h1, h.inter_singleton, Finset.card_image_of_injective _ h.e_injective] at h2
  simp only [bracketHeight]
  split_ifs at h2 ⊢ <;> simp at h2 <;> omega

/-- The quantum degree of a generator in coordinates. -/
theorem bracketDegree_lift (h : D'.IsSplitKink D e a s) (g : KhovanovGenerator D)
    (o : Option KhovanovLabel) :
    (h.lift g o).bracketDegree =
      g.bracketDegree + o.elim 1 KhovanovLabel.degree := by
  classical
  obtain ⟨ho, hr⟩ := h.lift_spec g o
  obtain ⟨hB, hC⟩ := h.restrictsTo_iff.1 hr
  have hh := h.bracketHeight_lift g o
  simp only [bracketHeight] at hh
  have key : (∑ C, ((h.lift g o).label C).degree) =
      (∑ C, (g.label C).degree) + o.elim 0 KhovanovLabel.degree := by
    cases o with
    | none =>
      have ha := (h.mem_state_lift_iff g none).2 rfl
      rw [Option.elim_none, add_zero]
      refine ((Function.Bijective.sum_comp
        ⟨h.mapCircle_injective hB, fun C' => ?_⟩ _).symm.trans ?_)
      · rcases h.mapCircle_cases hB C' with ⟨hn, -⟩ | hC'
        exacts [absurd ha hn, hC']
      · exact Finset.sum_congr rfl fun C _ => by rw [← hC]
    | some ℓ =>
      obtain ⟨ha, hsm⟩ := curlLabel_eq_some.1 ho
      have huniv : (Finset.univ : Finset (D'.Circle (h.lift g (some ℓ)).state)) =
          insert (D'.circleThrough _ (a, s))
            (Finset.univ.image (h.mapCircle g.state (h.lift g (some ℓ)).state)) := by
        ext C'
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        rcases h.mapCircle_cases hB C' with ⟨-, hC'⟩ | hC'
        exacts [Or.inl hC', Or.inr hC']
      rw [huniv, Finset.sum_insert (by simpa using h.mapCircle_ne_small hB ha),
        Finset.sum_image fun x _ y _ hxy => h.mapCircle_injective hB hxy, hsm, add_comm,
        Option.elim_some]
      exact congrArg (· + ℓ.degree) (Finset.sum_congr rfl fun C _ => by rw [← hC])
  simp only [bracketDegree, key]
  cases o <;> simp at hh ⊢ <;> omega

theorem mem_resolutionPart_zero (h : D'.IsSplitKink D e a s) (v : KhovanovGenerator D' → R) :
    v ∈ resolutionPart R D' {a} ∅ ↔ h.coord none v = 0 := by
  constructor
  · exact fun hv => funext fun g => hv _ (by simp [h.inter_singleton])
  · intro hv g' hg'
    obtain ⟨g, o, rfl⟩ := h.lift_cases g'
    cases o with
    | none => exact congrFun hv g
    | some ℓ => exact absurd (by simp [h.inter_singleton]) hg'

theorem mem_resolutionPart_one (h : D'.IsSplitKink D e a s) (v : KhovanovGenerator D' → R) :
    v ∈ resolutionPart R D' {a} {a} ↔ ∀ ℓ, h.coord (some ℓ) v = 0 := by
  constructor
  · exact fun hv ℓ => funext fun g => hv _ (by simp [h.inter_singleton,
      (Finset.singleton_ne_empty a).symm])
  · intro hv g' hg'
    obtain ⟨g, o, rfl⟩ := h.lift_cases g'
    cases o with
    | none => exact absurd (by simp [h.inter_singleton]) hg'
    | some ℓ => exact congrFun (hv ℓ) g

theorem mem_bracketChains_iff (h : D'.IsSplitKink D e a s) (v : KhovanovGenerator D' → R)
    (i q : ℤ) :
    v ∈ bracketChains R D' (i, q) ↔
      h.coord none v ∈ bracketChains R D (i - 1, q - 1) ∧
        ∀ ℓ, h.coord (some ℓ) v ∈ bracketChains R D (i, q - ℓ.degree) := by
  constructor
  · refine fun hv => ⟨fun g hg => hv _ ?_, fun ℓ g hg => hv _ ?_⟩ <;>
      · simp only [h.bracketHeight_lift, h.bracketDegree_lift, Option.elim_none, Option.elim_some,
          if_true, reduceCtorEq, if_false] at hg ⊢
        omega
  · rintro ⟨h1, h2⟩ g' hg'
    obtain ⟨g, o, rfl⟩ := h.lift_cases g'
    simp only [h.bracketHeight_lift, h.bracketDegree_lift] at hg'
    cases o with
    | none => exact h1 g (by simp only [if_true, Option.elim_none] at hg'; omega)
    | some ℓ => exact h2 ℓ g (by simp only [reduceCtorEq, if_false, Option.elim_some] at hg'; omega)

theorem coord_differentialComponent (h : D'.IsSplitKink D e a s)
    (v : KhovanovGenerator D' → R) :
    (∀ ℓ, h.coord (some ℓ) (differentialComponent R D' {a} ∅ {a} v) = 0) ∧
      h.coord none (differentialComponent R D' {a} ∅ {a} v) =
        h.coord (some .one) v + h.mergeX (0 : R) 0 (h.coord (some .x) v) := by
  set w := supportProjection R D' (fun g => g.state ∩ {a} = ∅) v with hw
  have hwo : ∀ o, h.coord o w = if o = none then 0 else h.coord o v := fun o => funext fun g => by
    rw [coord_apply, hw, supportProjection, LinearMap.pi_apply]
    cases o <;> simp [h.inter_singleton, coord_apply]
  have happ : ∀ o g, h.coord o (differentialComponent R D' {a} ∅ {a} v) g =
      if o = none then h.coord none (bracketDifferential R D' 0 0 w) g else 0 := fun o g => by
    rw [coord_apply, differentialComponent, LinearMap.comp_apply, LinearMap.comp_apply, ← hw,
      supportProjection, LinearMap.pi_apply]
    cases o <;> simp [h.inter_singleton, coord_apply, (Finset.singleton_ne_empty a).symm]
  refine ⟨fun ℓ => funext fun g => by simp [happ], funext fun g => ?_⟩
  rw [happ, if_pos rfl, h.coord_none_differential, hwo, hwo, hwo]
  simp

theorem differentialComponent_eq_crossing (h : D'.IsSplitKink D e a s) :
    differentialComponent R D' {a} ∅ {a} = crossingDifferential R D' a := by
  refine LinearMap.ext fun v => funext fun g' => ?_
  have hmem : ∀ g : KhovanovGenerator D', g.state ∩ {a} = ∅ ↔ a ∉ g.state := fun g => by
    simp [← Finset.disjoint_iff_inter_eq_empty]
  change (supportProjection R D' (fun g => g.state ∩ {a} = {a})
    (bracketDifferential R D' 0 0 (supportProjection R D' (fun g => g.state ∩ {a} = ∅) v))) g' =
    ∑ g, (if a ∉ g.state ∧ g'.state = insert a g.state then edgeCoeff (0 : R) 0 a g g' else 0) * v g
  by_cases hg' : a ∈ g'.state
  · rw [supportProjection, LinearMap.pi_apply,
      if_pos (Finset.inter_eq_right.2 (Finset.singleton_subset_iff.2 hg')), LinearMap.proj_apply,
      bracketDifferential_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : a ∈ g.state
    · simp [supportProjection, hg]
    · simp [supportProjection, hg, h.differentialCoeff_curl hg hg']
  · have : ¬ g'.state ∩ {a} = {a} := fun he => hg' (Finset.singleton_subset_iff.1
      (Finset.inter_eq_right.1 he))
    rw [supportProjection, LinearMap.pi_apply, if_neg this, LinearMap.zero_apply]
    exact (Finset.sum_eq_zero fun g _ => by
      rw [if_neg fun ⟨_, he⟩ => hg' (he ▸ Finset.mem_insert_self _ _), zero_mul]).symm

/-- On a planar diagram the bracket differential raises the height and keeps the degree. -/
theorem bracketDifferential_mem {E : UnorientedDiagram} (hE : E.IsPlanar) {i q : ℤ}
    {v : KhovanovGenerator E → R} (hv : v ∈ bracketChains R E (i, q)) :
    bracketDifferential R E 0 0 v ∈ bracketChains R E (i + 1, q) := by
  simpa using (raisesBidegree_bracketDifferential hE).map_mem hv

/-- The merge at the curl is a chain map of the bracket without the curl. -/
theorem mergeX_comm (h : D'.IsSplitKink D e a s) {hh t : R} (hD' : D'.IsPlanar)
    (z : KhovanovGenerator D → R) :
    h.mergeX hh t (bracketDifferential R D hh t z) =
      bracketDifferential R D hh t (h.mergeX hh t z) := by
  have hdd := congr($(bracketDifferential_comp_self hh t hD') (kinkTensor R e a s .x z))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
  have := congrArg (h.coord none) hdd
  rw [map_zero, h.coord_none_differential, h.coord_some_differential, h.coord_some_differential,
    h.coord_none_differential] at this
  simp only [h.coord_kinkTensor, reduceCtorEq, if_false, if_true, Option.some.injEq, map_zero,
    zero_add, sub_zero] at this
  exact sub_eq_zero.1 this

/-- The copy in the kernel of the merge of a chain of the diagram without the curl. -/
noncomputable def section₁ (h : D'.IsSplitKink D e a s) (hh t : R) :
    (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R) :=
  kinkTensor R e a s .x - kinkTensor R e a s .one ∘ₗ h.mergeX hh t

/-- The coordinates of the copy in the kernel of the merge. -/
theorem coord_section₁ (h : D'.IsSplitKink D e a s) {hh t : R} (z : KhovanovGenerator D → R) :
    h.coord none (h.section₁ hh t z) = 0 ∧ h.coord (some .one) (h.section₁ hh t z) =
      -h.mergeX hh t z ∧
      h.coord (some .x) (h.section₁ hh t z) = z := by
  simp [section₁, h.coord_kinkTensor]

/-- Taking the copy in the kernel of the merge commutes with the differentials. -/
theorem differential_section₁ (h : D'.IsSplitKink D e a s) {hh t : R} (hD' : D'.IsPlanar)
    (z : KhovanovGenerator D → R) :
    bracketDifferential R D' hh t (h.section₁ hh t z) =
      h.section₁ hh t (bracketDifferential R D hh t z) := by
  obtain ⟨h0, h1, h2⟩ := h.coord_section₁ (hh := hh) (t := t) z
  obtain ⟨k0, k1, k2⟩ := h.coord_section₁ (hh := hh) (t := t) (bracketDifferential R D hh t z)
  refine h.coord_ext fun o => ?_
  rcases o with _ | (_ | _)
  · rw [h.coord_none_differential, h0, h1, h2, k0]; simp
  · rw [h.coord_some_differential, h1, k1, map_neg, h.mergeX_comm hD']
  · rw [h.coord_some_differential, h2, k2]

/-- The chains that the component at the curl kills in the `0`-smoothing are the copies of their
`x`-coordinates. -/
theorem mem_kernel_iff (h : D'.IsSplitKink D e a s) (v : KhovanovGenerator D' → R) :
    v ∈ resolutionPart R D' {a} ∅ ⊓ LinearMap.ker (differentialComponent R D' {a} ∅ {a}) ↔
      v = h.section₁ (0 : R) 0 (h.coord (some .x) v) := by
  obtain ⟨c1, c0⟩ := h.coord_differentialComponent v
  obtain ⟨s0, s1, s2⟩ := h.coord_section₁ (hh := 0) (t := 0) (h.coord (some .x) v)
  rw [Submodule.mem_inf, h.mem_resolutionPart_zero, LinearMap.mem_ker]
  constructor
  · rintro ⟨h0, hk⟩
    have := congrArg (h.coord none) hk
    rw [c0, map_zero] at this
    refine h.coord_ext fun o => ?_
    rcases o with _ | (_ | _)
    · rw [h0, s0]
    · rw [s1, eq_neg_iff_add_eq_zero, this]
    · rw [s2]
  · intro hv
    have e0 := congrArg (h.coord none) hv
    have e1 := congrArg (h.coord (some .one)) hv
    refine ⟨e0.trans s0, h.coord_ext fun o => ?_⟩
    rcases o with _ | ℓ
    · rw [map_zero, c0, e1, s1, neg_add_cancel]
    · rw [map_zero, c1]

/-- The image of a homogeneous map is the sum of its intersections with the graded pieces. -/
theorem iSup_range_inf_eq {E E' : UnorientedDiagram}
    (f : (KhovanovGenerator E → R) →ₗ[R] (KhovanovGenerator E' → R)) (σ : ℤ × ℤ → ℤ × ℤ)
    (hf : ∀ p, ∀ v ∈ bracketChains R E p, f v ∈ bracketChains R E' (σ p))
    {X : Submodule R (KhovanovGenerator E' → R)} (hX : LinearMap.range f ≤ X) :
    LinearMap.range f ≤ ⨆ p, X ⊓ bracketChains R E' p := by
  rw [LinearMap.range_eq_map, ← iSup_bracketChains_eq_top (D := E), Submodule.map_iSup]
  refine iSup_le fun p => le_iSup_of_le (σ p) (le_inf ?_ ?_)
  · exact (LinearMap.map_le_range).trans hX
  · rintro _ ⟨v, hv, rfl⟩
    exact hf p v hv

end UnorientedDiagram.IsSplitKink

end Canon
