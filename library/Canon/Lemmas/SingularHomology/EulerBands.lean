/-
The Euler characteristic of a space made of discs and bands.
-/
import Canon.Lemmas.SingularHomology.EulerCover
import Mathlib.Analysis.Convex.Contractible

/-!
# The Euler characteristic of discs and bands

Let a Hausdorff space be the union of finitely many disjoint closed contractible sets, the discs,
and of finitely many disjoint squares, the bands, each of which meets the discs in two opposite
sides.  Off the middle lines of the bands the space retracts onto the discs, and the open bands
are contractible, with two halves off the middle line.  So the Euler characteristic is the number
of discs less the number of bands.

## Main results

* `AlgebraicTopology.nonempty_homotopyEquiv_of_bands`: the retraction.
* `AlgebraicTopology.eulerCharacteristic_of_bands`: the Euler characteristic.
-/

open Set Topology
open scoped unitInterval ContinuousMap

noncomputable section

universe u

namespace AlgebraicTopology

/-- A set in a compact set `K` is homeomorphic to its image under a map which is continuous and
injective on `K`. -/
theorem nonempty_homeomorph_image_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K S : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hi : InjOn f K) (hS : S ⊆ K) : Nonempty (S ≃ₜ f '' S) := by
  have := isCompact_iff_compactSpace.1 hK
  have h : IsEmbedding fun x : K => f x :=
    (hf.domRestrict.isClosedEmbedding fun x y h => Subtype.ext (hi x.2 y.2 h)).isEmbedding
  exact ⟨(h.comp (IsEmbedding.inclusion hS)).toHomeomorph.trans
    (Homeomorph.setCongr (by ext; simp))⟩

variable {X : Type u} [TopologicalSpace X] [T2Space X] {E : Type*} [Finite E] {A : Set X}
  {β : E → ℝ × ℝ → X}

/-- The push of a number in `[-1, 1]` to the end on its side. -/
private def endPush (s : I) (y : ℝ) : ℝ := ((1 - s) + s / |y|) * y

/-- The push stays in `[-1, 1]`, keeps the numbers off zero, ends at `±1` and fixes `±1`. -/
private theorem endPush_spec (s : I) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (h0 : y ≠ 0) :
    endPush s y ∈ Icc (-1 : ℝ) 1 ∧ endPush s y ≠ 0 ∧ |endPush 1 y| = 1 ∧
      (|y| = 1 → endPush s y = y) := by
  have hn : 0 < |y| := abs_pos.2 h0
  have hs := s.2
  have h1 : |y| ≤ 1 := abs_le.2 hy
  have hc : 0 < (1 - (s : ℝ)) + s / |y| := by
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]
      simpa using h0
    · exact add_pos_of_pos_of_nonneg (by linarith) (div_nonneg hs.1 hn.le)
  refine ⟨abs_le.1 ?_, mul_ne_zero hc.ne' h0, ?_, fun h => ?_⟩
  · rw [endPush, abs_mul, abs_of_pos hc, add_mul, div_mul_cancel₀ _ hn.ne']
    nlinarith [hs.1, hs.2]
  · simp [endPush, abs_mul, hn.ne']
  · simp [endPush, h]

/-- Let a closed set `A` and disjoint bands cover a Hausdorff space, such that the bands meet `A`
in two opposite sides.  Then the complement of the middle lines of the bands retracts onto `A`. -/
theorem nonempty_homotopyEquiv_of_bands (hA : IsClosed A)
    (hβ : ∀ e, ContinuousOn (β e) (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hinj : ∀ e e', ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, β e p = β e' q → e = e' ∧ p = q)
    (hcov : ∀ x, x ∈ A ∨ ∃ e, ∃ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, β e p = x)
    (hend : ∀ e, ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, β e p ∈ A ↔ |p.2| = 1) :
    Nonempty (A ≃ₕ ↥(⋃ e, β e '' (Icc (-1) 1 ×ˢ {0}))ᶜ) := by
  classical
  set Q : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1 with hQdef
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  set U : Set X := (⋃ e, β e '' (Icc (-1) 1 ×ˢ {0}))ᶜ with hU
  have hU0 : ∀ e, ∀ p ∈ Q, β e p ∈ U ↔ p.2 ≠ 0 := fun e p hp => by
    simp only [hU, mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun h h0 => h e ⟨p, ⟨hp.1, h0⟩, rfl⟩, fun h e' ⟨q, hq, he⟩ => ?_⟩
    have hq' : q ∈ Q := ⟨hq.1, by rw [show q.2 = 0 from hq.2]; norm_num⟩
    exact h ((hinj _ _ _ hq' _ hp he).2 ▸ hq.2)
  have hAU : A ⊆ U := fun x hx => by
    simp only [hU, mem_compl_iff, mem_iUnion, not_exists]
    rintro e ⟨q, hq, rfl⟩
    have h0 : q.2 = 0 := hq.2
    have := (hend e q ⟨hq.1, by rw [h0]; norm_num⟩).1 hx
    simp [h0] at this
  -- the deformation
  let F : U × I → X := fun q =>
    if h : ∃ ep : E × (ℝ × ℝ), ep.2 ∈ Q ∧ β ep.1 ep.2 = q.1 then
      β h.choose.1 (h.choose.2.1, endPush q.2 h.choose.2.2) else q.1
  have hFe : ∀ e, ∀ p ∈ Q, ∀ q : U × I, β e p = q.1 → F q = β e (p.1, endPush q.2 p.2) :=
    fun e p hp q hq => by
      have h : ∃ ep : E × (ℝ × ℝ), ep.2 ∈ Q ∧ β ep.1 ep.2 = q.1 := ⟨(e, p), hp, hq⟩
      obtain ⟨h1, h2⟩ := hinj _ _ _ h.choose_spec.1 _ hp (h.choose_spec.2.trans hq.symm)
      simp only [F, dif_pos h]
      rw [h1, h2]
  have hFA : ∀ q : U × I, (q.1 : X) ∈ A → F q = q.1 := fun q hq => by
    by_cases h : ∃ e, ∃ p ∈ Q, β e p = q.1
    · obtain ⟨e, p, hp, he⟩ := h
      have h1 := (hend e p hp).1 (he ▸ hq)
      have h0 : p.2 ≠ 0 := fun h0 => by simp [h0] at h1
      rw [hFe e p hp q he, (endPush_spec q.2 hp.2 h0).2.2.2 h1]
      exact he
    · simp only [F]
      rw [dif_neg]
      exact fun ⟨ep, hep⟩ => h ⟨ep.1, ep.2, hep⟩
  have hemb : ∀ e, IsClosedEmbedding fun p : Q => β e p := fun e => by
    have := isCompact_iff_compactSpace.1 hQ
    exact (hβ e).domRestrict.isClosedEmbedding fun x y h => Subtype.ext (hinj e e x x.2 y y.2 h).2
  have hFc : Continuous F := by
    let P : Option E → Set (U × I) := fun o =>
      o.elim {q | (q.1 : X) ∈ A} fun e => {q | (q.1 : X) ∈ range fun p : Q => β e p}
    have hPcl : ∀ o, IsClosed (P o) := by
      rintro (_ | e)
      · exact hA.preimage (continuous_subtype_val.comp continuous_fst)
      · exact (hemb e).isClosed_range.preimage (continuous_subtype_val.comp continuous_fst)
    refine (locallyFinite_of_finite P).continuous (eq_univ_of_forall fun q => ?_) hPcl ?_
    · rcases hcov q.1 with h | ⟨e, p, hp, he⟩
      · exact mem_iUnion.2 ⟨none, h⟩
      · exact mem_iUnion.2 ⟨some e, ⟨p, hp⟩, he⟩
    rintro (_ | e)
    · exact (continuous_subtype_val.comp continuous_fst).continuousOn.congr fun q hq => hFA q hq
    rw [continuousOn_iff_continuous_domRestrict]
    let h := (hemb e).isEmbedding.toHomeomorph
    let r : P (some e) → Q := fun q => h.symm ⟨q.1.1, q.2⟩
    have hr : ∀ q, β e (r q) = (q.1.1 : X) := fun q =>
      congrArg Subtype.val (h.apply_symm_apply ⟨q.1.1, q.2⟩)
    have hrc : Continuous r := h.symm.continuous.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)
    have hr0 : ∀ q, (r q : ℝ × ℝ).2 ≠ 0 := fun q => (hU0 e _ (r q).2).1 ((hr q).symm ▸ q.1.1.2)
    have hb : Continuous fun q : P (some e) => (r q : ℝ × ℝ) := continuous_subtype_val.comp hrc
    have hs : Continuous fun q : P (some e) => ((q.1.2 : I) : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hp : Continuous fun q : P (some e) =>
        ((r q : ℝ × ℝ).1, endPush q.1.2 (r q : ℝ × ℝ).2) :=
      (continuous_fst.comp hb).prodMk ((((continuous_const.sub hs).add
        (hs.div (continuous_snd.comp hb).abs fun q => abs_ne_zero.2 (hr0 q)))).mul
          (continuous_snd.comp hb))
    exact ((hβ e).comp_continuous hp fun q =>
      ⟨(r q).2.1, (endPush_spec _ (r q).2.2 (hr0 q)).1⟩).congr
        fun q => (hFe e (r q) (r q).2 q.1 (hr q)).symm
  have hFU : ∀ q, F q ∈ U := fun q => by
    rcases hcov q.1 with h | ⟨e, p, hp, he⟩
    · rw [hFA q h]
      exact q.1.2
    · have h := endPush_spec q.2 hp.2 ((hU0 e p hp).1 (he ▸ q.1.2))
      rw [hFe e p hp q he]
      exact (hU0 e (p.1, endPush q.2 p.2) ⟨hp.1, h.1⟩).2 h.2.1
  have hF0 : ∀ x : U, F (x, 0) = x := fun x => by
    rcases hcov x with h | ⟨e, p, hp, he⟩
    · exact hFA (x, 0) h
    · rw [hFe e p hp (x, 0) he]
      simpa [endPush] using he
  have hF1 : ∀ x : U, F (x, 1) ∈ A := fun x => by
    rcases hcov x with h | ⟨e, p, hp, he⟩
    · rw [hFA (x, 1) h]
      exact h
    · have h := endPush_spec 1 hp.2 ((hU0 e p hp).1 (he ▸ x.2))
      rw [hFe e p hp (x, 1) he]
      exact (hend e (p.1, endPush 1 p.2) ⟨hp.1, h.1⟩).2 h.2.2.1
  exact ⟨{
    toFun := ContinuousMap.inclusion hAU
    invFun := ⟨fun x => ⟨F (x, 1), hF1 x⟩,
      (hFc.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
    left_inv := by
      convert ContinuousMap.Homotopic.refl (ContinuousMap.id A)
      ext a
      exact hFA (Set.inclusion hAU a, 1) a.2
    right_inv := ContinuousMap.Homotopic.symm ⟨
      { toFun := fun q => ⟨F (q.2, q.1), hFU _⟩
        continuous_toFun := (hFc.comp (continuous_snd.prodMk continuous_fst)).subtype_mk _
        map_zero_left := fun x => Subtype.ext (hF0 x)
        map_one_left := fun x => rfl }⟩ }⟩

/-- **The Euler characteristic of discs and bands.**  A Hausdorff space is the union of finitely
many disjoint closed contractible sets and of finitely many disjoint bands, which meet these sets
exactly in two opposite sides.  Then its Euler characteristic is the number of the sets less the
number of the bands. -/
theorem eulerCharacteristic_of_bands {V : Type*} [Finite V] {d : V → Set X}
    (hdc : ∀ v, IsClosed (d v)) (hdk : ∀ v, ContractibleSpace (d v))
    (hdd : Pairwise fun v w => Disjoint (d v) (d w))
    (hβ : ∀ e, ContinuousOn (β e) (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hinj : ∀ e e', ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, β e p = β e' q → e = e' ∧ p = q)
    (hcov : ∀ x, x ∈ ⋃ v, d v ∨ ∃ e, ∃ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, β e p = x)
    (hend : ∀ e, ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, β e p ∈ ⋃ v, d v ↔ |p.2| = 1) :
    eulerCharacteristic X = Nat.card V - Nat.card E := by
  set Q : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1 with hQdef
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hA : IsClosed (⋃ v, d v) := isClosed_iUnion_of_finite hdc
  let _ : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  let _ : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  have hdisj : ∀ v w x, x ∈ d v → x ∈ d w → v = w := fun v w x hv hw =>
    by_contra fun h => Set.disjoint_left.1 (hdd h) hv hw
  -- the discs
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_of_bands hA hβ hinj hcov hend
  have hopen : ∀ v, IsOpen (Subtype.val ⁻¹' d v : Set ↥(⋃ v, d v)) := fun v => by
    have h : (Subtype.val ⁻¹' d v : Set ↥(⋃ v, d v)) =
        (⋃ w ∈ {w | w ≠ v}, Subtype.val ⁻¹' d w)ᶜ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun hx w hw hxw => hw (hdisj _ _ _ hxw hx), fun h => ?_⟩
      obtain ⟨w, hw⟩ := mem_iUnion.1 x.2
      by_contra hx
      exact h w (fun hwv => hx (hwv ▸ hw)) hw
    rw [h]
    exact ((Set.toFinite _).isClosed_biUnion fun w _ =>
      (hdc w).preimage continuous_subtype_val).isOpen_compl
  have hcontr : ∀ v, ContractibleSpace (Subtype.val ⁻¹' d v : Set ↥(⋃ v, d v)) := fun v => by
    have := hdk v
    exact (IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
      rw [Subtype.range_coe]
      exact subset_iUnion d v)).contractibleSpace
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_iUnion_of_contractibleSpace
    (fun v => (Subtype.val ⁻¹' d v : Set ↥(⋃ v, d v))) hopen fun v w x => hdisj v w x
  have huniv : ⋃ v, (Subtype.val ⁻¹' d v : Set ↥(⋃ v, d v)) = univ :=
    eq_univ_of_forall fun x => let ⟨v, hv⟩ := mem_iUnion.1 x.2; mem_iUnion.2 ⟨v, hv⟩
  let e₃ := (Homeomorph.Set.univ ↥(⋃ v, d v)).symm.toHomotopyEquiv.trans (huniv ▸ e₂)
  -- open parts of the bands
  have hQi : ∀ e, InjOn (β e) Q := fun e p hp q hq h => (hinj e e p hp q hq h).2
  have hpart : ∀ e (J : Set ℝ), J ⊆ Ioo (-1) 1 → J.Nonempty → Convex ℝ J → IsOpen J →
      IsOpen (β e '' (Icc (-1) 1 ×ˢ J)) ∧ ContractibleSpace (β e '' (Icc (-1) 1 ×ˢ J)) := by
    intro e J hJ hne hconv hop
    have hJQ : Icc (-1) 1 ×ˢ J ⊆ Q := prod_mono subset_rfl (hJ.trans Ioo_subset_Icc_self)
    constructor
    · have h : β e '' (Icc (-1) 1 ×ˢ J) =
          ((⋃ v, d v) ∪ (⋃ e' ∈ {e' | e' ≠ e}, β e' '' Q) ∪
            β e '' (Icc (-1) 1 ×ˢ (Icc (-1) 1 \ J)))ᶜ := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hpQ := hJQ hp
          rintro ((h | h) | ⟨q, hq, h⟩)
          · exact ((hend e p hpQ).1 h).not_lt (abs_lt.2 (hJ hp.2))
          · obtain ⟨e', he', q, hq, h⟩ := mem_iUnion₂.1 h
            exact he' (hinj _ _ _ hq _ hpQ h).1
          · exact hq.2.2 ((hQi e ⟨hq.1, hq.2.1⟩ hpQ h) ▸ hp.2)
        · intro hx
          obtain ⟨e', p, hp, rfl⟩ := (hcov x).resolve_left fun h => hx (Or.inl (Or.inl h))
          obtain rfl : e' = e := by_contra fun h =>
            hx (Or.inl (Or.inr (mem_iUnion₂.2 ⟨e', h, p, hp, rfl⟩)))
          exact ⟨p, ⟨hp.1, by_contra fun h => hx (Or.inr ⟨p, ⟨hp.1, hp.2, h⟩, rfl⟩)⟩, rfl⟩
      rw [h]
      refine ((hA.union ?_).union ?_).isOpen_compl
      · exact (Set.toFinite _).isClosed_biUnion fun e' _ =>
          (hQ.image_of_continuousOn (hβ e')).isClosed
      · exact ((isCompact_Icc.prod (isCompact_Icc.diff hop)).image_of_continuousOn
          ((hβ e).mono (prod_mono subset_rfl sdiff_subset))).isClosed
    · obtain ⟨h⟩ := nonempty_homeomorph_image_of_isCompact hQ (hβ e) (hQi e) hJQ
      have := ((convex_Icc (-1 : ℝ) 1).prod hconv).contractibleSpace
        ((nonempty_Icc.2 (by norm_num)).prod hne)
      exact h.symm.contractibleSpace
  have hband : ∀ {e e' : E} {J J' : Set ℝ} {x}, J ⊆ Ioo (-1) 1 → J' ⊆ Ioo (-1) 1 →
      x ∈ β e '' (Icc (-1) 1 ×ˢ J) → x ∈ β e' '' (Icc (-1) 1 ×ˢ J') →
        e = e' ∧ (J ∩ J').Nonempty := by
    rintro e e' J J' _ hJ hJ' ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    obtain ⟨h1, h2⟩ := hinj _ _ _ ⟨hq.1, Ioo_subset_Icc_self (hJ' hq.2)⟩ _
      ⟨hp.1, Ioo_subset_Icc_self (hJ hp.2)⟩ h
    exact ⟨h1.symm, p.2, hp.2, h2 ▸ hq.2⟩
  have hfull : (Ioo (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have := fun e => (hpart e _ subset_rfl hfull (convex_Ioo _ _) isOpen_Ioo).2
  obtain ⟨e₄⟩ := nonempty_homotopyEquiv_iUnion_of_contractibleSpace
    (fun e => β e '' (Icc (-1) 1 ×ˢ Ioo (-1) 1))
    (fun e => (hpart e _ subset_rfl hfull (convex_Ioo _ _) isOpen_Ioo).1)
    fun e e' x h h' => (hband subset_rfl subset_rfl h h').1
  let half : Bool → Set ℝ := fun b => if b then Ioo 0 1 else Ioo (-1) 0
  have hhalf : ∀ b, half b ⊆ Ioo (-1) 1 ∧ (half b).Nonempty ∧ Convex ℝ (half b) ∧
      IsOpen (half b) := by
    rintro (_ | _)
    · exact ⟨Ioo_subset_Ioo le_rfl zero_le_one, ⟨-1 / 2, by norm_num, by norm_num⟩,
        convex_Ioo _ _, isOpen_Ioo⟩
    · exact ⟨Ioo_subset_Ioo (by norm_num) le_rfl, ⟨1 / 2, by norm_num, by norm_num⟩,
        convex_Ioo _ _, isOpen_Ioo⟩
  have hh := fun b e => hpart e _ (hhalf b).1 (hhalf b).2.1 (hhalf b).2.2.1 (hhalf b).2.2.2
  have := fun x : E × Bool => (hh x.2 x.1).2
  obtain ⟨e₅⟩ := nonempty_homotopyEquiv_iUnion_of_contractibleSpace
    (fun x : E × Bool => β x.1 '' (Icc (-1) 1 ×ˢ half x.2)) (fun x => (hh x.2 x.1).1)
    fun x y z h h' => by
      obtain ⟨h1, t, h2, h3⟩ := hband (hhalf x.2).1 (hhalf y.2).1 h h'
      refine Prod.ext h1 ?_
      rcases x with ⟨_, _ | _⟩ <;> rcases y with ⟨_, _ | _⟩
      · rfl
      · exact absurd h3.1 h2.2.not_gt
      · exact absurd h2.1 h3.2.not_gt
      · rfl
  have hzero : {(0 : ℝ)} ⊆ Ioo (-1) 1 := singleton_subset_iff.2 (by norm_num)
  have hinter : (⋃ e, β e '' (Icc (-1) 1 ×ˢ {0}))ᶜ ∩ ⋃ e, β e '' (Icc (-1) 1 ×ˢ Ioo (-1) 1) =
      ⋃ x : E × Bool, β x.1 '' (Icc (-1) 1 ×ˢ half x.2) := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 hx'
      rcases lt_trichotomy p.2 0 with h | h | h
      · exact mem_iUnion.2 ⟨(e, false), p, ⟨hp.1, hp.2.1, h⟩, rfl⟩
      · exact (hx (mem_iUnion.2 ⟨e, p, ⟨hp.1, h⟩, rfl⟩)).elim
      · exact mem_iUnion.2 ⟨(e, true), p, ⟨hp.1, h, hp.2.2⟩, rfl⟩
    · intro hx
      obtain ⟨⟨e, b⟩, hx⟩ := mem_iUnion.1 hx
      refine ⟨fun h => ?_, mem_iUnion.2 ⟨e, image_mono (prod_mono subset_rfl (hhalf b).1) hx⟩⟩
      obtain ⟨e', h⟩ := mem_iUnion.1 h
      obtain ⟨-, t, ht, h0⟩ := hband (hhalf b).1 hzero hx h
      obtain rfl : t = 0 := h0
      cases b
      exacts [ht.2.ne rfl, ht.1.ne rfl]
  have hcover : (⋃ e, β e '' (Icc (-1) 1 ×ˢ {0}))ᶜ ∪ ⋃ e, β e '' (Icc (-1) 1 ×ˢ Ioo (-1) 1) =
      univ := by
    refine eq_univ_of_forall fun x => (em (x ∈ ⋃ e, β e '' (Icc (-1) 1 ×ˢ {0}))).symm.imp id ?_
    exact fun h => iUnion_mono (fun e => image_mono (prod_mono subset_rfl hzero)) h
  have hopenU : IsOpen (⋃ e, β e '' (Icc (-1) 1 ×ˢ {0}))ᶜ :=
    (isClosed_iUnion_of_finite fun e =>
      ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn ((hβ e).mono
        (prod_mono subset_rfl (hzero.trans Ioo_subset_Icc_self)))).isClosed).isOpen_compl
  have hopenW : IsOpen (⋃ e, β e '' (Icc (-1) 1 ×ˢ Ioo (-1) 1)) :=
    isOpen_iUnion fun e => (hpart e _ subset_rfl hfull (convex_Ioo _ _) isOpen_Ioo).1
  rw [eulerCharacteristic_eq_of_cover _ _ (by rw [hopenU.interior_eq, hopenW.interior_eq, hcover])
    (e₁.symm.trans e₃) e₄ (hinter ▸ e₅), Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool]
  push_cast
  ring

/-- The same count for a subset of a Hausdorff space. -/
theorem eulerCharacteristic_of_bands_subset {V : Type*} [Finite V] {F : Set X} {d : V → Set X}
    (hdc : ∀ v, IsClosed (d v)) (hdk : ∀ v, ContractibleSpace (d v))
    (hdd : Pairwise fun v w => Disjoint (d v) (d w))
    (hβ : ∀ e, ContinuousOn (β e) (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hinj : ∀ e e', ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, β e p = β e' q → e = e' ∧ p = q)
    (hF : F = (⋃ v, d v) ∪ ⋃ e, β e '' (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hend : ∀ e, ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, β e p ∈ ⋃ v, d v ↔ |p.2| = 1) :
    eulerCharacteristic F = Nat.card V - Nat.card E := by
  let c : ℝ × ℝ → ℝ × ℝ := fun p => (projIcc (-1 : ℝ) 1 (by norm_num) p.1,
    projIcc (-1 : ℝ) 1 (by norm_num) p.2)
  have hc : ∀ p, c p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p => ⟨Subtype.prop _, Subtype.prop _⟩
  have hcp : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, c p = p := fun p hp => by
    simp only [c, projIcc_of_mem _ hp.1, projIcc_of_mem _ hp.2]
  have hcc : Continuous c :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hdF : ∀ v, d v ⊆ F := fun v => hF ▸ (subset_iUnion d v).trans subset_union_left
  have hmem : ∀ e p, β e (c p) ∈ F := fun e p => hF ▸ Or.inr (mem_iUnion.2 ⟨e, _, hc p, rfl⟩)
  refine eulerCharacteristic_of_bands (d := fun v => Subtype.val ⁻¹' d v)
    (β := fun e p => ⟨β e (c p), hmem e p⟩) (fun v => (hdc v).preimage continuous_subtype_val)
    (fun v => ?_) (fun v w h => (hdd h).preimage _)
    (fun e => (((hβ e).comp_continuous hcc hc).subtype_mk _).continuousOn) ?_ ?_ ?_
  · have := hdk v
    exact (IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (by rw [Subtype.range_coe]; exact hdF v)).contractibleSpace
  · intro e e' p hp q hq h
    have h' := congrArg Subtype.val h
    simp only [hcp p hp, hcp q hq] at h'
    exact hinj _ _ _ hp _ hq h'
  · rintro ⟨x, hx⟩
    rcases hF.le hx with h | h
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨v, hv⟩)
    · obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 h
      exact Or.inr ⟨e, p, hp, Subtype.ext (congrArg (β e) (hcp p hp))⟩
  · intro e p hp
    rw [← hend e p hp, ← preimage_iUnion, mem_preimage]
    simp only [hcp p hp]

end AlgebraicTopology
