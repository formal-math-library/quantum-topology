import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic

/-!
# Absorbing motions of the boundary in a collar

Let a compact space have a collar of a closed set. A homeomorphism that fixes the set is moved
relative to it to one that is the identity near it, by pushing the space into itself along the
collar, and the same push carries the space off the set. An isotopy between the identity and a
homeomorphism fixing the set becomes relative to the set when the loop of homeomorphisms it leaves
on the set contracts.

Route: Alexander's trick along the collar; no uniqueness of collars is used.

## Main results

* `Canon.IsIsotopicToIdRel.of_bijective`: continuous families of bijections give isotopies.
* `Canon.exists_squeeze_collar`: the space squeezed off the lower quarter of a collar.
* `Canon.exists_pushOff_collar`: the space pushed off the set.
* `Canon.exists_isIsotopicToIdRel_eqOn_nhds`: a homeomorphism made the identity near the set.
* `Canon.exists_levelHomeomorph_collar`: motions of the set extended over the space.
* `Canon.isIsotopicToIdRel_of_loop`: a contractible loop on the set absorbed.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Set M}

/-- A continuous family of bijections from the identity fixing a set is an isotopy relative to
it. -/
theorem IsIsotopicToIdRel.of_bijective {f : M ≃ₜ M} (Φ : I → M → M)
    (hc : Continuous fun p : I × M => Φ p.1 p.2) (hb : ∀ t, Bijective (Φ t))
    (h0 : ∀ x, Φ 0 x = x) (h1 : ∀ x, Φ 1 x = f x) (hA : ∀ t, ∀ x ∈ A, Φ t x = x) :
    IsIsotopicToIdRel A f := by
  have hbij : Bijective fun p : I × M => (p.1, Φ p.1 p.2) := by
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨ht, hx⟩ := Prod.mk.inj h
      exact Prod.ext ht ((hb q.1).1 (by rwa [ht] at hx))
    · obtain ⟨x, hx⟩ := (hb p.1).2 p.2
      exact ⟨(p.1, x), Prod.ext rfl hx⟩
  exact ⟨(show Continuous (Equiv.ofBijective _ hbij) from
      continuous_fst.prodMk hc).homeoOfEquivCompactToT2, fun _ => rfl,
    fun x => Prod.ext rfl (h0 x), fun x => Prod.ext rfl (h1 x),
    fun t x hx => Prod.ext rfl (hA t x hx)⟩

omit [T2Space M] in
/-- A compact manifold has a collar of its boundary, which meets the boundary at the foot only. -/
theorem IsTopologicalManifoldWithBoundary.exists_boundaryCollar {n : ℕ} [NeZero n]
    (h : IsTopologicalManifoldWithBoundary n M) :
    ∃ c : manifoldBoundary n M × Ico (0 : ℝ) 1 → M, IsOpenEmbedding c ∧
      (∀ x, c (x, ⟨0, left_mem_Ico.2 one_pos⟩) = x) ∧
      ∀ q, c q ∈ manifoldBoundary n M → (q.2 : ℝ) = 0 := by
  obtain ⟨U, c, -, hU, hc, hc0, hcb, -⟩ := h.exists_collar isCompact_univ
  obtain rfl : U = univ := eq_univ_of_forall fun x => hU x (mem_univ _)
  let e := (Homeomorph.Set.univ (manifoldBoundary n M)).symm.prodCongr
    (Homeomorph.refl (Ico (0 : ℝ) 1))
  exact ⟨c ∘ e, hc.comp e.isOpenEmbedding, fun x => hc0 ⟨x, trivial⟩,
    fun q hq => hcb (e q) hq⟩

variable {c : A × Ico (0 : ℝ) 1 → M}

open scoped Classical in
/-- The map of the space given in the collar by `K` and the identity off the collar. -/
private def collarMap (c : A × Ico (0 : ℝ) 1 → M)
    (K : I → A × Ico (0 : ℝ) 1 → A × Ico (0 : ℝ) 1) (t : I) (x : M) : M :=
  if h : x ∈ range c then c (K t h.choose) else x

omit [CompactSpace M] [T2Space M] in
private theorem collarMap_apply (hc : IsOpenEmbedding c)
    (K : I → A × Ico (0 : ℝ) 1 → A × Ico (0 : ℝ) 1) (t : I) (q : A × Ico (0 : ℝ) 1) :
    collarMap c K t (c q) = c (K t q) := by
  rw [collarMap, dif_pos ⟨q, rfl⟩, hc.injective (mem_range_self (f := c) q).choose_spec]

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
private theorem collarMap_of_notMem {K : I → A × Ico (0 : ℝ) 1 → A × Ico (0 : ℝ) 1} (t : I)
    {x : M} (hx : x ∉ range c) : collarMap c K t x = x :=
  dif_neg hx

/-- A self map of the collar that is the identity from half way up extends continuously. -/
private theorem continuous_collarMap (hA : IsClosed A) (hc : IsOpenEmbedding c)
    {K : I → A × Ico (0 : ℝ) 1 → A × Ico (0 : ℝ) 1}
    (hK : Continuous fun p : I × (A × Ico (0 : ℝ) 1) => K p.1 p.2)
    (hid : ∀ t q, (1 / 2 : ℝ) ≤ q.2 → K t q = q) :
    Continuous fun p : I × M => collarMap c K p.1 p.2 := by
  have := isCompact_iff_compactSpace.1 hA.isCompact
  have hL : IsClosed (c '' (univ ×ˢ (Subtype.val ⁻¹' Icc (0 : ℝ) (1 / 2)))) := by
    refine ((isCompact_univ.prod ?_).image hc.continuous).isClosed
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    rw [Subtype.image_preimage_coe,
      inter_eq_right.2 (Icc_subset_Ico_right (by norm_num))]
    exact isCompact_Icc
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 ∈ range c
  · let e := hc.isEmbedding.toHomeomorph
    have hco : ContinuousOn (fun p : I × M => collarMap c K p.1 p.2) (univ ×ˢ range c) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hc.continuous.comp (hK.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (e.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk
          fun p => p.2.2))))).congr fun q => ?_
      obtain ⟨⟨t, x⟩, -, a, ha⟩ := q
      change c a = x at ha
      subst ha
      show c (K t (e.symm ⟨c a, _⟩)) = collarMap c K t (c a)
      rw [collarMap_apply hc, show e.symm ⟨c a, _⟩ = a from e.symm_apply_apply a]
    exact hco.continuousAt ((isOpen_univ.prod hc.isOpen_range).mem_nhds ⟨trivial, hp⟩)
  · refine continuousAt_snd.congr (Filter.eventually_of_mem
      ((hL.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hp (image_subset_range _ _ h))
      fun q hq => ?_)
    by_cases hq' : q.2 ∈ range c
    · obtain ⟨a, ha⟩ := hq'
      show q.2 = collarMap c K q.1 q.2
      rw [← ha, collarMap_apply hc, hid _ _ ?_]
      exact not_lt.1 fun h => hq ⟨a, ⟨trivial, a.2.2.1, h.le⟩, ha⟩
    · exact (collarMap_of_notMem q.1 hq').symm

/-- The height in the collar after the push by `s`. -/
private def pushHeight (s : I) (r : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨(r : ℝ) + (s : ℝ) / 4 * max 0 (1 - 2 * (r : ℝ)), add_nonneg r.2.1
    (mul_nonneg (div_nonneg s.2.1 (by norm_num)) (le_max_left _ _)), by
    rcases le_total (1 - 2 * (r : ℝ)) 0 with h | h
    · rw [max_eq_left h, mul_zero, add_zero]; exact r.2.2
    · rw [max_eq_right h]; nlinarith [r.2.1, s.2.1, s.2.2]⟩

private theorem strictMono_pushHeight (s : I) :
    StrictMono fun r : Ico (0 : ℝ) 1 => (pushHeight s r : ℝ) := by
  intro a b hab
  have hab' : (a : ℝ) < b := hab
  simp only [pushHeight]
  rcases le_total (1 - 2 * (a : ℝ)) 0 with h | h <;>
    rcases le_total (1 - 2 * (b : ℝ)) 0 with h' | h'
  all_goals simp only [max_eq_left, max_eq_right, h, h']
  all_goals nlinarith [s.2.1, s.2.2]

private theorem exists_pushHeight_eq {s : I} {τ : Ico (0 : ℝ) 1} (h : (s : ℝ) / 4 ≤ τ) :
    ∃ r, pushHeight s r = τ := by
  rcases le_total (1 / 2 : ℝ) τ with hτ | hτ
  · refine ⟨τ, Subtype.ext ?_⟩
    show (τ : ℝ) + _ * max 0 _ = τ
    rw [max_eq_left (by linarith), mul_zero, add_zero]
  · have h2 : (0 : ℝ) < 1 - (s : ℝ) / 2 := by linarith [s.2.2]
    have hr : ((τ : ℝ) - s / 4) / (1 - s / 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ h2]; linarith [s.2.1]
    refine ⟨⟨_, div_nonneg (by linarith) h2.le, hr.trans_lt (by norm_num)⟩, Subtype.ext ?_⟩
    show ((τ : ℝ) - s / 4) / (1 - s / 2) + _ * max 0 _ = τ
    rw [max_eq_right (by linarith)]
    have e := div_mul_cancel₀ ((τ : ℝ) - s / 4) h2.ne'
    linarith [e, show ((τ : ℝ) - s / 4) / (1 - s / 2) * (1 - s / 2) =
      ((τ : ℝ) - s / 4) / (1 - s / 2) - s / 2 * (((τ : ℝ) - s / 4) / (1 - s / 2)) by ring,
      show (s : ℝ) / 4 * (1 - 2 * (((τ : ℝ) - s / 4) / (1 - s / 2))) =
      s / 4 - s / 2 * (((τ : ℝ) - s / 4) / (1 - s / 2)) by ring]

/-- The push along the collar. -/
private theorem exists_push (hA : IsClosed A) (hc : IsOpenEmbedding c) :
    ∃ h : I → M → M, Continuous (fun p : I × M => h p.1 p.2) ∧ (∀ s, Injective (h s)) ∧
      (∀ x, h 0 x = x) ∧ (∀ s, ∀ x ∉ range c, h s x = x) ∧
      (∀ s q, h s (c q) = c (q.1, pushHeight s q.2)) ∧
      ∀ s y, y ∉ range (h s) → ∃ q, c q = y ∧ (q.2 : ℝ) < s / 4 := by
  set K : I → A × Ico (0 : ℝ) 1 → A × Ico (0 : ℝ) 1 := fun s q => (q.1, pushHeight s q.2)
  have hKi : ∀ s, Injective (K s) := fun s a b h => Prod.ext (Prod.mk.inj h).1
    ((strictMono_pushHeight s).injective (congrArg Subtype.val (Prod.mk.inj h).2))
  refine ⟨collarMap c K, continuous_collarMap hA hc ?_ fun t q hq => ?_, fun s x y h => ?_,
    fun x => ?_, fun s x hx => ?_, fun s q => collarMap_apply hc K s q, fun s y hy => ?_⟩
  · refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  · refine Prod.ext rfl (Subtype.ext ?_)
    show (q.2 : ℝ) + _ * max 0 _ = q.2
    rw [max_eq_left (by linarith), mul_zero, add_zero]
  · by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      rw [collarMap_apply hc, collarMap_apply hc] at h
      rw [hKi s (hc.injective h)]
    · obtain ⟨a, rfl⟩ := hx
      rw [collarMap_apply hc, collarMap_of_notMem s hy] at h
      exact absurd ⟨_, h⟩ hy
    · obtain ⟨b, rfl⟩ := hy
      rw [collarMap_apply hc, collarMap_of_notMem s hx] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rwa [collarMap_of_notMem s hx, collarMap_of_notMem s hy] at h
  · by_cases hx : x ∈ range c
    · obtain ⟨a, rfl⟩ := hx
      rw [collarMap_apply hc]
      exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [K, pushHeight])))
    · exact collarMap_of_notMem 0 hx
  · exact collarMap_of_notMem s hx
  · by_cases hy' : y ∈ range c
    · obtain ⟨q, rfl⟩ := hy'
      refine ⟨q, rfl, not_le.1 fun hle => ?_⟩
      obtain ⟨r, hr⟩ := exists_pushHeight_eq hle
      exact hy ⟨c (q.1, r), (collarMap_apply hc K s _).trans (by rw [show K s (q.1, r) = q from
        Prod.ext rfl hr])⟩
    · exact absurd ⟨y, collarMap_of_notMem s hy'⟩ hy

/-- A space with a collar of a closed set is pushed off the set by an injective family from the
identity. -/
theorem exists_pushOff_collar (hA : IsClosed A) (hc : IsOpenEmbedding c)
    (hc0 : ∀ x : A, c (x, ⟨0, left_mem_Ico.2 one_pos⟩) = x) (hcA : ∀ q, c q ∈ A → (q.2 : ℝ) = 0) :
    ∃ h : I → M → M, Continuous (fun p : I × M => h p.1 p.2) ∧ (∀ s, Injective (h s)) ∧
      (∀ x, h 0 x = x) ∧ ∀ s, s ≠ 0 → ∀ x, h s x ∉ A := by
  obtain ⟨h, hh, hi, h0, hout, hq, -⟩ := exists_push hA hc
  refine ⟨h, hh, hi, h0, fun s hs x hx => ?_⟩
  by_cases hxc : x ∈ range c
  · obtain ⟨q, rfl⟩ := hxc
    rw [hq] at hx
    have := hcA _ hx
    have hs' : 0 < (s : ℝ) := s.2.1.lt_of_ne fun e => hs (Subtype.ext e.symm)
    have hr : (q.2 : ℝ) + (s : ℝ) / 4 * max 0 (1 - 2 * (q.2 : ℝ)) = 0 := this
    rcases le_total (1 - 2 * (q.2 : ℝ)) 0 with h' | h'
    · rw [max_eq_left h'] at hr; linarith
    · rw [max_eq_right h'] at hr
      nlinarith [mul_nonneg q.2.2.1 (sub_nonneg.2 s.2.2), mul_nonneg q.2.2.1 s.2.1]
  · rw [hout s x hxc] at hx
    exact hxc ⟨_, hc0 ⟨x, hx⟩⟩

/-- A space with a collar is squeezed onto what lies off the lower quarter of the collar, the
collared set going to the quarter level along the fibres. -/
theorem exists_squeeze_collar (hA : IsClosed A) (hc : IsOpenEmbedding c) :
    ∃ h : M → M, IsEmbedding h ∧ (∀ x ∉ range c, h x = x) ∧
      (∀ q, ∃ r : Ico (0 : ℝ) 1, h (c q) = c (q.1, r) ∧ (1 / 4 : ℝ) ≤ r ∧
        ((r : ℝ) = 1 / 4 ↔ (q.2 : ℝ) = 0)) ∧
      ∀ y, y ∈ range h ↔ ∀ q, c q = y → (1 / 4 : ℝ) ≤ q.2 := by
  obtain ⟨h, hh, hi, -, hout, hq, hmiss⟩ := exists_push hA hc
  have hr : ∀ r : Ico (0 : ℝ) 1, (1 / 4 : ℝ) ≤ pushHeight 1 r ∧
      ((pushHeight 1 r : ℝ) = 1 / 4 ↔ (r : ℝ) = 0) := fun r => by
    have h0 : (pushHeight 1 ⟨0, left_mem_Ico.2 one_pos⟩ : ℝ) = 1 / 4 := by simp [pushHeight]
    rw [← h0]
    exact ⟨(strictMono_pushHeight 1).monotone r.2.1,
      ((strictMono_pushHeight 1).injective.eq_iff).trans Subtype.ext_iff⟩
  refine ⟨h 1, ((hh.comp (Continuous.prodMk_right 1)).isClosedEmbedding (hi 1)).isEmbedding,
    hout 1, fun q => ⟨_, hq 1 q, hr q.2⟩, fun y => ⟨?_, fun hy => by_contra fun hn => ?_⟩⟩
  · rintro ⟨x, rfl⟩ q he
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [hq] at he
      rw [hc.injective he]
      exact (hr p.2).1
    · rw [hout 1 x hx] at he
      exact absurd ⟨q, he⟩ hx
  · obtain ⟨q, hq', hlt⟩ := hmiss 1 y hn
    exact (hy q hq').not_gt (by simpa using hlt)

/-- **Absorbing a collar**: a homeomorphism that fixes a collared set is isotopic relative to it to
one that is the identity near it. -/
theorem exists_isIsotopicToIdRel_eqOn_nhds (hA : IsClosed A) (hc : IsOpenEmbedding c)
    (hc0 : ∀ x : A, c (x, ⟨0, left_mem_Ico.2 one_pos⟩) = x) {f : M ≃ₜ M}
    (hf : ∀ x ∈ A, f x = x) :
    ∃ φ : M ≃ₜ M, IsIsotopicToIdRel A φ ∧ ∃ U, IsOpen U ∧ A ⊆ U ∧ ∀ x ∈ U, f (φ x) = x := by
  classical
  obtain ⟨h, hh, hi, h0, hfix, hq, hout⟩ := exists_push hA hc
  let F : I → M → M := fun s y => if e : y ∈ range (h s) then h s (f e.choose) else y
  have hF : ∀ s x, F s (h s x) = h s (f x) := fun s x => by
    simp only [F, dif_pos (mem_range_self (f := h s) x)]
    rw [hi s (mem_range_self (f := h s) x).choose_spec]
  have hFn : ∀ s y, y ∉ range (h s) → F s y = y := fun s y hy => dif_neg hy
  -- the two closed parts
  have := isCompact_iff_compactSpace.1 hA.isCompact
  have hG : IsClosedEmbedding fun p : I × M => (p.1, h p.1 p.2) :=
    (continuous_fst.prodMk hh).isClosedEmbedding fun p q e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      exact Prod.ext e₁ (hi q.1 (by rwa [e₁] at e₂))
  let Q : Set (I × M) := (fun p : I × A × I => (p.1, c (p.2.1, ⟨(p.2.2 : ℝ) * p.1 / 4,
      div_nonneg (mul_nonneg p.2.2.2.1 p.1.2.1) (by norm_num), by
      nlinarith [p.2.2.2.1, p.2.2.2.2, p.1.2.1, p.1.2.2]⟩))) '' univ
  have hQc : IsClosed Q := (isCompact_univ.image (continuous_fst.prodMk (hc.continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk
       (by fun_prop) _))))).isClosed
  have hQF : ∀ p ∈ Q, F p.1 p.2 = p.2 := by
    rintro _ ⟨⟨s, a, u⟩, -, rfl⟩
    set r : Ico (0 : ℝ) 1 := _
    show F s (c (a, r)) = c (a, r)
    by_cases e : c (a, r) ∈ range (h s)
    · obtain ⟨x, hx⟩ := e
      have hxc : x ∈ range c := by
        by_contra hxc
        exact hxc ⟨_, ((hfix s x hxc).symm.trans hx).symm⟩
      obtain ⟨⟨b, τ⟩, rfl⟩ := hxc
      rw [← hx, hF]
      rw [hq] at hx
      obtain ⟨rfl, hτ⟩ := Prod.mk.inj (hc.injective hx)
      have hτ0 : (τ : ℝ) = 0 := le_antisymm (by
        have e : (τ : ℝ) + (s : ℝ) / 4 * max 0 (1 - 2 * (τ : ℝ)) = u * s / 4 :=
          congrArg Subtype.val hτ
        rcases le_total (1 - 2 * (τ : ℝ)) 0 with h' | h'
        · rw [max_eq_left h'] at e; nlinarith [u.2.2, s.2.1, s.2.2]
        · rw [max_eq_right h'] at e
          nlinarith [mul_nonneg s.2.1 (sub_nonneg.2 u.2.2),
            mul_nonneg τ.2.1 (sub_nonneg.2 s.2.2)]) τ.2.1
      obtain rfl : τ = ⟨0, left_mem_Ico.2 one_pos⟩ := Subtype.ext hτ0
      rw [hc0, hf b b.2]
    · exact hFn s _ e
  have hcov : range (fun p : I × M => (p.1, h p.1 p.2)) ∪ Q = univ := by
    refine eq_univ_of_forall fun p => or_iff_not_imp_left.2 fun hp => ?_
    obtain ⟨q, hq', hlt⟩ := hout p.1 p.2 fun ⟨x, e⟩ => hp ⟨(p.1, x), Prod.ext rfl e⟩
    have hs : 0 < (p.1 : ℝ) := by linarith [q.2.2.1]
    refine ⟨(p.1, q.1, ⟨(q.2 : ℝ) * 4 / p.1, div_nonneg (by linarith [q.2.2.1]) hs.le,
      (div_le_one hs).2 (by linarith)⟩), trivial, Prod.ext rfl ?_⟩
    show c (q.1, _) = p.2
    rw [← hq']
    refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
    show (q.2 : ℝ) * 4 / p.1 * p.1 / 4 = q.2
    field_simp
  have hFc : Continuous fun p : I × M => F p.1 p.2 := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_snd.congr hQF) hG.isClosed_range hQc
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((hh.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))).comp
      hG.isEmbedding.toHomeomorph.symm.continuous).congr fun q => ?_
    obtain ⟨_, ⟨⟨s, x⟩, rfl⟩⟩ := q
    show h _ (f _) = F s (h s x)
    rw [show hG.isEmbedding.toHomeomorph.symm ⟨(s, h s x), _⟩ = (s, x) from
      hG.isEmbedding.toHomeomorph.symm_apply_apply (s, x), hF]
  have hFb : ∀ s, Bijective (F s) := fun s => by
    refine ⟨fun y z e => ?_, fun y => ?_⟩
    · by_cases hy : y ∈ range (h s) <;> by_cases hz : z ∈ range (h s)
      · obtain ⟨a, rfl⟩ := hy
        obtain ⟨b, rfl⟩ := hz
        rw [hF, hF] at e
        rw [f.injective (hi s e)]
      · obtain ⟨a, rfl⟩ := hy
        rw [hF, hFn s z hz] at e
        exact absurd ⟨_, e⟩ hz
      · obtain ⟨b, rfl⟩ := hz
        rw [hF, hFn s y hy] at e
        exact absurd ⟨_, e.symm⟩ hy
      · rwa [hFn s y hy, hFn s z hz] at e
    · by_cases hy : y ∈ range (h s)
      · obtain ⟨a, rfl⟩ := hy
        exact ⟨h s (f.symm a), by rw [hF, f.apply_symm_apply]⟩
      · exact ⟨y, hFn s y hy⟩
  have hF0 : ∀ x, F 0 x = f x := fun x => by conv_lhs => rw [← h0 x, hF, h0]
  have hFA : ∀ s, ∀ x ∈ A, F s x = x := fun s x hx =>
    hQF (s, x) ⟨(s, ⟨x, hx⟩, 0), trivial, Prod.ext rfl (by
      show c (⟨x, hx⟩, _) = x
      refine Eq.trans (b := c (⟨x, hx⟩, ⟨0, left_mem_Ico.2 one_pos⟩)) ?_ (hc0 ⟨x, hx⟩)
      exact congrArg c (Prod.ext rfl (Subtype.ext (by simp))))⟩
  have hb : ∀ s, Bijective fun x => f.symm (F s x) := fun s => f.symm.bijective.comp (hFb s)
  let φ : M ≃ₜ M := (show Continuous (Equiv.ofBijective _ (hb 1)) from f.symm.continuous.comp
    (hFc.comp (Continuous.prodMk_right 1))).homeoOfEquivCompactToT2
  refine ⟨φ, IsIsotopicToIdRel.of_bijective (fun s x => f.symm (F s x))
    (f.symm.continuous.comp hFc) hb (fun x => by rw [hF0, f.symm_apply_apply]) (fun x => rfl)
    fun s x hx => by rw [hFA s x hx, f.symm_apply_eq, hf x hx],
    c '' (univ ×ˢ (Subtype.val ⁻¹' Iio (1 / 4 : ℝ))), hc.isOpenMap _
      (isOpen_univ.prod (isOpen_Iio.preimage continuous_subtype_val)), fun x hx =>
      ⟨_, ⟨trivial, by show (0 : ℝ) < 1 / 4; norm_num⟩, hc0 ⟨x, hx⟩⟩, ?_⟩
  rintro _ ⟨⟨a, r⟩, ⟨-, hr⟩, rfl⟩
  show f (f.symm (F 1 (c (a, r)))) = c (a, r)
  rw [f.apply_symm_apply]
  refine hQF (1, c (a, r)) ⟨(1, a, ⟨(r : ℝ) * 4, by linarith [r.2.1], by
    linarith [show (r : ℝ) < 1 / 4 from hr]⟩), trivial, Prod.ext rfl (congrArg c ?_)⟩
  exact Prod.ext rfl (Subtype.ext (by simp))

/-- **Extending a motion**: a family of motions of a collared set, each run down to the identity,
is carried by level homeomorphisms of the space. -/
theorem exists_levelHomeomorph_collar (hA : IsClosed A) (hc : IsOpenEmbedding c)
    (hc0 : ∀ x : A, c (x, ⟨0, left_mem_Ico.2 one_pos⟩) = x) (G : I → I → A → A)
    (hG : Continuous fun p : I × I × A => G p.1 p.2.1 p.2.2) (hGb : ∀ t r, Bijective (G t r))
    (hG1 : ∀ t x, G t 1 x = x) :
    ∃ E : I × M ≃ₜ I × M, (∀ p, (E p).1 = p.1) ∧
      (∀ t (x : A), E (t, (x : M)) = (t, (G t 0 x : M))) ∧
      ∀ t, (∀ r x, G t r x = x) → ∀ x, E (t, x) = (t, x) := by
  let K : I → A × Ico (0 : ℝ) 1 → A × Ico (0 : ℝ) 1 := fun t q =>
    (G t (projIcc 0 1 zero_le_one (2 * q.2)) q.1, q.2)
  have hKb : ∀ t, Bijective (K t) := fun t => by
    refine ⟨fun a b e => ?_, fun q => ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      exact Prod.ext ((hGb t _).1 (by rwa [e₂] at e₁)) e₂
    · obtain ⟨x, hx⟩ := (hGb t (projIcc 0 1 zero_le_one (2 * q.2))).2 q.1
      exact ⟨(x, q.2), Prod.ext hx rfl⟩
  have hEc : Continuous fun p : I × M => collarMap c K p.1 p.2 := by
    refine continuous_collarMap hA hc (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd))
      fun t q hq => Prod.ext ?_ rfl
    · have h2 : Continuous fun p : I × A × Ico (0 : ℝ) 1 => 2 * (p.2.2 : ℝ) := by fun_prop
      exact hG.comp (continuous_fst.prodMk (((continuous_projIcc (h := zero_le_one)).comp h2).prodMk
        (continuous_fst.comp continuous_snd)))
    · show G t _ q.1 = q.1
      rw [projIcc_of_right_le _ (by linarith)]
      exact hG1 t _
  have hEb : ∀ t, Bijective (collarMap c K t) := fun t => by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        rw [collarMap_apply hc, collarMap_apply hc] at e
        rw [(hKb t).1 (hc.injective e)]
      · obtain ⟨a, rfl⟩ := hx
        rw [collarMap_apply hc, collarMap_of_notMem t hy] at e
        exact absurd ⟨_, e⟩ hy
      · obtain ⟨b, rfl⟩ := hy
        rw [collarMap_apply hc, collarMap_of_notMem t hx] at e
        exact absurd ⟨_, e.symm⟩ hx
      · rwa [collarMap_of_notMem t hx, collarMap_of_notMem t hy] at e
    · by_cases hy : y ∈ range c
      · obtain ⟨b, rfl⟩ := hy
        obtain ⟨a, rfl⟩ := (hKb t).2 b
        exact ⟨c a, collarMap_apply hc K t a⟩
      · exact ⟨y, collarMap_of_notMem t hy⟩
  have hbij : Bijective fun p : I × M => (p.1, collarMap c K p.1 p.2) := by
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨ht, hx⟩ := Prod.mk.inj h
      exact Prod.ext ht ((hEb q.1).1 (by rwa [ht] at hx))
    · obtain ⟨x, hx⟩ := (hEb p.1).2 p.2
      exact ⟨(p.1, x), Prod.ext rfl hx⟩
  let E : I × M ≃ₜ I × M := (show Continuous (Equiv.ofBijective _ hbij) from
    continuous_fst.prodMk hEc).homeoOfEquivCompactToT2
  refine ⟨E, fun _ => rfl, fun t x => Prod.ext rfl ?_, fun t ht x => ?_⟩
  · show collarMap c K t (x : M) = (G t 0 x : M)
    conv_lhs => rw [← hc0 x, collarMap_apply hc]
    show c (G t (projIcc 0 1 zero_le_one (2 * 0)) x, _) = _
    rw [mul_zero, projIcc_left, show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, hc0]
  · refine Prod.ext rfl ?_
    show collarMap c K t x = x
    by_cases hx : x ∈ range c
    · obtain ⟨a, rfl⟩ := hx
      rw [collarMap_apply hc]
      exact congrArg c (Prod.ext (ht _ _) rfl)
    · exact collarMap_of_notMem t hx

/-- **Absorbing a loop**: an isotopy from the identity to a homeomorphism that fixes a collared set
becomes relative to the set when the loop it leaves there contracts. -/
theorem isIsotopicToIdRel_of_loop (hA : IsClosed A) (hc : IsOpenEmbedding c)
    (hc0 : ∀ x : A, c (x, ⟨0, left_mem_Ico.2 one_pos⟩) = x) {f : M ≃ₜ M}
    (Φ : I × M ≃ₜ I × M) (hlev : ∀ p, (Φ p).1 = p.1) (hΦ0 : ∀ x, Φ (0, x) = (0, x))
    (hΦ1 : ∀ x, Φ (1, x) = (1, f x)) (G : I → I → A → A)
    (hG : Continuous fun p : I × I × A => G p.1 p.2.1 p.2.2) (hGb : ∀ t r, Bijective (G t r))
    (hGΦ : ∀ t (x : A), (Φ (t, (x : M))).2 = G t 0 x) (hG1 : ∀ t x, G t 1 x = x)
    (hG0 : ∀ r x, G 0 r x = x) (hGe : ∀ r x, G 1 r x = x) : IsIsotopicToIdRel A f := by
  obtain ⟨E, hlev', hEA, hend⟩ := exists_levelHomeomorph_collar hA hc hc0 G hG hGb hG1
  have hlevE : ∀ p, (E.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← E.apply_symm_apply p, hlev']
  refine ⟨E.symm.trans Φ, fun p => (hlev _).trans (hlevE p), fun x => ?_, fun x => ?_,
    fun t x hx => ?_⟩
  · show Φ (E.symm (0, x)) = _
    rw [E.symm_apply_eq.2 (hend 0 hG0 x).symm, hΦ0]
  · show Φ (E.symm (1, x)) = _
    rw [E.symm_apply_eq.2 (hend 1 hGe x).symm, hΦ1]
  · obtain ⟨y, hy⟩ := (hGb t 0).2 ⟨x, hx⟩
    have hEy : E (t, (y : M)) = (t, x) := by rw [hEA, hy]
    show Φ (E.symm (t, x)) = _
    rw [E.symm_apply_eq.2 hEy.symm]
    exact Prod.ext (hlev _) ((hGΦ t y).trans (congrArg Subtype.val hy))

end Canon

end
