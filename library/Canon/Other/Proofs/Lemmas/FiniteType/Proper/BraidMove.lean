import Canon.Other.Proofs.FiniteType.Goussarov.CkMove
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.Layers
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SameImage

/-!
# A braid trivial up to `k + 1` double points is not seen by type `k`

Links in a three-manifold that agree outside a ball and carry in it a braid that is trivial up to
`k + 1` double points and straight strands differ by an element of the step `k + 1` of the
Vassiliev–Goussarov filtration.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.BraidWord

open Layer ComponentParam

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

namespace Layer

variable {m : ℕ} {A : Type*} [AddCommGroup A]

/-- A double point splits an alternating sum in two. -/
lemma altSum_split_zero (f : List (Layer m) → A) (pre post : List (Layer m)) (i : Fin (m - 1)) :
    altSum f (pre ++ some (i, 0) :: post) =
      altSum f (pre ++ some (i, 1) :: post) - altSum f (pre ++ some (i, -1) :: post) := by
  simp only [altSum_append, ← altSum_sub]
  congr 1
  funext v
  simp [altSum, coeff, withCoeff]

/-- A function whose alternating sums over `n + 1` double points vanish has order `n`. -/
theorem hasOrder_of_forall_succ {n : ℕ} {f : List (Layer m) → A}
    (hf : ∀ w, IsValid w → zeros w = n + 1 → altSum f w = 0) : HasOrder n f := by
  suffices ∀ d w, IsValid w → zeros w = n + 1 + d → altSum f w = 0 from fun w hw hz =>
    this (zeros w - (n + 1)) w hw (by omega)
  intro d
  induction d with
  | zero => exact hf
  | succ d ih =>
    intro w hw hz
    obtain ⟨pre, i, post, rfl, -⟩ := exists_split w (j := 0) (by omega)
    have hv : ∀ c : ℝ, |c| = 1 → IsValid (pre ++ some (i, c) :: post) := fun c hc l hl => by
      simp only [List.mem_append, List.mem_cons] at hl
      rcases hl with hl | rfl | hl
      · exact hw l (by simp [hl])
      · exact Or.inl hc
      · exact hw l (by simp [hl])
    have hzc : ∀ c : ℝ, c ≠ 0 → zeros (pre ++ some (i, c) :: post) = n + 1 + d := fun c hc => by
      simp [zeros, coeff, hc] at hz ⊢
      omega
    rw [altSum_split_zero, ih _ (hv 1 (by simp)) (hzc 1 one_ne_zero),
      ih _ (hv (-1) (by simp)) (hzc (-1) (by norm_num)), sub_zero]

end Layer

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a m : ℕ}
  {e : V → M} {w : BraidWord m} {L : ProperLink J M c a}

/-- The points of a component. -/
def componentSet (L : ProperLink J M c a) : Fin c ⊕ Fin a → Set M :=
  Sum.elim (fun i => range (L.circle i)) fun i => L.arc i '' Icc 0 1

lemma isClosed_componentSet (L : ProperLink J M c a) (i : Fin c ⊕ Fin a) :
    IsClosed (componentSet L i) := by
  rcases i with i | i
  · exact (Periodic.compact_of_continuous (L.isProperLinkFamily.circle_periodic i) one_ne_zero
      (L.isProperLinkFamily.circle_smooth i).continuous).isClosed
  · exact (isCompact_Icc.image_of_continuousOn
      (L.isProperLinkFamily.arc_smooth i).continuousOn).isClosed

lemma eq_of_mem_componentSet {i j : Fin c ⊕ Fin a} {x : M} (hi : x ∈ componentSet L i)
    (hj : x ∈ componentSet L j) : i = j := by
  have hL := L.isProperLinkFamily
  rcases i with i | i <;> rcases j with j | j <;> obtain ⟨s, hs⟩ := hi <;> obtain ⟨t, ht⟩ := hj
  · exact congrArg _ (hL.circle_injective i j s t (hs.trans ht.symm)).1
  · exact absurd (hs.trans ht.2.symm) (hL.disjoint i j s t ht.1)
  · exact absurd (ht.trans hs.2.symm) (hL.disjoint j i t s hs.1)
  · exact congrArg _ (hL.arc_injective i j s hs.1 t ht.1 (hs.2.trans ht.2.symm)).1

lemma componentSet_subset_image (i : Fin c ⊕ Fin a) : componentSet L i ⊆ L.image := by
  rcases i with i | i <;> intro x hx
  · exact Or.inl (mem_iUnion.2 ⟨i, hx⟩)
  · exact Or.inr (mem_iUnion.2 ⟨i, hx⟩)

lemma exists_componentSet {x : M} (hx : x ∈ L.image) : ∃ i, x ∈ componentSet L i := by
  rcases hx with hx | hx <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  · exact ⟨Sum.inl i, hi⟩
  · exact ⟨Sum.inr i, hi⟩

/-- A connected piece of a link lies in one component. -/
lemma subset_componentSet {S : Set M} (hS : IsPreconnected S) (hsub : S ⊆ L.image)
    {i : Fin c ⊕ Fin a} {x : M} (hxS : x ∈ S) (hx : x ∈ componentSet L i) :
    S ⊆ componentSet L i := by
  intro y hy
  by_contra hyi
  have hv : IsClosed (⋃ j ∈ {j | j ≠ i}, componentSet L j) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => isClosed_componentSet L j
  obtain ⟨z, -, hzi, hzv⟩ := isPreconnected_closed_iff.1 hS _ _ (isClosed_componentSet L i) hv
    (fun z hz => by
      obtain ⟨j, hj⟩ := exists_componentSet (hsub hz)
      rcases eq_or_ne j i with rfl | hji
      · exact Or.inl hj
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
    ⟨x, hxS, hx⟩ (by
      obtain ⟨j, hj⟩ := exists_componentSet (hsub hy)
      exact ⟨y, hy, mem_iUnion₂.2 ⟨j, fun hji => hyi (hji ▸ hj), hj⟩⟩)
  obtain ⟨j, hji, hzj⟩ := mem_iUnion₂.1 hzv
  exact hji (eq_of_mem_componentSet hzj hzi)

lemma componentSet_diff_eq {B : Set M} {L' : ProperLink J M c a}
    (h : ProperLink.AgreeOutside B L L') (i : Fin c ⊕ Fin a) :
    componentSet L i \ B = componentSet L' i \ B := by
  rcases i with i | i
  · exact (h.1 i).1
  · exact (h.2 i).1

namespace SeesBraidIn

variable (h : SeesBraidIn e w L)

include h

/-- The top end of a strand is a limit of points of its component outside the box. -/
lemma top_mem_closure {i : Fin c ⊕ Fin a} {p : Fin m}
    (hp : e (strand w p 1) ∈ componentSet L i) :
    e (strand w p 1) ∈ closure (componentSet L i \ e '' box m) := by
  obtain ⟨q, hq, hqi, hqp⟩ : ∃ q : ComponentParam c a, q.IsValid ∧ q.1 = i ∧
      q.point L.circle L.arc = e (strand w p 1) := by
    rcases i with i | i
    · obtain ⟨t, ht⟩ := hp
      exact ⟨(Sum.inl i, t), trivial, rfl, ht⟩
    · obtain ⟨t, ht, hte⟩ := hp
      exact ⟨(Sum.inr i, t), ht, rfl, hte⟩
  obtain ⟨hγ, -, hv⟩ := h.curve_near hq hqp
  obtain ⟨hy, hon⟩ := h.eventually_strand hq hqp
  set γ := q.curve L.circle L.arc
  set t := q.2
  have hmem : ∀ᶠ s in 𝓝 t, γ s ∈ componentSet L i := by
    subst hqi
    obtain ⟨i | i, t'⟩ := q
    · exact Eventually.of_forall fun s => mem_range_self s
    · have hi := h.isInteriorPoint (strand w p 1)
      rw [← hqp, J.isInteriorPoint_iff_not_isBoundaryPoint] at hi
      have hne : ¬(t' = 0 ∨ t' = 1) := fun ht =>
        hi ((L.isProperLinkFamily.arc_boundary i t' hq).2 ht)
      push Not at hne
      filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hq.1 (Ne.symm hne.1))
        (lt_of_le_of_ne hq.2 hne.2)] with s hs using mem_image_of_mem _ hs
  by_contra hcl
  have hbox : ∀ᶠ s in 𝓝 t, γ s ∈ e '' box m := by
    filter_upwards [hmem, hγ.continuousAt.eventually_mem
      (isClosed_closure.isOpen_compl.mem_nhds (show γ t ∈ (closure _)ᶜ from hqp ▸ hcl))]
      with s hs hsc
    exact by_contra fun hb => hsc (subset_closure ⟨hs, hb⟩)
  have hinv : ∀ y, Function.invFun e (e y) = y :=
    Function.leftInverse_invFun h.isOpenEmbedding.injective
  set y₂ := fun s => Function.invFun e (γ s) 2
  have ht1 : y₂ t = 1 := by simp [y₂, show γ t = e (strand w p 1) from hqp, hinv, strand_two]
  have hmax : IsLocalMax y₂ t := by
    filter_upwards [hbox] with s ⟨y, hy', hye⟩
    simp only [ht1]
    rw [show y₂ s = y 2 by simp [y₂, ← hye, hinv]]
    exact hy'.2.2.2
  have hev : γ =ᶠ[𝓝 t] (fun z => e (strand w p z)) ∘ y₂ :=
    (hon.and hbox).mono fun s hs => hs.1.1 hs.2
  refine hv ?_
  show curveVelocity J γ t = 0
  have hd : curveVelocity J γ t = curveVelocity J ((fun z => e (strand w p z)) ∘ y₂) t := by
    simp only [curveVelocity, hev.mfderiv_eq]
    rfl
  refine hd.trans ((curveVelocity_comp (γ := fun z => e (strand w p z))
    (h.contMDiff.mdifferentiableAt (by simp) |>.comp _
      ((contDiff_strand w p).differentiable (by simp) _).mdifferentiableAt)
    (hy.differentiableAt (by simp))).trans ?_)
  rw [hmax.deriv_eq_zero]
  exact zero_smul ℝ _

/-- Another pure braid in the place of the braid gives the link that has that braid in the ball
and is the same outside. -/
theorem isIsotopic_relinkLink_of_agreeOutside {L' : ProperLink J M c a} {w' : BraidWord m}
    (hw' : BraidGroup.toPerm (BraidGroup.ofWord w') = 1)
    (hin' : L'.image ∩ e '' box m = e '' geometricBraid w')
    (hag : ProperLink.AgreeOutside (e '' box m) L L')
    (h₂ : IsStrands (strand w')) : (h.relinkLink h₂).IsIsotopic L' := by
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have htop : ∀ p, strand w p 1 = strand w' p 1 := fun p =>
    (strand_eq_nil w h.isPure p (by simp)).trans (strand_eq_nil w' hw' p (by simp)).symm
  have hstrand : ∀ (u : BraidWord m) p, IsPreconnected (e '' (strand u p '' Icc 0 1)) := fun u p =>
    ((isPreconnected_Icc.image _ (contDiff_strand u p).continuous.continuousOn)).image _
      h.isOpenEmbedding.continuous.continuousOn
  have hsubL : ∀ p, e '' (strand w p '' Icc 0 1) ⊆ L.image := fun p x ⟨_, ⟨z, hz, rfl⟩, hx⟩ =>
    (h.inter_box.symm.subset ⟨_, mem_iUnion.2 ⟨p, z, hz, rfl⟩, hx⟩).1
  have hsub' : ∀ p, e '' (strand w' p '' Icc 0 1) ⊆ L'.image :=
    fun p x ⟨_, ⟨z, hz, rfl⟩, hx⟩ => (hin'.symm.subset ⟨_, mem_iUnion.2 ⟨p, z, hz, rfl⟩, hx⟩).1
  have hcl : ∀ {i p}, e (strand w p 1) ∈ componentSet L i →
      e (strand w' p 1) ∈ componentSet L' i := fun {i p} hp => by
    have := h.top_mem_closure hp
    rw [componentSet_diff_eq hag i, htop] at this
    exact (isClosed_componentSet L' i).closure_subset_iff.2 sdiff_subset this
  have hfwd : ∀ {i x}, x ∈ componentSet L i →
      relink e (strand w) (strand w') x ∈ componentSet L' i := fun {i x} hx => by
    rcases h.inside_or_outside (componentSet_subset_image i hx) with ⟨p, z, hz, rfl⟩ | hb
    · rw [h.relink_strand _ p hz]
      have h1 : e (strand w p 1) ∈ componentSet L i :=
        subset_componentSet (hstrand w p) (hsubL p) ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hx
          ⟨_, ⟨1, hone, rfl⟩, rfl⟩
      exact subset_componentSet (hstrand w' p) (hsub' p) ⟨_, ⟨1, hone, rfl⟩, rfl⟩ (hcl h1)
        ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rw [relink_of_notMem _ hb]
      exact ((componentSet_diff_eq hag i).subset ⟨hx, hb⟩).1
  have heq : ∀ i, relink e (strand w) (strand w') '' componentSet L i =
      componentSet L' i := fun i => by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => hfwd hx) fun y hy => ?_
    by_cases hb : y ∈ e '' box m
    · obtain ⟨v, hv, rfl⟩ := hin'.subset ⟨componentSet_subset_image i hy, hb⟩
      obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hv
      obtain ⟨i', hi'⟩ := exists_componentSet (hsubL p ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
      have := hfwd hi'
      rw [h.relink_strand _ p hz] at this
      obtain rfl := eq_of_mem_componentSet this hy
      exact ⟨_, hi', h.relink_strand _ p hz⟩
    · exact ⟨y, ((componentSet_diff_eq hag i).symm.subset ⟨hy, hb⟩).1, relink_of_notMem _ hb⟩
  refine ProperLink.isIsotopic_of_range_eq (fun i => ⟨?_, ?_⟩) fun i => ⟨?_, ?_, ?_⟩
  · have := heq (Sum.inl i)
    rw [componentSet, Sum.elim_inl, ← range_comp] at this
    exact this
  · obtain ⟨s, hs⟩ : ∃ s, L.circle i s ∉ e '' box m := by
      rcases h.inside_or_outside (circle_mem_image L i 0) with ⟨p, z, hz, h0⟩ | h0
      · have h1 : e (strand w p 1) ∈ componentSet L (Sum.inl i) :=
          subset_componentSet (hstrand w p) (hsubL p) ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            (show e (strand w p z) ∈ componentSet L (Sum.inl i) from h0 ▸ mem_range_self 0)
            ⟨_, ⟨1, hone, rfl⟩, rfl⟩
        obtain ⟨_, ⟨s, rfl⟩, hs⟩ := closure_nonempty_iff.1 ⟨_, h.top_mem_closure h1⟩
        exact ⟨s, hs⟩
      · exact ⟨0, h0⟩
    obtain ⟨⟨t, ht⟩, -⟩ := (hag.1 i).1.subset ⟨mem_range_self s, hs⟩
    refine ⟨s, t, (relink_of_notMem _ hs).trans ht.symm, ?_⟩
    have hev : (fun u => relink e (strand w) (strand w') (L.circle i u))
        =ᶠ[𝓝 s] L.circle i :=
      ((L.isProperLinkFamily.circle_smooth i).continuous.continuousAt.eventually_mem
        (h.isClosed_image_box.isOpen_compl.mem_nhds hs)).mono fun u hu => relink_of_notMem _ hu
    have := (hag.1 i).2 s t ht.symm hs
    show SameRay ℝ (curveVelocity J
      (fun u => relink e (strand w) (strand w') (L.circle i u)) s : V) _
    rwa [show (curveVelocity J
      (fun u => relink e (strand w) (strand w') (L.circle i u)) s : V) =
        curveVelocity J (L.circle i) s by simp only [curveVelocity, hev.mfderiv_eq]; rfl]
  · have := heq (Sum.inr i)
    rw [componentSet, Sum.elim_inr, image_image] at this
    exact this
  · exact (h.relink_of_isBoundaryPoint _ ((L.isProperLinkFamily.arc_boundary i 0 (by simp)).2
      (Or.inl rfl))).trans (hag.2 i).2.1
  · exact (h.relink_of_isBoundaryPoint _ ((L.isProperLinkFamily.arc_boundary i 1 (by simp)).2
      (Or.inr rfl))).trans (hag.2 i).2.2.1

/-- Straight strands in the place of the braid give the link that has straight strands in the
ball and is the same outside. -/
theorem isIsotopic_relinkLink_nil {L' : ProperLink J M c a}
    (hin' : L'.image ∩ e '' box m = e '' geometricBraid ([] : BraidWord m))
    (hag : ProperLink.AgreeOutside (e '' box m) L L')
    (h₂ : IsStrands (strand ([] : BraidWord m))) : (h.relinkLink h₂).IsIsotopic L' :=
  h.isIsotopic_relinkLink_of_agreeOutside (w' := []) (by simp [BraidGroup.ofWord]) hin' hag h₂

end SeesBraidIn

/-- Straight strands never meet. -/
lemma isStrands_nil : IsStrands (strand ([] : BraidWord m)) :=
  strand_eq_strands ([] : BraidWord m) ▸
    isStrands_strands (Layer.ofWord []) (by simp [Layer.ofWord, bottom]) (isSigned_ofWord [])

/-- Links that agree outside a ball and carry in it a pure braid trivial up to `k + 1` double
points and straight strands differ by an element of the step `k + 1`. -/
theorem single_sub_single_mem_of_isTrivialUpTo {o : ManifoldOrientation J M} {k : ℕ}
    (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1)
    (htriv : ∀ (A : Type (max 0 u_2)) [AddCommGroup A] (f : List (Layer m) → A),
      CancelsInverses f → HasOrder k f → IsTrivialUpTo k (k + 1) f (Layer.ofWord w))
    {L' : ProperLink J M c a} (hr : L.ReplacesBraid o w L') :
    Finsupp.single L.type (1 : ℤ) - Finsupp.single L'.type 1 ∈
      vassilievFiltration c a o (k + 1) := by
  classical
  obtain ⟨e, hpos, hin, hin', hag⟩ := hr
  have h : SeesBraidIn e w L :=
    ⟨hpos.1, hpos.2.1, hpos.bijective_mfderiv, hw, hin⟩
  set N := vassilievFiltration c a o (k + 1)
  set f : List (Layer m) → ((ProperLinkType J M c a →₀ ℤ) ⧸ N) := fun u =>
    if bottom u = 1 then
      QuotientAddGroup.mk' N (Finsupp.single (h.relinkClass (Layer.strands u)) 1)
    else 0 with hf
  have hc : CancelsInverses f := by
    intro pre post i c k hpre hpost hc1
    simp only [hf, bottom_append, bottom_cancelling, bottom_replicate, one_mul]
    split_ifs with hb
    · exact congrArg (fun x => QuotientAddGroup.mk' N (Finsupp.single x 1))
        (apply_cancelling (h.relinkClass) (fun P h₁ h₂ h₃ => h.relinkClass_family h₁ h₂ h₃)
          hc1 hpre hpost hb)
    · rfl
  have hn : HasOrder k f := hasOrder_of_forall_succ fun u hu hz => by
    rw [altSum_eq_sum]
    by_cases hb : bottom u = 1
    · simp only [hf, bottom_subst, hb, if_true, ← map_zsmul, ← map_sum]
      exact (QuotientAddGroup.eq_zero_iff _).2 (hz ▸ h.sum_relinkClass_mem hb hu o hpos)
    · simp [hf, bottom_subst, hb]
  have key := htriv _ f hc hn [] [] (by simp [Layer.IsValid]) (by simp [Layer.IsValid]) (by
      simp [zeros])
  simp only [List.nil_append, List.append_nil] at key
  rw [altSum_of_isSigned f (isSigned_ofWord w), altSum_of_isSigned f (isSigned_replicate _)] at key
  simp only [hf, bottom_ofWord, hw, inv_one, bottom_replicate, if_true, strand_eq_strands] at key
  have h₁ : IsStrands (strand w) := strand_eq_strands w ▸ isStrands_strands (Layer.ofWord w)
    (by rw [bottom_ofWord, hw, inv_one]) (isSigned_ofWord w)
  have h₀ : Layer.strands (List.replicate (Layer.ofWord w).length (none : Layer m)) =
      strand ([] : BraidWord m) := by
    funext p z
    simp [Layer.strands, Layer.graph, x_replicate, y_replicate, strand_nil]
  rw [h₀, h.relinkClass_eq h₁, h.relinkClass_eq isStrands_nil] at key
  have e₁ : h.relinkLink h₁ = L := by
    obtain ⟨circle, arc, hL⟩ := L
    simp only [SeesBraidIn.relinkLink, SeesBraidIn.relink_self]
  have e₂ : (h.relinkLink (isStrands_nil (m := m))).type = L'.type :=
    Quot.eqvGen_sound (.rel _ _ (h.isIsotopic_relinkLink_nil hin' hag isStrands_nil))
  rw [e₁, e₂] at key
  exact (QuotientAddGroup.eq_zero_iff _).1
    ((map_sub (QuotientAddGroup.mk' N) _ _).trans (sub_eq_zero.2 key))

end Canon.BraidWord
