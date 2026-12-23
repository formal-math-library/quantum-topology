/-
Two systems of local equations of one submanifold of codimension two differ by an isotopy.
-/
import Canon.Lemmas.Manifold.EquationIsotopy
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.Manifold.EquationSystem.Extend
import Canon.Lemmas.Manifold.EquationSystem.Parts
import Canon.Lemmas.Manifold.EquationSystem.Pull
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.SupportedExtension

/-!
# Two systems of local equations of one submanifold

A submanifold of codimension two may have several systems of local equations.  If they agree off a
compact set, an isotopy in this set which keeps the points of the submanifold carries one system to
the other, up to factors and conjugation.  It also keeps the points of a set on which there are real
local equations.

## Main results

* `Manifold.IsEquationSystem.exists_isotopy_of_im_eq_zero`,
  `Manifold.IsEquationSystem.exists_isotopy_of_isOpen`
* `Manifold.IsEquationSystem.exists_isotopy_of_isClosed`: the submanifold may have singular points
  in a closed set.
-/

open Set Filter Function
open scoped ContDiff Manifold Topology ComplexConjugate

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}

/-- Equations which agree with those of a system up to factors can be added. -/
theorem IsEquationSystem.sumElim_of_isConformalAt {ι κ : Type*} {U : ι → Set M} {V : κ → Set M}
    {e : ι → M → ℂ} {f : κ → M → ℂ} (h : IsEquationSystem I S U e) (hV : ∀ j, IsOpen (V j))
    (hf : ∀ j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (f j) (V j))
    (hc : ∀ j, ∀ x ∈ V j, ∃ i, x ∈ U i ∧ IsConformalAt I (f j) (e i) x) :
    IsEquationSystem I S (Sum.elim U V) (Sum.elim e f) := by
  refine h.sumElim ⟨hV, hf, fun {j x} hx => ?_, fun {j x} hx hS => ?_, fun {j k x} hj hk => ?_⟩
    fun i j x hi hj => ?_
  · obtain ⟨i, hi, h1⟩ := hc j x hx
    exact h1.eq_zero_iff.trans (h.eq_zero_iff hi)
  · obtain ⟨i, hi, h1⟩ := hc j x hx
    exact h1.surjective_mfderiv ((h.contMDiffOn i).contMDiffAt ((h.isOpen i).mem_nhds hi))
      ((h.eq_zero_iff hi).2 hS) (h.surjective hi hS)
  · obtain ⟨i, hi, h1⟩ := hc j x hj
    obtain ⟨l, hl, h2⟩ := hc k x hk
    exact h1.trans ((h.isConformalAt hi hl).trans h2.symm)
  · obtain ⟨l, hl, h1⟩ := hc j x hj
    exact h1.trans (h.isConformalAt hl hi)

/-- Where the submanifold does not depend on the time, the derivative of an equation at a fixed time
is surjective. -/
private theorem surjective_mfderiv_of_prod {F : ℝ × M → ℂ} {p : ℝ × M}
    (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) F p) (h0 : ∀ᶠ t in 𝓝 p.1, F (t, p.2) = 0)
    (hs : Surjective (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) F p)) :
    Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => F (p.1, y)) p.2) := by
  let D : ℝ × E →L[ℝ] ℂ := mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) F p
  have h1 : mfderiv I 𝓘(ℝ, ℂ) (fun y => F (p.1, y)) p.2 = D.comp (.inr ℝ ℝ E) :=
    (hF.hasMFDerivAt.comp p.2 ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) p.1 p.2).prodMk
      (hasMFDerivAt_id p.2))).mfderiv
  have h2 : D.comp (.inl ℝ ℝ E) = 0 :=
    (hF.hasMFDerivAt.comp p.1 ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.1).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) p.2 p.1))).mfderiv.symm.trans
        ((EventuallyEq.mfderiv_eq h0).trans mfderiv_const)
  intro z
  obtain ⟨v, hv⟩ := hs z
  refine ⟨(v : ℝ × E).2, (congrArg (fun L : E →L[ℝ] ℂ => L (v : ℝ × E).2) h1).trans ?_⟩
  have h3 : D ((v : ℝ × E).1, 0) = 0 := congrArg (fun L : ℝ →L[ℝ] ℂ => L (v : ℝ × E).1) h2
  have h4 : D (v : ℝ × E) = D ((v : ℝ × E).1, 0) + D (0, (v : ℝ × E).2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  rw [h3, zero_add] at h4
  exact h4.symm.trans hv

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- An equation agrees, up to a factor, with one which has the values of a given equation `v` where
these are real. -/
theorem exists_isConformalAt_of_im_eq_zero {f v : M → ℂ} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y) (hfs : Surjective (mfderiv I 𝓘(ℝ, ℂ) f x))
    (hv : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v y) (hvs : Surjective (mfderiv I 𝓘(ℝ, ℂ) v x))
    (h0 : ∀ᶠ y in 𝓝 x, v y = 0 → f y = 0) (hx : v x = 0) :
    ∃ g : M → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y ∧ IsConformalAt I g f y ∧
      ((v y).im = 0 → g y = v y) := by
  obtain ⟨α, β, hαβ, h, hne⟩ := exists_eq_mul_add_mul_conj_of_surjective hf hv hfs hvs h0 hx
  have h1 : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => α y + β y) y :=
    hαβ.mono fun y hy => hy.1.add hy.2
  have h2 : ∀ᶠ y in 𝓝 x, α y + β y ≠ 0 := h1.self_of_nhds.continuousAt.eventually_ne fun h2 =>
    hne (by rw [eq_neg_of_add_eq_zero_left h2, norm_neg])
  have h3 : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => (α y + β y)⁻¹) y := by
    filter_upwards [h1, h2] with y hy hy0 using contMDiffAt_complex_inv hy hy0
  refine ⟨fun y => (α y + β y)⁻¹ * f y, ?_⟩
  filter_upwards [hf, h3.eventually_nhds, h2, h] with y hy hy' hy0 hyf
  refine ⟨contMDiffAt_complex_mul hy'.self_of_nhds hy, ⟨_, hy', inv_ne_zero hy0,
    .inl (.of_forall fun _ => rfl)⟩, fun hv0 => ?_⟩
  rw [hyf, Complex.conj_eq_iff_im.2 hv0, ← add_mul, inv_mul_cancel_left₀ hy0]

variable [T2Space M] [SigmaCompactSpace M]

/-- **Two systems of local equations** of one submanifold which agree on the open set `A`, up to
factors and conjugation, differ by an isotopy in the compact set `K`, which contains a neighbourhood
of the other points of the submanifold.  It keeps the points of `w` if there are local equations
which are real on `w`. -/
theorem IsEquationSystem.exists_isotopy_of_im_eq_zero {ι κ : Type*} {U : ι → Set M} {V : κ → Set M}
    {e : ι → M → ℂ} {f : κ → M → ℂ} (he : IsEquationSystem I S U e)
    (hf : IsEquationSystem I S V f) (hS : IsClosed S) (hU : S ⊆ ⋃ i, U i) (hV : S ⊆ ⋃ j, V j)
    {A K w : Set M} (hA : IsOpen A) (hK : IsCompact K) (hAK : S \ interior K ⊆ A)
    (hef : ∀ i j, ∀ x ∈ A, x ∈ U i → x ∈ V j → IsConformalAt I (f j) (e i) x)
    (hw : ∀ x ∈ S ∩ interior K, ∃ v : M → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v y ∧
      (v y = 0 ↔ y ∈ S) ∧ (y ∈ w → (v y).im = 0)) ∧ Surjective (mfderiv I 𝓘(ℝ, ℂ) v x)) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∀ t x, x ∉ K ∨ x ∈ S ∪ w → ψ t x = x) ∧ ∀ i j x, x ∈ U i → ψ 1 x ∈ V j →
        IsConformalAt I (f j ∘ ψ 1) (e i) x := by
  have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd : ℝ × M → M) := contMDiff_snd
  have hsd (p : ℝ × M) : Surjective (mfderiv (𝓘(ℝ, ℝ).prod I) I (Prod.snd : ℝ × M → M) p) :=
    fun v => ⟨(0, v), by rw [mfderiv_snd]; rfl⟩
  have he' := he.comp_of_surjective hsnd hsd
  have hf' := hf.comp_of_surjective hsnd hsd
  have h3 : IsOpen ({p : ℝ × M | p.1 < 1 / 3} ∪ Prod.snd ⁻¹' A) :=
    (isOpen_lt continuous_fst continuous_const).union (hA.preimage continuous_snd)
  have h4 : IsOpen {p : ℝ × M | 2 / 3 < p.1} := isOpen_lt continuous_const continuous_fst
  -- where the systems do not agree, the first one is used early and the second one late
  have hW := (he'.mono (fun i => h3.inter (he'.isOpen i)) fun _ => inter_subset_right).sumElim
      (hf'.mono (fun j => h4.inter (hf'.isOpen j)) fun _ => inter_subset_right)
      fun i j p hi hj => by
    have h5 : p.2 ∈ A := hi.1.resolve_left fun h5 => by
      have h6 : p.1 < 1 / 3 := h5
      have h7 : 2 / 3 < p.1 := hj.1
      linarith
    exact (hef i j p.2 h5 hi.2 hj.2).comp hsnd
  let C : Set (ℝ × M) := {p | p.1 ≤ 1 / 4} ∪ {p | 3 / 4 ≤ p.1} ∪ Prod.snd ⁻¹' (interior K)ᶜ
  have hC : IsClosed C := ((isClosed_le continuous_fst continuous_const).union
    (isClosed_le continuous_const continuous_fst)).union
      (isOpen_interior.isClosed_compl.preimage continuous_snd)
  have hS' : IsClosed (Prod.snd ⁻¹' S : Set (ℝ × M)) := hS.preimage continuous_snd
  obtain ⟨b, W, g, hg, hSW, hgW⟩ := hW.exists_of_isCompact hS' hC (fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hU hp.1)
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hV hp.1)
      rcases hp.2 with (h5 | h5) | h5
      · exact mem_iUnion.2 ⟨.inl i, .inl (lt_of_le_of_lt (id h5 : p.1 ≤ 1 / 4) (by norm_num)), hi⟩
      · exact mem_iUnion.2 ⟨.inr j, lt_of_lt_of_le (by norm_num) (id h5 : 3 / 4 ≤ p.1), hj⟩
      · exact mem_iUnion.2 ⟨.inl i, .inr (hAK ⟨hp.1, h5⟩), hi⟩)
    ((isCompact_Icc.prod hK).of_isClosed_subset (hS'.sdiff isOpen_interior) fun p hp => by
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> by_contra h5 <;> refine hp.2 (mem_interior_iff_mem_nhds.2 ?_)
      · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (not_le.1 h5)] with q
          hq using .inl (.inl hq.le)
      · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (not_le.1 h5)] with q
          hq using .inl (.inr hq.le)
      · filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds h5] with q hq
          using .inr fun h6 => hq (interior_subset h6))
    fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hU hp.1)
      refine ⟨_, ?_, he'.surjective (i := i) hi hp.1⟩
      filter_upwards [(he'.isOpen i).mem_nhds hi] with q hq using
        ⟨(he'.contMDiffOn i).contMDiffAt ((he'.isOpen i).mem_nhds hq), (he'.eq_zero_iff hq).symm⟩
  -- equations which do not depend on the time on `w`
  have h6 (p : {p : ℝ × M // p.2 ∈ S ∩ interior K}) : ∃ (O : Set (ℝ × M)) (k : ℝ × M → ℂ),
      IsOpen O ∧ p.1 ∈ O ∧ ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ k O ∧
        (∀ q ∈ O, ∃ n, q ∈ W n ∧ IsConformalAt (𝓘(ℝ, ℝ).prod I) k (g n) q) ∧
          ∃ v : M → ℂ, ∀ q ∈ O, q.2 ∈ S ∪ w → k q = v q.2 := by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hSW p.2.1)
    have hn' := (hg.isOpen n).mem_nhds hn
    obtain ⟨v, hv, hvs⟩ := hw p.1.2 p.2
    have hv' := continuous_snd.continuousAt.eventually hv
    obtain ⟨k, hk⟩ := exists_isConformalAt_of_im_eq_zero (f := g n) (v := v ∘ Prod.snd)
      (eventually_of_mem hn' fun q hq =>
        (hg.contMDiffOn n).contMDiffAt ((hg.isOpen n).mem_nhds hq)) (hg.surjective hn p.2.1)
      (hv'.mono fun q hq => hq.1.comp q hsnd.contMDiffAt) (by
        rw [mfderiv_comp p.1 (hv.self_of_nhds.1.mdifferentiableAt (by simp))
          (hsnd.mdifferentiableAt (by simp))]
        exact hvs.comp (hsd _)) (by
        filter_upwards [hv', hn'] with q hq hqn hq0 using (hg.eq_zero_iff hqn).2 (hq.2.1.1 hq0))
      (hv.self_of_nhds.2.1.2 p.2.1)
    obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hk hv') hn')
    refine ⟨O, k, hOo, hpO, fun q hq => (hO hq).1.1.1.contMDiffWithinAt,
      fun q hq => ⟨n, (hO hq).2, (hO hq).1.1.2.1⟩, v, fun q hq h => (hO hq).1.1.2.2 ?_⟩
    obtain h | h := h
    · rw [comp_apply, (hO hq).1.2.2.1.2 h, Complex.zero_im]
    · exact (hO hq).1.2.2.2 h
  choose O k hO hpO hk hc v hv using h6
  have hg' := hg.sumElim_of_isConformalAt hO hk hc
  obtain ⟨ψ, hψ, hψS, -, h⟩ := hg'.exists_isotopy (S := S ∪ w) hS' (fun n p hp hpS =>
      surjective_mfderiv_of_prod (((hg'.contMDiffOn n).contMDiffAt
        ((hg'.isOpen n).mem_nhds hp)).mdifferentiableAt (by simp)) (by
          filter_upwards [((hg'.isOpen n).preimage (Continuous.prodMk_left p.2)).mem_nhds hp]
            with t ht using (hg'.eq_zero_iff ht).2 hpS) (hg'.surjective hp hpS)) hK fun p hp => by
    by_cases hpK : p.2 ∈ interior K
    · refine ⟨.inr ⟨p, hp, hpK⟩, hpO _, ?_⟩
      filter_upwards [(hO _).mem_nhds (hpO ⟨p, hp, hpK⟩),
        (isOpen_interior.preimage continuous_snd).mem_nhds hpK] with q hq hqK hq'
      refine (hasDerivAt_const q.1 (v ⟨p, hp, hpK⟩ q.2)).congr_of_eventuallyEq ?_
      filter_upwards [((hO _).preimage (Continuous.prodMk_left q.2)).mem_nhds hq] with t ht
        using hv _ _ ht (hq'.resolve_left fun h5 => h5 (interior_subset hqK))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU hp)
      refine ⟨.inl (.inl (.inl i)), (hgW (.inl i)).2.2 ⟨⟨hp, .inr hpK⟩, .inr (hAK ⟨hp, hpK⟩), hi⟩,
        .of_forall fun q _ => ?_⟩
      show HasDerivAt (fun t => g (.inl (.inl i)) (t, q.2)) 0 q.1
      rw [(hgW (.inl i)).1]
      exact hasDerivAt_const q.1 (e i q.2)
  refine ⟨ψ, hψ, hψS, fun i j x hi hj => ?_⟩
  by_cases hxS : x ∈ S
  · have hx : ψ 1 x = x := hψS 1 x (.inr (.inl hxS))
    have h5 := h 1 (.inl (.inl (.inr j))) (.inl (.inl (.inl i))) x
      ((hgW (.inr j)).2.2 ⟨⟨hx.symm ▸ hxS, .inl (.inr (by norm_num))⟩, by norm_num, hj⟩)
      ((hgW (.inl i)).2.2 ⟨⟨hxS, .inl (.inl (by norm_num))⟩, .inl (by norm_num), hi⟩)
    rwa [Sum.elim_inl, Sum.elim_inl, (hgW (.inr j)).1, (hgW (.inl i)).1] at h5
  · refine .of_ne_zero ?_ ?_ (fun h => hxS ?_) (mt (he.eq_zero_iff hi).1 hxS)
    · filter_upwards [(ψ 1).contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((hf.isOpen j).mem_nhds hj)] with y hy
      exact ((hf.contMDiffOn j).contMDiffAt ((hf.isOpen j).mem_nhds hy)).comp y
        (ψ 1).contMDiff.contMDiffAt
    · filter_upwards [(he.isOpen i).mem_nhds hi] with y hy
        using (he.contMDiffOn i).contMDiffAt ((he.isOpen i).mem_nhds hy)
    · have h1 := (hf.eq_zero_iff hj).1 h
      exact (ψ 1).injective (hψS 1 _ (.inr (.inl h1))) ▸ h1

/-- **Two systems of local equations** of one submanifold which agree on the open set `A`, up to
factors and conjugation, differ by an isotopy in the compact set `K`, which contains a neighbourhood
of the other points of the submanifold. -/
theorem IsEquationSystem.exists_isotopy_of_isOpen {ι κ : Type*} {U : ι → Set M} {V : κ → Set M}
    {e : ι → M → ℂ} {f : κ → M → ℂ} (he : IsEquationSystem I S U e)
    (hf : IsEquationSystem I S V f) (hS : IsClosed S) (hU : S ⊆ ⋃ i, U i) (hV : S ⊆ ⋃ j, V j)
    {A K : Set M} (hA : IsOpen A) (hK : IsCompact K) (hAK : S \ interior K ⊆ A)
    (hef : ∀ i j, ∀ x ∈ A, x ∈ U i → x ∈ V j → IsConformalAt I (f j) (e i) x) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∀ t x, x ∉ K ∨ x ∈ S → ψ t x = x) ∧ ∀ i j x, x ∈ U i → ψ 1 x ∈ V j →
        IsConformalAt I (f j ∘ ψ 1) (e i) x := by
  obtain ⟨ψ, hψ, hψS, h⟩ := he.exists_isotopy_of_im_eq_zero (w := ∅) hf hS hU hV hA hK hAK hef
    fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hU hx.1)
      refine ⟨e i, ?_, he.surjective hi hx.1⟩
      filter_upwards [(he.isOpen i).mem_nhds hi] with y hy using
        ⟨(he.contMDiffOn i).contMDiffAt ((he.isOpen i).mem_nhds hy), he.eq_zero_iff hy, False.elim⟩
  exact ⟨ψ, hψ, fun t x hx => hψS t x (hx.imp_right .inl), h⟩

/-- **Two systems of local equations off a closed set.**  The theorem holds for the part of the
submanifold off the closed set `C`, which need not have local equations at the points of `C`. -/
theorem IsEquationSystem.exists_isotopy_of_isClosed {ι κ : Type*} {U : ι → Set M} {V : κ → Set M}
    {e : ι → M → ℂ} {f : κ → M → ℂ} (he : IsEquationSystem I S U e)
    (hf : IsEquationSystem I S V f) (hS : IsClosed S) {A C K w : Set M} (hC : IsClosed C)
    (hU : S \ C ⊆ ⋃ i, U i) (hV : S \ C ⊆ ⋃ j, V j) (hA : IsOpen A) (hK : IsCompact K)
    (hKC : Disjoint K C) (hAK : (S \ C) \ interior K ⊆ A)
    (hef : ∀ i j, ∀ x ∈ A, x ∈ U i → x ∈ V j → IsConformalAt I (f j) (e i) x)
    (hw : ∀ x ∈ S ∩ interior K, ∃ v : M → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v y ∧
      (v y = 0 ↔ y ∈ S) ∧ (y ∈ w → (v y).im = 0)) ∧ Surjective (mfderiv I 𝓘(ℝ, ℂ) v x)) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∀ t x, x ∉ K ∨ x ∈ S ∪ w → ψ t x = x) ∧ ∀ i j x, x ∉ C → x ∈ U i → ψ 1 x ∈ V j →
        IsConformalAt I (f j ∘ ψ 1) (e i) x := by
  let N : TopologicalSpace.Opens M := ⟨Cᶜ, hC.isOpen_compl⟩
  have hN : IsLocalDiffeomorph I I ∞ (Subtype.val : N → M) := isLocalDiffeomorph_subtype_val N
  have hNo : Topology.IsOpenEmbedding (Subtype.val : N → M) := N.isOpen.isOpenEmbedding_subtypeVal
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : SigmaCompactSpace N := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hi : Subtype.val ⁻¹' interior K = interior (Subtype.val ⁻¹' K : Set N) :=
    hNo.isOpenMap.preimage_interior_eq_interior_preimage hNo.continuous K
  obtain ⟨ψ, hψ, hψK, h⟩ := (he.comp_isLocalDiffeomorph hN).exists_isotopy_of_im_eq_zero
    (K := Subtype.val ⁻¹' K) (w := Subtype.val ⁻¹' w)
    (hf.comp_isLocalDiffeomorph hN) (hS.preimage hNo.continuous)
    (fun x hx => by simpa using hU ⟨hx, x.2⟩) (fun x hx => by simpa using hV ⟨hx, x.2⟩)
    (hA.preimage hNo.continuous) ((hNo.isInducing.isCompact_preimage_iff fun x hx =>
      ⟨⟨x, disjoint_left.1 hKC hx⟩, rfl⟩).2 hK)
    (fun x hx => hAK ⟨⟨hx.1, x.2⟩, fun h => hx.2 (hi ▸ h)⟩)
    (fun i j x hx hxi hxj => (hef i j x hx hxi hxj).comp hN.contMDiff) fun x hx => by
      obtain ⟨v, hv, hvs⟩ := hw x ⟨hx.1, hi.superset hx.2⟩
      refine ⟨v ∘ Subtype.val, ?_, ?_⟩
      · filter_upwards [hNo.continuous.continuousAt.eventually hv] with y hy
        exact ⟨hy.1.comp y hN.contMDiff.contMDiffAt, hy.2⟩
      · rw [mfderiv_comp x (hv.self_of_nhds.1.mdifferentiableAt (by simp))
          (hN.contMDiff.mdifferentiableAt (by simp))]
        exact hvs.comp ((hN x).mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain hN0 | hN0 := isEmpty_or_nonempty N
  · exact ⟨fun _ => .refl I M ∞, ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩,
      fun _ _ _ => rfl, fun i j x hx => (hN0.false ⟨x, hx⟩).elim⟩
  obtain ⟨L, hL, hψL⟩ := hψ.2.2
  obtain ⟨Φ, hΦ, hΦψ, hΦ0, hΦL⟩ := exists_diffeomorph_family_extend (P := ℝ) (g := fun t => ψ t)
    hNo hN.contMDiff (fun p => ((hN p).mfderivToContinuousLinearEquiv (by simp)).bijective) hψ.1
    (fun t => (ψ t).bijective) (fun t p => (((ψ t).isLocalDiffeomorph
      p).mfderivToContinuousLinearEquiv (by simp)).bijective) hL hψL
  have hΦK (t : ℝ) (x : M) (hx : x ∉ K ∨ x ∈ S ∪ w) : Φ t x = x := by
    by_cases hxC : x ∈ C
    · refine hΦL t x ?_
      rintro ⟨y, -, rfl⟩
      exact y.2 hxC
    · exact (hΦψ t ⟨x, hxC⟩).trans (congrArg Subtype.val (hψK t ⟨x, hxC⟩ hx))
  refine ⟨Φ, ⟨hΦ, Diffeomorph.ext (hΦ0 0 ?_), K, hK, fun t x hx => hΦK t x (.inl hx)⟩, hΦK,
    fun i j x hx hxi hxj => ?_⟩
  · rw [hψ.2.1]
    rfl
  · refine IsConformalAt.of_comp (φ := Subtype.val) ?_ (hN ⟨x, hx⟩)
    exact (h i j ⟨x, hx⟩ hxi (by rwa [mem_preimage, ← hΦψ])).congr
      (.of_forall fun y => congrArg (f j) (hΦψ 1 y)) .rfl

end Manifold
