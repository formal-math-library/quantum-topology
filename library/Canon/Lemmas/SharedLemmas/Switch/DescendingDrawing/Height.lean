import Canon.Lemmas.GaussDiagram.Descending.FreeArcs
import Canon.Lemmas.GaussDiagram.Descending.TreeMatch
import Canon.Lemmas.GaussDiagram.Formula.LongIsotopy

/-!
# Long knots over the curves of descending diagrams

A descending diagram of a singular long knot has a plane curve whose double points are the chords
and, at all its other crossings, the branch met first above.  A long knot resolves it if it has
the same projection and the same upper branches at these crossings, and a chosen upper branch at
each chord.  One height does this for all members of a smooth family of such curves, so the
resolutions of all descending diagrams with the same chords and signs are isotopic.

## Main definitions and results

* `SharedLemmas.DescendingDrawing.IsHeight`: the heights that resolve a descending diagram.
* `SharedLemmas.DescendingDrawing.Resolves`: the long knots that resolve it.
* `SharedLemmas.DescendingDrawing.isotopic_of_isDescPlane`: they are isotopic.
-/

open Set Filter Descending Knot
open scoped ContDiff Topology

noncomputable section

namespace SharedLemmas.DescendingDrawing

variable {k : ℕ} {τ : ChordTimes k} {ε : Fin k → ℝ} {ov : Fin k → Bool} {M M' η η' : ℝ}
  {p q : ℝ → ℝ × ℝ} {z : ℝ → ℝ} {K L : LongKnot}

/-- The height `z` resolves the descending diagram over the plane curve `p` with the chords `τ`:
the branch met first is above at the chord `i` exactly if `ov i` holds, and it is above at every
other crossing.  Where the curve `p` stops the height falls. -/
structure IsHeight (τ : ChordTimes k) (ov : Fin k → Bool) (p : ℝ → ℝ × ℝ) (z : ℝ → ℝ) : Prop where
  /-- The upper branch at a chord. -/
  pair : ∀ i, if ov i then z (τ.R i) < z (τ.L i) else z (τ.L i) < z (τ.R i)
  /-- The upper branch at another crossing. -/
  lt_of_lt : ∀ t s, t < s → p t = p s → IsPair τ t s ∨ z s < z t
  /-- The height falls where the curve stops. -/
  deriv_neg : ∀ t, deriv p t ≠ 0 ∨ deriv z t < 0

/-- The long knot `K` resolves the descending diagram over `p`, with the upper branches `ov` at the
chords. -/
def Resolves (τ : ChordTimes k) (ov : Fin k → Bool) (p : ℝ → ℝ × ℝ) (K : LongKnot) : Prop :=
  (∀ t, p t = (K t 0, K t 1)) ∧ IsHeight τ ov p fun t => K t 2

/-- A resolving height separates the points over each point of the plane. -/
theorem IsHeight.eq_of_eq (h : IsHeight τ ov p z) {t s : ℝ} (hp : p t = p s) (hz : z t = z s) :
    t = s := by
  have key : ∀ {t s}, t < s → p t = p s → z t ≠ z s := by
    intro t s hlt hp hz
    rcases h.lt_of_lt t s hlt hp with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h'
    · have := h.pair i
      split_ifs at this <;> linarith
    · exact absurd hlt (τ.lt i).not_gt
    · exact h'.ne' hz
  rcases lt_trichotomy t s with hlt | rfl | hlt
  · exact absurd hz (key hlt hp)
  · rfl
  · exact absurd hz.symm (key hlt hp.symm)

/-- A smooth family of plane curves with resolving heights is an isotopy of long knots. -/
theorem exists_isotopy {H : ℝ → ℝ → ℝ × ℝ} {Z : ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 x.2) (hZ : ContDiff ℝ ∞ fun x : ℝ × ℝ => Z x.1 x.2)
    (hM : ∀ s t, M ≤ |t| → H s t = (t, 0) ∧ Z s t = 0) (h : ∀ s, IsHeight τ ov (H s) (Z s)) :
    ∃ F : ℝ → LongKnot, (∀ s t, F s t = !₂[(H s t).1, (H s t).2, Z s t]) ∧
      (F 0).Isotopic (F 1) := by
  let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x => !₂[(H x.1 x.2).1, (H x.1 x.2).2, Z x.1 x.2]
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · simpa [f] using hH.fst
    · simpa [f] using hH.snd
    · simpa [f] using hZ
  have hs : ∀ s, ContDiff ℝ ∞ fun t => f (s, t) := fun s =>
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hline : ∀ s t, M ≤ |t| → f (s, t) = LongKnot.line t := fun s t ht => by
    simp [f, hM s t ht, LongKnot.line]
  have hder : ∀ s t, deriv (fun t => f (s, t)) t ≠ 0 := fun s t h0 => by
    have hc : ∀ i : Fin 3, HasDerivAt (fun u => f (s, u) i) 0 t := fun i => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
        ((hs s).differentiable (by simp) t).hasDerivAt
      rwa [h0, map_zero] at this
    exact ((h s).deriv_neg t).elim (· ((hc 0).prodMk (hc 1)).deriv) fun h2 => h2.ne (hc 2).deriv
  have hinj : ∀ s, Function.Injective fun t => f (s, t) := fun s t u e => by
    have e' : ∀ i : Fin 3, f (s, t) i = f (s, u) i := fun i => congrArg (· i) e
    exact (h s).eq_of_eq (Prod.ext (e' 0) (e' 1)) (e' 2)
  let F : ℝ → LongKnot := fun s => ⟨fun t => f (s, t), hs s, hder s, hinj s, M, hline s⟩
  exact ⟨F, fun s t => rfl, F, hf, ⟨M, hline⟩, rfl, rfl⟩

/-- Long knots which resolve one descending diagram with the same upper branches are isotopic. -/
theorem Resolves.isotopic (hK : Resolves τ ov p K) (hL : Resolves τ ov p L) : K.Isotopic L := by
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have h0 : ∀ u, 0 ≤ σ u := Real.smoothTransition.nonneg
  have h1 : ∀ u, 0 ≤ 1 - σ u := fun u => sub_nonneg.2 (Real.smoothTransition.le_one u)
  have key : ∀ u {a b a' b' : ℝ}, a < b → a' < b' →
      (1 - σ u) * a + σ u * a' < (1 - σ u) * b + σ u * b' := by
    intro u a b a' b' hab hab'
    rcases (h0 u).eq_or_lt with he | hlt
    · rw [← he]; simpa using hab
    · nlinarith [mul_lt_mul_of_pos_left hab' hlt, mul_le_mul_of_nonneg_left hab.le (h1 u)]
  have hc : ∀ (N : LongKnot) i, ContDiff ℝ ∞ fun t => N t i := fun N i =>
    contDiff_euclidean.1 N.contDiff' i
  have hσs : ContDiff ℝ ∞ fun x : ℝ × ℝ => σ x.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  have hp : ContDiff ℝ ∞ p := by
    rw [funext hK.1]
    exact (hc K 0).prodMk (hc K 1)
  have hz : ∀ u, IsHeight τ ov p fun t => (1 - σ u) * K t 2 + σ u * L t 2 := by
    refine fun u => ⟨fun i => ?_, fun t s hts he => ?_, fun t => ?_⟩
    · have a := hK.2.pair i
      have b := hL.2.pair i
      split_ifs at a b ⊢ <;> exact key u a b
    · exact (hK.2.lt_of_lt t s hts he).elim .inl fun a =>
        (hL.2.lt_of_lt t s hts he).imp_right fun b => key u a b
    · refine or_iff_not_imp_left.2 fun hp0 => ?_
      have a := (hK.2.deriv_neg t).resolve_left hp0
      have b := (hL.2.deriv_neg t).resolve_left hp0
      have hd : HasDerivAt (fun t => (1 - σ u) * K t 2 + σ u * L t 2)
          ((1 - σ u) * deriv (fun t => K t 2) t + σ u * deriv (fun t => L t 2) t) t :=
        (((hc K 2).differentiable (by simp) t).hasDerivAt.const_mul _).add
          (((hc L 2).differentiable (by simp) t).hasDerivAt.const_mul _)
      rw [hd.deriv]
      simpa using key u a b
  obtain ⟨R, hR⟩ := K.eq_line'
  obtain ⟨R', hR'⟩ := L.eq_line'
  obtain ⟨F, hF, hiso⟩ := exists_isotopy (M := max R R') (hp.comp contDiff_snd)
    (((contDiff_const.sub hσs).mul ((hc K 2).comp contDiff_snd)).add
      (hσs.mul ((hc L 2).comp contDiff_snd)))
    (fun u t ht => by
      simp [hK.1 t, hR t (le_of_max_le_left ht), hR' t (le_of_max_le_right ht), LongKnot.line]) hz
  have e0 : F 0 = K := LongKnot.ext fun t => by
    ext i
    fin_cases i <;> simp [hF, hK.1 t, hσ, Real.smoothTransition.zero_of_nonpos le_rfl]
  have e1 : F 1 = L := LongKnot.ext fun t => by
    ext i
    fin_cases i <;> simp [hF, hL.1 t, hσ]
  rwa [e0, e1] at hiso

/-- One height resolves all descending diagrams with the chords `τ`, the prohibited parameters being
those with margin `η`. -/
theorem exists_height (hM : τ.Within M) (hη : 0 < η) (ov : Fin k → Bool) :
    ∃ z : ℝ → ℝ, ContDiff ℝ ∞ z ∧ (∀ t, M ≤ |t| → z t = 0) ∧
      ∀ {ε p}, IsDescPlane τ ε M η p → IsHeight τ ov p z := by
  classical
  set A := closure (τ.prohibited M η)ᶜ with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (t := Icc (-M) M) (fun t ht =>
      ⟨by by_contra hc; exact ht (.inl (by linarith)),
        by by_contra hc; exact ht (.inr (.inl (by linarith)))⟩) isClosed_Icc)
  -- the upper ends of the chords
  set U : Finset ℝ := Finset.univ.image fun i => if ov i then τ.L i else τ.R i with hU
  have hUe : U ⊆ τ.ends := fun t ht => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact τ.mem_ends.2 ⟨i, by split_ifs <;> simp⟩
  set Z := {t : ℝ | M ≤ |t|} with hZ
  have hZc : IsClosed Z := isClosed_le continuous_const continuous_abs
  have hZe : ∀ t ∈ τ.ends, t ∉ Z := fun t ht h =>
    (abs_lt.2 (hM.mem_Ioo ht)).not_ge h
  have hint : Z ∪ τ.ends ⊆ Aᶜ := by
    rw [hA, closure_compl, compl_compl]
    rintro t (ht | ht)
    · rcases le_abs.1 (show M ≤ |t| from ht) with h | h
      · exact interior_maximal (fun u hu => .inr (.inl (le_of_lt hu))) isOpen_Ioi
          (show M - η < t by linarith)
      · exact interior_maximal (fun u hu => .inl (le_of_lt hu)) isOpen_Iio
          (show t < -M + η by linarith)
    · refine interior_maximal (t := Ioo (t - η) (t + η)) (fun u hu => ?_) isOpen_Ioo
        ⟨by linarith, by linarith⟩
      obtain ⟨i, rfl | rfl⟩ := τ.mem_ends.1 (Finset.mem_coe.1 ht)
      · exact .inr (.inr ⟨i, .inl ⟨by linarith [hu.1, τ.prev_lt hM i], hu.2.le⟩⟩)
      · exact .inr (.inr ⟨i, .inr (Ioo_subset_Icc_self hu)⟩)
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := RibbonGraphB.exists_contDiff_cutoff hAc
    (hZc.union τ.ends.finite_toSet.isClosed) (disjoint_left.2 fun t ht h => hint h ht)
  obtain ⟨ψ, hψ, hψ1, hψ0⟩ := RibbonGraphB.exists_contDiff_cutoff U.finite_toSet.isCompact
    ((hZc.union (τ.ends \ U).finite_toSet.isClosed).union hAc.isClosed)
    (disjoint_left.2 fun t ht h => by
      have hte := hUe (Finset.mem_coe.1 ht)
      rcases h with (h | h) | h
      · exact hZe t hte h
      · exact (Finset.mem_sdiff.1 (Finset.mem_coe.1 h)).2 ht
      · exact hint (.inr hte) h)
  have hval : ∀ t ∈ τ.ends, χ t * -(t + M) + ψ t = if t ∈ U then 1 else 0 := fun t ht => by
    rw [(hχ0 t (.inr ht)).self_of_nhds]
    split_ifs with h
    · simp [(hψ1 t h).self_of_nhds]
    · simp [(hψ0 t (.inl (.inr (Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨ht, h⟩))))).self_of_nhds]
  have hdir : ∀ t ∉ τ.prohibited M η, (fun t => χ t * -(t + M) + ψ t) =ᶠ[𝓝 t] fun t => -(t + M) :=
    fun t ht => by
      filter_upwards [hχ1 t (subset_closure ht), hψ0 t (.inr (subset_closure ht))] with u h1 h2
      simp [h1, h2]
  refine ⟨fun t => χ t * -(t + M) + ψ t, (hχ.mul (by fun_prop)).add hψ, fun t ht => by
    simp [(hχ0 t (.inl ht)).self_of_nhds, (hψ0 t (.inl (.inl ht))).self_of_nhds],
    fun {ε p} h => ⟨fun i => ?_, fun t s hts he => ?_, fun t => ?_⟩⟩
  · have hL : τ.L i ∈ U ↔ ov i := by
      simp only [hU, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨i, if_pos h⟩⟩
      split_ifs at hj with h'
      · exact τ.mono.injective hj ▸ h'
      · exact absurd hj (τ.R_ne_L j i)
    have hR : τ.R i ∈ U ↔ ¬ ov i := by
      simp only [hU, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨i, if_neg h⟩⟩
      split_ifs at hj with h'
      · exact absurd hj.symm (τ.R_ne_L i j)
      · exact τ.R_injective hj ▸ h'
    rw [hval _ (τ.mem_ends.2 ⟨i, .inl rfl⟩), hval _ (τ.mem_ends.2 ⟨i, .inr rfl⟩)]
    by_cases ho : ov i <;> simp [hL, hR, ho]
  · by_cases ht : t ∈ τ.prohibited M η
    · exact .inl ((h.unique t ht s he.symm).resolve_left hts.ne')
    by_cases hs : s ∈ τ.prohibited M η
    · obtain ⟨i, hi⟩ := (h.unique s hs t he).resolve_left hts.ne
      exact .inl ⟨i, hi.symm.imp And.symm And.symm⟩
    have h1 := (hdir t ht).self_of_nhds
    have h2 := (hdir s hs).self_of_nhds
    exact .inr (by dsimp only at h1 h2 ⊢; linarith)
  · by_cases ht : t ∈ τ.prohibited M η
    · exact .inl (h.deriv_ne_zero t ht)
    · exact .inr ((hdir t ht).deriv_eq.trans_lt (by simp))

/-- The resolutions of two descending diagrams whose plane curves are connected are isotopic, and
one has resolutions if the other has. -/
theorem isotopic_of_connected (h : Connected τ ε p q) :
    ((∃ K, Resolves τ ov p K) ↔ ∃ K, Resolves τ ov q K) ∧
      ∀ K L, Resolves τ ov p K → Resolves τ ov q L → K.Isotopic L := by
  induction h with
  | rel p q h =>
    obtain ⟨M, η, H, hH, h0, h1⟩ := h
    obtain rfl : H 0 = p := funext h0
    obtain rfl : H 1 = q := funext h1
    obtain ⟨z, hz, hzM, hzH⟩ := exists_height (hH.isDescPlane 0).within (hH.isDescPlane 0).pos ov
    obtain ⟨F, hF, hiso⟩ := exists_isotopy hH.contDiff (hz.comp contDiff_snd)
      (fun s t ht => ⟨(hH.isDescPlane s).eq_axis t ht, hzM t ht⟩) fun s => hzH (hH.isDescPlane s)
    have hF' : ∀ s, Resolves τ ov (H s) (F s) := fun s =>
      ⟨fun t => by simp [hF], by simpa [hF] using hzH (hH.isDescPlane s)⟩
    exact ⟨⟨fun _ => ⟨_, hF' 1⟩, fun _ => ⟨_, hF' 0⟩⟩, fun K L hK hL =>
      ((hK.isotopic (hF' 0)).trans hiso).trans ((hF' 1).isotopic hL)⟩
  | refl p => exact ⟨Iff.rfl, fun K L hK hL => hK.isotopic hL⟩
  | symm p q _ ih => exact ⟨ih.1.symm, fun K L hK hL => (ih.2 L K hL hK).symm⟩
  | trans p q r _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun K L hK hL => ?_⟩
    obtain ⟨N, hN⟩ := ih₁.1.1 ⟨K, hK⟩
    exact (ih₁.2 K N hK hN).trans (ih₂.2 N L hN hL)

/-- **The resolutions of descending diagrams with the same chords and signs are isotopic.** -/
theorem isotopic_of_isDescPlane (hp : IsDescPlane τ ε M η p) (hq : IsDescPlane τ ε M' η' q)
    (hK : Resolves τ ov p K) (hL : Resolves τ ov q L) : K.Isotopic L := by
  obtain ⟨N, δ, e, ρ, p', q', hgap, heδ, hρ, hρe, hp', hq', hc, hd, h⟩ := exists_treeMatch hp hq
  exact (isotopic_of_connected ((hc.trans _ _ _
    (connected_of_eqOn_thick hp' hq' hgap heδ hρ hρe h)).trans _ _ _ (hd.symm _ _))).2 K L hK hL

end SharedLemmas.DescendingDrawing
