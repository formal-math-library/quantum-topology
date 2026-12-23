import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumberDiagram
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Visit

/-!
# The framing number of the blackboard framing

Shifted horizontally at right angles to its shadow, a component passes under itself once at each of
its self-crossings, with the local writhe. So its blackboard framing number is the sum of these
writhes, and for a knot the writhe of the diagram.

For small shifts the meeting points of the two shadows are found by the inverse function theorem at
the crossings; compactness excludes all others.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

variable {L : Link} {D : LinkDiagram}

/-- A plane vector turned a quarter anticlockwise. -/
private def turn (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

/-- The difference between the shadow of component `i` and that of its horizontal shift, paired
with the size of the shift. -/
private def gap (L : Link) (i : Fin L.numComponents) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (L.shadow i p.1.1 - L.shadow i p.1.2 - p.2 • turn (deriv (L.shadow i) p.1.2), p.2)

private lemma exists_equiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : V → V} {Λ : V →L[ℝ] V} {x : V} (h : HasStrictFDerivAt f Λ x)
    (hΛ : ∀ v, Λ v = 0 → v = 0) :
    ∃ e : V ≃L[ℝ] V, HasStrictFDerivAt f (e : V →L[ℝ] V) x :=
  ⟨(LinearEquiv.ofInjectiveEndo Λ.toLinearMap
    ((injective_iff_map_eq_zero _).2 hΛ)).toContinuousLinearEquiv, h⟩

private lemma hasStrictFDerivAt_gap (i : Fin L.numComponents) {a b : ℝ}
    (hne : Link.planeCross (deriv (L.shadow i) a) (deriv (L.shadow i) b) ≠ 0) :
    ∃ e : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ),
      HasStrictFDerivAt (gap L i) (e : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ)) ((a, b), 0) := by
  have hs := L.contDiff_shadow_infty i
  have hd : ContDiff ℝ ∞ (deriv (L.shadow i)) := (contDiff_infty_iff_deriv.mp hs).2
  have hN : ContDiff ℝ ∞ fun t => turn (deriv (L.shadow i) t) := hd.snd.neg.prodMk hd.fst
  let A : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let B : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let E : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  have h1 := ((hs.contDiffAt (x := a)).hasStrictDerivAt (by simp)).hasStrictFDerivAt.comp
    ((a, b), (0 : ℝ)) A.hasStrictFDerivAt
  have h2 := ((hs.contDiffAt (x := b)).hasStrictDerivAt (by simp)).hasStrictFDerivAt.comp
    ((a, b), (0 : ℝ)) B.hasStrictFDerivAt
  have h3 := ((hN.contDiffAt (x := b)).hasStrictDerivAt (by simp)).hasStrictFDerivAt.comp
    ((a, b), (0 : ℝ)) B.hasStrictFDerivAt
  have h := ((h1.sub h2).sub (E.hasStrictFDerivAt.smul h3)).prodMk
    (E.hasStrictFDerivAt (x := ((a, b), (0 : ℝ))))
  refine exists_equiv (f := gap L i) h fun v hv => ?_
  simp [A, B, E, turn, Prod.ext_iff] at hv
  obtain ⟨⟨e1, e2⟩, e3⟩ := hv
  rw [e3] at e1 e2
  simp only [Link.planeCross] at hne
  have k1 : v.1.1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right hne
    linear_combination (deriv (L.shadow i) b).2 * e1 - (deriv (L.shadow i) b).1 * e2
  have k2 : v.1.2 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right hne
    linear_combination (deriv (L.shadow i) a).2 * e1 - (deriv (L.shadow i) a).1 * e2
  simp [Prod.ext_iff, k1, k2, e3]

/-- Near the diagonal the shifted shadow misses the shadow. -/
private lemma eventually_gap_ne (hg : L.IsGeneric) (i : Fin L.numComponents) (b₀ : ℝ) (k : ℤ) :
    ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (0, (b₀ + k, b₀)), 0 < p.1 → (gap L i (p.2, p.1)).1 ≠ 0 := by
  have hs := L.contDiff_shadow_infty i
  have hd : Continuous (deriv (L.shadow i)) := (contDiff_infty_iff_deriv.mp hs).2.continuous
  set d := deriv (L.shadow i)
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (b₀, b₀), 0 < (d p.1).1 * (d p.2).1 + (d p.1).2 * (d p.2).2 := by
    refine continuousAt_const.eventually_lt (by fun_prop) ?_
    have : (d b₀).1 ≠ 0 ∨ (d b₀).2 ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hg.immersed i b₀ (Prod.ext h.1 h.2)
    rcases this with h | h <;> simp only [← sq] <;> positivity
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hpos
  have hnear : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (0, (b₀ + k, b₀)),
      p.2.1 - k ∈ Ioo (b₀ - η) (b₀ + η) ∧ p.2.2 ∈ Ioo (b₀ - η) (b₀ + η) := by
    refine ((continuous_snd.fst.sub continuous_const).continuousAt.eventually_mem
      (Ioo_mem_nhds ?_ ?_)).and (continuous_snd.snd.continuousAt.eventually_mem
      (Ioo_mem_nhds ?_ ?_)) <;> simp [hη]
  filter_upwards [hnear] with ⟨ε, a, b⟩ ⟨ha, hb⟩ hε he
  simp only at ha hb hε he
  have hshift : L.shadow i (a - k) = L.shadow i a := by
    rw [← L.shadow_add_int i (a - k) k, sub_add_cancel]
  simp only [gap, turn, ← hshift, sub_eq_zero] at he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp at h1 h2
  let f : ℝ → ℝ := fun x => (L.shadow i x).1 * (d b).1 + (L.shadow i x).2 * (d b).2
  have hf : ∀ x, HasDerivAt f ((d x).1 * (d b).1 + (d x).2 * (d b).2) x := fun x => by
    have hx := (hs.differentiable (by simp) x).hasDerivAt
    exact (((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt x hx).mul_const _).add
      (((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt x hx).mul_const _)
  have hmono : StrictMonoOn f (Ioo (b₀ - η) (b₀ + η)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x _ => (hf x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hf x).deriv]
    refine hball (y := (x, b)) ?_
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hb.1], by linarith [hb.2]⟩
  have hab : a - k = b := by
    refine hmono.injOn ha hb ?_
    simp only [f]
    linear_combination (d b).1 * h1 + (d b).2 * h2
  rw [hab] at h1 h2
  refine hg.immersed i b (Prod.ext ?_ ?_)
  · simpa [hε.ne'] using h2
  · simpa [hε.ne'] using h1

namespace LinkDiagram.Visits

/-- The blackboard framing number of a component is the sum of the local writhes of the crossings
at which both strands lie on it. -/
theorem framingNumber_blackboard (V : D.Visits L) (i : Fin L.numComponents) :
    (L.blackboard V.generic.immersed).framingNumber i =
      ∑ c, if (V.strand (c, true)).1 = i ∧ (V.strand (c, false)).1 = i then D.sign c else 0 := by
  classical
  obtain ⟨hg, strand, hinj, hrange, hmeets, hhigher, hpositive, -, -⟩ := V
  refine (L.blackboard hg.immersed).framingNumber_eq_of_hasPushOffLinking i ?_
  have hcross := fun c => And.intro (hmeets c) (And.intro (hhigher c) (hpositive c))
  set γ := L.curve i with hγ
  set bb := blackboardField γ with hbb
  set d := deriv (L.shadow i) with hd
  have hloop := (L.blackboard hg.immersed).eventually_areDisjointLoops_pushOff_framing i
  let S := {x : Fin D.numCrossings × Bool // (strand x).1 = i ∧ (strand (x.1, !x.2)).1 = i}
  set lim : S → ℝ × ℝ := fun x => ((strand x.1).2, (strand (x.1.1, !x.1.2)).2) with hlim
  have hmem : ∀ x, (strand x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((hrange _).1 ⟨x, rfl⟩).1
  have hflip : ∀ x, strand x ≠ strand (x.1, !x.2) := fun x => hinj.ne fun h => by
    simpa using congrArg Prod.snd h
  have hsh : ∀ x, L.shadow (strand x).1 (strand x).2 =
      L.shadow (strand (x.1, !x.2)).1 (strand (x.1, !x.2)).2 := fun ⟨c, b⟩ => by
    cases b
    exacts [(hcross c).1.symm, (hcross c).1]
  have hlim0 : ∀ x : S, gap L i (lim x, 0) = (0, 0) := fun x => by
    have := hsh x.1
    rw [x.2.1, x.2.2] at this
    simp [gap, hlim, this]
  have hne : ∀ x : S, Link.planeCross (d (lim x).1) (d (lim x).2) ≠ 0 := fun x => by
    have := hg.transverse _ _ (hmem _) (hmem _) (hflip x.1) (hsh x.1)
    rwa [x.2.1, x.2.2] at this
  choose e he using fun x : S => hasStrictFDerivAt_gap i (hne x)
  let w : S → ℝ → ℝ × ℝ := fun x ε => ((he x).localInverse _ _ _ (0, ε)).1
  have hw : ∀ x, Tendsto (w x) (𝓝 0) (𝓝 (lim x)) := fun x => by
    have h1 := (he x).localInverse_continuousAt
    have h2 := (he x).localInverse_apply_image
    rw [hlim0] at h1 h2
    have h3 : Tendsto (fun ε : ℝ => ((0 : ℝ × ℝ), ε)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
    have h4 := (continuous_fst.tendsto _).comp (h1.tendsto.comp h3)
    rwa [h2] at h4
  have hwgap : ∀ x, ∀ᶠ ε in 𝓝 0, (gap L i (w x ε, ε)).1 = 0 := fun x => by
    have h := (he x).eventually_right_inverse
    rw [hlim0] at h
    have h3 : Tendsto (fun ε : ℝ => ((0 : ℝ × ℝ), ε)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
    filter_upwards [h3.eventually h] with ε hε
    have h2 : ((he x).localInverse _ _ _ (0, ε)).2 = ε := congrArg Prod.snd hε
    have : (w x ε, ε) = (he x).localInverse _ _ _ (0, ε) := Prod.ext rfl h2.symm
    rw [this, hε]
  have hgap_int : ∀ (a b ε : ℝ) (k l : ℤ),
      gap L i ((a + k, b + l), ε) = gap L i ((a, b), ε) := fun a b ε k l => by
    simp [gap, Link.shadow_add_int, Link.deriv_shadow_add_int]
  let P : ℝ → ℝ × ℝ → Prop := fun ε y => 0 < ε → (gap L i (y, ε)).1 = 0 →
    ∃ x : S, ∃ k l : ℤ, y = ((w x ε).1 + k, (w x ε).2 + l)
  have hlocal : ∀ y : ℝ × ℝ, ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0, y), P z.1 z.2 := by
    rintro ⟨a, b⟩
    by_cases h0 : L.shadow i a = L.shadow i b
    · by_cases hdiag : ∃ k : ℤ, a = b + k
      · obtain ⟨k, rfl⟩ := hdiag
        filter_upwards [eventually_gap_ne hg i b k] with z hz hε h
        exact absurd h (hz hε)
      have hfr : ∀ t : ℝ, L.shadow i (Int.fract t) = L.shadow i t := fun t => by
        conv_rhs => rw [← Int.fract_add_floor t, L.shadow_add_int]
      have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
        ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      have hnefr : Int.fract a ≠ Int.fract b := fun h => hdiag <| by
        obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h
        exact ⟨k, by linarith⟩
      have hab : L.shadow i (Int.fract b) = L.shadow i (Int.fract a) := by rw [hfr, hfr, h0]
      obtain ⟨x, hx⟩ := (hrange (i, Int.fract a)).2 ⟨hI a, (i, Int.fract b), hI b, fun h => by
        obtain ⟨-, k, hk⟩ := h
        exact hdiag ⟨k + ⌊a⌋ - ⌊b⌋, by
          push_cast; linarith [Int.fract_add_floor a, Int.fract_add_floor b, hk]⟩, hab⟩
      have hx' : strand (x.1, !x.2) = (i, Int.fract b) := by
        rcases hg.double (strand x) (strand (x.1, !x.2)) (i, Int.fract b) (hmem _) (hmem _) (hI b)
          (hsh x) (by rw [hx]; exact hab.symm) with h | h | h
        · exact absurd h (hflip x)
        · rw [hx] at h
          exact absurd (congrArg Prod.snd h) hnefr
        · exact h
      let X : S := ⟨x, by rw [hx], by rw [hx']⟩
      have hl : lim X = (Int.fract a, Int.fract b) := by simp [hlim, X, hx, hx']
      have hmap : Tendsto (fun z : ℝ × (ℝ × ℝ) =>
          ((z.2.1 + (-⌊a⌋ : ℤ), z.2.2 + (-⌊b⌋ : ℤ)), z.1)) (𝓝 (0, (a, b))) (𝓝 (lim X, 0)) := by
        refine (Continuous.tendsto' (by fun_prop) _ _ ?_)
        simp [hl, Int.fract, sub_eq_add_neg]
      filter_upwards [hmap.eventually (he X).eventually_left_inverse] with z hz hε h
      have hz0 : gap L i ((z.2.1 + (-⌊a⌋ : ℤ), z.2.2 + (-⌊b⌋ : ℤ)), z.1) = (0, z.1) := by
        rw [hgap_int]
        exact Prod.ext h rfl
      rw [hz0] at hz
      refine ⟨X, ⌊a⌋, ⌊b⌋, ?_⟩
      have : w X z.1 = (z.2.1 + (-⌊a⌋ : ℤ), z.2.2 + (-⌊b⌋ : ℤ)) := congrArg Prod.fst hz
      simp [this]
    · have hc : Continuous fun z : ℝ × (ℝ × ℝ) => (gap L i (z.2, z.1)).1 := by
        have h1 := (L.contDiff_shadow_infty i).continuous
        have h2 := (contDiff_infty_iff_deriv.mp (L.contDiff_shadow_infty i)).2.continuous
        unfold gap turn
        fun_prop
      filter_upwards [(isOpen_ne_fun hc continuous_const).mem_nhds
        (show (0, (a, b)) ∈ {z : ℝ × (ℝ × ℝ) | (gap L i (z.2, z.1)).1 ≠ 0} by
          simp [gap, sub_eq_zero, h0])] with z hz _ h
      exact absurd h hz
  have hall := (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (P := P) fun y _ => hlocal y
  have hsep : ∀ x y : S, ∀ᶠ ε in 𝓝 0,
      (∃ k : ℤ, (w y ε).2 - (w x ε).2 = k) → y = x := fun x y => by
    by_cases hxy : y = x
    · exact .of_forall fun _ _ => hxy
    have hnot : (lim y).2 - (lim x).2 ∈ (range fun k : ℤ => (k : ℝ))ᶜ := by
      rintro ⟨k, hk⟩
      simp only [hlim] at hk
      have h1 := hmem (y.1.1, !y.1.2)
      have h2 := hmem (x.1.1, !x.1.2)
      have hk0 : k = 0 := by
        have : (-1 : ℝ) < k ∧ (k : ℝ) < 1 :=
          ⟨by linarith [h1.1, h2.2, hk], by linarith [h1.2, h2.1, hk]⟩
        obtain ⟨a1, a2⟩ := this
        have : -1 < k := by exact_mod_cast a1
        have : k < 1 := by exact_mod_cast a2
        omega
      subst hk0
      have : (y.1.1, !y.1.2) = (x.1.1, !x.1.2) :=
        hinj (Prod.ext (y.2.2.trans x.2.2.symm) (by simpa [sub_eq_zero] using hk.symm))
      exact hxy (Subtype.ext (Prod.ext (congrArg Prod.fst this :)
        (by simpa using congrArg Prod.snd this)))
    filter_upwards [((continuous_snd.tendsto _).comp (hw y) |>.sub
      ((continuous_snd.tendsto _).comp (hw x))).eventually_mem
      (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.mem_nhds hnot)] with ε hε
    rintro ⟨k, hk⟩
    exact absurd ⟨k, hk.symm⟩ hε
  have hγ' : Continuous (deriv γ) := (contDiff_infty_iff_deriv.mp (L.smooth i)).2.continuous
  have hbs : ContDiff ℝ ∞ bb := ((L.blackboard hg.immersed).isFraming i).smooth
  have hbs' : Continuous (deriv bb) := (contDiff_infty_iff_deriv.mp hbs).2.continuous
  have hside : ∀ x : S, ∀ᶠ ε in 𝓝 0, (x.1.2 = true ↔ (γ (w x ε).2 + ε • bb (w x ε).2) 2 <
      γ (w x ε).1 2) := fun x => by
    have hc : ∀ ε, (γ (w x ε).2 + ε • bb (w x ε).2) 2 = γ (w x ε).2 2 := fun ε => by
      simp [hbb, blackboardField]
    have hz : Continuous fun t => γ t 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (L.smooth i).continuous
    have ht1 := (hz.tendsto _).comp ((continuous_fst.tendsto _).comp (hw x))
    have ht2 := (hz.tendsto _).comp ((continuous_snd.tendsto _).comp (hw x))
    simp only [hc]
    obtain ⟨⟨c, b⟩, hc1, hc2⟩ := x
    have hh := (hcross c).2.1
    cases b
    · simp only [Bool.not_false] at hc2
      rw [hc1, hc2] at hh
      filter_upwards [ht1.eventually_lt ht2 hh] with ε hε
      simpa using hε.le
    · simp only [Bool.not_true] at hc2
      rw [hc1, hc2] at hh
      filter_upwards [ht2.eventually_lt ht1 hh] with ε hε
      simpa using hε
  let cr : S → ℝ → ℝ := fun x ε => Link.planeCross (d (w x ε).1)
    ((deriv γ (w x ε).2 + ε • deriv bb (w x ε).2) 0,
      (deriv γ (w x ε).2 + ε • deriv bb (w x ε).2) 1)
  have hderiv : ∀ t, d t = (deriv γ t 0, deriv γ t 1) := fun t => L.deriv_shadow i t
  have hsign : ∀ x : S, x.1.2 = true →
      ∀ᶠ ε in 𝓝 0, cr x ε ≠ 0 ∧ (0 < cr x ε ↔ D.isPositive x.1.1 = true) := fun x hx => by
    have hd' : Continuous d :=
      (contDiff_infty_iff_deriv.mp (L.contDiff_shadow_infty i)).2.continuous
    have hF : Continuous fun z : (ℝ × ℝ) × ℝ => Link.planeCross (d z.1.1)
        ((deriv γ z.1.2 + z.2 • deriv bb z.1.2) 0, (deriv γ z.1.2 + z.2 • deriv bb z.1.2) 1) := by
      unfold Link.planeCross
      fun_prop
    have ht : Tendsto (cr x) (𝓝 0) (𝓝 (Link.planeCross (d (lim x).1) (d (lim x).2))) := by
      have := (hF.tendsto (lim x, 0)).comp ((hw x).prodMk_nhds tendsto_id)
      simpa [Function.comp_def, cr, hderiv (lim x).2] using this
    obtain ⟨⟨c, b⟩, hc1, hc2⟩ := x
    obtain rfl : b = true := hx
    simp only [Bool.not_true] at hc2
    have h3 := (hcross c).2.2
    rw [hc1, hc2] at h3
    rcases lt_or_gt_of_ne (hne ⟨(c, true), hc1, hc2⟩) with h | h
    · filter_upwards [ht.eventually_lt_const h] with ε hε
      exact ⟨hε.ne, iff_of_false hε.not_gt fun hp => (h3.1 hp).not_gt h⟩
    · filter_upwards [ht.eventually_const_lt h] with ε hε
      exact ⟨hε.ne', iff_of_true hε (h3.2 h)⟩
  filter_upwards [self_mem_nhdsWithin, hloop,
    (hall.and ((eventually_all.2 hwgap).and ((eventually_all.2 fun x => eventually_all.2 (hsep x)).and
      ((eventually_all.2 hside).and (eventually_all.2 fun x => eventually_imp_distrib_left.2
        (hsign x)))))).filter_mono nhdsWithin_le_nhds] with ε (hε : 0 < ε) hdis
    ⟨hall, hwgap, hsep, hside, hsign⟩
  let T := {c : Fin D.numCrossings // (strand (c, true)).1 = i ∧ (strand (c, false)).1 = i}
  let X : T → S := fun c => ⟨(c.1, true), c.2.1, c.2.2⟩
  replace hdis : AreDisjointLoops γ fun t => γ t + ε • bb t := hdis
  have hδper : Function.Periodic (fun t => γ t + ε • bb t) 1 := hdis.periodic_right
  have hfrac : ∀ t, γ (Int.fract t) + ε • bb (Int.fract t) = γ t + ε • bb t := fun t => by
    have := hδper.sub_int_mul_eq (x := t) ⌊t⌋
    simp only [mul_one] at this
    exact this
  have hmeet : ∀ a b, (gap L i ((a, b), ε)).1 = 0 ↔
      γ a 0 = (γ b + ε • bb b) 0 ∧ γ a 1 = (γ b + ε • bb b) 1 := fun a b => by
    simp [gap, turn, hbb, blackboardField, Link.shadow, L.deriv_shadow, hγ, Prod.ext_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hfind : ∀ a b, γ a 0 = (γ b + ε • bb b) 0 → γ a 1 = (γ b + ε • bb b) 1 →
      ∃ x : S, ∃ k l : ℤ, a = (w x ε).1 + k ∧ b = (w x ε).2 + l := fun a b e0 e1 => by
    obtain ⟨x, k, l, hxkl⟩ := hall (Int.fract a, Int.fract b)
      ⟨⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩,
        Int.fract_nonneg b, (Int.fract_lt_one b).le⟩ hε <| by
      have := hgap_int (Int.fract a) (Int.fract b) ε ⌊a⌋ ⌊b⌋
      rw [Int.fract_add_floor, Int.fract_add_floor] at this
      rw [← this]
      exact (hmeet a b).2 ⟨e0, e1⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxkl
    exact ⟨x, k + ⌊a⌋, l + ⌊b⌋, by push_cast; linarith [Int.fract_add_floor a],
      by push_cast; linarith [Int.fract_add_floor b]⟩
  have hper : ∀ (t : ℝ) (k : ℤ), γ (t + k) = γ t := fun t k => L.curve_add_int i t k
  have hδ' : ∀ t, deriv (fun t => γ t + ε • bb t) t = deriv γ t + ε • deriv bb t := fun t =>
    (((L.smooth i).differentiable (by simp) t).hasDerivAt.add
      ((hbs.differentiable (by simp) t).hasDerivAt.const_smul ε)).deriv
  have hδ'per : ∀ t, deriv γ (Int.fract t) + ε • deriv bb (Int.fract t) =
      deriv γ t + ε • deriv bb t := fun t => by
    have := (GaussIntegral.periodic_deriv hδper).sub_int_mul_eq (x := t) ⌊t⌋
    simp only [mul_one, hδ'] at this
    exact this
  have key := linkingNumber_eq_sum_underSign hdis (fun c : T => (w (X c) ε).1)
    (fun c : T => Int.fract (w (X c) ε).2)
    (fun c => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    (fun c c' h => by
      have := congrArg Subtype.val (hsep (X c') (X c) ((Int.fract_eq_fract).1 h))
      exact Subtype.ext (congrArg Prod.fst this :))
    (fun c => by
      show _ = (γ (Int.fract _) + ε • bb (Int.fract _)) 0 ∧ _ = (γ _ + ε • bb _) 1
      rw [hfrac]
      exact (hmeet _ _).1 (hwgap (X c)))
    (fun c => by
      show (γ (Int.fract _) + ε • bb (Int.fract _)) 2 < _
      rw [hfrac]
      exact (hside (X c)).1 rfl)
    (fun c a e0 e1 => by
      obtain ⟨x, k, l, hk, hl⟩ := hfind a _ e0 e1
      have : X c = x := hsep x (X c) ⟨l + ⌊(w (X c) ε).2⌋, by
        push_cast; linarith [Int.fract_add_floor (w (X c) ε).2]⟩
      exact ⟨k, this ▸ hk⟩)
    (fun a b e0 e1 hlt => by
      obtain ⟨x, k, l, hk, hl⟩ := hfind a b e0 e1
      have hb : (γ b + ε • bb b) 2 = (γ (w x ε).2 + ε • bb (w x ε).2) 2 := by
        have := hδper.int_mul l (w x ε).2
        simp only [mul_one] at this
        rw [hl, this]
      have ha : γ a = γ (w x ε).1 := by rw [hk, hper]
      have hup : x.1.2 = true := (hside x).2 (by
        rw [← hb, ← ha]; exact hlt)
      obtain ⟨⟨c, b'⟩, hc1, hc2⟩ := x
      obtain rfl : b' = true := hup
      refine ⟨⟨c, hc1, hc2⟩, l + ⌊(w (X ⟨c, hc1, hc2⟩) ε).2⌋, ?_⟩
      show b = Int.fract _ + _
      rw [hl]
      push_cast
      linarith [Int.fract_add_floor (w (X ⟨c, hc1, hc2⟩) ε).2])
    (fun c => by
      have := (hsign (X c) rfl).1
      simp only [cr, hderiv] at this
      rwa [hδ', hδ'per])
  have := linkingNumber_cast hdis
  show gaussLinkingIntegral γ (fun t => γ t + ε • bb t) = _
  rw [← this, key, ← Finset.sum_filter,
    Finset.sum_subtype (p := fun c => (strand (c, true)).1 = i ∧ (strand (c, false)).1 = i) _
      (fun c => by simp)]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := (hsign (X c) rfl).2
  simp only [cr, hderiv] at h
  rw [hδ', hδ'per, sign]
  by_cases hp : D.isPositive c.1 = true
  · rw [if_pos (h.2 hp), if_pos hp]
    simp
  · rw [if_neg (h.1.mt hp), if_neg hp]
    simp

end LinkDiagram.Visits

namespace LinkDiagram.IsProjectionOf

/-- The blackboard framing number of a component is the sum of the local writhes of the crossings
of the component with itself. -/
theorem exists_framingNumber_blackboard (hD : D.IsProjectionOf L) :
    ∃ comp : Fin D.numCrossings × Bool → Fin L.numComponents,
      (∀ c, D.componentSetoid (c, 0) (c, 1) ↔ comp (c, false) = comp (c, true)) ∧
      ∀ i : Fin L.numComponents,
      (L.blackboard hD.1.immersed).framingNumber i =
        ∑ c, if comp (c, true) = i ∧ comp (c, false) = i then D.sign c else 0 :=
  let ⟨V⟩ := hD.nonempty_visits
  ⟨fun x => (V.strand x).1, componentSetoid_crossing_iff V.injective V.mem_range V.next,
    V.framingNumber_blackboard⟩

/-- The blackboard framing number of a knot is the writhe of its diagram. -/
theorem framingNumber_blackboard_eq_writhe (hD : D.IsProjectionOf L) (hL : L.IsKnot)
    (i : Fin L.numComponents) :
    (L.blackboard hD.1.immersed).framingNumber i = D.writhe := by
  obtain ⟨comp, -, h⟩ := hD.exists_framingNumber_blackboard
  have : Subsingleton (Fin L.numComponents) := by
    rw [show L.numComponents = 1 from hL]; infer_instance
  rw [h i, writhe]
  exact Finset.sum_congr rfl fun c _ => if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end LinkDiagram.IsProjectionOf

/-- A diagram of a framed knot has writhe equal to the framing number. -/
theorem LinkDiagram.RepresentsFramed.framingNumber_eq_writhe {F : SpatialFramedLink}
    (hD : D.RepresentsFramed F) (hF : F.IsKnot) (i : Fin F.numComponents) :
    F.framingNumber i = D.writhe := by
  obtain ⟨M, hM, hiso⟩ := hD
  obtain ⟨e, he⟩ := hiso.exists_framingNumber_eq
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [he j]
  refine hM.framingNumber_blackboard_eq_writhe ?_ j
  have hc := Fintype.card_congr e
  simp only [Fintype.card_fin] at hc
  exact hc.trans hF

end Canon
