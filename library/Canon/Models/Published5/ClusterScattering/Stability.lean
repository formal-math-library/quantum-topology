import Canon.Models.Published5.ClusterScattering.LocalStructure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

open Filter Topology Cluster
open scoped ContDiff

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

/-- Two real numbers with a positive product have the same sign. -/
theorem sign_eq_of_mul_pos {a b : ℝ} (h : 0 < a * b) : SignType.sign a = SignType.sign b := by
  rcases mul_pos_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [sign_pos ha, sign_pos hb]
  · rw [sign_neg ha, sign_neg hb]

/-- Near a point off the singular locus that lies on a wall, the walls through this point are the
whole hyperplane of that wall, and there are no other walls of a given order. -/
theorem eventually_mem_support_iff {𝔇 : ScatteringDiagram B k} (N : ℕ) {x : ι → ℝ}
    (hx : x ∉ 𝔇.singularLocus) {W₀ : Wall B k} (h₀ : W₀ ∈ 𝔇.walls) (hx₀ : x ∈ W₀.support) :
    ∀ᶠ y in 𝓝 x, ∀ W ∈ {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N},
      (y ∈ W.support ↔ x ∈ W.support ∧ y ∈ wallHyperplane W₀.normal) := by
  refine (eventually_all_finite (𝔇.finite_nontrivialAt N)).2 fun W hW => ?_
  by_cases h : x ∈ W.support
  · have hn := normal_eq_of_notMem_singularLocus hx h₀ hW.1 hx₀ h
    filter_upwards [eventually_mem_support h fun h' => hx (Or.inl (Set.mem_biUnion hW.1 h'))]
      with y hy
    rw [hn]
    exact ⟨fun h' => ⟨h, support_subset_wallHyperplane W h'⟩, fun h' => hy h'.2⟩
  · filter_upwards [(isClosed_support W).isOpen_compl.mem_nhds h] with y hy
    exact ⟨fun h' => absurd h' hy, fun h' => absurd h'.1 h⟩

/-- A transversal crossing persists under a small translation, with the same walls and the same
direction, at one time close by. -/
theorem eventually_exists_crossing {𝔇 : ScatteringDiagram B k} (N : ℕ) {γ : ℝ → ι → ℝ}
    (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (hsing : γ t ∉ 𝔇.singularLocus) {W₀ : Wall B k}
    (h₀ : W₀ ∈ 𝔇.walls) (ht₀ : γ t ∈ W₀.support)
    (htrans : intPairing (wallNormal W₀.normal) (deriv γ t) ≠ 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ c in 𝓝 (0 : ι → ℝ), ∃ τ ∈ Set.Ioo (t - η) (t + η),
      ∀ W ∈ {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N},
        (∀ s ∈ Set.Icc (t - η) (t + η), γ s + c ∈ W.support ↔ γ t ∈ W.support ∧ s = τ) ∧
        (γ t ∈ W.support → SignType.sign (intPairing (wallNormal W.normal) (deriv γ τ)) =
          SignType.sign (intPairing (wallNormal W.normal) (deriv γ t))) := by
  set n := wallNormal W₀.normal with hn
  set ε := intPairing n (deriv γ t) with hε
  have hd : ∀ s, HasDerivAt (fun s => ε * intPairing n (γ s)) (ε * intPairing n (deriv γ s)) s :=
    fun s => (hasDerivAt_intPairing n (hγ.differentiable (by simp) s).hasDerivAt).const_mul ε
  have hc1 : Continuous fun s => ε * intPairing n (deriv γ s) :=
    ((continuous_intPairing n).comp (hγ.continuous_deriv (by simp))).const_mul ε
  have hV := (eventually_mem_support_iff N hsing h₀ ht₀).eventually_nhds
  have hs := (hγ.continuous.continuousAt.eventually hV).and
    (hc1.continuousAt.eventually_const_lt
      (mul_self_pos.2 htrans : 0 < ε * intPairing n (deriv γ t)))
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff.1 hs
  filter_upwards [Ioo_mem_nhdsGT hr] with η hη
  have hI : ∀ s ∈ Set.Icc (t - η) (t + η), dist s t < r := fun s hs => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, hη.2]
  have hmono : StrictMonoOn (fun s => ε * intPairing n (γ s)) (Set.Icc (t - η) (t + η)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => by
        rw [(hd s).deriv]
        exact (hrs (hI s (interior_subset hs))).2
  have hft : ε * intPairing n (γ t) = 0 := by
    rw [show intPairing n (γ t) = 0 from support_subset_wallHyperplane W₀ ht₀, mul_zero]
  have hη0 : 0 < η := hη.1
  have hl : ε * intPairing n (γ (t - η)) < 0 := hft ▸ hmono ⟨le_rfl, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  have hr' : 0 < ε * intPairing n (γ (t + η)) := hft ▸ hmono ⟨by linarith, by linarith⟩
    ⟨by linarith, le_rfl⟩ (by linarith)
  have hcont : ∀ s, Continuous fun c => ε * intPairing n (γ s + c) := fun s =>
    ((continuous_intPairing n).comp (continuous_const.add continuous_id)).const_mul ε
  have hcl := ((hcont (t - η)).tendsto 0).eventually_lt_const (u := 0) (by simpa using hl)
  have hcr := ((hcont (t + η)).tendsto 0).eventually_const_lt (u := 0) (by simpa using hr')
  have hcP := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ι → ℝ))
    (K := Set.Icc (t - η) (t + η)) (P := fun c s => ∀ W ∈ {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N},
      (γ s + c ∈ W.support ↔ γ t ∈ W.support ∧ γ s + c ∈ wallHyperplane W₀.normal)) fun s hs => by
    have h1 : ContinuousAt (fun z : (ι → ℝ) × ℝ => γ z.2 + z.1) (0, s) :=
      ((hγ.continuous.comp continuous_snd).add continuous_fst).continuousAt
    have h2 := (hrs (hI s hs)).1
    rw [← add_zero (γ s)] at h2
    exact h1.eventually h2
  filter_upwards [hcl, hcr, hcP] with c h1 h2 h3
  have hadd : ∀ s, ε * intPairing n (γ s + c) = ε * intPairing n (γ s) + ε * intPairing n c :=
    fun s => by rw [intPairing_add_right, mul_add]
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Ioo (by linarith : t - η ≤ t + η)
    (f := fun s => ε * intPairing n (γ s + c)) (by
      simp only [hadd]
      exact fun s _ => ((hd s).continuousAt.add continuousAt_const).continuousWithinAt) ⟨h1, h2⟩
  refine ⟨τ, hτ, fun W hW => ⟨fun s hs => (h3 s hs W hW).trans (and_congr_right fun _ => ?_),
    fun hWt => ?_⟩⟩
  · change intPairing n (γ s + c) = 0 ↔ s = τ
    constructor
    · intro h0
      refine hmono.injOn hs ⟨hτ.1.le, hτ.2.le⟩ ?_
      have h4 : ε * intPairing n (γ s + c) = ε * intPairing n (γ τ + c) := by
        rw [h0, mul_zero]
        exact hτ0.symm
      rw [hadd, hadd] at h4
      exact add_right_cancel h4
    · rintro rfl
      exact (mul_eq_zero.1 hτ0).resolve_left htrans
  · rw [← normal_eq_of_notMem_singularLocus hsing h₀ hW.1 ht₀ hWt]
    exact (sign_eq_of_mul_pos (hrs (hI τ ⟨hτ.1.le, hτ.2.le⟩)).2).symm

variable [DecidableEq ι]

/-- The path-ordered product only depends on the walls that are crossed and on the directions of the
crossings, and not on their times. -/
theorem pathOrderedProduct_map (q : kˣ) {γ γ' : ℝ → ι → ℝ} {τ : ℝ → ℝ} (l : List (ℝ × Wall B k))
    (h : ∀ a ∈ l, SignType.sign (intPairing (wallNormal a.2.normal) (deriv γ' (τ a.1))) =
      SignType.sign (intPairing (wallNormal a.2.normal) (deriv γ a.1))) :
    pathOrderedProduct q γ' (l.map fun a => (τ a.1, a.2)) = pathOrderedProduct q γ l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, pathOrderedProduct_cons, pathOrderedProduct_cons,
      ih fun b hb => h b (List.mem_cons_of_mem a hb), h a List.mem_cons_self]

/-- **Stability of the path-ordered product.**  A small translation of an admissible path does not
change its path-ordered product to a given order. -/
theorem eventually_exists_isCrossingList {𝔇 : ScatteringDiagram B k} {N : ℕ} {γ : ℝ → ι → ℝ}
    (hγ : 𝔇.IsAdmissiblePath γ) {l : List (ℝ × Wall B k)} (hl : 𝔇.IsCrossingList γ N l) (q : kˣ) :
    ∀ᶠ c in 𝓝 (0 : ι → ℝ), ∃ l', 𝔇.IsCrossingList (fun t => γ t + c) N l' ∧
      pathOrderedProduct q (fun t => γ t + c) l' = pathOrderedProduct q γ l := by
  obtain ⟨hsmooth, -, hsing, h0, h1, htrans⟩ := hγ
  set T : Set ℝ := {t | ∃ W, (t, W) ∈ l} with hT
  have hTfin : T.Finite := (l.map Prod.fst).finite_toSet.subset fun t ⟨W, hW⟩ =>
    List.mem_map.2 ⟨_, hW, rfl⟩
  have hT01 : ∀ t ∈ T, 0 < t ∧ t < 1 := fun t ⟨W, hW⟩ =>
    ⟨((hl.2.2 _).1 hW).1, ((hl.2.2 _).1 hW).2.1⟩
  -- disjoint intervals around the times of the crossings
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t ∈ T, (∀ᶠ c in 𝓝 (0 : ι → ℝ), ∃ τ ∈ Set.Ioo (t - η) (t + η),
      ∀ W ∈ {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N},
        (∀ s ∈ Set.Icc (t - η) (t + η), γ s + c ∈ W.support ↔ γ t ∈ W.support ∧ s = τ) ∧
        (γ t ∈ W.support → SignType.sign (intPairing (wallNormal W.normal) (deriv γ τ)) =
          SignType.sign (intPairing (wallNormal W.normal) (deriv γ t)))) ∧
      (0 < t - η ∧ t + η < 1) ∧ ∀ t' ∈ T, t < t' → t + η < t' - η := by
    refine (eventually_all_finite hTfin).2 fun t ht => ?_
    obtain ⟨W, hW⟩ := id ht
    obtain ⟨ht0, ht1, hW𝔇, -, hWs⟩ := (hl.2.2 _).1 hW
    have hI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
    have hsmall : ∀ r : ℝ, 0 < r → ∀ᶠ η in 𝓝[>] (0 : ℝ), η < r := fun r hr =>
      mem_of_superset (Ioo_mem_nhdsGT hr) fun η hη => hη.2
    refine (eventually_exists_crossing N hsmooth (hsing t hI) hW𝔇 hWs (htrans t hI W hW𝔇 hWs)).and
      (?_ : ∀ᶠ η in 𝓝[>] (0 : ℝ), _)
    refine Eventually.and ?_ ((eventually_all_finite hTfin).2 fun t' _ => ?_)
    · filter_upwards [hsmall t ht0, hsmall (1 - t) (by linarith)] with η h h'
      constructor <;> linarith
    · by_cases htt : t < t'
      · filter_upwards [hsmall ((t' - t) / 2) (by linarith)] with η h _
        linarith
      · exact Eventually.of_forall fun _ h => absurd h htt
  obtain ⟨η, hη, hη0⟩ := (hη.and self_mem_nhdsWithin).exists
  -- away from these times the path does not come near the walls
  have hK : ∀ᶠ c in 𝓝 (0 : ι → ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1 \ ⋃ t ∈ T, Set.Ioo (t - η) (t + η),
      ∀ W ∈ {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N}, γ s + c ∉ W.support := by
    refine (isCompact_Icc.diff (isOpen_biUnion fun _ _ => isOpen_Ioo))
      |>.eventually_forall_of_forall_eventually fun s hs => ?_
    refine (eventually_all_finite (𝔇.finite_nontrivialAt N)).2 fun W hW => ?_
    have hnot : γ s + 0 ∉ W.support := by
      rw [add_zero]
      intro hWs
      have hs0 : s ≠ 0 := fun h => h0 (h ▸ Set.mem_biUnion hW.1 hWs)
      have hs1 : s ≠ 1 := fun h => h1 (h ▸ Set.mem_biUnion hW.1 hWs)
      refine hs.2 (Set.mem_biUnion (x := s) ⟨W, (hl.2.2 (s, W)).2 ⟨hs.1.1.lt_of_ne' hs0,
        hs.1.2.lt_of_ne hs1, hW.1, hW.2, hWs⟩⟩ ?_)
      constructor <;> linarith
    have hcont : ContinuousAt (fun z : (ι → ℝ) × ℝ => γ z.2 + z.1) (0, s) :=
      ((hsmooth.continuous.comp continuous_snd).add continuous_fst).continuousAt
    exact hcont.eventually ((isClosed_support W).isOpen_compl.mem_nhds hnot)
  filter_upwards [hK, (eventually_all_finite hTfin).2 fun t ht => (hη t ht).1] with c hcK hcT
  choose! τ hτ hτW using hcT
  have hlT : ∀ a ∈ l, a.1 ∈ T := fun a ha => ⟨a.2, ha⟩
  have hlt : ∀ t ∈ T, ∀ t' ∈ T, t < t' → τ t < τ t' := fun t ht t' ht' h =>
    (hτ t ht).2.trans (((hη t ht).2.2 t' ht' h).trans (hτ t' ht').1)
  have hinj : ∀ t ∈ T, ∀ t' ∈ T, τ t = τ t' → t = t' := fun t ht t' ht' h => by
    rcases lt_trichotomy t t' with h' | h' | h'
    · exact absurd h (hlt t ht t' ht' h').ne
    · exact h'
    · exact absurd h (hlt t' ht' t ht h').ne'
  refine ⟨l.map fun a => (τ a.1, a.2), ⟨?_, ?_, fun x => ?_⟩, ?_⟩
  · exact hl.1.map_on fun a ha b hb h => Prod.ext
      (hinj _ (hlT a ha) _ (hlT b hb) (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · refine List.pairwise_map.2 (hl.2.1.imp_of_mem fun ha hb hab => ?_)
    rcases hab.eq_or_lt with h | h
    · exact (congrArg τ h).le
    · exact (hlt _ (hlT _ ha) _ (hlT _ hb) h).le
  · rw [List.mem_map]
    constructor
    · rintro ⟨⟨t, W⟩, ha, rfl⟩
      have ht := hlT _ ha
      obtain ⟨-, -, hW, hN, hWs⟩ := (hl.2.2 _).1 ha
      have h2 := hτ t ht
      have h3 := (hη t ht).2.1
      exact ⟨h3.1.trans h2.1, h2.2.trans h3.2, hW, hN,
        ((hτW t ht W ⟨hW, hN⟩).1 _ ⟨h2.1.le, h2.2.le⟩).2 ⟨hWs, rfl⟩⟩
    · rintro ⟨hs0, hs1, hW, hN, hWs⟩
      by_cases hs : x.1 ∈ ⋃ t ∈ T, Set.Ioo (t - η) (t + η)
      · obtain ⟨t, ht, hst⟩ := Set.mem_iUnion₂.1 hs
        obtain ⟨hWt, hsτ⟩ := ((hτW t ht x.2 ⟨hW, hN⟩).1 _ ⟨hst.1.le, hst.2.le⟩).1 hWs
        exact ⟨(t, x.2), (hl.2.2 _).2 ⟨(hT01 t ht).1, (hT01 t ht).2, hW, hN, hWt⟩,
          Prod.ext hsτ.symm rfl⟩
      · exact absurd hWs (hcK _ ⟨⟨hs0.le, hs1.le⟩, hs⟩ x.2 ⟨hW, hN⟩)
  · refine pathOrderedProduct_map q l fun a ha => ?_
    obtain ⟨-, -, hW, hN, hWs⟩ := (hl.2.2 _).1 ha
    rw [deriv_add_const]
    exact (hτW _ (hlT a ha) a.2 ⟨hW, hN⟩).2 hWs

end Published5.Scattering
