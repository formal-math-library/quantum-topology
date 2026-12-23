import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.ParameterShifts
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Deformation
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.MarkBase

/-!
# Moving links near a time of general position

General position on a closed periodic set of parameters persists for a short time, its crossings
are finitely many, and diffeomorphisms of the surface near the identity carry the projection at
those parameters, reparametrised to keep the crossings, to the projection at nearby times.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}
  {A : FibreAtlas I J hM o p}

namespace SurfaceFamily

variable {G : SurfaceFamily A}

/-- At time `τ` the parameters in `S` project in general position. -/
structure IsGenericOn (G : SurfaceFamily A) (τ : ℝ) (S : Set (Fin G.numComponents × ℝ)) : Prop where
  immersed : ∀ a ∈ S, G.velocity τ a ≠ 0
  transverse : ∀ a ∈ S, ∀ b ∈ S, G.IsMeeting τ a b →
    LinearIndependent ℝ ![G.velocity τ a, G.velocity τ b]
  noTriple : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.IsMeeting τ a b → G.IsMeeting τ a c → SameParam b c

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- General position of all parameters is general position of the projection. -/
lemma isGenericOn_univ_iff {τ : ℝ} : G.IsGenericOn τ univ ↔ G.IsGenericAt τ :=
  ⟨fun h => ⟨fun a => h.immersed a trivial, fun a b => h.transverse a trivial b trivial,
    fun a b c => h.noTriple a trivial b trivial c trivial⟩,
  fun h => ⟨fun a _ => h.immersed a, fun a _ b _ => h.transverse a b,
    fun a _ b _ c _ => h.noTriple a b c⟩⟩

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- Every parameter is equivalent to one in the unit interval, in the same periodic set. -/
lemma exists_sameParam_unit {S : Set (Fin G.numComponents × ℝ)}
    (hper : ∀ a ∈ S, ∀ k : ℤ, (a.1, a.2 + k) ∈ S) {a : Fin G.numComponents × ℝ} (ha : a ∈ S) :
    Int.fract a.2 ∈ Ico (0 : ℝ) 1 ∧ (a.1, Int.fract a.2) ∈ S ∧
      SameParam (a.1, Int.fract a.2) a := by
  refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, rfl, ⌊a.2⌋, (Int.fract_add_floor _).symm⟩
  have := hper a ha (-⌊a.2⌋)
  rwa [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this

variable {τ₀ : ℝ} {S : Set (Fin G.numComponents × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- General position at nearby times may be checked near the parameters of each point at the time
itself and near each pair and triple of parameters which lie there over one point. -/
theorem eventually_isGenericOn_of_local (hS : IsClosed S)
    (hper : ∀ a ∈ S, ∀ k : ℤ, (a.1, a.2 + k) ∈ S) {P : ℝ → Prop}
    (himm : ∀ a ∈ S, ∀ᶠ z : ℝ × ℝ in 𝓝 (τ₀, a.2), P z.1 → G.velocity z.1 (a.1, z.2) ≠ 0)
    (htr : ∀ a ∈ S, ∀ b ∈ S, G.shadow a.1 (τ₀, a.2) = G.shadow b.1 (τ₀, b.2) →
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, a.2, b.2), P z.1 →
        G.IsMeeting z.1 (a.1, z.2.1) (b.1, z.2.2) →
        LinearIndependent ℝ ![G.velocity z.1 (a.1, z.2.1), G.velocity z.1 (b.1, z.2.2)])
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.shadow a.1 (τ₀, a.2) = G.shadow b.1 (τ₀, b.2) →
      G.shadow a.1 (τ₀, a.2) = G.shadow c.1 (τ₀, c.2) →
      ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (τ₀, a.2, b.2, c.2), P z.1 →
        G.IsMeeting z.1 (a.1, z.2.1) (b.1, z.2.2.1) →
        G.IsMeeting z.1 (a.1, z.2.1) (c.1, z.2.2.2) →
        SameParam (b.1, z.2.2.1) (c.1, z.2.2.2)) :
    ∀ᶠ τ in 𝓝 τ₀, P τ → G.IsGenericOn τ S := by
  have hout : ∀ i s, (i, s) ∉ S → ∀ᶠ u in 𝓝 s, (i, u) ∉ S := fun i s hs =>
    (hS.preimage (Continuous.prodMk_right i)).isOpen_compl.mem_nhds hs
  have h₁ : ∀ᶠ τ in 𝓝 τ₀, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (i, s) ∈ S → P τ →
      G.velocity τ (i, s) ≠ 0 := by
    refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
      fun s _ => ?_
    by_cases hs : (i, s) ∈ S
    · exact (himm _ hs).mono fun z hz _ => hz
    · filter_upwards [continuous_snd.continuousAt.eventually (hout i s hs)] with z hz hm
      exact absurd hm hz
  have h₂ : ∀ᶠ τ in 𝓝 τ₀, ∀ i j, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (i, w.1) ∈ S →
      (j, w.2) ∈ S → P τ → G.IsMeeting τ (i, w.1) (j, w.2) →
      LinearIndependent ℝ ![G.velocity τ (i, w.1), G.velocity τ (j, w.2)] := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun w _ => ?_
    obtain ⟨s, t⟩ := w
    by_cases hs : (i, s) ∈ S
    swap
    · filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually (hout i s hs)]
        with z hz hm
      exact absurd hm hz
    by_cases ht : (j, t) ∈ S
    swap
    · filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually (hout j t ht)]
        with z hz _ hm
      exact absurd hm hz
    by_cases heq : G.shadow i (τ₀, s) = G.shadow j (τ₀, t)
    swap
    · have c₁ : Continuous fun z : ℝ × ℝ × ℝ => G.shadow i (z.1, z.2.1) :=
        (G.contMDiff_shadow i).continuous.comp (by fun_prop)
      have c₂ : Continuous fun z : ℝ × ℝ × ℝ => G.shadow j (z.1, z.2.2) :=
        (G.contMDiff_shadow j).continuous.comp (by fun_prop)
      filter_upwards [(isOpen_ne_fun c₁ c₂).mem_nhds heq] with z hz _ _ _ hm
      exact absurd hm.1 hz
    exact (htr (i, s) hs (j, t) ht heq).mono fun z hz _ _ => hz
  have h₃ : ∀ᶠ τ in 𝓝 τ₀, ∀ i j l,
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (i, w.1) ∈ S → (j, w.2.1) ∈ S →
      (l, w.2.2) ∈ S → P τ → G.IsMeeting τ (i, w.1) (j, w.2.1) →
      G.IsMeeting τ (i, w.1) (l, w.2.2) → SameParam (j, w.2.1) (l, w.2.2) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun l =>
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
        fun w _ => ?_
    obtain ⟨s, t, u⟩ := w
    by_cases hs : (i, s) ∈ S
    swap
    · filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually (hout i s hs)]
        with z hz hm
      exact absurd hm hz
    by_cases ht : (j, t) ∈ S
    swap
    · filter_upwards [((continuous_fst.comp continuous_snd).comp continuous_snd).continuousAt
        |>.eventually (hout j t ht)] with z hz _ hm
      exact absurd hm hz
    by_cases hu : (l, u) ∈ S
    swap
    · filter_upwards [((continuous_snd.comp continuous_snd).comp continuous_snd).continuousAt
        |>.eventually (hout l u hu)] with z hz _ _ hm
      exact absurd hm hz
    by_cases heq : G.shadow i (τ₀, s) = G.shadow j (τ₀, t)
    swap
    · have c₁ : Continuous fun z : ℝ × ℝ × ℝ × ℝ => G.shadow i (z.1, z.2.1) :=
        (G.contMDiff_shadow i).continuous.comp (by fun_prop)
      have c₂ : Continuous fun z : ℝ × ℝ × ℝ × ℝ => G.shadow j (z.1, z.2.2.1) :=
        (G.contMDiff_shadow j).continuous.comp (by fun_prop)
      filter_upwards [(isOpen_ne_fun c₁ c₂).mem_nhds heq] with z hz _ _ _ _ hm
      exact absurd hm.1 hz
    by_cases heq' : G.shadow i (τ₀, s) = G.shadow l (τ₀, u)
    swap
    · have c₁ : Continuous fun z : ℝ × ℝ × ℝ × ℝ => G.shadow i (z.1, z.2.1) :=
        (G.contMDiff_shadow i).continuous.comp (by fun_prop)
      have c₂ : Continuous fun z : ℝ × ℝ × ℝ × ℝ => G.shadow l (z.1, z.2.2.2) :=
        (G.contMDiff_shadow l).continuous.comp (by fun_prop)
      filter_upwards [(isOpen_ne_fun c₁ c₂).mem_nhds heq'] with z hz _ _ _ _ _ hm
      exact absurd hm.1 hz
    exact (h3 (i, s) hs (j, t) ht (l, u) hu heq heq').mono fun z hz _ _ _ => hz
  filter_upwards [h₁, h₂, h₃] with τ e₁ e₂ e₃ hP
  refine ⟨fun a ha => ?_, fun a ha b hb hm => ?_, fun a ha b hb c hc hm hm' => ?_⟩
  · obtain ⟨hI, hmem, hsame⟩ := exists_sameParam_unit hper ha
    rw [velocity_eq_of_sameParam hsame]
    exact e₁ _ _ (Ico_subset_Icc_self hI) hmem hP
  · obtain ⟨ha₁, ha₂, ha₃⟩ := exists_sameParam_unit hper ha
    obtain ⟨hb₁, hb₂, hb₃⟩ := exists_sameParam_unit hper hb
    rw [velocity_eq_of_sameParam ha₃, velocity_eq_of_sameParam hb₃]
    exact e₂ _ _ (_, _) ⟨Ico_subset_Icc_self ha₁, Ico_subset_Icc_self hb₁⟩ ha₂ hb₂ hP
      (hm.congr ha₃.symm hb₃.symm)
  · obtain ⟨ha₁, ha₂, ha₃⟩ := exists_sameParam_unit hper ha
    obtain ⟨hb₁, hb₂, hb₃⟩ := exists_sameParam_unit hper hb
    obtain ⟨hc₁, hc₂, hc₃⟩ := exists_sameParam_unit hper hc
    exact hb₃.symm.trans ((e₃ _ _ _ (_, _, _) ⟨Ico_subset_Icc_self ha₁, Ico_subset_Icc_self hb₁,
      Ico_subset_Icc_self hc₁⟩ ha₂ hb₂ hc₂ hP (hm.congr ha₃.symm hb₃.symm)
      (hm'.congr ha₃.symm hc₃.symm)).trans hc₃)

omit [T2Space F] in
/-- Near equivalent immersed parameters no two parameters meet. -/
lemma eventually_not_isMeeting (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) {a b : Fin G.numComponents × ℝ}
    (ha : G.velocity τ₀ a ≠ 0) (hab : SameParam a b) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, a.2, b.2), ¬G.IsMeeting z.1 (a.1, z.2.1) (b.1, z.2.2) := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  obtain ⟨hij, k, hk⟩ := hab
  simp only at hij hk
  subst hij hk
  filter_upwards [eventually_eq_of_shadow_eq hτ₀ k ha] with z hz hm
  exact hm.2 ⟨rfl, k, hz hm.1⟩

omit [T2Space F] in
/-- Near immersed parameters over one point, two of them equivalent, the meetings of the first are
with one parameter. -/
lemma eventually_sameParam_of_isMeeting (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    {a b c : Fin G.numComponents × ℝ} (ha : G.velocity τ₀ a ≠ 0) (hb : G.velocity τ₀ b ≠ 0)
    (h : SameParam a b ∨ SameParam a c ∨ SameParam b c) :
    ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (τ₀, a.2, b.2, c.2),
      G.IsMeeting z.1 (a.1, z.2.1) (b.1, z.2.2.1) →
      G.IsMeeting z.1 (a.1, z.2.1) (c.1, z.2.2.2) →
      SameParam (b.1, z.2.2.1) (c.1, z.2.2.2) := by
  rcases h with h | h | h
  · have hc : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2.1) := by fun_prop
    exact ((hc.tendsto _).eventually (eventually_not_isMeeting hτ₀ ha h)).mono
      fun _ hz hm _ => absurd hm hz
  · have hc : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2.2) := by fun_prop
    exact ((hc.tendsto _).eventually (eventually_not_isMeeting hτ₀ ha h)).mono
      fun _ hz _ hm => absurd hm hz
  obtain ⟨j, t⟩ := b
  obtain ⟨l, u⟩ := c
  obtain ⟨hjl, k, hk⟩ := h
  simp only at hjl hk
  subst hjl hk
  have hc : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.2.1, z.2.2.2) := by fun_prop
  filter_upwards [(hc.tendsto _).eventually (eventually_eq_of_shadow_eq hτ₀ k hb)] with z hz hm hm'
  exact ⟨rfl, k, hz (hm.1.symm.trans hm'.1)⟩

/-- General position on a closed periodic set of parameters persists nearby. -/
theorem IsGenericOn.eventually (h : G.IsGenericOn τ₀ S) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (hS : IsClosed S) (hper : ∀ a ∈ S, ∀ k : ℤ, (a.1, a.2 + k) ∈ S) :
    ∀ᶠ τ in 𝓝 τ₀, G.IsGenericOn τ S := by
  refine (eventually_isGenericOn_of_local (P := fun _ => True) hS hper (fun a ha =>
    (eventually_velocity_ne_zero hτ₀ (h.immersed a ha)).mono fun _ hz _ => hz)
    (fun a ha b hb hab => ?_) fun a ha b hb c hc hab hac => ?_).mono fun _ hτ => hτ trivial
  · by_cases hs : SameParam a b
    · exact (eventually_not_isMeeting hτ₀ (h.immersed a ha) hs).mono fun _ hz _ hm => absurd hm hz
    · exact (eventually_linearIndependent hτ₀ hab (h.transverse a ha b hb ⟨hab, hs⟩)).mono
        fun _ hz _ hm => hz hm.1
  refine (eventually_sameParam_of_isMeeting hτ₀ (h.immersed a ha) (h.immersed b hb) ?_).mono
    fun _ hz _ => hz
  by_contra! hne
  exact hne.2.2 (h.noTriple a ha b hb c hc ⟨hab, hne.1⟩ ⟨hac, hne.2.1⟩)

/-- At a time of general position all nearby times are of general position. -/
theorem IsGenericAt.eventually (h : G.IsGenericAt τ₀) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ τ in 𝓝 τ₀, G.IsGenericAt τ :=
  ((isGenericOn_univ_iff.2 h).eventually hτ₀ isClosed_univ fun _ _ _ => trivial).mono
    fun _ => isGenericOn_univ_iff.1

/-- The crossings of parameters in general position are finitely many, each listed once. -/
theorem IsGenericOn.exists_crossingList (h : G.IsGenericOn τ₀ S) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (hS : IsClosed S) (hper : ∀ a ∈ S, ∀ k : ℤ, (a.1, a.2 + k) ∈ S) :
    ∃ (C : Type) (_ : Fintype C) (a : C × Bool → Fin G.numComponents × ℝ),
      (∀ x, a x ∈ S) ∧ (∀ c, G.IsMeeting τ₀ (a (c, true)) (a (c, false))) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.IsMeeting τ₀ u v →
        ∃ c b, SameParam (a (c, b)) u ∧ SameParam (a (c, !b)) v) ∧
      ∀ x y, SameParam (a x) (a y) → x = y := by
  let N : Fin G.numComponents → Fin G.numComponents → Set (ℝ × ℝ) := fun i j =>
    {w | w.1 ∈ Ico (0 : ℝ) 1 ∧ w.2 ∈ Ico (0 : ℝ) 1 ∧ (i, w.1) ∈ S ∧ (j, w.2) ∈ S ∧
      G.IsMeeting τ₀ (i, w.1) (j, w.2) ∧ (i < j ∨ i = j ∧ w.1 < w.2)}
  have hN : ∀ i j, (N i j).Finite := by
    intro i j
    have hfin := (isCompact_Icc.prod isCompact_Icc).induction_on
      (p := fun K : Set (ℝ × ℝ) => (K ∩ N i j).Finite) (by simp)
      (fun K K' hKK' h => h.subset (inter_subset_inter_left _ hKK'))
      (fun K K' h h' => by rw [union_inter_distrib_right]; exact h.union h')
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) fun x _ => ?_
    · exact hfin.subset fun y hy => ⟨⟨Ico_subset_Icc_self hy.1, Ico_subset_Icc_self hy.2.1⟩, hy⟩
    suffices hev : ∀ᶠ w in 𝓝 x, w ∈ N i j → w = x by
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hev,
        (finite_singleton x).subset fun w hw => hw.1 hw.2⟩
    by_cases hs : (i, x.1) ∈ S
    swap
    · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((hS.preimage (Continuous.prodMk_right i)).isOpen_compl.mem_nhds hs)] with w hw hm
      exact absurd hm.2.2.1 hw
    by_cases ht : (j, x.2) ∈ S
    swap
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((hS.preimage (Continuous.prodMk_right j)).isOpen_compl.mem_nhds ht)] with w hw hm
      exact absurd hm.2.2.2.1 hw
    by_cases heq : G.shadow i (τ₀, x.1) = G.shadow j (τ₀, x.2)
    swap
    · have h₁ : Continuous fun w : ℝ × ℝ => G.shadow i (τ₀, w.1) :=
        (G.contMDiff_shadow i).continuous.comp (by fun_prop)
      have h₂ : Continuous fun w : ℝ × ℝ => G.shadow j (τ₀, w.2) :=
        (G.contMDiff_shadow j).continuous.comp (by fun_prop)
      filter_upwards [(isOpen_ne_fun h₁ h₂).mem_nhds heq] with w hw hm
      exact absurd hm.2.2.2.2.1.1 hw
    have hmk : Tendsto (fun w : ℝ × ℝ => (τ₀, w)) (𝓝 x) (𝓝 (τ₀, x)) :=
      (Continuous.prodMk_right τ₀).tendsto x
    by_cases hst : SameParam (i, x.1) (j, x.2)
    · obtain ⟨hij, k, hk⟩ := hst
      simp only at hij hk
      subst hij
      have hev := eventually_eq_of_shadow_eq hτ₀ k (h.immersed _ hs)
      rw [← hk] at hev
      filter_upwards [hmk.eventually hev] with w hw hm
      exact absurd ⟨rfl, k, hw hm.2.2.2.2.1.1⟩ hm.2.2.2.2.1.2
    · obtain ⟨U, V, hU, hV, -, -, -, huniq⟩ := exists_meeting_track (a := (i, x.1)) (b := (j, x.2))
        hτ₀ heq (h.transverse _ hs _ ht ⟨heq, hst⟩)
      filter_upwards [hmk.eventually huniq] with w hw hm
      obtain ⟨e₁, e₂⟩ := hw hm.2.2.2.2.1.1
      exact Prod.ext (e₁.trans hU) (e₂.trans hV)
  let C := Σ i, Σ j, N i j
  have : ∀ i j, Finite (N i j) := fun i j => (hN i j).to_subtype
  have : Finite C := inferInstance
  let a : C × Bool → Fin G.numComponents × ℝ := fun x =>
    if x.2 then (x.1.1, x.1.2.2.1.1) else (x.1.2.1, x.1.2.2.1.2)
  have hmem : ∀ x, a x ∈ S := by
    rintro ⟨c, _ | _⟩
    exacts [c.2.2.2.2.2.2.1, c.2.2.2.2.2.1]
  have hmeet : ∀ c, G.IsMeeting τ₀ (a (c, true)) (a (c, false)) := fun c => c.2.2.2.2.2.2.2.1
  refine ⟨C, Fintype.ofFinite C, a, hmem, hmeet, fun u hu v hv hm => ?_, ?_⟩
  · obtain ⟨hu₁, hu₂, hu₃⟩ := exists_sameParam_unit hper hu
    obtain ⟨hv₁, hv₂, hv₃⟩ := exists_sameParam_unit hper hv
    have hm' := hm.congr hu₃.symm hv₃.symm
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hlt
    · exact ⟨⟨u.1, v.1, ⟨(_, _), hu₁, hv₁, hu₂, hv₂, hm', Or.inl hlt⟩⟩, true, hu₃, hv₃⟩
    · rcases lt_trichotomy (Int.fract u.2) (Int.fract v.2) with hl | he | hl
      · exact ⟨⟨u.1, v.1, ⟨(_, _), hu₁, hv₁, hu₂, hv₂, hm', Or.inr ⟨heq, hl⟩⟩⟩, true, hu₃, hv₃⟩
      · exact absurd ⟨heq, 0, by simpa using he.symm⟩ hm'.2
      · exact ⟨⟨v.1, u.1, ⟨(_, _), hv₁, hu₁, hv₂, hu₂, hm'.symm, Or.inr ⟨heq.symm, hl⟩⟩⟩, false,
          hu₃, hv₃⟩
    · exact ⟨⟨v.1, u.1, ⟨(_, _), hv₁, hu₁, hv₂, hu₂, hm'.symm, Or.inl hlt⟩⟩, false, hu₃, hv₃⟩
  · rintro ⟨c, b⟩ ⟨d, b'⟩ hcd
    have hval : ∀ x, (a x).2 ∈ Ico (0 : ℝ) 1 := by
      rintro ⟨c, _ | _⟩
      exacts [c.2.2.2.2.1, c.2.2.2.1]
    have hsame : ∀ x y, SameParam (a x) (a y) → a x = a y := fun x y ⟨h₁, k, hk⟩ => by
      refine Prod.ext h₁ ?_
      have h₂ := Int.fract_eq_self.2 (hval x)
      have h₃ := Int.fract_eq_self.2 (hval y)
      rw [hk, Int.fract_add_intCast] at h₃
      rw [hk, ← h₃, h₂]
    have hm₁ : ∀ (c : C) b, G.IsMeeting τ₀ (a (c, b)) (a (c, !b)) := fun c b => by
      cases b
      exacts [(hmeet c).symm, hmeet c]
    have h₁ := hsame _ _ hcd
    have h₂ : a (c, !b) = a (d, !b') := hsame _ _ (h.noTriple _ (hmem _) _ (hmem _) _ (hmem _)
      (hm₁ c b) (h₁ ▸ hm₁ d b'))
    obtain ⟨i, j, ⟨s, t⟩, hst⟩ := c
    obtain ⟨i', j', ⟨s', t'⟩, hst'⟩ := d
    have hord := hst.2.2.2.2.2
    have hord' := hst'.2.2.2.2.2
    cases b <;> cases b' <;>
      simp only [a, Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true,
        Prod.mk.injEq] at h₁ h₂ <;> obtain ⟨rfl, rfl⟩ := h₁ <;> obtain ⟨rfl, rfl⟩ := h₂
    all_goals first
      | rfl
      | (exfalso; rcases hord with hl | ⟨he, hl⟩ <;> rcases hord' with hl' | ⟨he', hl'⟩ <;>
          first | exact lt_asymm hl hl' | exact absurd he' hl.ne' | exact absurd he hl'.ne')

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- A mark depends on the parameters up to periods only. -/
lemma isMarkedAt_congr {τ : ℝ} {a a' b b' : Fin G.numComponents × ℝ} (ha : SameParam a a')
    (hb : SameParam b b') (hm : G.IsMeeting τ a b) :
    G.IsMarkedAt τ a' b' ↔ G.IsMarkedAt τ a b := by
  have hsh := shadow_eq_of_sameParam ha τ
  have key : ∀ {c c' : Fin G.numComponents × ℝ}, SameParam c c' →
      G.shadow c.1 (τ, c.2) = G.shadow a.1 (τ, a.2) →
      partialParam (G.plane (G.shadow a.1 (τ, a.2)) c'.1) (τ, c'.2) =
          partialParam (G.plane (G.shadow a.1 (τ, a.2)) c.1) (τ, c.2) ∧
        G.height (G.shadow a.1 (τ, a.2)) c'.1 (τ, c'.2) =
          G.height (G.shadow a.1 (τ, a.2)) c.1 (τ, c.2) := by
    intro c c' h hc
    have hs := shadow_eq_of_sameParam h τ
    refine ⟨?_, ?_⟩
    · rw [G.partialParam_plane (by rw [hs, hc]; exact A.mem_base _),
        G.partialParam_plane (by rw [hc]; exact A.mem_base _), hs, velocity_eq_of_sameParam h]
    · obtain ⟨h₁, k, hk⟩ := h
      rw [← h₁, hk, height, height]
      congr 1
      simpa using (show Periodic (fun u => G.curve c.1 (τ, u)) 1 from
        fun u => G.periodic c.1 τ u).int_mul k c.2
  rw [G.isMarkedAt_iff (hm.congr ha hb) (b := G.shadow a.1 (τ, a.2)) (hsh ▸ A.mem_base _),
    G.isMarkedAt_iff hm (A.mem_base _), (key ha rfl).1, (key ha rfl).2, (key hb hm.1.symm).1,
    (key hb hm.1.symm).2]

/-- Near a time at which the parameters outside open periodic sets `W` project in general
position, with their crossings away from the closures of `W`, diffeomorphisms of the surface
carry the projection there onto that at nearby times, read with changes of parameter that follow
the crossings and fix `W`; the marks of the crossings are kept. -/
theorem exists_deformation [SecondCountableTopology F] (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (W : Fin G.numComponents → Set ℝ) (hW : ∀ i, IsOpen (W i))
    (hWper : ∀ i, ∀ t ∈ W i, ∀ k : ℤ, t + k ∈ W i)
    (hgen : G.IsGenericOn τ₀ {a | a.2 ∉ W a.1})
    (hfar : ∀ a b, G.IsMeeting τ₀ a b → a.2 ∉ W a.1 → b.2 ∉ W b.1 → a.2 ∉ closure (W a.1)) :
    ∃ (C : Type) (_ : Fintype C) (w : ℝ → C × Bool → ℝ)
      (h : (C × Bool → ℝ) → Fin G.numComponents → ℝ → ℝ)
      (Ψ : DiffeoFamily I F ((τ₀, 0) : ℝ × (C × Bool → ℝ))),
      ContinuousAt w τ₀ ∧ w τ₀ = 0 ∧
      (∀ i, ContDiff ℝ ∞ fun z : (C × Bool → ℝ) × ℝ => h z.1 i z.2) ∧
      (∀ v i t (k : ℤ), h v i (t + k) = h v i t + k) ∧ (∀ i t, h 0 i t = t) ∧
      (∀ v i, ∀ t ∈ W i, h v i t = t) ∧
      ∀ᶠ τ in 𝓝 τ₀, (∀ i t, 0 < deriv (h (w τ) i) t) ∧
        (∀ i t, t ∉ W i →
          Ψ.toFun ((τ, w τ), G.shadow i (τ₀, t)) = G.shadow i (τ, h (w τ) i t)) ∧
        ∀ a b, a.2 ∉ W a.1 → b.2 ∉ W b.1 → G.IsMeeting τ₀ a b →
          (G.IsMarkedAt τ (a.1, h (w τ) a.1 a.2) (b.1, h (w τ) b.1 b.2) ↔
            G.IsMarkedAt τ₀ a b) := by
  classical
  set S : Set (Fin G.numComponents × ℝ) := {a | a.2 ∉ W a.1}
  have hS : IsClosed S := by
    rw [← isOpen_compl_iff]
    refine isOpen_prod_iff.2 fun i t (ht : ¬ t ∉ W i) =>
      ⟨{i}, W i, isOpen_discrete _, hW i, rfl, not_not.1 ht, ?_⟩
    rintro ⟨j, u⟩ ⟨hj, hu⟩
    rw [mem_singleton_iff] at hj
    subst hj
    exact fun h => h hu
  have hper : ∀ a ∈ S, ∀ k : ℤ, (a.1, a.2 + k) ∈ S := fun a ha k hk =>
    ha (by simpa using hWper _ _ hk (-k))
  obtain ⟨C, hC, a, hmem, hmeet, hlist, hinj⟩ := hgen.exists_crossingList hτ₀ hS hper
  have hm₁ : ∀ (c : C) β, G.IsMeeting τ₀ (a (c, β)) (a (c, !β)) := fun c β => by
    cases β
    exacts [(hmeet c).symm, hmeet c]
  -- the crossings are followed
  choose U V hU hV hUd hVd hUV _ using fun c =>
    exists_meeting_track hτ₀ (hmeet c).1 (hgen.transverse _ (hmem _) _ (hmem _) (hmeet c))
  let T : ℝ → C × Bool → ℝ := fun τ x => if x.2 then U x.1 τ else V x.1 τ
  have hT₀ : ∀ x, T τ₀ x = (a x).2 := by
    rintro ⟨c, _ | _⟩ <;> simp [T, hU, hV]
  obtain ⟨h, hhs, hhk, hh0, hhW, hha⟩ := exists_shifts a hinj W hWper fun x => by
    obtain ⟨c, β⟩ := x
    exact hfar _ _ (hm₁ c β) (hmem (c, β)) (hmem (c, !β))
  let w : ℝ → C × Bool → ℝ := fun τ x => T τ x - (a x).2
  have hw : ContinuousAt w τ₀ := continuousAt_pi.2 fun ⟨c, β⟩ => by
    cases β
    exacts [(hVd c).continuousAt.sub continuousAt_const,
      (hUd c).continuousAt.sub continuousAt_const]
  have hw₀ : w τ₀ = 0 := funext fun x => by simp [w, hT₀]
  have hhaw : ∀ τ x, h (w τ) (a x).1 (a x).2 = T τ x := fun τ x => by rw [hha]; simp [w]
  let g : Fin G.numComponents → ℝ → F := fun i t => G.shadow i (τ₀, t)
  let Γ : Fin G.numComponents → (ℝ × (C × Bool → ℝ)) × ℝ → F := fun i z =>
    G.shadow i (z.1.1, h z.1.2 i z.2)
  have hsys : IsCrossingSystem I g S a :=
    ⟨hS, hper, fun i => (G.contMDiff_shadow i).comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun i t => congrArg p (G.periodic i τ₀ t),
      fun b _ => G.isInteriorPoint τ₀ hτ₀ b.1 b.2, fun b hb => hgen.immersed b hb,
      fun b hb c hc he hne => hgen.transverse b hb c hc ⟨he, hne⟩,
      fun b hb c hc d hd he he' => by
        by_contra hno
        simp only [not_or] at hno
        exact hno.2.2 (hgen.noTriple b hb c hc d hd ⟨he, hno.1⟩ ⟨he', hno.2.1⟩),
      fun b hb c hc he hne => hlist b hb c hc ⟨he, hne⟩⟩
  obtain ⟨Ψ, hΨ⟩ := hsys.exists_deformation (fun c => (hmeet c).1) A.finrank_eq_two
    (z₀ := ((τ₀, 0) : ℝ × (C × Bool → ℝ))) (G := Γ)
    (fun i => (G.contMDiff_shadow i).comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((hhs i).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))).contMDiff)
    (fun i z t k => by simp only [Γ, hhk, shadow_add_int]) (fun i t => by simp [Γ, g, hh0])
  refine ⟨C, hC, w, h, Ψ, hw, hw₀, hhs, hhk, hh0, hhW, ?_⟩
  have hgood : ∀ᶠ τ in 𝓝 τ₀, ∀ c,
      G.shadow (a (c, true)).1 (τ, h (w τ) (a (c, true)).1 (a (c, true)).2) =
        G.shadow (a (c, false)).1 (τ, h (w τ) (a (c, false)).1 (a (c, false)).2) := by
    refine eventually_all.2 fun c => ?_
    filter_upwards [hUV c] with τ hτ
    simpa [hhaw, T] using hτ
  have hpos : ∀ᶠ τ in 𝓝 τ₀, ∀ i t, 0 < deriv (h (w τ) i) t := by
    refine eventually_all.2 fun i => ?_
    let dh : (C × Bool → ℝ) × ℝ → ℝ := fun z =>
      fderiv ℝ (fun z : (C × Bool → ℝ) × ℝ => h z.1 i z.2) z (0, 1)
    have hd : ∀ v t, deriv (h v i) t = dh (v, t) := fun v t =>
      (((hhs i).differentiable (by simp) (v, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t v).prodMk (hasDerivAt_id t))).deriv
    have hdc : Continuous dh := ((hhs i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hdper : ∀ v t, deriv (h v i) (t - ⌊t⌋) = deriv (h v i) t := fun v t => by
      have e : (fun u => h v i (u + ((-⌊t⌋ : ℤ) : ℝ))) = fun u => h v i u + ((-⌊t⌋ : ℤ) : ℝ) :=
        funext fun u => hhk v i u _
      have := congrFun (congrArg deriv e) t
      rw [deriv_comp_add_const, deriv_add_const] at this
      simpa [sub_eq_add_neg] using this
    have hev : ∀ᶠ v in 𝓝 (0 : C × Bool → ℝ), ∀ t ∈ (univ : Set ℝ), 0 < deriv (h v i) t := by
      refine eventually_forall_periodic_set (P := fun v t => 0 < deriv (h v i) t) isClosed_univ
        (fun _ _ => trivial) (fun v t h' => by rwa [hdper] at h') fun t _ => ?_
      simp only [hd]
      refine hdc.continuousAt.eventually (lt_mem_nhds ?_)
      rw [← hd, show h 0 i = id from funext (hh0 i), deriv_id]
      exact one_pos
    exact ((hw₀ ▸ hw.tendsto : Tendsto w (𝓝 τ₀) (𝓝 0)).eventually hev).mono
      fun τ hτ t => hτ t trivial
  have hmark : ∀ᶠ τ in 𝓝 τ₀, ∀ c β,
      G.IsMeeting τ ((a (c, β)).1, T τ (c, β)) ((a (c, !β)).1, T τ (c, !β)) →
        (G.IsMarkedAt τ ((a (c, β)).1, T τ (c, β)) ((a (c, !β)).1, T τ (c, !β)) ↔
          G.IsMarkedAt τ₀ (a (c, β)) (a (c, !β))) := by
    refine eventually_all.2 fun c => eventually_all.2 fun β => ?_
    set u := a (c, β)
    set v := a (c, !β)
    set b := G.shadow u.1 (τ₀, u.2)
    have hu : G.shadow u.1 (τ₀, u.2) ∈ A.base b := A.mem_base b
    have hv : G.shadow v.1 (τ₀, v.2) ∈ A.base b := (hm₁ c β).1 ▸ hu
    have hTx : ∀ x, ContinuousAt (fun τ => (τ, T τ x)) τ₀ := fun ⟨c, β⟩ => by
      cases β
      exacts [continuousAt_id.prodMk (hVd c).continuousAt,
        continuousAt_id.prodMk (hUd c).continuousAt]
    have hcurve : ∀ (i : Fin G.numComponents) x, ContinuousAt (fun τ => G.curve i (τ, T τ x)) τ₀ :=
      fun i x => (G.contMDiff i).continuous.continuousAt.comp (f := fun τ => (τ, T τ x)) (hTx x)
    have hplane : ∀ (i : Fin G.numComponents) x (t : ℝ), (a x).2 = t →
        G.shadow i (τ₀, t) ∈ A.base b →
        ContinuousAt (fun τ => partialParam (G.plane b i) (τ, T τ x)) τ₀ ∧
        ContinuousAt (fun τ => G.height b i (τ, T τ x)) τ₀ := fun i x t ht hx => by
      rw [← ht, ← hT₀ x] at hx
      refine ⟨?_, ?_⟩
      · have hd : ContDiffAt ℝ 1 (G.plane b i) (τ₀, T τ₀ x) :=
          (G.contDiffAt_plane hx).of_le (by exact_mod_cast le_top)
        have hc : ContinuousAt (fun q => partialParam (G.plane b i) q) (τ₀, T τ₀ x) :=
          (hd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
        exact hc.comp (f := fun τ => (τ, T τ x)) (hTx x)
      · exact (A.contMDiffAt_height hx).continuousAt.comp (f := fun τ => G.curve i (τ, T τ x))
          (hcurve i x)
    obtain ⟨hpu, hhu⟩ := hplane u.1 (c, β) u.2 rfl hu
    obtain ⟨hpv, hhv⟩ := hplane v.1 (c, !β) v.2 rfl hv
    let P : ℝ → ℝ := fun τ =>
      Link.planeCross (partialParam (G.plane b u.1) (τ, T τ (c, β)))
          (partialParam (G.plane b v.1) (τ, T τ (c, !β))) *
        (G.height b u.1 (τ, T τ (c, β)) - G.height b v.1 (τ, T τ (c, !β)))
    have hP : ContinuousAt P τ₀ :=
      ((hpu.fst.mul hpv.snd).sub (hpu.snd.mul hpv.fst)).mul (hhu.sub hhv)
    have hP₀ : P τ₀ = Link.planeCross (partialParam (G.plane b u.1) (τ₀, u.2))
        (partialParam (G.plane b v.1) (τ₀, v.2)) *
          (G.height b u.1 (τ₀, u.2) - G.height b v.1 (τ₀, v.2)) := by
      simp only [P, hT₀, u, v]
    have hne : P τ₀ ≠ 0 := by
      rw [hP₀]
      refine mul_ne_zero ?_ (sub_ne_zero.2 fun he => (hm₁ c β).2 ?_)
      · rw [G.partialParam_plane hu, G.partialParam_plane hv, ← (hm₁ c β).1]
        exact fun he => (A.coordCross_eq_zero_iff hu _ _).1 he
          (hgen.transverse _ (hmem _) _ (hmem _) (hm₁ c β))
      · refine G.injective τ₀ hτ₀ _ _ _ _ ?_
        rw [← A.point_height b (G.curve u.1 (τ₀, u.2)) hu,
          ← A.point_height b (G.curve v.1 (τ₀, v.2)) hv]
        exact congrArg₂ (A.point b) (hm₁ c β).1 he
    have hbase : ∀ᶠ τ in 𝓝 τ₀, G.shadow u.1 (τ, T τ (c, β)) ∈ A.base b :=
      ((G.contMDiff_shadow u.1).continuous.continuousAt.comp (f := fun τ => (τ, T τ (c, β)))
        (hTx _)).preimage_mem_nhds ((A.isOpen_base b).mem_nhds (by rw [comp_apply, hT₀]; exact hu))
    have hsign : ∀ᶠ τ in 𝓝 τ₀, (0 < P τ ↔ 0 < P τ₀) := by
      rcases lt_or_gt_of_ne hne with hl | hl
      · filter_upwards [hP.eventually (gt_mem_nhds hl)] with τ hτ
        exact iff_of_false (not_lt.2 hτ.le) (not_lt.2 hl.le)
      · filter_upwards [hP.eventually (lt_mem_nhds hl)] with τ hτ
        exact iff_of_true hτ hl
    filter_upwards [hbase, hsign] with τ hb hs hm
    rw [G.isMarkedAt_iff hm hb, G.isMarkedAt_iff (hm₁ c β) hu, ← hP₀]
    exact hs
  have hz : Tendsto (fun τ => (τ, w τ)) (𝓝 τ₀) (𝓝 ((τ₀, 0) : ℝ × (C × Bool → ℝ))) := by
    simpa [hw₀] using (continuousAt_id.prodMk hw).tendsto
  filter_upwards [hz.eventually hΨ, hgood, hpos, hmark]
    with τ hΨτ hgoodτ hposτ hmarkτ
  have hΨS := hΨτ hgoodτ
  refine ⟨hposτ, fun i t ht => hΨS (i, t) ht, fun u v hu hv hm => ?_⟩
  have hinjh : ∀ i s t, (∃ k : ℤ, h (w τ) i t = h (w τ) i s + k) → ∃ k : ℤ, t = s + k :=
    fun i s t ⟨k, hk⟩ =>
      ⟨k, (strictMono_of_deriv_pos (hposτ i)).injective (hk.trans (hhk _ _ _ _).symm)⟩
  have hlift : ∀ {x y : Fin G.numComponents × ℝ}, SameParam x y →
      SameParam (x.1, h (w τ) x.1 x.2) (y.1, h (w τ) y.1 y.2) := fun {x y} ⟨h₁, k, hk⟩ =>
    ⟨h₁, k, by show h (w τ) y.1 y.2 = _; rw [← h₁, hk, hhk]⟩
  have hmτ : G.IsMeeting τ (u.1, h (w τ) u.1 u.2) (v.1, h (w τ) v.1 v.2) :=
    ⟨(hΨS u hu).symm.trans ((congrArg (fun x => Ψ.toFun ((τ, w τ), x)) hm.1).trans (hΨS v hv)),
      fun ⟨h₁, h₂⟩ => hm.2 ⟨h₁, hinjh u.1 _ _ (by
        obtain ⟨k, hk⟩ := h₂
        exact ⟨k, by simp only at h₁ hk; rw [← h₁] at hk; exact hk⟩)⟩⟩
  obtain ⟨c, β, h₁, h₂⟩ := hlist u hu v hv hm
  have hl₁ := hlift h₁
  have hl₂ := hlift h₂
  rw [hhaw] at hl₁ hl₂
  have hma := hmτ.congr hl₁.symm hl₂.symm
  rw [G.isMarkedAt_congr hl₁ hl₂ hma, hmarkτ c β hma, ← G.isMarkedAt_congr h₁ h₂ (hm₁ c β)]

end SurfaceFamily

end Canon
