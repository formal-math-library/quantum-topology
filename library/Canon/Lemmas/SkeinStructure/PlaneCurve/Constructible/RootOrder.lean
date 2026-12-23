/-
Finite families of roots trivialised by the lexicographic order.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.RootPattern

/-!
# Ordering the roots of a family

Let a monic complex polynomial depend continuously on a parameter, and let a closed family of its
roots be given.  If the numbers of the roots, of the sums of a root and a conjugate root, and of
the family are constant, then two roots with one real part keep one real part nearby, so the
lexicographic order of real and imaginary parts numbers the family continuously: it is a product.

## Main results

* `SkeinStructure.Constructible.eventually_roots_matched`: nearby roots match one to one.
* `SkeinStructure.Constructible.exists_homeomorph_prod_fin`: the product structure.
-/

open Set Polynomial Topology Filter

noncomputable section

namespace SkeinStructure.Constructible

/-- The lexicographic order on complex numbers, real parts first. -/
def lexBefore (z w : ℂ) : Prop :=
  z.re < w.re ∨ z.re = w.re ∧ z.im < w.im

/-- The lexicographic order is total. -/
theorem lexBefore_trichotomy (z w : ℂ) : lexBefore z w ∨ z = w ∨ lexBefore w z := by
  rcases lt_trichotomy z.re w.re with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy z.im w.im with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inl (Complex.ext h h'))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The lexicographic order is transitive. -/
theorem lexBefore_trans {z w u : ℂ} (h : lexBefore z w) (h' : lexBefore w u) : lexBefore z u := by
  rcases h with h | ⟨h, h₁⟩ <;> rcases h' with h' | ⟨h', h₂⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h' ▸ h)
  · exact Or.inl (h ▸ h')
  · exact Or.inr ⟨h.trans h', h₁.trans h₂⟩

/-- The lexicographic order is irreflexive. -/
theorem not_lexBefore_self (z : ℂ) : ¬lexBefore z z := by
  simp [lexBefore]

/-- The position of a point in a set of complex numbers. -/
def lexRank (S : Set ℂ) (z : ℂ) : ℕ :=
  {w ∈ S | lexBefore w z}.ncard

/-- The positions in a finite set are its indices. -/
theorem bijOn_lexRank {S : Set ℂ} (hS : S.Finite) : BijOn (lexRank S) S (Iio S.ncard) := by
  have hlt : ∀ {z w}, z ∈ S → lexBefore z w → lexRank S z < lexRank S w := fun {z w} hz h =>
    ncard_lt_ncard ⟨fun u hu => ⟨hu.1, lexBefore_trans hu.2 h⟩,
      fun hsub => not_lexBefore_self z (hsub ⟨hz, h⟩).2⟩ (hS.subset fun u hu => hu.1)
  have hmaps : MapsTo (lexRank S) S (Iio S.ncard) := fun z hz =>
    ncard_lt_ncard ⟨fun u hu => hu.1, fun hsub => not_lexBefore_self z (hsub hz).2⟩ hS
  have hinj : InjOn (lexRank S) S := fun z hz w hw h => by
    rcases lexBefore_trichotomy z w with h' | h' | h'
    · exact absurd h (hlt hz h').ne
    · exact h'
    · exact absurd h (hlt hw h').ne'
  refine ⟨hmaps, hinj, ?_⟩
  have himage := eq_of_subset_of_ncard_le hmaps.image_subset (by
    rw [hinj.ncard_image, ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio])
    (finite_Iio _)
  exact himage.ge

variable {X : Type*} [TopologicalSpace X]

/-- **Nearby roots match.** Near a parameter at which the number of distinct roots is the same,
each small disc around a root holds exactly one root, and there is no other. -/
theorem eventually_roots_matched {Q : X → ℂ[X]} {d : ℕ} (hm : ∀ s, (Q s).Monic)
    (hd : ∀ s, (Q s).natDegree = d) (hc : ∀ k, Continuous fun s => (Q s).coeff k) {p : ℕ}
    (hp : ∀ s, {z | (Q s).IsRoot z}.ncard = p) (s₀ : X) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → ∀ᶠ s in 𝓝 s₀,
      (∀ z, (Q s₀).IsRoot z → ∃! w, (Q s).IsRoot w ∧ dist z w < ε) ∧
        ∀ w, (Q s).IsRoot w → ∃ z, (Q s₀).IsRoot z ∧ dist z w < ε := by
  classical
  set Z := (Q s₀).roots.toFinset with hZ
  have hmem : ∀ s z, z ∈ (Q s).roots.toFinset ↔ (Q s).IsRoot z := fun s z => by
    simp [mem_roots (hm s).ne_zero]
  have hcard : ∀ s, (Q s).roots.toFinset.card = p := fun s => by
    rw [← hp s, setOf_isRoot_eq_roots (hm s).ne_zero, ncard_coe_finset]
  obtain ⟨δ, hδ, hsep⟩ := RealAlgebraic.exists_separation Z
  refine ⟨δ / 2, by positivity, fun ε hε hεδ => ?_⟩
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Z, ∃ w, (Q s).IsRoot w ∧ dist z w < ε :=
    (eventually_all_finset Z).2 fun z hz =>
      RealAlgebraic.exists_root_near hm hd hc ((hmem s₀ z).1 hz) hε
  filter_upwards [hev] with s hs
  choose! f hf using hs
  have hinj : Set.InjOn f Z := fun a ha b hb hab => by
    by_contra hne
    have h1 := (hf a ha).2
    have h2 := (hf b hb).2
    rw [← hab] at h2
    linarith [hsep a ha b hb hne, dist_triangle_right a b (f a)]
  have himage : Z.image f = (Q s).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact (hmem s _).2 (hf z hz).1
    · rw [Finset.card_image_of_injOn hinj, hcard, hcard]
  have hall : ∀ w, (Q s).IsRoot w → ∃ z ∈ Z, f z = w := fun w hw => by
    rw [← Finset.mem_image, himage]
    exact (hmem s w).2 hw
  refine ⟨fun z hz => ⟨f z, hf z ((hmem s₀ z).2 hz), fun w hw => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨z', hz', rfl⟩ := hall w hw.1
    by_cases hzz : z' = z
    · rw [hzz]
    · linarith [hsep z' hz' z ((hmem s₀ z).2 hz) hzz, dist_triangle_right z' z (f z'),
        (hf z' hz').2, hw.2]
  · obtain ⟨z, hz, rfl⟩ := hall w hw
    exact ⟨z, (hmem s₀ z).1 hz, (hf z hz).2⟩

variable {Q M : X → ℂ[X]} {d e p q k : ℕ} {E : Set (X × ℂ)}

/-- **The order of nearby roots.** When the numbers of roots and of sums of a root and a
conjugate root are constant, and those of a closed family of roots, the root of the family near a
given one has its position. -/
theorem eventually_lexRank_eq (hm : ∀ s, (Q s).Monic) (hd : ∀ s, (Q s).natDegree = d)
    (hc : ∀ k, Continuous fun s => (Q s).coeff k) (hp : ∀ s, {z | (Q s).IsRoot z}.ncard = p)
    (hMm : ∀ s, (M s).Monic) (hMd : ∀ s, (M s).natDegree = e)
    (hMc : ∀ k, Continuous fun s => (M s).coeff k)
    (hMr : ∀ s, {u | (M s).IsRoot u} = conjugateSums (Q s))
    (hq : ∀ s, (conjugateSums (Q s)).ncard = q)
    (hE : IsClosed E) (hEQ : ∀ y ∈ E, (Q y.1).IsRoot y.2)
    (hk : ∀ s, {z | (s, z) ∈ E}.ncard = k) {s₀ : X} {z₀ : ℂ} (hz₀ : (s₀, z₀) ∈ E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η, 0 < η ∧ η ≤ ε ∧ ∀ᶠ s in 𝓝 s₀, ∃ w, (s, w) ∈ E ∧ dist z₀ w < η ∧
      (∀ w', (s, w') ∈ E → dist z₀ w' < η → w' = w) ∧
      lexRank {z | (s, z) ∈ E} w = lexRank {z | (s₀, z) ∈ E} z₀ := by
  classical
  obtain ⟨δ, hδ, hroots⟩ := eventually_roots_matched hm hd hc hp s₀
  obtain ⟨δ', hδ', hsums⟩ := eventually_roots_matched hMm hMd hMc
    (fun s => by rw [hMr s]; exact hq s) s₀
  set Z := (Q s₀).roots.toFinset with hZ
  have hZmem : ∀ z, z ∈ Z ↔ (Q s₀).IsRoot z := fun z => by simp [hZ, mem_roots (hm s₀).ne_zero]
  obtain ⟨δ₁, hδ₁, hsep₁⟩ := RealAlgebraic.exists_separation Z
  obtain ⟨δ₂, hδ₂, hsep₂⟩ := RealAlgebraic.exists_separation (Z.image Complex.re)
  obtain ⟨δ₃, hδ₃, hsep₃⟩ := RealAlgebraic.exists_separation (Z.image Complex.im)
  have hout : ∀ z ∈ Z.filter (fun z => (s₀, z) ∉ E), ∃ r > (0 : ℝ),
      ∀ᶠ s in 𝓝 s₀, ∀ w, dist z w < r → (s, w) ∉ E := fun z hz => by
    obtain ⟨U, hU, V, hV, hUV⟩ :=
      mem_nhds_prod_iff.1 (hE.isOpen_compl.mem_nhds (Finset.mem_filter.1 hz).2)
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨r, hr, ?_⟩
    filter_upwards [hU] with s hs w hw
    exact hUV (mk_mem_prod hs (hrV (by rwa [Metric.mem_ball, dist_comm])))
  choose! r hr hrE using hout
  obtain ⟨η, hη, hηε, hηδ, hηδ', hη₁, hη₂, hη₃, hηr⟩ : ∃ η > 0, η ≤ ε ∧ η ≤ δ ∧ 2 * η ≤ δ' ∧
      2 * η ≤ δ₁ ∧ 2 * η ≤ δ₂ ∧ 2 * η ≤ δ₃ ∧ ∀ z ∈ Z.filter (fun z => (s₀, z) ∉ E), η ≤ r z := by
    set T : Finset ℝ := {ε, δ, δ' / 2, δ₁ / 2, δ₂ / 2, δ₃ / 2} ∪
      (Z.filter fun z => (s₀, z) ∉ E).image r
    have hT : T.Nonempty := ⟨ε, by simp [T]⟩
    have hpos : ∀ t ∈ T, 0 < t := by
      intro t ht
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image] at ht
      rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨z, hz, rfl⟩
      all_goals first | exact hr z hz | positivity
    have hle : ∀ t ∈ T, T.min' hT ≤ t := fun t ht => Finset.min'_le T t ht
    refine ⟨T.min' hT, hpos _ (T.min'_mem hT), hle _ (by simp [T]), hle _ (by simp [T]), ?_, ?_,
      ?_, ?_, fun z hz => hle _ (Finset.mem_union_right _ (Finset.mem_image_of_mem r hz))⟩
    · linarith [hle (δ' / 2) (by simp [T])]
    · linarith [hle (δ₁ / 2) (by simp [T])]
    · linarith [hle (δ₂ / 2) (by simp [T])]
    · linarith [hle (δ₃ / 2) (by simp [T])]
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Z.filter (fun z => (s₀, z) ∉ E),
      ∀ w, dist z w < r z → (s, w) ∉ E := (eventually_all_finset _).2 hrE
  refine ⟨η, hη, hηε, ?_⟩
  filter_upwards [hroots η hη hηδ, hsums (2 * η) (by positivity) hηδ', hev]
    with s ⟨huniq, hcov⟩ ⟨hsum, _⟩ hs
  choose! g hg hgu using huniq
  have hgmem : ∀ z, (s₀, z) ∈ E ↔ (Q s₀).IsRoot z ∧ (s, g z) ∈ E := by
    set A := Z.filter fun z => (s₀, z) ∈ E
    set B := Z.filter fun z => (s, g z) ∈ E
    have hBA : B ⊆ A := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨hz.1, by_contra fun hn => ?_⟩
      exact hs z (Finset.mem_filter.2 ⟨hz.1, hn⟩) _
        (((hg z ((hZmem z).1 hz.1)).2).trans_le (hηr z (Finset.mem_filter.2 ⟨hz.1, hn⟩))) hz.2
    have hA : (A : Set ℂ) = {z | (s₀, z) ∈ E} := by
      ext z
      simp only [A, Finset.coe_filter, mem_ofPred_eq, hZmem]
      exact ⟨fun h => h.2, fun h => ⟨hEQ _ h, h⟩⟩
    have hB : g '' (B : Set ℂ) = {w | (s, w) ∈ E} := by
      ext w
      simp only [B, Finset.coe_filter, mem_image, mem_ofPred_eq, hZmem]
      refine ⟨fun ⟨z, hz, h⟩ => h ▸ hz.2, fun hw => ?_⟩
      obtain ⟨z, hz, hzw⟩ := hcov w (hEQ _ hw)
      have := hgu z hz w ⟨hEQ _ hw, hzw⟩
      exact ⟨z, ⟨hz, this ▸ hw⟩, this.symm⟩
    have hcard : A.card ≤ B.card := by
      rw [← ncard_coe_finset, hA, hk, ← hk s, ← hB, ← ncard_coe_finset]
      exact ncard_image_le B.finite_toSet
    have hAB := Finset.eq_of_subset_of_card_le hBA hcard
    intro z
    constructor
    · intro hz
      have : z ∈ B := hAB ▸ Finset.mem_filter.2 ⟨(hZmem z).2 (hEQ _ hz), hz⟩
      exact ⟨hEQ _ hz, (Finset.mem_filter.1 this).2⟩
    · rintro ⟨hz, hz'⟩
      have : z ∈ A := hAB ▸ Finset.mem_filter.2 ⟨(hZmem z).2 hz, hz'⟩
      exact (Finset.mem_filter.1 this).2
  have hre : ∀ z w, (Q s₀).IsRoot z → (Q s₀).IsRoot w → z.re = w.re → (g z).re = (g w).re := by
    intro z w hz hw he
    obtain ⟨u, -, hu⟩ := hsum (z + starRingEnd ℂ z) ((Set.ext_iff.1 (hMr s₀) _).2 ⟨z, z, hz, hz, rfl⟩)
    have hclose : ∀ a, (Q s₀).IsRoot a → a.re = z.re →
        g a + starRingEnd ℂ (g a) = u := fun a ha hae => by
      refine hu _ ⟨(Set.ext_iff.1 (hMr s) _).2 ⟨_, _, (hg a ha).1, (hg a ha).1, rfl⟩, ?_⟩
      have hae' : z + starRingEnd ℂ z = a + starRingEnd ℂ a := by
        simp [Complex.add_conj, hae]
      rw [hae']
      calc dist (a + starRingEnd ℂ a) (g a + starRingEnd ℂ (g a))
          ≤ dist a (g a) + dist (starRingEnd ℂ a) (starRingEnd ℂ (g a)) := dist_add_add_le _ _ _ _
        _ < 2 * η := by
          rw [Complex.dist_conj_conj]
          linarith [(hg a ha).2]
    have h := (hclose z hz rfl).trans (hclose w hw he.symm).symm
    simpa [Complex.add_conj] using h
  have hpres : ∀ z w, (Q s₀).IsRoot z → (Q s₀).IsRoot w → lexBefore z w →
      lexBefore (g z) (g w) := by
    intro z w hz hw hlex
    have h1 := Complex.abs_re_le_norm (z - g z)
    have h2 := Complex.abs_re_le_norm (w - g w)
    have h3 := Complex.abs_im_le_norm (z - g z)
    have h4 := Complex.abs_im_le_norm (w - g w)
    rw [← dist_eq_norm, abs_le] at h1 h2 h3 h4
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2 h3 h4
    have d1 := (hg z hz).2
    have d2 := (hg w hw).2
    rcases hlex with h | ⟨h, h'⟩
    · have := hsep₂ _ (Finset.mem_image_of_mem _ ((hZmem z).2 hz))
        _ (Finset.mem_image_of_mem _ ((hZmem w).2 hw)) h.ne
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 h)] at this
      exact Or.inl (by linarith)
    · have := hsep₃ _ (Finset.mem_image_of_mem _ ((hZmem z).2 hz))
        _ (Finset.mem_image_of_mem _ ((hZmem w).2 hw)) h'.ne
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 h')] at this
      exact Or.inr ⟨hre z w hz hw h, by linarith⟩
  have hz₀' := hEQ _ hz₀
  refine ⟨g z₀, ((hgmem z₀).1 hz₀).2, (hg z₀ hz₀').2,
    fun w' hw' hd' => hgu z₀ hz₀' w' ⟨hEQ _ hw', hd'⟩, ?_⟩
  have himage : g '' {w | (s₀, w) ∈ E ∧ lexBefore w z₀} =
      {w | (s, w) ∈ E ∧ lexBefore w (g z₀)} := by
    ext w
    constructor
    · rintro ⟨a, ⟨ha, hlex⟩, rfl⟩
      exact ⟨((hgmem a).1 ha).2, hpres a z₀ (hEQ _ ha) hz₀' hlex⟩
    · rintro ⟨hw, hlex⟩
      obtain ⟨a, ha, had⟩ := hcov w (hEQ _ hw)
      have hwa := hgu a ha w ⟨hEQ _ hw, had⟩
      subst hwa
      refine ⟨a, ⟨(hgmem a).2 ⟨ha, hw⟩, ?_⟩, rfl⟩
      rcases lexBefore_trichotomy a z₀ with h | h | h
      · exact h
      · exact absurd (h ▸ hlex) (not_lexBefore_self _)
      · exact absurd (lexBefore_trans hlex (hpres z₀ a hz₀' ha h)) (not_lexBefore_self _)
  have hinj : InjOn g {w | (s₀, w) ∈ E ∧ lexBefore w z₀} := fun a ha b hb hab => by
    by_contra hne
    have h1 := (hg a (hEQ _ ha.1)).2
    have h2 := (hg b (hEQ _ hb.1)).2
    rw [← hab] at h2
    linarith [hsep₁ a ((hZmem a).2 (hEQ _ ha.1)) b ((hZmem b).2 (hEQ _ hb.1)) hne,
      dist_triangle_right a b (g a)]
  show {w | (s, w) ∈ E ∧ lexBefore w (g z₀)}.ncard = {w | (s₀, w) ∈ E ∧ lexBefore w z₀}.ncard
  rw [← himage, hinj.ncard_image]

/-- **The trivialisation.** A closed family of roots with constant counts is a product. -/
theorem exists_homeomorph_prod_fin (hm : ∀ s, (Q s).Monic) (hd : ∀ s, (Q s).natDegree = d)
    (hc : ∀ k, Continuous fun s => (Q s).coeff k) (hp : ∀ s, {z | (Q s).IsRoot z}.ncard = p)
    (hMm : ∀ s, (M s).Monic) (hMd : ∀ s, (M s).natDegree = e)
    (hMc : ∀ k, Continuous fun s => (M s).coeff k)
    (hMr : ∀ s, {u | (M s).IsRoot u} = conjugateSums (Q s))
    (hq : ∀ s, (conjugateSums (Q s)).ncard = q)
    (hE : IsClosed E) (hEQ : ∀ y ∈ E, (Q y.1).IsRoot y.2)
    (hk : ∀ s, {z | (s, z) ∈ E}.ncard = k) :
    Nonempty (E ≃ₜ X × Fin k) := by
  have hfin : ∀ s, {z | (s, z) ∈ E}.Finite := fun s =>
    (finite_setOfPred_isRoot (hm s).ne_zero).subset fun z hz => hEQ _ hz
  have hbij : ∀ s, BijOn (lexRank {z | (s, z) ∈ E}) {z | (s, z) ∈ E} (Iio k) := fun s =>
    hk s ▸ bijOn_lexRank (hfin s)
  let F : E → X × Fin k := fun y => (y.1.1, ⟨_, (hbij y.1.1).mapsTo y.2⟩)
  have hF : Function.Bijective F := by
    refine ⟨fun ⟨⟨s, z⟩, hz⟩ ⟨⟨s', z'⟩, hz'⟩ h => ?_, fun ⟨s, i⟩ => ?_⟩
    · obtain ⟨rfl, h⟩ : s = s' ∧ lexRank {z | (s, z) ∈ E} z = lexRank {z | (s', z) ∈ E} z' :=
        ⟨congrArg Prod.fst h, congrArg (fun a : X × Fin k => (a.2 : ℕ)) h⟩
      exact Subtype.ext (Prod.ext rfl ((hbij s).injOn hz hz' h))
    · obtain ⟨z, hz, hzi⟩ := (hbij s).surjOn i.2
      exact ⟨⟨(s, z), hz⟩, Prod.ext rfl (Fin.ext hzi)⟩
  have key := fun (y : E) (ε : ℝ) (hε : 0 < ε) =>
    eventually_lexRank_eq hm hd hc hp hMm hMd hMc hMr hq hE hEQ hk (z₀ := y.1.2) y.2 hε
  have hcF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun y => (continuousAt_fst.comp
      continuous_subtype_val.continuousAt).prodMk (continuousAt_const.congr
        (?_ : (fun _ : E => (F y).2) =ᶠ[𝓝 y] fun a => (F a).2))
    obtain ⟨η, hη, -, h⟩ := key y 1 one_pos
    have hfst : Tendsto (fun a : E => a.1.1) (𝓝 y) (𝓝 y.1.1) :=
      (continuous_fst.comp continuous_subtype_val).tendsto y
    have hsnd : ∀ᶠ a : E in 𝓝 y, dist y.1.2 a.1.2 < η := by
      have hc : Continuous fun a : E => dist y.1.2 a.1.2 :=
        continuous_const.dist (continuous_snd.comp continuous_subtype_val)
      exact (hc.tendsto y).eventually_lt_const (by simpa using hη)
    filter_upwards [hfst.eventually h, hsnd] with a ⟨w, hw, _, hu, hr⟩ ha
    exact Fin.ext (by rw [← hu _ a.2 ha] at hr; exact hr.symm)
  refine ⟨⟨Equiv.ofBijective F hF, hcF, ?_⟩⟩
  refine continuous_iff_continuousAt.2 fun b => ?_
  obtain ⟨y, rfl⟩ := hF.surjective b
  show Tendsto (Equiv.ofBijective F hF).symm (𝓝 (F y)) (𝓝 _)
  rw [tendsto_subtype_rng, show (Equiv.ofBijective F hF).invFun (F y) = y from
    Equiv.ofBijective_symm_apply_apply F hF y]
  have hfst : ∀ b, ((Equiv.ofBijective F hF).symm b).1.1 = b.1 := fun b =>
    congrArg Prod.fst ((Equiv.ofBijective F hF).apply_symm_apply b)
  refine Tendsto.prodMk_nhds ?_ (Metric.tendsto_nhds.2 fun ε hε => ?_)
  · simpa [hfst] using (continuous_fst.tendsto (F y))
  · obtain ⟨η, hη, hηε, h⟩ := key y ε hε
    have hnear : ∀ᶠ b : X × Fin k in 𝓝 (F y), b.2 = (F y).2 :=
      continuous_snd.continuousAt.tendsto.eventually
        ((isOpen_discrete {(F y).2}).mem_nhds rfl)
    filter_upwards [(continuous_fst.tendsto (F y)).eventually h, hnear] with b ⟨w, hw, hd', _, hr⟩ hb
    have hsymm : (Equiv.ofBijective F hF).symm b = ⟨(b.1, w), hw⟩ := by
      rw [Equiv.symm_apply_eq]
      exact Prod.ext rfl (by rw [hb]; exact Fin.ext hr.symm)
    rw [hsymm, dist_comm]
    exact hd'.trans_le hηε

end SkeinStructure.Constructible

end
