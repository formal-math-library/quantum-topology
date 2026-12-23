/-
The crossing map of the strip between two branches of a level beside a saddle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunDegree
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Order.IntermediateValue

/-!
# The foot strip

In coordinates of a rectangle of a level the set between two branches is on one side of the band
and what is beyond them on the other. A thin strip across cuts the face between, which lies only
beside the first side, so there is a map to the circle of the level less the vertices that gains
one, in one direction or the other, along each of the two arcs and nothing along the others. A
closed run gains what its arcs gain.

## Main results

* `Manifold3.SeifertIsotopy.exists_footCrossing`
* `Manifold3.SeifertIsotopy.IsPushed.loopDegree_run_crossing`
-/

open Set Function Filter Topology Port Surface Bruschlinsky
open scoped Manifold unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- **A staircase along an arc**: where an arc runs through a closed piece across which a function
goes from zero to one, a function on the arc that agrees there and is whole elsewhere gains one or
loses one. -/
theorem exists_stair {S : Type*} [TopologicalSpace S] [T2Space S] (c : C(I, S))
    (hinj : ∀ u u' : I, 0 < u → u < 1 → c u = c u' → u = u') {a b : ℝ} (hab : a < b)
    (φ : C(↥(Icc a b), S)) (hφ : Injective φ)
    (hsub : ∀ y, ∃ u : I, 0 < u ∧ u < 1 ∧ c u = φ y) (s : C(S, ℝ))
    (ha : s (φ ⟨a, left_mem_Icc.2 hab.le⟩) = 0) (hb : s (φ ⟨b, right_mem_Icc.2 hab.le⟩) = 1) :
    ∃ (G : C(I, ℝ)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ G 1 = G 0 + ε ∧
      Circle.exp (2 * π * G 0) = 1 ∧ Circle.exp (2 * π * G 1) = 1 ∧
      (∀ u, c u ∈ range φ → G u = max 0 (min 1 (s (c u)))) ∧
      ∀ u, c u ∉ range φ → Circle.exp (2 * π * G u) = 1 := by
  classical
  choose β hβ0 hβ1 hβ using hsub
  have hA : IsClosed (c ⁻¹' range φ) :=
    (isCompact_range φ.continuous).isClosed.preimage c.continuous
  have hAmem : ∀ u ∈ c ⁻¹' range φ, ∃ y, β y = u := fun u ⟨y, hy⟩ =>
    ⟨y, hinj _ u (hβ0 y) (hβ1 y) ((hβ y).trans hy)⟩
  have : CompactSpace ↥(c ⁻¹' range φ) := isCompact_iff_compactSpace.1 hA.isCompact
  have hemb : IsClosedEmbedding fun u : ↥(c ⁻¹' range φ) => c u :=
    (c.continuous.comp continuous_subtype_val).isClosedEmbedding fun u u' he => by
      obtain ⟨y, hy⟩ := hAmem _ u.2
      exact Subtype.ext (hy ▸ hinj _ u' (hβ0 y) (hβ1 y) (hy ▸ he))
  have hβA : ∀ y, β y ∈ c ⁻¹' range φ := fun y => ⟨y, (hβ y).symm⟩
  have hβc : Continuous β := by
    have : Continuous fun y => (⟨β y, hβA y⟩ : ↥(c ⁻¹' range φ)) :=
      hemb.isInducing.continuous_iff.2 (φ.continuous.congr fun y => (hβ y).symm)
    exact continuous_subtype_val.comp this
  set bb : ℝ → ℝ := fun y => (β (projIcc a b hab.le y) : ℝ)
  have hbb : Continuous bb := continuous_subtype_val.comp (hβc.comp continuous_projIcc)
  have hbbinj : InjOn bb (Icc a b) := fun y hy y' hy' he => by
    have h1 : φ (projIcc a b hab.le y) = φ (projIcc a b hab.le y') := by
      rw [← hβ, ← hβ, (Subtype.ext he : β (projIcc a b hab.le y) = β (projIcc a b hab.le y'))]
    simpa [projIcc_of_mem hab.le hy, projIcc_of_mem hab.le hy'] using congrArg Subtype.val (hφ h1)
  set p₁ := min (bb a) (bb b)
  set p₂ := max (bb a) (bb b)
  have hp : p₁ ≤ p₂ := min_le_max
  have hp1 : 0 < p₁ := lt_min (hβ0 _) (hβ0 _)
  have hp2 : p₂ < 1 := max_lt (hβ1 _) (hβ1 _)
  have himage : bb '' Icc a b = Icc p₁ p₂ := by
    rcases hbb.continuousOn.strictMonoOn_of_injOn_Icc' hab.le hbbinj with hm | hm
    · have hle : bb a ≤ bb b := hm.monotoneOn (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le
      rw [show p₁ = bb a from min_eq_left hle, show p₂ = bb b from max_eq_right hle]
      exact subset_antisymm hm.monotoneOn.image_Icc_subset
        (intermediate_value_Icc hab.le hbb.continuousOn)
    · have hle : bb b ≤ bb a := hm.antitoneOn (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le
      rw [show p₁ = bb b from min_eq_right hle, show p₂ = bb a from max_eq_left hle]
      exact subset_antisymm hm.antitoneOn.image_Icc_subset
        (intermediate_value_Icc' hab.le hbb.continuousOn)
  let cl : I → I := fun u => ⟨max p₁ (min p₂ u),
    le_max_of_le_left hp1.le, max_le (hp.trans hp2.le) ((min_le_left _ _).trans hp2.le)⟩
  let G : C(I, ℝ) := ⟨fun u => max 0 (min 1 (s (c (cl u)))), by fun_prop⟩
  have hval : ∀ y : ℝ, ∀ hy : y ∈ Icc a b, ∀ u : I, (u : ℝ) = bb y → c u = φ ⟨y, hy⟩ := by
    intro y hy u hu
    rw [(Subtype.ext hu : u = β (projIcc a b hab.le y)), hβ, projIcc_of_mem hab.le hy]
  have hend : ∀ u : I, (cl u : ℝ) = bb a ∨ (cl u : ℝ) = bb b → G u = 0 ∨ G u = 1 := by
    rintro u (he | he)
    · exact Or.inl (by simp [G, hval a (left_mem_Icc.2 hab.le) _ he, ha])
    · exact Or.inr (by simp [G, hval b (right_mem_Icc.2 hab.le) _ he, hb])
  have hlow : ∀ u : I, (u : ℝ) ≤ p₁ → (cl u : ℝ) = p₁ := fun u hu => by
    simp only [cl]
    rw [max_eq_left ((min_le_right _ _).trans hu)]
  have hhigh : ∀ u : I, p₂ ≤ (u : ℝ) → (cl u : ℝ) = p₂ := fun u hu => by
    simp only [cl]
    rw [min_eq_left hu, max_eq_right hp]
  have h0 : (cl 0 : ℝ) = p₁ := hlow 0 hp1.le
  have h1 : (cl 1 : ℝ) = p₂ := hhigh 1 hp2.le
  have hwhole : ∀ u, G u = 0 ∨ G u = 1 → Circle.exp (2 * π * G u) = 1 := by
    rintro u (hu | hu) <;> simp [hu]
  have hmm : ∀ x : ℝ, x = p₁ ∨ x = p₂ → x = bb a ∨ x = bb b := fun x hx => by
    rcases hx with rfl | rfl
    exacts [min_choice _ _, max_choice _ _]
  obtain ⟨ε, hε, hGε⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ G 1 = G 0 + ε := by
    rcases le_total (bb a) (bb b) with hle | hle
    · refine ⟨1, Or.inl rfl, ?_⟩
      simp [G, hval a (left_mem_Icc.2 hab.le) _ (h0.trans (min_eq_left hle)),
        hval b (right_mem_Icc.2 hab.le) _ (h1.trans (max_eq_right hle)), ha, hb]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      simp [G, hval b (right_mem_Icc.2 hab.le) _ (h0.trans (min_eq_right hle)),
        hval a (left_mem_Icc.2 hab.le) _ (h1.trans (max_eq_left hle)), ha, hb]
  refine ⟨G, ε, hε, hGε, hwhole 0 (hend 0 (hmm _ (Or.inl h0))),
    hwhole 1 (hend 1 (hmm _ (Or.inr h1))), fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨y, rfl⟩ := hAmem u hu
    have hmem : bb y ∈ Icc p₁ p₂ := himage ▸ mem_image_of_mem bb y.2
    simp only [bb, projIcc_val] at hmem
    have : cl (β y) = β y := Subtype.ext (by
      simp only [cl]
      rw [min_eq_right hmem.2, max_eq_right hmem.1])
    simp [G, this]
  · refine hwhole u (hend u (hmm _ ?_))
    rcases le_or_gt (u : ℝ) p₁ with hu1 | hu1
    · exact Or.inl (hlow u hu1)
    rcases le_or_gt p₂ (u : ℝ) with hu2 | hu2
    · exact Or.inr (hhigh u hu2)
    obtain ⟨y, hy, hyu⟩ : (u : ℝ) ∈ bb '' Icc a b := himage.symm ▸ ⟨hu1.le, hu2.le⟩
    exact absurd ⟨⟨y, hy⟩, (hval y hy u hyu.symm).symm⟩ hu

variable {S : Type} [TopologicalSpace S] [T2Space S] {M : Type} [TopologicalSpace M] [T2Space M]
  {n : ℕ} [NeZero n] {j : C(S, M)} {P : Finset S} {cc : ZMod n → C(I, S)} {U U' : Set M}
  {Φ Φ' : C(SolidTorus, M)} {b b' : ℤ → C(I, Cover)} {sh sh' q q' t t' : ℤ}

/-- **The crossing map of the foot strip.** A rectangle of coordinates is on `U` between the two
branches and on `U'` beyond them, the branches reach the arcs `l₁` and `l₂`, and the face `f`
beside `l₁` on `U` is beside no arc on `U'`. -/
theorem exists_footCrossing [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hs : IsGraphSide j P cc U Φ b sh q t) (hs' : IsGraphSide j P cc U' Φ' b' sh' q' t')
    (hP : IsArcGraph P cc) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, cc l 0 = v)
    (hUU : Disjoint U U') {r : ℝ} (hr : 0 < r) (D : OpenPartialHomeomorph (ℝ × ℝ) S)
    (hD : D.source = Ioo (-(2 * r)) (2 * r) ×ˢ Ioo (-r) r)
    (hmid : ∀ p ∈ D.source, p.1 ^ 2 < r ^ 2 + p.2 ^ 2 → j (D p) ∈ U)
    (hout : ∀ p ∈ D.source, r ^ 2 + p.2 ^ 2 < p.1 ^ 2 → j (D p) ∈ U')
    {l₁ l₂ : ℤ} {s₁ s₂ : I} (hs₁ : 0 < s₁ ∧ s₁ < 1) (hs₂ : 0 < s₂ ∧ s₂ < 1)
    (hb₁ : D (-r, 0) = cc l₁ s₁) (hb₂ : D (r, 0) = cc l₂ s₂)
    (hne : (l₁ : ZMod n) ≠ l₂) {y : S} {f : Set S}
    (hfy : f = connectedComponentIn (graph P cc)ᶜ y) (hfl : IsAdjacentFace j Φ b l₁ f)
    (hnot : ∀ l, ¬ IsAdjacentFace j Φ' b' l f) :
    ∃ (Γ : C(↥((↑P : Set S)ᶜ), Circle)) (L : C(↥((↑P : Set S)ᶜ), ℝ)) (Γ' : S → Circle)
      (G : ZMod n → C(I, ℝ)) (gain : ZMod n → ℤ),
      (∀ x : ↥((↑P : Set S)ᶜ), (x : S) ∉ f → Γ x = Circle.exp (L x)) ∧
      (∀ x : ↥((↑P : Set S)ᶜ), (x : S) ∈ f → Γ x = Γ' x) ∧ ContinuousOn Γ' (f ∪ graph P cc) ∧
      (∀ m u, Γ' (cc m u) = Circle.exp (2 * π * G m u)) ∧ (∀ m, G m 1 = G m 0 + gain m) ∧
      (gain l₁ = 1 ∨ gain l₁ = -1) ∧ (gain l₂ = 1 ∨ gain l₂ = -1) ∧
      (∀ m : ZMod n, m ≠ l₁ → m ≠ l₂ → gain m = 0) ∧ IsAdjacentFace j Φ b l₂ f := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable S
  set G₀ := graph P cc
  have hG₀ : IsClosed G₀ := isClosed_graph
  have hU : ∀ z, j z ∈ U → z ∈ G₀ᶜ := fun z hz hG => hs.notMem_of_mem_graph hG hends hz
  have hU' : ∀ z, j z ∈ U' → z ∈ G₀ᶜ := fun z hz hG => hs'.notMem_of_mem_graph hG hends hz
  set ρ : ℝ → ℝ := fun y => Real.sqrt (r ^ 2 + y ^ 2)
  have hρc : Continuous ρ := by fun_prop
  have hρ2 : ∀ y, ρ y ^ 2 = r ^ 2 + y ^ 2 := fun y => Real.sq_sqrt (by positivity)
  have hρ0 : ∀ y, 0 < ρ y := fun y => Real.sqrt_pos.2 (by positivity)
  have hρr : ρ 0 = r := by simp [ρ, Real.sqrt_sq hr.le]
  have hρlt : ∀ y, |y| < r → ρ y < 2 * r := fun y hy => (Real.sqrt_lt' (by linarith)).2 (by
    nlinarith [sq_abs y, abs_nonneg y])
  have hsrc : ∀ x y : ℝ, |x| < 2 * r → |y| < r → (x, y) ∈ D.source := fun x y hx hy =>
    hD ▸ ⟨abs_lt.1 hx, abs_lt.1 hy⟩
  -- a piece of the rectangle reaches an arc from its side
  have hreach : ∀ {V : Set M} {ΦV : C(SolidTorus, M)} {bV : ℤ → C(I, Cover)} {shV qV tV : ℤ},
      IsGraphSide j P cc V ΦV bV shV qV tV → ∀ (Ω : Set (ℝ × ℝ)) (ω : ℝ × ℝ → ℝ × ℝ),
      IsPreconnected Ω → Continuous ω → (∀ p ∈ Ω, ω p ∈ D.source ∧ j (D (ω p)) ∈ V) →
      ∀ p₀ ∈ closure Ω, ω p₀ ∈ D.source → ∀ (l : ℤ) (s : I), 0 < s → s < 1 →
        D (ω p₀) = cc l s → ∀ p ∈ Ω,
          IsAdjacentFace j ΦV bV l (connectedComponentIn G₀ᶜ (D (ω p))) := by
    intro V ΦV bV shV qV tV hV Ω ω hΩ hω hmem p₀ hp₀ hp₀s l s h0 h1 he p hp
    refine hV.isAdjacentFace_of_mem_closure hP hj hends h0 h1 ?_
    have hcont : ContinuousOn (fun p => D (ω p)) Ω :=
      D.continuousOn.comp hω.continuousOn fun p hp => (hmem p hp).1
    have hsub : (fun p => D (ω p)) '' Ω ⊆ connectedComponentIn G₀ᶜ (D (ω p)) :=
      (hΩ.image _ hcont).subset_connectedComponentIn (mem_image_of_mem _ hp) (by
        rintro _ ⟨p', hp', rfl⟩ hG
        exact hV.notMem_of_mem_graph hG hends (hmem p' hp').2)
    rw [← he]
    refine closure_mono ?_ (ContinuousWithinAt.mem_closure_image (f := fun p => D (ω p))
      ((D.continuousAt hp₀s).comp hω.continuousAt).continuousWithinAt hp₀)
    rintro _ ⟨p', hp', rfl⟩
    exact ⟨hsub (mem_image_of_mem _ hp'), (hmem p' hp').2⟩
  -- between the branches is the face
  set Ωm : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-r) r
  let ωm : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * ρ p.2, p.2)
  have hΩm : IsPreconnected Ωm := isPreconnected_Ioo.prod isPreconnected_Ioo
  have hωm : Continuous ωm := by fun_prop
  have hωmU : ∀ p ∈ Ωm, ωm p ∈ D.source ∧ j (D (ωm p)) ∈ U := fun p ⟨hu, hv⟩ => by
    have hu' : |p.1| < 1 := abs_lt.2 hu
    have hlt : |p.1 * ρ p.2| < ρ p.2 := by
      rw [abs_mul, abs_of_pos (hρ0 _)]
      exact mul_lt_of_lt_one_left (hρ0 _) hu'
    have hmem := hsrc _ _ (hlt.trans (hρlt _ (abs_lt.2 hv))) (abs_lt.2 hv)
    refine ⟨hmem, hmid _ hmem ?_⟩
    rw [← hρ2, sq_lt_sq, abs_of_pos (hρ0 _)]
    exact hlt
  have hclm : ∀ u ∈ Icc (-1 : ℝ) 1, ((u, (0 : ℝ)) : ℝ × ℝ) ∈ closure Ωm := fun u hu => by
    rw [closure_prod_eq, closure_Ioo (by norm_num), closure_Ioo (by linarith)]
    exact ⟨hu, by linarith, hr.le⟩
  have hbr₁ : ωm (-1, 0) = (-r, 0) := by simp [ωm, hρr]
  have hbr₂ : ωm (1, 0) = (r, 0) := by simp [ωm, hρr]
  have hr2 : |r| < 2 * r := by rw [abs_of_pos hr]; linarith
  have hr0 : |(0 : ℝ)| < r := by simpa using hr
  have hsrc₁ : ((-r, 0) : ℝ × ℝ) ∈ D.source := hsrc _ _ (by rwa [abs_neg]) hr0
  have hsrc₂ : ((r, 0) : ℝ × ℝ) ∈ D.source := hsrc _ _ hr2 hr0
  have hmidf : ∀ p ∈ Ωm, connectedComponentIn G₀ᶜ (D (ωm p)) = f := fun p hp => by
    rw [hfy]
    exact hs.isAdjacentFace_unique hP hj hends (hreach hs Ωm ωm hΩm hωm hωmU (-1, 0)
      (hclm _ (left_mem_Icc.2 (by norm_num))) (hbr₁.symm ▸ hsrc₁) l₁ s₁ hs₁.1 hs₁.2
      (by rw [hbr₁, hb₁]) p hp) (hfy ▸ hfl)
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Ωm := ⟨⟨by norm_num, by norm_num⟩, by linarith, hr⟩
  have hfl₂ : IsAdjacentFace j Φ b l₂ f := hmidf _ h00 ▸ hreach hs Ωm ωm hΩm hωm hωmU (1, 0)
    (hclm _ (right_mem_Icc.2 (by norm_num))) (hbr₂.symm ▸ hsrc₂) l₂ s₂ hs₂.1 hs₂.2
    (by rw [hbr₂, hb₂]) _ h00
  -- the branches follow the arcs for a while
  let br : ℝ → ℝ → ℝ × ℝ := fun g y => (g * ρ y, y)
  have hbrs : ∀ g : ℝ, |g| = 1 → ∀ y, |y| < r → br g y ∈ D.source := fun g hg y hy =>
    hsrc _ _ (by rw [abs_mul, hg, one_mul, abs_of_pos (hρ0 _)]; exact hρlt _ hy) hy
  have hfollow : ∀ g : ℝ, |g| = 1 → ∀ (l : ℤ) (s : I), 0 < s → s < 1 → D (br g 0) = cc l s →
      ∀ᶠ y in 𝓝 (0 : ℝ), ∃ u : I, 0 < u ∧ u < 1 ∧ cc l u = D (br g y) := by
    intro g hg l s h0 h1 he
    set A : Set S := (↑P : Set S) ∪ ⋃ m ∈ {m : ZMod n | m ≠ l}, range (cc m)
    have hA : IsClosed A := P.finite_toSet.isClosed.union ((Set.toFinite _).isClosed_biUnion
      fun m _ => (isCompact_range (cc m).continuous).isClosed)
    have hnA : cc l s ∉ A := by
      rintro (hA' | hA')
      · exact hP.interior_notMem _ s h0 h1 hA'
      · obtain ⟨m, hm, s', hs'⟩ := mem_iUnion₂.1 hA'
        exact hm (hP.interior_injective _ _ s s' h0 h1 hs'.symm).1.symm
    have hcont : ContinuousAt (fun y => D (br g y)) 0 :=
      (D.continuousAt (hbrs g hg 0 hr0)).comp (f := br g) (by fun_prop)
    filter_upwards [hcont.preimage_mem_nhds (he.symm ▸ inter_mem (hA.isOpen_compl.mem_nhds hnA)
        (hs.near (cc l s) (Or.inr (mem_iUnion.2 ⟨_, s, rfl⟩)))),
      (continuous_abs.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (Iio_mem_nhds (by simpa using hr))] with y ⟨hyA, hynear⟩ hy
    have hy' : |y| < r := hy
    set z := D (br g y)
    have hsq : (g * ρ y) ^ 2 = r ^ 2 + y ^ 2 := by rw [mul_pow, ← sq_abs g, hg, hρ2]; ring
    have hfr : j z ∈ frontier U := by
      rw [hs.isOpen.frontier_eq]
      constructor
      · have hcl : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
          rw [closure_Ioo (by norm_num)]; exact right_mem_Icc.2 zero_le_one
        have := ContinuousWithinAt.mem_closure_image (f := fun v : ℝ => j (D (ωm (v * g, y))))
          (s := Ioo (0 : ℝ) 1) ?_ hcl
        · refine closure_mono ?_ (by simpa [ωm, br, z] using this)
          rintro _ ⟨v, hv, rfl⟩
          refine (hωmU (v * g, y) ⟨abs_lt.1 ?_, abs_lt.1 hy'⟩).2
          rw [abs_mul, hg, mul_one, abs_of_pos hv.1]
          exact hv.2
        · refine (j.continuous.continuousAt.comp ?_).continuousWithinAt
          refine ContinuousAt.comp (g := D) ?_ (by fun_prop)
          exact D.continuousAt (by simpa [ωm, br] using hbrs g hg y hy')
      · intro hzU
        have hc : ContinuousAt (fun v : ℝ => j (D (v * (g * ρ y), y))) 1 :=
          j.continuous.continuousAt.comp (ContinuousAt.comp (g := D)
            (D.continuousAt (by simpa [br] using hbrs g hg y hy')) (by fun_prop))
        have hc2 : ContinuousAt (fun v : ℝ => |v * (g * ρ y)|) 1 := by fun_prop
        have h1 : ∀ᶠ v : ℝ in 𝓝 1, j (D (v * (g * ρ y), y)) ∈ U :=
          hc.preimage_mem_nhds (hs.isOpen.mem_nhds (by simpa [z, br] using hzU))
        have h2 : ∀ᶠ v : ℝ in 𝓝 1, |v * (g * ρ y)| < 2 * r :=
          hc2.preimage_mem_nhds (Iio_mem_nhds (by
            rw [one_mul, abs_mul, hg, one_mul, abs_of_pos (hρ0 _)]
            exact hρlt _ hy'))
        obtain ⟨v, ⟨hvU, hv2⟩, hv1⟩ := (((h1.and h2).filter_mono (nhdsWithin_le_nhds
          (s := Ioi (1 : ℝ)))).and self_mem_nhdsWithin).exists
        replace hv1 : 1 < v := hv1
        refine disjoint_left.1 hUU hvU (hout _ (hsrc _ _ hv2 hy') ?_)
        show r ^ 2 + y ^ 2 < (v * (g * ρ y)) ^ 2
        rw [mul_pow, hsq]
        nlinarith [mul_pos (mul_pos hr hr) (sub_pos.2 (one_lt_pow₀ hv1 two_ne_zero)), sq_nonneg y,
          mul_nonneg (sub_pos.2 (one_lt_pow₀ hv1 two_ne_zero)).le (sq_nonneg y)]
    have hzG : z ∈ G₀ := hynear hfr
    rcases hzG with hzP | hzc
    · exact absurd (Or.inl hzP) hyA
    obtain ⟨m, u, hu⟩ := mem_iUnion.1 hzc
    obtain rfl : m = l := by_contra fun hm => hyA (Or.inr (mem_iUnion₂.2 ⟨m, hm, u, hu⟩))
    exact ⟨u, unitInterval.pos_iff_ne_zero.2 fun h0' => hyA (Or.inl (by
        show z ∈ (↑P : Set S); rw [← hu, h0']; exact (hP.ends _).1)),
      unitInterval.lt_one_iff_ne_one.2 fun h1' => hyA (Or.inl (by
        show z ∈ (↑P : Set S); rw [← hu, h1']; exact (hP.ends _).2)), hu⟩
  obtain ⟨δ, ⟨hδ1, hδr⟩, hδ⟩ : ∃ δ : ℝ, ((∀ y, |y| ≤ δ →
      (∃ u : I, 0 < u ∧ u < 1 ∧ cc l₁ u = D (br (-1) y)) ∧
      ∃ u : I, 0 < u ∧ u < 1 ∧ cc l₂ u = D (br 1 y)) ∧ δ < r) ∧ 0 < δ := by
    obtain ⟨κ, hκ, hball⟩ := Metric.eventually_nhds_iff.1
      ((hfollow (-1) (by norm_num) l₁ s₁ hs₁.1 hs₁.2 (by simp [br, hρr, hb₁])).and
        (hfollow 1 (by norm_num) l₂ s₂ hs₂.1 hs₂.2 (by simp [br, hρr, hb₂])))
    refine ⟨min (κ / 2) (r / 2), ⟨fun y hy => hball ?_, ?_⟩, lt_min (half_pos hκ) (half_pos hr)⟩
    · rw [Real.dist_eq, sub_zero]
      linarith [hy.trans (min_le_left _ _)]
    · linarith [min_le_right (κ / 2) (r / 2)]
  -- the strip
  set A : Set (ℝ × ℝ) := {p | |p.2| ≤ δ ∧ |p.1| ≤ ρ p.2}
  have hAc : IsCompact A := by
    refine ((isCompact_Icc (a := -(2 * r)) (b := 2 * r)).prod
      (isCompact_Icc (a := -δ) (b := δ))).of_isClosed_subset
      ((isClosed_le continuous_snd.abs continuous_const).inter
        (isClosed_le continuous_fst.abs (hρc.comp continuous_snd))) fun p ⟨h1, h2⟩ => ?_
    exact ⟨abs_le.1 (h2.trans (hρlt _ (h1.trans_lt hδr)).le), abs_le.1 h1⟩
  have hAs : A ⊆ D.source := fun p ⟨h1, h2⟩ =>
    hsrc _ _ (h2.trans_lt (hρlt _ (h1.trans_lt hδr))) (h1.trans_lt hδr)
  set K := D '' A
  have hK : IsClosed K := (hAc.image_of_continuousOn (D.continuousOn.mono hAs)).isClosed
  have hKT : K ⊆ D.target := image_subset_iff.2 fun p hp => D.map_source (hAs hp)
  obtain ⟨s, hsK⟩ : ∃ s : C(S, ℝ), ∀ p ∈ A, s (D p) = (p.2 + δ) / (2 * δ) := by
    have hc : Continuous fun z : K => ((D.symm (z : S)).2 + δ) / (2 * δ) :=
      ((((continuous_snd.comp_continuousOn (D.continuousOn_symm.mono hKT))).domRestrict).add
        continuous_const).div_const _
    obtain ⟨s, hs⟩ := ContinuousMap.exists_restrict_eq hK ⟨_, hc⟩
    refine ⟨s, fun p hp => ?_⟩
    have h1 := DFunLike.congr_fun hs ⟨D p, mem_image_of_mem D hp⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk] at h1
    rw [h1, D.left_inv (hAs hp)]
  have hAbr : ∀ p ∈ A, D p ∈ G₀ → p = br (-1) p.2 ∨ p = br 1 p.2 := fun p hp hG => by
    rcases lt_or_eq_of_le hp.2 with hlt | he
    · refine absurd hG (hU _ (hmid p (hAs hp) ?_))
      rw [← hρ2, sq_lt_sq, abs_of_pos (hρ0 _)]
      exact hlt
    · rcases (abs_eq (hρ0 _).le).1 he with he' | he'
      · exact Or.inr (Prod.ext (by simpa [br] using he') rfl)
      · exact Or.inl (Prod.ext (by simpa [br] using he') rfl)
  have hbrA : ∀ g : ℝ, |g| = 1 → ∀ y, |y| ≤ δ → br g y ∈ A := fun g hg y hy =>
    ⟨hy, by simp [br, abs_mul, hg, abs_of_pos (hρ0 _)]⟩
  -- the staircases
  let φ : ∀ g : ℝ, |g| = 1 → C(↥(Icc (-δ) δ), S) := fun g hg =>
    ⟨fun y => D (br g y), D.continuousOn.comp_continuous (by fun_prop)
      fun y => hAs (hbrA g hg y (abs_le.2 y.2))⟩
  have hφi : ∀ g hg, Injective (φ g hg) := fun g hg y y' he => Subtype.ext
    (congrArg Prod.snd (D.injOn (hAs (hbrA g hg y (abs_le.2 y.2)))
      (hAs (hbrA g hg y' (abs_le.2 y'.2))) he))
  have hinj : ∀ (l : ZMod n) (u u' : I), 0 < u → u < 1 → cc l u = cc l u' → u = u' :=
    fun l u u' h0 h1 he => (hP.interior_injective l l u u' h0 h1 he).2
  have hδ' : (-δ : ℝ) < δ := by linarith
  have hse : ∀ g hg (y : ↥(Icc (-δ) δ)), s (φ g hg y) = ((y : ℝ) + δ) / (2 * δ) := fun g hg y =>
    hsK _ (hbrA g hg y (abs_le.2 y.2))
  have hneg : |(-1 : ℝ)| = 1 := by norm_num
  have hone : |(1 : ℝ)| = 1 := by norm_num
  obtain ⟨G₁, ε₁, hε₁, hG₁, hG₁0, hG₁1, hG₁in, hG₁out⟩ := exists_stair (cc l₁) (hinj _) hδ'
    (φ (-1) hneg) (hφi _ hneg) (fun y => (hδ1 y (abs_le.2 y.2)).1) s
    ((hse _ hneg _).trans (by simp)) ((hse _ hneg _).trans (by field_simp; ring))
  obtain ⟨G₂, ε₂, hε₂, hG₂, hG₂0, hG₂1, hG₂in, hG₂out⟩ := exists_stair (cc l₂) (hinj _) hδ'
    (φ 1 hone) (hφi _ hone) (fun y => (hδ1 y (abs_le.2 y.2)).2) s
    ((hse _ hone _).trans (by simp)) ((hse _ hone _).trans (by field_simp; ring))
  set G : ZMod n → C(I, ℝ) := fun m =>
    if m = (l₁ : ZMod n) then G₁ else if m = (l₂ : ZMod n) then G₂ else 0
  set gain : ZMod n → ℤ := fun m =>
    if m = (l₁ : ZMod n) then ε₁ else if m = (l₂ : ZMod n) then ε₂ else 0
  -- what is beyond the branches is not in the face
  have houtf : ∀ p ∈ D.source, |p.2| < δ → ρ p.2 < |p.1| → D p ∉ f := by
    intro p hp hpδ hlt hpf
    obtain ⟨g, hg, hgp, hb⟩ : ∃ g : ℝ, |g| = 1 ∧ |p.1| = g * p.1 ∧
        ∃ (l : ℤ) (u : I), 0 < u ∧ u < 1 ∧ D (br g p.2) = cc l u := by
      obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := hδ1 p.2 hpδ.le
      rcases le_total 0 p.1 with hx | hx
      · exact ⟨1, by norm_num, by simp [abs_of_nonneg hx], l₂, u', hu'.1, hu'.2.1, hu'.2.2.symm⟩
      · exact ⟨-1, by norm_num, by simp [abs_of_nonpos hx], l₁, u, hu.1, hu.2.1, hu.2.2.symm⟩
    obtain ⟨l, u, h0, h1, he⟩ := hb
    have hgg : g * g = 1 := by rw [← abs_mul_abs_self, hg, one_mul]
    set top := |p.1|
    set Ω : Set (ℝ × ℝ) := Ioc (ρ p.2) top ×ˢ {p.2}
    let ω : ℝ × ℝ → ℝ × ℝ := fun q => (g * q.1, q.2)
    have hpx : |p.1| < 2 * r := abs_lt.2 (hD ▸ hp).1
    have hyr : |p.2| < r := hpδ.trans hδr
    have hωU : ∀ q ∈ Ω, ω q ∈ D.source ∧ j (D (ω q)) ∈ U' := by
      rintro ⟨x, y⟩ ⟨hx, rfl : y = p.2⟩
      have hx0 : 0 < x := (hρ0 _).trans hx.1
      have hmem := hsrc (g * x) p.2
        (by rw [abs_mul, hg, one_mul, abs_of_pos hx0]; exact hx.2.trans_lt hpx) hyr
      refine ⟨hmem, hout _ hmem ?_⟩
      show r ^ 2 + p.2 ^ 2 < (g * x) ^ 2
      rw [← hρ2, sq_lt_sq, abs_mul, hg, one_mul, abs_of_pos (hρ0 _), abs_of_pos hx0]
      exact hx.1
    have hωp : ω (top, p.2) = p := Prod.ext
      (show g * top = p.1 by rw [hgp, ← mul_assoc, hgg, one_mul]) rfl
    have := hreach hs' Ω ω (isPreconnected_Ioc.prod isPreconnected_singleton) (by fun_prop) hωU
      (ρ p.2, p.2) (by
        rw [closure_prod_eq, closure_Ioc hlt.ne, closure_singleton]
        exact ⟨left_mem_Icc.2 hlt.le, rfl⟩)
      (hbrs g hg _ hyr) l u h0 h1 he (top, p.2) ⟨⟨hlt, le_rfl⟩, rfl⟩
    rw [hωp, ← connectedComponentIn_eq (hfy ▸ hpf), ← hfy] at this
    exact hnot l this
  have hfo : IsOpen f := hfy ▸ hG₀.isOpen_compl.connectedComponentIn
  have hfr : closure f ∩ G₀ᶜ ⊆ f := fun z ⟨hz, hzG⟩ => by
    obtain ⟨w, hwz, hwf⟩ := mem_closure_iff.1 hz _ hG₀.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hzG)
    rw [hfy] at hwf ⊢
    rw [connectedComponentIn_eq hwf, ← connectedComponentIn_eq hwz]
    exact mem_connectedComponentIn hzG
  have hKP : ∀ z ∈ P, z ∉ K := by
    rintro _ hzP ⟨p, hp, rfl⟩
    have hy : |p.2| ≤ δ := hp.1
    rcases hAbr p hp (Or.inl hzP) with he | he
    · obtain ⟨u, h0, h1, hu⟩ := (hδ1 _ hy).1
      rw [he, ← hu] at hzP
      exact hP.interior_notMem _ u h0 h1 hzP
    · obtain ⟨u, h0, h1, hu⟩ := (hδ1 _ hy).2
      rw [he, ← hu] at hzP
      exact hP.interior_notMem _ u h0 h1 hzP
  have hedge : ∀ z ∈ K, z ∈ closure (f \ K) → s z ≤ 0 ∨ 1 ≤ s z := by
    rintro _ ⟨p, hp, rfl⟩ hcl
    rw [hsK p hp]
    by_contra hne'
    push Not at hne'
    have hpδ : |p.2| < δ := by
      rw [abs_lt]
      have h1 := (div_pos_iff_of_pos_right (by linarith : 0 < 2 * δ)).1 hne'.1
      have h2 := (div_lt_one (by linarith : 0 < 2 * δ)).1 hne'.2
      constructor <;> linarith
    obtain ⟨_, ⟨q, ⟨hq, hqδ⟩, rfl⟩, hqf, hqK⟩ := mem_closure_iff.1 hcl
      (D '' (D.source ∩ {q | |q.2| < δ}))
      (D.isOpen_image_of_subset_source
        (D.open_source.inter (isOpen_lt continuous_snd.abs continuous_const)) inter_subset_left)
      (mem_image_of_mem D ⟨hAs hp, hpδ⟩)
    exact houtf q hq hqδ (not_le.1 fun hle => hqK (mem_image_of_mem D ⟨le_of_lt hqδ, hle⟩)) hqf
  have hin : ∀ m u, 0 < u → u < 1 → cc m u ∈ closure f →
      (cc m u ∈ K → Circle.exp (2 * π * G m u) =
        Circle.exp (2 * π * max 0 (min 1 (s (cc m u))))) ∧
      (cc m u ∉ K → Circle.exp (2 * π * G m u) = 1) := by
    intro m u h0 h1 _
    constructor
    · rintro ⟨p, hp, hpe⟩
      have hy : |p.2| ≤ δ := hp.1
      rcases hAbr p hp (hpe ▸ Or.inr (mem_iUnion.2 ⟨m, u, rfl⟩)) with he | he
      · obtain ⟨u', -, -, hu'⟩ := (hδ1 _ hy).1
        obtain ⟨rfl, -⟩ := hP.interior_injective m _ u u' h0 h1 (by rw [hu', ← he, hpe])
        simp only [G, if_pos]
        rw [hG₁in u ⟨⟨p.2, abs_le.1 hy⟩, (congrArg D he).symm.trans hpe⟩]
      · obtain ⟨u', -, -, hu'⟩ := (hδ1 _ hy).2
        obtain ⟨rfl, -⟩ := hP.interior_injective m _ u u' h0 h1 (by rw [hu', ← he, hpe])
        simp only [G, if_neg (Ne.symm hne), if_pos]
        rw [hG₂in u ⟨⟨p.2, abs_le.1 hy⟩, (congrArg D he).symm.trans hpe⟩]
    · intro hK'
      simp only [G]
      split_ifs with hm hm'
      · subst hm
        exact hG₁out u fun ⟨y', hy'⟩ => hK' ⟨_, hbrA _ (by norm_num) y' (abs_le.2 y'.2), hy'⟩
      · subst hm'
        exact hG₂out u fun ⟨y', hy'⟩ => hK' ⟨_, hbrA _ (by norm_num) y' (abs_le.2 y'.2), hy'⟩
      · simp
  obtain ⟨Γ, L, Γ', hΓL, hΓΓ', hΓc, hΓG⟩ := exists_faceCrossing hP hfo hfr hK hKP s hedge G
    (fun m => by
      simp only [G]
      split_ifs
      exacts [⟨hG₁0, hG₁1⟩, ⟨hG₂0, hG₂1⟩, by simp]) hin
  refine ⟨Γ, ⟨fun x => 2 * π * L x, by fun_prop⟩, Γ', G, gain, hΓL, fun x _ => hΓΓ' x, hΓc, hΓG,
    fun m => ?_, ?_, ?_, fun m h1 h2 => by simp [gain, h1, h2], hfl₂⟩
  · simp only [G, gain]
    split_ifs
    exacts [hG₁, hG₂, by simp]
  · simpa [gain] using hε₁
  · simpa [gain, Ne.symm hne] using hε₂

namespace IsPushed

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {c d lev ta : ℝ} {η : I} {P : Finset {y : M // h y = ta}}
  {cc : ZMod n → C(I, {y : M // h y = ta})} [ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}]

/-- **A closed run gains what its arcs gain** under a crossing map of a face. -/
theorem loopDegree_run_crossing (hp : IsPushed h γ Θ c d lev Φ b sh t η)
    (hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ)
    (hs : IsGraphSide ⟨Subtype.val, continuous_subtype_val⟩ P cc U Φ b sh q t)
    (hP : IsArcGraph P cc) (hends : ∀ v ∈ P, ∃ l, cc l 0 = v) (hta : ta ∈ Icc c d)
    (hdom : ∀ x, h (Φ (coverMap x)) = ta → pushDomain h Φ c d η ∈ 𝓝 x)
    {ρ : C(LevelOff h γ lev, ↥((↑P : Set {y : M // h y = ta})ᶜ))}
    (hρ : ∀ x, ((ρ x : {y : M // h y = ta}) : M) = levelProj h Θ ta (x : {y : M // h y = lev}))
    {y : {y : M // h y = ta}} {f : Set {y : M // h y = ta}}
    (hfy : f = connectedComponentIn (graph P cc)ᶜ y)
    (Γ : C(↥((↑P : Set {y : M // h y = ta})ᶜ), Circle))
    (L : C(↥((↑P : Set {y : M // h y = ta})ᶜ), ℝ)) (Γ' : {y : M // h y = ta} → Circle)
    (hΓL : ∀ x : ↥((↑P : Set {y : M // h y = ta})ᶜ), (x : {y : M // h y = ta}) ∉ f →
      Γ x = Circle.exp (L x))
    (hΓ : ∀ x : ↥((↑P : Set {y : M // h y = ta})ᶜ), (x : {y : M // h y = ta}) ∈ f → Γ x = Γ' x)
    (hΓc : ContinuousOn Γ' (f ∪ graph P cc)) (G : ZMod n → C(I, ℝ))
    (hG : ∀ m u, Γ' (cc m u) = Circle.exp (2 * π * G m u)) (gain : ZMod n → ℤ)
    (hgain : ∀ m, G m 1 = G m 0 + gain m)
    (hsupp : ∀ m : ℤ, gain m ≠ 0 → IsAdjacentFace ⟨Subtype.val, continuous_subtype_val⟩ Φ b m f)
    {l : ℤ} {k : ℕ} {jc : ℤ} (hk : (k : ℤ) * sh = n * jc)
    (e : hp.base l = hp.base (l + k * sh)) :
    loopDegree (hp.base l) (Γ.comp ρ)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run l k).cast rfl e))) =
      Multiplicative.ofAdd (∑ i ∈ Finset.range k, gain ((l + i * sh : ℤ) : ZMod n)) := by
  obtain ⟨y', -, hf'⟩ := hs.exists_isAdjacentFace hP IsEmbedding.subtypeVal hends l
  by_cases he : connectedComponentIn (graph P cc)ᶜ y' = f
  · exact hp.loopDegree_run hoff hs hP hends hta hdom hρ hk hfy (he ▸ hf') e Γ Γ' hΓc hΓ G hG
      gain hgain
  have hzero : ∀ i : ℕ, gain ((l + i * sh : ℤ) : ZMod n) = 0 := fun i => by_contra fun hne => by
    have h1 := hs.isAdjacentFace_cycle hP IsEmbedding.subtypeVal hends hf' i 0
    rw [zero_mul, add_zero] at h1
    exact he (hfy ▸ hs.isAdjacentFace_unique hP IsEmbedding.subtypeVal hends h1
      (hfy ▸ hsupp _ hne))
  rw [Finset.sum_eq_zero fun i _ => hzero i, ofAdd_zero]
  refine hp.loopDegree_run_eq_one hoff hs hP hends hta hdom hρ hk rfl hf' e Γ L fun x hx =>
    hΓL x fun hxf => he ?_
  rw [hfy] at hxf ⊢
  exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hxf).symm

end IsPushed

end Manifold3.SeifertIsotopy

end
