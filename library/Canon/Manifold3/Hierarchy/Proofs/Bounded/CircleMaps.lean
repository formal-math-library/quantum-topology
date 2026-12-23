/-
Circle maps with lifts off unions of closed sets, and lifts across the rim of a disc.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.TietzeExtension

/-!
# Circle maps and lifts to the line

A map to the circle with a lift off a union of disjoint closed sets is a product of maps with lifts
off one of them each, so when it has no lift on some set, neither has one of the factors. A lift
off a closed curve that is the rim of a closed set on which there is a lift is corrected to a lift
everywhere when the curve has a band with connected halves.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_lift_off_one`
* `NormalSurfaces.Haken.Hierarchy.exists_lift_of_rim`
-/

noncomputable section

open Set Filter Topology Function

namespace NormalSurfaces.Haken.Hierarchy

variable {X : Type*} [TopologicalSpace X]

/-- Real lifts of one circle-valued function on a preconnected set differ by a constant. -/
theorem sub_eq_sub_of_circleExp_eqOn {s : Set X} (hs : IsPreconnected s) {θ η : X → ℝ}
    (hθ : ContinuousOn θ s) (hη : ContinuousOn η s)
    (he : ∀ x ∈ s, Circle.exp (θ x) = Circle.exp (η x)) {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    θ b - η b = θ a - η a := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have h := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun x : s => θ x - η x)
    (g₂ := fun _ : s => θ a - η a) (hθ.domRestrict.sub hη.domRestrict) continuous_const
    (funext fun x => by simp [Circle.exp_sub, he x x.2, he a ha]) ⟨a, ha⟩ rfl
  exact congrFun h ⟨b, hb⟩

/-- A map to the circle with a lift off two disjoint closed sets is a product of two maps, each
with a lift off one of them. -/
theorem exists_mul_lift_off [NormalSpace X] (f : C(X, Circle)) {θ : X → ℝ} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (hθ : ContinuousOn θ (A ∪ B)ᶜ)
    (hθf : ∀ x ∉ A ∪ B, Circle.exp (θ x) = f x) :
    ∃ f₁ f₂ : C(X, Circle), (∀ x, f₁ x * f₂ x = f x) ∧
      (∃ θ₁ : X → ℝ, ContinuousOn θ₁ Aᶜ ∧ ∀ x ∉ A, Circle.exp (θ₁ x) = f₁ x) ∧
      ∃ θ₂ : X → ℝ, ContinuousOn θ₂ Bᶜ ∧ ∀ x ∉ B, Circle.exp (θ₂ x) = f₂ x := by
  classical
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  let η : C(X, ℝ) := ⟨fun x => max 0 (min 1 (3 * u x - 1)), by fun_prop⟩
  have hη0 : ∀ x, u x < 1 / 3 → η x = 0 := fun x hx =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hη1 : ∀ x, 2 / 3 < u x → η x = 1 := fun x hx => by
    show max 0 (min 1 (3 * u x - 1)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hA' : ∀ x ∈ A, u x < 1 / 3 := fun x hx => by rw [hu0 hx]; norm_num
  have hB' : ∀ x ∈ B, 2 / 3 < u x := fun x hx => by rw [hu1 hx]; norm_num
  have hnot : ∀ x, x ∉ A → x ∉ B → x ∈ (A ∪ B)ᶜ := fun x hxA hxB h => h.elim hxA hxB
  have hθc : ∀ x, x ∉ A → x ∉ B → ContinuousAt θ x := fun x hxA hxB =>
    hθ.continuousAt ((hA.union hB).isOpen_compl.mem_nhds (hnot x hxA hxB))
  let θ₁ : X → ℝ := fun x => (1 - η x) * θ x
  let θ₂ : X → ℝ := fun x => η x * θ x
  have h₁ : ContinuousOn θ₁ Aᶜ := fun x hx => by
    by_cases hxB : x ∈ B
    · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [(isOpen_lt continuous_const u.continuous).mem_nhds (hB' x hxB)] with y hy
      simp [θ₁, hη1 y hy]
    · exact ((continuousAt_const.sub η.continuous.continuousAt).mul
        (hθc x hx hxB)).continuousWithinAt
  have h₂ : ContinuousOn θ₂ Bᶜ := fun x hx => by
    by_cases hxA : x ∈ A
    · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [(isOpen_lt u.continuous continuous_const).mem_nhds (hA' x hxA)] with y hy
      simp [θ₂, hη0 y hy]
    · exact (η.continuous.continuousAt.mul (hθc x hxA hx)).continuousWithinAt
  let F : X → Circle := fun x => if x ∈ A then f x else Circle.exp (θ₁ x)
  have hFA : ∀ x, u x < 1 / 3 → F x = f x := fun x hx => by
    by_cases hxA : x ∈ A
    · exact if_pos hxA
    · have hxB : x ∉ B := fun h => by linarith [hB' x h]
      show (if x ∈ A then f x else Circle.exp (θ₁ x)) = f x
      rw [if_neg hxA, show θ₁ x = θ x by simp [θ₁, hη0 x hx]]
      exact hθf x (hnot x hxA hxB)
  have hF : Continuous F := continuous_iff_continuousAt.2 fun x => by
    by_cases hxA : x ∈ A
    · exact f.continuous.continuousAt.congr (by
        filter_upwards [(isOpen_lt u.continuous continuous_const).mem_nhds (hA' x hxA)] with y hy
          using (hFA y hy).symm)
    · exact (Circle.exp.continuous.continuousAt.comp
        (h₁.continuousAt (hA.isOpen_compl.mem_nhds hxA))).congr (by
          filter_upwards [hA.isOpen_compl.mem_nhds hxA] with y hy using (if_neg hy).symm)
  refine ⟨⟨F, hF⟩, ⟨fun x => (F x)⁻¹ * f x, hF.inv.mul f.continuous⟩,
    fun x => mul_inv_cancel_left _ _, ⟨θ₁, h₁, fun x hx => (if_neg hx).symm⟩, θ₂, h₂,
    fun x hx => ?_⟩
  show Circle.exp (θ₂ x) = (F x)⁻¹ * f x
  by_cases hxA : x ∈ A
  · rw [hFA x (hA' x hxA), inv_mul_cancel, show θ₂ x = 0 by simp [θ₂, hη0 x (hA' x hxA)],
      Circle.exp_zero]
  · rw [show F x = Circle.exp (θ₁ x) from if_neg hxA, ← hθf x (hnot x hxA hx), ← Circle.exp_neg,
      ← Circle.exp_add]
    congr 1
    simp only [θ₁, θ₂]
    ring

/-- A map to the circle without lift on `K` and with a lift off finitely many disjoint closed sets
gives one without lift on `K` and with a lift off one of these sets. -/
theorem exists_lift_off_one [NormalSpace X] (𝒞 : Finset (Set X)) (hcl : ∀ C ∈ 𝒞, IsClosed C)
    (hdisj : (𝒞 : Set (Set X)).PairwiseDisjoint id) {K : Set X} (f : C(X, Circle)) {θ : X → ℝ}
    (hθ : ContinuousOn θ (⋃₀ (𝒞 : Set (Set X)))ᶜ)
    (hθf : ∀ x ∉ ⋃₀ (𝒞 : Set (Set X)), Circle.exp (θ x) = f x)
    (hno : ¬ ∃ L : X → ℝ, ContinuousOn L K ∧ ∀ x ∈ K, Circle.exp (L x) = f x) :
    ∃ C ∈ 𝒞, ∃ (g : C(X, Circle)) (θ' : X → ℝ), ContinuousOn θ' Cᶜ ∧
      (∀ x ∉ C, Circle.exp (θ' x) = g x) ∧
      ¬ ∃ L : X → ℝ, ContinuousOn L K ∧ ∀ x ∈ K, Circle.exp (L x) = g x := by
  classical
  induction 𝒞 using Finset.induction_on generalizing f θ with
  | empty =>
    simp only [Finset.coe_empty, sUnion_empty, compl_empty] at hθ hθf
    exact absurd ⟨θ, hθ.mono (subset_univ _), fun x _ => hθf x (notMem_empty x)⟩ hno
  | @insert A 𝒟 hA ih =>
    rw [Finset.coe_insert, sUnion_insert] at hθ hθf
    have hD : IsClosed (⋃₀ (𝒟 : Set (Set X))) := by
      rw [sUnion_eq_biUnion]
      exact 𝒟.finite_toSet.isClosed_biUnion fun C hC => hcl C (Finset.mem_insert_of_mem hC)
    have hAD : Disjoint A (⋃₀ (𝒟 : Set (Set X))) := disjoint_sUnion_right.2 fun C hC =>
      hdisj (Finset.mem_insert_self A 𝒟) (Finset.mem_insert_of_mem hC) fun h => hA (h ▸ hC)
    obtain ⟨f₁, f₂, hmul, ⟨θ₁, hθ₁, hθ₁f⟩, θ₂, hθ₂, hθ₂f⟩ :=
      exists_mul_lift_off f (hcl A (Finset.mem_insert_self A 𝒟)) hD hAD hθ hθf
    by_cases h₁ : ∃ L : X → ℝ, ContinuousOn L K ∧ ∀ x ∈ K, Circle.exp (L x) = f₁ x
    swap
    · exact ⟨A, Finset.mem_insert_self A 𝒟, f₁, θ₁, hθ₁, hθ₁f, h₁⟩
    obtain ⟨L₁, hL₁, hL₁f⟩ := h₁
    obtain ⟨C, hC, h⟩ := ih (fun C hC => hcl C (Finset.mem_insert_of_mem hC))
      (hdisj.subset (by simp)) f₂ hθ₂ hθ₂f fun ⟨L₂, hL₂, hL₂f⟩ =>
        hno ⟨fun x => L₁ x + L₂ x, hL₁.add hL₂, fun x hx => by
          rw [Circle.exp_add, hL₁f x hx, hL₂f x hx, hmul]⟩
    exact ⟨C, Finset.mem_insert_of_mem hC, h⟩

/-- A lift on a closed set extends to an open set about it. -/
private theorem exists_lift_nhds [NormalSpace X] (f : C(X, Circle)) {D : Set X} (hD : IsClosed D)
    (Ψ₀ : C(D, ℝ)) (hΨ₀ : ∀ x, Circle.exp (Ψ₀ x) = f x) :
    ∃ (U : Set X) (L : X → ℝ), IsOpen U ∧ D ⊆ U ∧ ContinuousOn L U ∧
      ∀ x, Circle.exp (L x) = f x := by
  obtain ⟨Ψ, hΨ⟩ := Ψ₀.exists_restrict_eq hD
  have hΨD : ∀ x (hx : x ∈ D), Ψ x = Ψ₀ ⟨x, hx⟩ := fun x hx => congrArg (· ⟨x, hx⟩) hΨ
  let q : X → ℂ := fun x => ((f x * (Circle.exp (Ψ x))⁻¹ : Circle) : ℂ)
  have hq : Continuous q := continuous_subtype_val.comp
    (f.continuous.mul (Circle.exp.continuous.comp Ψ.continuous).inv)
  let U : Set X := q ⁻¹' Complex.slitPlane
  let L₀ : X → ℝ := fun x => Ψ x + Complex.arg (q x)
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage hq
  have hq1 : ∀ x ∈ D, q x = 1 := fun x hx => by
    show ((f x * (Circle.exp (Ψ x))⁻¹ : Circle) : ℂ) = 1
    rw [hΨD x hx, hΨ₀ ⟨x, hx⟩, mul_inv_cancel, Circle.coe_one]
  have hDU : D ⊆ U := fun x hx => by
    show q x ∈ Complex.slitPlane
    rw [hq1 x hx]
    exact Complex.one_mem_slitPlane
  have hL₀ : ContinuousOn L₀ U := fun x hx => (Ψ.continuous.continuousAt.add
    ((Complex.continuousAt_arg hx).comp hq.continuousAt)).continuousWithinAt
  have hL₀f : ∀ x, Circle.exp (L₀ x) = f x := fun x => by
    show Circle.exp (Ψ x + Complex.arg _) = f x
    rw [Circle.exp_add, Circle.exp_arg, mul_comm (f x), mul_inv_cancel_left]
  exact ⟨U, L₀, hU, hDU, hL₀, hL₀f⟩

/-- The half of a short interval about zero on one side is preconnected. -/
private theorem isPreconnected_halfInterval {δ' : ℝ} (hle : δ' ≤ 1 / 2) (s : Bool) :
    IsPreconnected {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| < δ' ∧
      0 < bif s then (t : ℝ) else -(t : ℝ)} := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have heq : (Subtype.val '' {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| < δ' ∧
      0 < bif s then (t : ℝ) else -(t : ℝ)}) = bif s then Ioo 0 δ' else Ioo (-δ') 0 := by
    ext t
    constructor
    · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩
      rw [abs_lt] at hu
      cases s
      · exact ⟨hu.1, neg_pos.1 hu0⟩
      · exact ⟨hu0, hu.2⟩
    · cases s <;> rintro ⟨h1, h2⟩ <;>
        refine ⟨⟨t, by constructor <;> linarith⟩, ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩, rfl⟩
      exacts [neg_pos.2 h2, h1]
  rw [heq]
  cases s <;> exact isPreconnected_Ioo

/-- A map to the circle with a lift off a compact connected rim `R` of a closed set `D`, open off
`R`, and with a lift on `D`, has a lift everywhere, if `R` has a band. -/
theorem exists_lift_of_rim [NormalSpace X] [T2Space X] (f : C(X, Circle)) {D R : Set X}
    (hD : IsClosed D)
    (hRD : R ⊆ D) (hopen : IsOpen (D \ R)) (hclosure : R ⊆ closure (D \ R)) (hR : IsConnected R)
    (hRc : IsCompact R) (Ψ₀ : C(D, ℝ)) (hΨ₀ : ∀ x, Circle.exp (Ψ₀ x) = f x) {θ : X → ℝ}
    (hθ : ContinuousOn θ Rᶜ) (hθf : ∀ x ∉ R, Circle.exp (θ x) = f x)
    {b : R × Ioo (-1 : ℝ) 1 → X} (hb : IsOpenEmbedding b)
    (hb0 : ∀ r : R, b (r, ⟨0, by norm_num⟩) = r) :
    ∃ L : C(X, ℝ), ∀ x, Circle.exp (L x) = f x := by
  classical
  obtain ⟨U, L₀, hU, hDU, hL₀, hL₀f⟩ := exists_lift_nhds f hD Ψ₀ hΨ₀
  -- a narrow band and its halves
  obtain ⟨V, W, -, hW, hRV, h0W, hVW⟩ := generalized_tube_lemma (isCompact_univ_iff.2
      (isCompact_iff_compactSpace.1 hRc))
    (isCompact_singleton (x := (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1)))
    (hU.preimage hb.continuous) (by
      rintro ⟨r, t⟩ ⟨-, rfl⟩
      show b _ ∈ U
      rw [hb0]
      exact hDU (hRD r.2))
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW _ (h0W rfl)
  let δ' := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  let band : Set (R × Ioo (-1 : ℝ) 1) := {p | |(p.2 : ℝ)| < δ'}
  have hband : ∀ p ∈ band, b p ∈ U := fun p hp => hVW ⟨hRV trivial, hδW (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simpa using hp.trans_le (min_le_left _ _))⟩
  let half : Bool → Set X := fun s => b '' {p | p ∈ band ∧ 0 < bif s then (p.2 : ℝ) else -(p.2 : ℝ)}
  have hhalf : ∀ s, IsPreconnected (half s) := fun s => by
    refine IsPreconnected.image ?_ _ hb.continuous.continuousOn
    have : PreconnectedSpace R := Subtype.preconnectedSpace hR.isPreconnected
    have hI : IsPreconnected {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| < δ' ∧
        0 < bif s then (t : ℝ) else -(t : ℝ)} := isPreconnected_halfInterval (min_le_right _ _) s
    have heq : {p : R × Ioo (-1 : ℝ) 1 | p ∈ band ∧ 0 < bif s then (p.2 : ℝ) else -(p.2 : ℝ)} =
        univ ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| < δ' ∧
          0 < bif s then (t : ℝ) else -(t : ℝ)} := by
      ext p
      simp [band]
    rw [heq]
    exact isPreconnected_univ.prod hI
  have hsub : ∀ s, half s ⊆ U ∩ Rᶜ := by
    rintro s _ ⟨p, ⟨hp, hp0⟩, rfl⟩
    refine ⟨hband p hp, fun hR' => ?_⟩
    have : p = (⟨b p, hR'⟩, ⟨0, by norm_num⟩) := hb.injective (by rw [hb0])
    rw [this] at hp0
    cases s <;> simp at hp0
  have hside : ∀ s, half s ⊆ D ∨ Disjoint (half s) D := fun s => by
    rcases (half s).eq_empty_or_nonempty with he | -
    · exact .inl (he ▸ empty_subset _)
    rcases (hhalf s).subset_or_subset hopen hD.isOpen_compl
      (disjoint_compl_right.mono_left sdiff_subset)
      (fun x hx => (em (x ∈ D)).imp (fun h => ⟨h, (hsub s hx).2⟩) id) with h | h
    exacts [.inl (h.trans sdiff_subset), .inr (disjoint_left.2 fun x hx hxD => h hx hxD)]
  have hnhds : ∀ r ∈ R, b '' band ∈ 𝓝 r := fun r hr => by
    refine (hb.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
      ⟨(⟨r, hr⟩, ⟨0, by norm_num⟩), ?_, hb0 _⟩
    simpa [band] using hδ'
  have hcases : ∀ p ∈ band, (b p ∈ D ∧ (p.2 : ℝ) = 0) ∨ ∃ s, b p ∈ half s := fun p hp => by
    rcases lt_trichotomy (p.2 : ℝ) 0 with h | h | h
    · exact .inr ⟨false, p, ⟨hp, by simpa using h⟩, rfl⟩
    · refine .inl ⟨?_, h⟩
      rw [show p = (p.1, ⟨0, by norm_num⟩) from Prod.ext rfl (Subtype.ext h), hb0]
      exact hRD p.1.2
    · exact .inr ⟨true, p, ⟨hp, by simpa using h⟩, rfl⟩
  have hdiff : ∀ s, ∀ x ∈ half s, ∀ y ∈ half s, L₀ y - θ y = L₀ x - θ x := fun s x hx y hy =>
    sub_eq_sub_of_circleExp_eqOn (hhalf s) (hL₀.mono fun z hz => (hsub s hz).1)
      (hθ.mono fun z hz => (hsub s hz).2)
      (fun z hz => (hL₀f z).trans (hθf z (hsub s hz).2).symm) hx hy
  -- one constant for the halves outside
  obtain ⟨c, hcint, hc⟩ : ∃ c, Circle.exp c = 1 ∧
      ∀ s, ∀ x ∈ half s, x ∉ D → L₀ x = θ x + c := by
    by_cases h : ∃ s x, x ∈ half s ∧ x ∉ D
    swap
    · exact ⟨0, Circle.exp_zero, fun s x hx hxD => absurd ⟨s, x, hx, hxD⟩ h⟩
    obtain ⟨s, x, hx, hxD⟩ := h
    refine ⟨L₀ x - θ x, by rw [Circle.exp_sub, hL₀f, hθf x (hsub s hx).2, div_self'], ?_⟩
    intro s' y hy hyD
    suffices s' = s by
      subst this
      linarith [hdiff s' x hx y hy]
    by_contra hne
    -- both halves outside leave no room for the set near its rim
    have hdisj : ∀ i, Disjoint (half i) D := fun i => by
      obtain ⟨z, hz, hzD⟩ : ∃ z, z ∈ half i ∧ z ∉ D := by
        rcases Bool.eq_false_or_eq_true i with rfl | rfl <;> cases s <;> cases s' <;>
          first | exact ⟨x, hx, hxD⟩ | exact ⟨y, hy, hyD⟩ | exact absurd rfl hne
      exact (hside i).resolve_left fun h => hzD (h hz)
    obtain ⟨r, hr⟩ := hR.nonempty
    obtain ⟨z, ⟨p, hp, rfl⟩, hz⟩ := mem_closure_iff_nhds.1 (hclosure hr) _ (hnhds r hr)
    rcases hcases p hp with ⟨-, h0⟩ | ⟨i, hi⟩
    · rw [show p = (p.1, ⟨0, by norm_num⟩) from Prod.ext rfl (Subtype.ext h0), hb0] at hz
      exact hz.2 p.1.2
    · exact (hdisj i).le_bot ⟨hi, hz.1⟩
  let G : X → ℝ := fun x => if x ∈ D then L₀ x else θ x + c
  refine ⟨⟨G, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x => ?_⟩
  · by_cases hxR : x ∈ R
    · refine (hL₀.continuousAt (hU.mem_nhds (hDU (hRD hxR)))).congr ?_
      filter_upwards [hnhds x hxR]
      rintro _ ⟨p, hp, rfl⟩
      by_cases hpD : b p ∈ D
      · exact (if_pos hpD).symm
      · obtain ⟨s, hs⟩ := (hcases p hp).resolve_left fun h => hpD h.1
        exact (hc s _ hs hpD).trans (if_neg hpD).symm
    by_cases hxD : x ∈ D
    · exact (hL₀.continuousAt (hU.mem_nhds (hDU hxD))).congr (by
        filter_upwards [hopen.mem_nhds ⟨hxD, hxR⟩] with y hy using (if_pos hy.1).symm)
    · exact ((hθ.continuousAt (hRc.isClosed.isOpen_compl.mem_nhds hxR)).add
        continuousAt_const).congr (by
          filter_upwards [hD.isOpen_compl.mem_nhds hxD] with y hy using (if_neg hy).symm)
  · show Circle.exp (if x ∈ D then L₀ x else θ x + c) = f x
    split
    · exact hL₀f x
    · rename_i hxD
      rw [Circle.exp_add, hcint, mul_one, hθf x fun h => hxD (hRD h)]

end NormalSurfaces.Haken.Hierarchy

end
