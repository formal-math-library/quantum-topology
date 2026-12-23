/-
The winding numbers of the curves of an even diagram of the torus.
-/
import Canon.Surface.Even
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.SimpleLoopTorus
import Canon.Lemmas.Surface.TorusMeridianPush
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.CircleSignChanges
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Winding numbers in an even diagram of the torus

The torus is `Circle × Circle` and its meridian is the curve `Circle × {1}`.  A closed curve of
the torus winds a number of times around the second factor: the degree of its second coordinate.
If a system of disjoint simple closed curves has an even geometric intersection number with the
meridian, then the sum of these winding numbers is even.

The proof moves the system by an isotopy until it meets the meridian in as few points as
possible.  Then no curve of the system touches the meridian without crossing it, for the meridian
could be pushed off such a point.  Along each curve the number of crossings has the parity of the
winding number, by a count of sign changes.

## Main results

* `Surface.TorusEven.even_ncard_add_degree`: a map of the circle to itself which crosses the
  point `1` at each of the finitely many points that it sends to `1` has a degree of the parity
  of the number of these points.
* `Surface.TorusEven.exists_isotopic_meridian_inter_subset`: the meridian can be pushed off a
  point where a set touches it from one side.
* `Surface.TorusEven.even_sum_degree_of_even_geometricIntersection`: the statement above;
  `even_sum_degree_fst_of_even_geometricIntersection`: the same for the longitude `{1} × Circle`
  and the winding numbers around the first factor.
* `Surface.TorusEven.even_sum_loopClass_of_isEvenDiagram`: the classes in `ℤ²` of the curves of
  an even diagram of the torus add up to a vector with even coordinates, that is, an even diagram
  is zero in the homology of the torus modulo `2`.
* `Surface.TorusEven.not_isEvenDiagram_of_isSimpleClosedCurve`: no simple closed curve of the
  torus is an even diagram.
-/

open Topology Set

namespace Surface.TorusEven

/-! ### Crossings of the point `1` and the degree -/

/-- **Crossings and degree.**  Let `g` be a continuous map of the circle to itself which sends
finitely many points to `1`, and suppose that near each of them the imaginary part of `g` takes
both signs.  Then the number of these points has the parity of the degree of `g`. -/
theorem even_ncard_add_degree {g : C(Circle, Circle)} (hfin : {ζ | g ζ = 1}.Finite)
    (hchange : ∀ ζ, g ζ = 1 → ∀ U ∈ 𝓝 ζ,
      (∃ x ∈ U, 0 < ((g x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((g x : Circle) : ℂ).im < 0) :
    Even (({ζ | g ζ = 1}.ncard : ℤ) + Circle.degree g) := by
  -- a point which is not sent to `1`
  obtain ⟨ζ₀, hζ₀⟩ : ∃ ζ₀, g ζ₀ ≠ 1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨⟨x, -, hx⟩, -⟩ := hchange 1 (h 1) univ Filter.univ_mem
    rw [h x] at hx
    simp at hx
  obtain ⟨G, hG⟩ := Circle.exists_lift g
  set t₀ : ℝ := Complex.arg (ζ₀ : ℂ) with ht₀
  have hexp₀ : Circle.exp t₀ = ζ₀ := Circle.exp_arg ζ₀
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set f : ℝ → ℝ := fun t => Real.sin (G t / 2) with hf
  have hfc : Continuous f := Real.continuous_sin.comp (G.continuous.div_const 2)
  -- the zeros of `f` are the parameters of the points sent to `1`
  have hzero : ∀ t, f t = 0 ↔ g (Circle.exp t) = 1 := by
    intro t
    rw [← hG t, Circle.exp_eq_one]
    show Real.sin (G t / 2) = 0 ↔ _
    rw [Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
  have ha : f t₀ ≠ 0 := fun h => hζ₀ (by rw [← hexp₀]; exact (hzero t₀).1 h)
  have hb : f (t₀ + 2 * Real.pi) ≠ 0 := fun h => hζ₀ (by
    rw [← hexp₀, ← Circle.exp_add_two_pi]
    exact (hzero _).1 h)
  set S : Set ℝ := {t | t ∈ Icc t₀ (t₀ + 2 * Real.pi) ∧ f t = 0} with hS
  have hSsub : S ⊆ Ico t₀ (t₀ + 2 * Real.pi) := fun t ht =>
    ⟨ht.1.1, lt_of_le_of_ne ht.1.2 fun h => hb (by rw [← h]; exact ht.2)⟩
  have hinj : InjOn Circle.exp S := (Circle.exp_injOn_Ico (by linarith)).mono hSsub
  have himage : Circle.exp '' S = {ζ | g ζ = 1} := by
    ext ζ
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (hzero t).1 ht.2
    · intro hζ
      have he : Circle.exp (t₀ + Circle.angleDiff ζ₀ ζ) = ζ := by
        rw [Circle.exp_add, hexp₀, mul_comm, Circle.exp_angleDiff_mul]
      refine ⟨t₀ + Circle.angleDiff ζ₀ ζ, ⟨⟨by linarith [Circle.angleDiff_nonneg ζ₀ ζ],
        by linarith [Circle.angleDiff_lt_two_pi ζ₀ ζ]⟩, ?_⟩, he⟩
      rw [hzero, he]
      exact hζ
  have hSfin : S.Finite := Finite.of_finite_image (himage ▸ hfin) hinj
  have hcard : S.ncard = {ζ | g ζ = 1}.ncard := by rw [← himage, hinj.ncard_image]
  -- the imaginary part of `g` along the parameter line
  have him : ∀ s, ((g (Circle.exp s) : Circle) : ℂ).im = 2 * f s * Real.cos (G s / 2) := by
    intro s
    rw [← hG s, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, ← Real.sin_two_mul]
    congr 1
    ring
  -- every zero of `f` is a sign change
  have hchange' : ∀ t ∈ Ioo t₀ (t₀ + 2 * Real.pi), f t = 0 →
      ∀ U ∈ 𝓝 t, (∃ x ∈ U, 0 < f x) ∧ ∃ x ∈ U, f x < 0 := by
    intro t _ ht U hU
    have hg1 : g (Circle.exp t) = 1 := (hzero t).1 ht
    have hc : Real.cos (G t / 2) = 1 ∨ Real.cos (G t / 2) = -1 :=
      Real.sin_eq_zero_iff_cos_eq.1 ht
    have hW : {s | 0 < Real.cos (G t / 2) * Real.cos (G s / 2)} ∈ 𝓝 t := by
      have hcont : Continuous fun s => Real.cos (G t / 2) * Real.cos (G s / 2) :=
        continuous_const.mul (Real.continuous_cos.comp (G.continuous.div_const 2))
      refine (isOpen_lt continuous_const hcont).mem_nhds ?_
      show 0 < Real.cos (G t / 2) * Real.cos (G t / 2)
      rcases hc with h | h <;> rw [h] <;> norm_num
    obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := hchange (Circle.exp t) hg1
      (Circle.exp '' (U ∩ {s | 0 < Real.cos (G t / 2) * Real.cos (G s / 2)}))
      (isLocalHomeomorph_circleExp.isOpenMap.image_mem_nhds (Filter.inter_mem hU hW))
    obtain ⟨x', ⟨hx'U, hx'W⟩, rfl⟩ := hx
    obtain ⟨y', ⟨hy'U, hy'W⟩, rfl⟩ := hy
    rw [him] at hx0 hy0
    have hx'W' : 0 < Real.cos (G t / 2) * Real.cos (G x' / 2) := hx'W
    have hy'W' : 0 < Real.cos (G t / 2) * Real.cos (G y' / 2) := hy'W
    rcases hc with h | h
    · rw [h, one_mul] at hx'W' hy'W'
      refine ⟨⟨x', hx'U, ?_⟩, y', hy'U, ?_⟩
      · have := pos_of_mul_pos_left hx0 hx'W'.le
        linarith
      · have := neg_of_mul_neg_left hy0 hy'W'.le
        linarith
    · rw [h] at hx'W' hy'W'
      have hcx : Real.cos (G x' / 2) < 0 := by linarith
      have hcy : Real.cos (G y' / 2) < 0 := by linarith
      refine ⟨⟨y', hy'U, ?_⟩, x', hx'U, ?_⟩
      · have := pos_of_mul_neg_left hy0 hcy.le
        linarith
      · have := neg_of_mul_pos_left hx0 hcx.le
        linarith
  have hkey := neg_one_pow_mul_pos_of_sign_changes hfc ha S.ncard (t₀ + 2 * Real.pi)
    (by linarith) hb hSfin rfl hchange'
  -- the value after one turn
  have hend : f (t₀ + 2 * Real.pi) = (-1 : ℝ) ^ Circle.degree g * f t₀ := by
    show Real.sin (G (t₀ + 2 * Real.pi) / 2) = _
    rw [Circle.lift_add_two_pi G.continuous hG t₀,
      show (G t₀ + Circle.degree g * (2 * Real.pi)) / 2 = G t₀ / 2 + Circle.degree g * Real.pi
        by ring, Real.sin_add_int_mul_pi]
  rw [hend, hcard] at hkey
  have hsq : 0 < f t₀ * f t₀ := mul_self_pos.2 ha
  rcases Nat.even_or_odd {ζ | g ζ = 1}.ncard with hn | hn <;>
    rcases Int.even_or_odd (Circle.degree g) with hd | hd
  · exact ((Int.even_coe_nat _).2 hn).add hd
  · rw [hn.neg_one_pow, hd.neg_one_zpow] at hkey
    nlinarith
  · rw [hn.neg_one_pow, hd.neg_one_zpow] at hkey
    nlinarith
  · exact ((Int.odd_coe_nat _).2 hn).add_odd hd

/-! ### Pushing the meridian off a point where a set touches it -/

/-- Let `K` be a subset of the torus which, near a point `x₀` of the meridian `Circle × {1}`,
stays on one side of the meridian.  Then the meridian can be moved by an isotopy to a curve that
meets `K` only in points where the meridian met it, and not in `x₀`. -/
theorem exists_isotopic_meridian_inter_subset {K : Set (Circle × Circle)} {x₀ : Circle × Circle}
    (hx₀ : x₀.2 = 1) {V : Set (Circle × Circle)} (hV : V ∈ 𝓝 x₀)
    (hside : (∀ p ∈ K ∩ V, 0 ≤ (p.2 : ℂ).im) ∨ ∀ p ∈ K ∩ V, (p.2 : ℂ).im ≤ 0) :
    ∃ β' : Set (Circle × Circle),
      IsotopicWithCompactSupport {p : Circle × Circle | p.2 = 1} β' ∧
      β' ∩ K ⊆ ({p : Circle × Circle | p.2 = 1} ∩ K) \ {x₀} := by
  have hV' : V ∈ 𝓝 (x₀.1, x₀.2) := hV
  obtain ⟨V₁, hV₁, V₂, hV₂, hVV⟩ := mem_nhds_prod_iff.1 hV'
  have hre : ((x₀.2 : Circle) : ℂ).re = 1 := by rw [hx₀]; simp
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (∀ p ∈ K ∩ V, σ * (p.2 : ℂ).im ≤ 0) →
      ∃ β' : Set (Circle × Circle),
        IsotopicWithCompactSupport {p : Circle × Circle | p.2 = 1} β' ∧
        β' ∩ K ⊆ ({p : Circle × Circle | p.2 = 1} ∩ K) \ {x₀} := by
    intro σ hσ hsign
    obtain ⟨h, hc, h0, hdent⟩ :=
      exists_isotopy_dent_meridian x₀.1 (Or.inl hx₀ : x₀.2 = 1 ∨ x₀.2 = -1) hσ hV₁ hV₂
    refine ⟨h 1 '' {p | p.2 = 1},
      ⟨h, hc, h0, ⟨univ, isCompact_univ, fun _ x hx => absurd (mem_univ x) hx⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨p, hp, rfl⟩, hK⟩
    rcases hdent p (Or.inl hp) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [h1] at hK ⊢
      exact ⟨⟨hp, hK⟩, h2⟩
    · exfalso
      rw [hre, mul_one] at h3
      exact absurd (hsign _ ⟨hK, hVV (⟨h1, h2⟩ : h 1 p ∈ V₁ ×ˢ V₂)⟩) (not_le.2 h3)
  rcases hside with hpos | hneg
  · exact key (-1) (Or.inr rfl) fun p hp => by linarith [hpos p hp]
  · exact key 1 (Or.inl rfl) fun p hp => by linarith [hneg p hp]

/-! ### Minimal position -/

/-- **Crossings in minimal position.**  Let a system of disjoint simple closed curves of the
torus meet the meridian `Circle × {1}` in finitely many points, as few as the geometric
intersection number allows.  Then the number of these points has the parity of the sum of the
winding numbers of the curves around the second factor. -/
theorem even_ncard_add_sum_degree_of_minimal {n : ℕ} {γ : Fin n → C(Circle, Circle × Circle)}
    (hinj : ∀ i, Function.Injective (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i)))
    (hfin : ({p : Circle × Circle | p.2 = 1} ∩ ⋃ i, range (γ i)).Finite)
    (hmin : ({p : Circle × Circle | p.2 = 1} ∩ ⋃ i, range (γ i)).encard =
      geometricIntersection {p : Circle × Circle | p.2 = 1} (⋃ i, range (γ i))) :
    Even ((({p : Circle × Circle | p.2 = 1} ∩ ⋃ i, range (γ i)).ncard : ℤ) +
      ∑ i, Circle.degree (ContinuousMap.snd.comp (γ i))) := by
  set β₀ : Set (Circle × Circle) := {p | p.2 = 1} with hβ₀
  set α : Set (Circle × Circle) := ⋃ i, range (γ i) with hα
  set Z : Fin n → Set Circle := fun i => {ζ | (γ i ζ).2 = 1} with hZ
  have hdecomp : β₀ ∩ α = ⋃ i, γ i '' Z i := by
    ext p
    constructor
    · rintro ⟨hp, hpα⟩
      obtain ⟨i, ζ, rfl⟩ := mem_iUnion.1 hpα
      exact mem_iUnion.2 ⟨i, ζ, hp, rfl⟩
    · intro hp
      obtain ⟨i, ζ, hζ, rfl⟩ := mem_iUnion.1 hp
      exact ⟨hζ, mem_iUnion.2 ⟨i, ζ, rfl⟩⟩
  have hZfin : ∀ i, (Z i).Finite := fun i =>
    Finite.of_finite_image
      (hfin.subset (hdecomp ▸ subset_iUnion (fun i => γ i '' Z i) i)) (hinj i).injOn
  have hd' : Pairwise (Function.onFun Disjoint fun i => γ i '' Z i) := fun i j hij =>
    (hdisj hij).mono (image_subset_range _ _) (image_subset_range _ _)
  have hcard : (β₀ ∩ α).ncard = ∑ i, (Z i).ncard := by
    rw [hdecomp, ncard_iUnion_of_finite (fun i => (hZfin i).image _) hd',
      finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun i _ => ncard_image_of_injective _ (hinj i)
  -- no curve touches the meridian without crossing it
  have hchange : ∀ i ζ, (γ i ζ).2 = 1 → ∀ U ∈ 𝓝 ζ,
      (∃ x ∈ U, 0 < ((γ i x).2 : ℂ).im) ∧ ∃ x ∈ U, ((γ i x).2 : ℂ).im < 0 := by
    intro i ζ₀ h1 U hU
    by_contra hcon
    have hside : (∀ x ∈ U, 0 ≤ ((γ i x).2 : ℂ).im) ∨ ∀ x ∈ U, ((γ i x).2 : ℂ).im ≤ 0 := by
      by_contra h
      push Not at h
      obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := h
      exact hcon ⟨⟨y, hy, hy'⟩, x, hx, hx'⟩
    -- a neighbourhood of `γ i ζ₀` which the system enters only along `γ i`, with parameters
    -- in `U`
    have hK₁ : IsClosed (γ i '' (interior U)ᶜ) :=
      (isOpen_interior.isClosed_compl.isCompact.image (γ i).continuous).isClosed
    have hK₂ : IsClosed (⋃ j ∈ {j : Fin n | j ≠ i}, range (γ j)) :=
      (toFinite {j : Fin n | j ≠ i}).isClosed_biUnion fun j _ =>
        (isCompact_range (γ j).continuous).isClosed
    have hx₁ : γ i ζ₀ ∉ γ i '' (interior U)ᶜ := by
      rintro ⟨ζ, hζ, he⟩
      rw [hinj i he] at hζ
      exact hζ (mem_interior_iff_mem_nhds.2 hU)
    have hx₂ : γ i ζ₀ ∉ ⋃ j ∈ {j : Fin n | j ≠ i}, range (γ j) := by
      intro hmem
      obtain ⟨j, hj, hmem'⟩ := mem_iUnion₂.1 hmem
      exact Set.disjoint_left.1 (hdisj hj) hmem' (mem_range_self ζ₀)
    have hVn : (γ i '' (interior U)ᶜ ∪ ⋃ j ∈ {j : Fin n | j ≠ i}, range (γ j))ᶜ ∈
        𝓝 (γ i ζ₀) :=
      (hK₁.union hK₂).isOpen_compl.mem_nhds fun h => h.elim hx₁ hx₂
    have hparam : ∀ p ∈ α ∩ (γ i '' (interior U)ᶜ ∪ ⋃ j ∈ {j : Fin n | j ≠ i}, range (γ j))ᶜ,
        ∃ x ∈ U, γ i x = p := by
      rintro p ⟨hpα, hpV⟩
      obtain ⟨j, ζ, rfl⟩ := mem_iUnion.1 hpα
      by_cases hj : j = i
      · subst hj
        refine ⟨ζ, ?_, rfl⟩
        by_contra hζ
        exact hpV (Or.inl ⟨ζ, fun h => hζ (interior_subset h), rfl⟩)
      · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hj, mem_range_self ζ⟩)) hpV
    obtain ⟨β', hβ', hsub⟩ := exists_isotopic_meridian_inter_subset (K := α) h1 hVn (by
      rcases hside with hs | hs
      · left
        intro p hp
        obtain ⟨x, hx, rfl⟩ := hparam p hp
        exact hs x hx
      · right
        intro p hp
        obtain ⟨x, hx, rfl⟩ := hparam p hp
        exact hs x hx)
    have h1' := geometricIntersection_le_encard_inter hβ' (IsotopicWithCompactSupport.refl α)
    have h2 := encard_le_encard hsub
    have hmem : γ i ζ₀ ∈ β₀ ∩ α := ⟨h1, mem_iUnion.2 ⟨i, ζ₀, rfl⟩⟩
    have h3 : ((β₀ ∩ α) \ {γ i ζ₀}).encard < (β₀ ∩ α).encard :=
      (hfin.subset sdiff_subset).encard_lt_encard
        ⟨sdiff_subset, fun hsup => (hsup hmem).2 rfl⟩
    rw [hmin] at h3
    exact absurd (h1'.trans h2) (not_le.2 h3)
  have hpar : ∀ i, Even (((Z i).ncard : ℤ) + Circle.degree (ContinuousMap.snd.comp (γ i))) :=
    fun i => even_ncard_add_degree (g := ContinuousMap.snd.comp (γ i)) (hZfin i) (hchange i)
  rw [hcard]
  push_cast
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun i _ => hpar i

/-- **Winding numbers in an even system.**  If a system of disjoint simple closed curves of the
torus has an even geometric intersection number with the meridian `Circle × {1}`, then the sum
of the winding numbers of its curves around the second factor is even. -/
theorem even_sum_degree_of_even_geometricIntersection {n : ℕ}
    {γ : Fin n → C(Circle, Circle × Circle)} (hinj : ∀ i, Function.Injective (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i))) {m : ℕ} (hm : Even m)
    (hgi : geometricIntersection (⋃ i, range (γ i)) {p : Circle × Circle | p.2 = 1} = m) :
    Even (∑ i, Circle.degree (ContinuousMap.snd.comp (γ i))) := by
  rw [geometricIntersection_comm] at hgi
  obtain ⟨α', hα', hcard⟩ :=
    exists_isotopic_encard_inter_eq {p : Circle × Circle | p.2 = 1} (⋃ i, range (γ i))
  have hgi' := geometricIntersection_congr_right {p : Circle × Circle | p.2 = 1} hα'
  obtain ⟨h, hc, h0, -, h1⟩ := hα'
  -- the curves moved by the isotopy
  let γ' : Fin n → C(Circle, Circle × Circle) := fun i =>
    ⟨fun ζ => h 1 (γ i ζ), (h 1).continuous.comp (γ i).continuous⟩
  have hα'eq : α' = ⋃ i, range (γ' i) := by
    rw [← h1, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    rfl
  have hdeg : ∀ i, Circle.degree (ContinuousMap.snd.comp (γ' i)) =
      Circle.degree (ContinuousMap.snd.comp (γ i)) := by
    intro i
    refine Circle.degree_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp (ContinuousMap.Homotopic.symm ?_))
    exact ⟨{ toFun := fun p => h p.1 (γ i p.2)
             continuous_toFun := hc.comp
               (continuous_fst.prodMk ((γ i).continuous.comp continuous_snd))
             map_zero_left := fun ζ => by
               show h 0 (γ i ζ) = γ i ζ
               rw [h0]
               rfl
             map_one_left := fun ζ => rfl }⟩
  have hinj' : ∀ i, Function.Injective (γ' i) := fun i => (h 1).injective.comp (hinj i)
  have hdisj' : Pairwise (Function.onFun Disjoint fun i => range (γ' i)) := by
    intro i j hij
    have e : ∀ k, range (γ' k) = h 1 '' range (γ k) := fun k => by
      rw [← range_comp]
      rfl
    show Disjoint (range (γ' i)) (range (γ' j))
    rw [e i, e j]
    exact (disjoint_image_iff (h 1).injective).2 (hdisj hij)
  have hcard' : ({p : Circle × Circle | p.2 = 1} ∩ ⋃ i, range (γ' i)).encard =
      geometricIntersection {p : Circle × Circle | p.2 = 1} (⋃ i, range (γ' i)) := by
    rw [← hα'eq, hcard, hgi']
  have hm' : ({p : Circle × Circle | p.2 = 1} ∩ ⋃ i, range (γ' i)).encard = m := by
    rw [← hα'eq, hcard, hgi]
  have hfin : ({p : Circle × Circle | p.2 = 1} ∩ ⋃ i, range (γ' i)).Finite := by
    rw [← encard_lt_top_iff, hm']
    exact ENat.natCast_lt_top m
  have key := even_ncard_add_sum_degree_of_minimal hinj' hdisj' hfin hcard'
  have hncard : ({p : Circle × Circle | p.2 = 1} ∩ ⋃ i, range (γ' i)).ncard = m := by
    have := hfin.cast_ncard_eq
    rw [hm'] at this
    exact_mod_cast this
  rw [hncard, Finset.sum_congr rfl fun i _ => hdeg i] at key
  exact (Int.even_add.1 key).1 ((Int.even_coe_nat m).2 hm)

/-- If a system of disjoint simple closed curves of the torus has an even geometric intersection
number with the longitude `{1} × Circle`, then the sum of the winding numbers of its curves
around the first factor is even: the statement for the meridian, after exchanging the two
factors of the torus. -/
theorem even_sum_degree_fst_of_even_geometricIntersection {n : ℕ}
    {γ : Fin n → C(Circle, Circle × Circle)} (hinj : ∀ i, Function.Injective (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i))) {m : ℕ} (hm : Even m)
    (hgi : geometricIntersection (⋃ i, range (γ i)) {p : Circle × Circle | p.1 = 1} = m) :
    Even (∑ i, Circle.degree (ContinuousMap.fst.comp (γ i))) := by
  let e : Circle × Circle ≃ₜ Circle × Circle := Homeomorph.prodComm Circle Circle
  let γ' : Fin n → C(Circle, Circle × Circle) := fun i =>
    ⟨fun ζ => e (γ i ζ), e.continuous.comp (γ i).continuous⟩
  have hr : ∀ i, range (γ' i) = e '' range (γ i) := fun i => by
    rw [← range_comp]
    rfl
  have hU : (⋃ i, range (γ' i)) = e '' ⋃ i, range (γ i) := by
    rw [image_iUnion]
    exact iUnion_congr hr
  have hmer : e '' {p : Circle × Circle | p.1 = 1} = {p : Circle × Circle | p.2 = 1} := by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨⟨a, b⟩, hp, h⟩
      have hb : a = w := congrArg Prod.snd h
      rw [← hb]
      exact hp
    · intro hp
      exact ⟨(w, z), hp, rfl⟩
  have hgi' : geometricIntersection (⋃ i, range (γ' i)) {p : Circle × Circle | p.2 = 1} = m := by
    rw [hU, ← hmer, geometricIntersection_image, hgi]
  have hdisj' : Pairwise (Function.onFun Disjoint fun i => range (γ' i)) := by
    intro i j hij
    show Disjoint (range (γ' i)) (range (γ' j))
    rw [hr i, hr j]
    exact (disjoint_image_iff e.injective).2 (hdisj hij)
  exact even_sum_degree_of_even_geometricIntersection (γ := γ')
    (fun i => e.injective.comp (hinj i)) hdisj' hm hgi'

/-- **An even diagram is even in homology.**  The classes in `ℤ²` of the curves of an even
diagram of the torus, each run in any direction, add up to a vector with even coordinates. -/
theorem even_sum_loopClass_of_isEvenDiagram {n : ℕ} {γ : Fin n → C(Circle, Circle × Circle)}
    (hinj : ∀ i, Function.Injective (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i)))
    (h : IsEvenDiagram (⋃ i, range (γ i))) (k : Fin 2) :
    Even (∑ i, Torus.loopClass (γ i) k) := by
  fin_cases k
  · obtain ⟨m, hm, hgi⟩ := h.2 _ isSimpleClosedCurve_torus_longitude
    exact even_sum_degree_fst_of_even_geometricIntersection hinj hdisj hm hgi
  · obtain ⟨m, hm, hgi⟩ := h.2 _ isSimpleClosedCurve_torus_meridian
    exact even_sum_degree_of_even_geometricIntersection hinj hdisj hm hgi

/-- **No simple closed curve of the torus is an even diagram.**  A simple closed curve which is
a simple diagram does not bound a disc, so its class in `ℤ²` is primitive, and a primitive
vector does not have two even coordinates. -/
theorem not_isEvenDiagram_of_isSimpleClosedCurve {C : Set (Circle × Circle)}
    (hC : IsSimpleClosedCurve C) : ¬ IsEvenDiagram C := by
  intro h
  obtain ⟨n, c, hc, hdisj, hCeq⟩ := h.1
  choose γ₀ hγ₀ using fun i => (hc i).1
  let γ : Fin n → C(Circle, Circle × Circle) := fun i => ⟨γ₀ i, (hγ₀ i).1.continuous⟩
  have hr : ∀ i, range (γ i) = c i := fun i => (hγ₀ i).2
  have hinj : ∀ i, Function.Injective (γ i) := fun i => (hγ₀ i).1.injective
  have hdisj' : Pairwise (Function.onFun Disjoint fun i => range (γ i)) := fun i j hij => by
    show Disjoint (range (γ i)) (range (γ j))
    rw [hr i, hr j]
    exact hdisj hij
  -- the curve is connected, so it is one of the curves of the system and there is no other
  obtain ⟨i₀, hi₀⟩ := FinitePieces.exists_subset (fun i => (hc i).1.isCompact.isClosed) hdisj
    hC.isConnected hCeq.subset
  have hall : ∀ j, j = i₀ := by
    intro j
    by_contra hj
    obtain ⟨x, hx⟩ : (c j).Nonempty := (hc j).1.isConnected.nonempty
    exact Set.disjoint_left.1 (hdisj hj) hx (hi₀ (hCeq ▸ mem_iUnion.2 ⟨j, hx⟩))
  have hsum := even_sum_loopClass_of_isEvenDiagram hinj hdisj'
    (by rw [iUnion_congr hr, ← hCeq]; exact h)
  have hsingle : ∀ k, ∑ i, Torus.loopClass (γ i) k = Torus.loopClass (γ i₀) k := fun k =>
    Fintype.sum_eq_single i₀ fun j hj => absurd (hall j) hj
  have hne : Torus.loopClass (γ i₀) ≠ 0 := fun h0 => (hc i₀).2 (by
    rw [← hr i₀]
    exact (boundsDisk_range_torus_iff_loopClass_eq_zero (γ := γ i₀) (hγ₀ i₀).1).2 h0)
  obtain ⟨u, v, huv⟩ := SimpleLoop.isCoprime_loopClass_of_injective (γ i₀) (hinj i₀) hne
  obtain ⟨a, ha⟩ := hsingle 0 ▸ hsum 0
  obtain ⟨b, hb⟩ := hsingle 1 ▸ hsum 1
  rw [ha, hb] at huv
  have h2 : (2 : ℤ) ∣ 1 := ⟨u * a + v * b, by linear_combination -huv⟩
  obtain ⟨d, hd⟩ := h2
  omega

end Surface.TorusEven
