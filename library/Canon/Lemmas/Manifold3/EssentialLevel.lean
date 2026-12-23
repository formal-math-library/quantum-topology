/-
A level circle which bounds no disc on a surface in Morse position.
-/
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.Manifold3.MorsePosition
import Canon.Lemmas.Manifold3.Sweep.LevelDiscs
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Surface.Curve

/-!
# An essential circle on a regular level

On a closed orientable surface of positive genus in Morse position some regular level has a circle
that bounds no disc on the surface.  Otherwise, at the last regular value above which two given
independent maps to the circle lift, one of their non-zero combinations would lift everywhere.

## Main results

* `Manifold3.IsMorsePosition.exists_essential_circle`
-/

open Set Metric Function Filter Topology

noncomputable section

namespace Manifold3

/-- A property that fails at `a` and holds at `b` does so at the ends of an interval with at most
one member of a finite set in between. -/
theorem exists_change {V : Finset ℝ} {P : ℝ → Prop} {a b : ℝ} (hab : a < b) (ha : a ∉ V)
    (hb : b ∉ V) (hPa : ¬P a) (hPb : P b) :
    ∃ a' b', a' < b' ∧ a' ∉ V ∧ b' ∉ V ∧ ¬P a' ∧ P b' ∧
      (V.filter fun v => a' < v ∧ v < b').card ≤ 1 := by
  induction hn : (V.filter fun v => a < v ∧ v < b).card using Nat.strong_induction_on
    generalizing a b with
  | _ n ih =>
    by_cases h1 : (V.filter fun v => a < v ∧ v < b).card ≤ 1
    · exact ⟨a, b, hab, ha, hb, hPa, hPb, h1⟩
    obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ V.filter (fun v => a < v ∧ v < b),
        ∃ y ∈ V.filter (fun v => a < v ∧ v < b), x < y := by
      obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.1 (not_le.1 h1)
      rcases lt_or_gt_of_ne hne with h | h
      exacts [⟨v, hv, w, hw, h⟩, ⟨w, hw, v, hv, h⟩]
    obtain ⟨c, hc, hcV⟩ := ((Ioo_infinite hxy).sdiff V.finite_toSet).nonempty
    simp only [Finset.mem_filter] at hx hy
    have hac : a < c := hx.2.1.trans hc.1
    have hcb : c < b := hc.2.trans hy.2.2
    have hlt : ∀ {u w : ℝ}, (∀ v, u < v ∧ v < w → a < v ∧ v < b) →
        (∃ z ∈ V, (a < z ∧ z < b) ∧ ¬(u < z ∧ z < w)) →
        (V.filter fun v => u < v ∧ v < w).card < n := fun hsub ⟨z, hz, hzab, hzuw⟩ => hn ▸
      Finset.card_lt_card ⟨Finset.monotone_filter_right V fun v _ => hsub v,
        fun h => hzuw (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hz, hzab⟩))).2⟩
    by_cases hPc : P c
    · exact ih _ (hlt (fun v hv => ⟨hv.1, hv.2.trans hcb⟩)
        ⟨y, hy.1, hy.2, fun h => lt_asymm h.2 hc.2⟩) hac ha hcV hPa hPc rfl
    · exact ih _ (hlt (fun v hv => ⟨hac.trans hv.1, hv.2⟩)
        ⟨x, hx.1, hx.2, fun h => lt_asymm h.1 hc.1⟩) hcb hcV hb hPc hPb rfl

/-- A surface of positive genus has two maps to the circle of which no non-trivial combination
lifts. -/
theorem exists_independent_maps {X : Type*} [TopologicalSpace X] {g : ℕ} (hg : 1 ≤ g)
    (hT : Surface.IsOfType X g 0 0) :
    ∃ e : Fin 2 → X → Circle, (∀ j, Continuous (e j)) ∧
      ∀ n : Fin 2 → ℤ, n ≠ 0 → ¬Sweep.HasLift (Sweep.combination e n) univ := by
  obtain ⟨hfin, -, hr⟩ := hT.finrank_H1
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
    (R := ℤ) (M := Bruschlinsky.H1 X) (n := 2) (by rw [hr rfl]; omega)
  choose u hu using fun j => Bruschlinsky.cls_surjective (v j)
  refine ⟨fun j => u j, fun j => (u j).continuous, fun n hn ⟨L, hL, hLe⟩ => hn ?_⟩
  have hnull : Bruschlinsky.IsNull (u 0 ^ n 0 * u 1 ^ n 1) :=
    ⟨⟨L, continuousOn_univ.1 hL⟩, fun x => by
      show (u 0 ^ n 0 * u 1 ^ n 1) x = Circle.exp (L x)
      rw [hLe x (mem_univ x)]
      simp [Sweep.combination, Fin.prod_univ_two]⟩
  rw [← Bruschlinsky.cls_eq_zero_iff, Bruschlinsky.cls_mul, Bruschlinsky.cls_zsmul,
    Bruschlinsky.cls_zsmul, hu, hu] at hnull
  refine funext fun j => Fintype.linearIndependent_iff.1 hv n ?_ j
  rwa [Fin.sum_univ_two]

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {C : Finset (EuclideanSpace ℝ (Fin 3))}

/-- **An essential circle on a regular level.**  On a surface of positive genus in Morse position
some level all of whose points are regular has a smooth Jordan curve which bounds no disc on the
surface. -/
theorem IsMorsePosition.exists_essential_circle (h : IsMorsePosition S C)
    (hS : IsSmoothSurface S) (hc : IsCompact S) {g : ℕ} (hg : 1 ≤ g)
    (hT : Surface.IsOfType ↥S g 0 0) :
    ∃ (c : ℝ) (γ : Circle → ℂ),
      (∀ z, Knot.levelPoint c z ∈ S → IsHeightRegular S (Knot.levelPoint c z)) ∧
      Continuous γ ∧ Injective γ ∧ range γ ⊆ Knot.levelPoint c ⁻¹' S ∧
      (∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) ∧
      ¬Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' (Knot.levelPoint c '' range γ)) := by
  classical
  by_contra! hno
  have := isCompact_iff_compactSpace.1 hc
  have := hT.connectedSpace
  set f : S → ℝ := fun x => (x : EuclideanSpace ℝ (Fin 3)) 0
  have hf : Continuous f :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  have hparam : ∀ x : S, ∃ P U y, IsSurfaceParam S P U ∧ y ∈ U ∧ P y = x := fun x => by
    obtain ⟨k, P, U, hP, ⟨y, hy, hyx⟩, -⟩ := hS.exists_graphParam x.2
    exact ⟨P, U, y, hP, hy, hyx⟩
  have hX : ∀ x : S, ∃ φ : OpenPartialHomeomorph S (ℝ × ℝ), x ∈ φ.source := fun x => by
    obtain ⟨P, U, y, hP, hy, hyx⟩ := hparam x
    obtain ⟨M, φ, hφ, -⟩ := hP.exists_chart hy
    exact ⟨φ, (Subtype.ext hyx : (⟨P y, hP.mem hy⟩ : S) = x) ▸ hφ⟩
  set D : Finset S := C.subtype fun x => x ∈ S
  have hD : ∀ {x : S}, x ∈ D ↔ (x : EuclideanSpace ℝ (Fin 3)) ∈ C := by simp [D]
  have hreg : ∀ x : S, x ∉ D → Sweep.HasOnePiece f x ∧ Sweep.HasOnePiece (fun y => -f y) x ∧
      x ∈ closure {y | f x < f y} := fun x hx => by
    obtain ⟨P, U, y, hP, hy, hyx⟩ := hparam x
    exact (h.regular x x.2 fun hc => hx (hD.2 hc)).hasOnePiece hP hy hyx
  set V := D.image f
  obtain ⟨e, he, hind⟩ := exists_independent_maps hg hT
  -- the two cases at a regular value
  have hdich : ∀ a, a ∉ V → ¬(∀ j, Sweep.HasLift (e j) {x | a ≤ f x}) →
      ∀ u : S → Circle, Continuous u → Sweep.HasLift u {x | a ≤ f x} → Sweep.HasLift u univ := by
    intro a ha hP
    have hregA : ∀ z, Knot.levelPoint a z ∈ S → IsHeightRegular S (Knot.levelPoint a z) :=
      fun z hz => h.regular _ hz fun hzC => ha (Finset.mem_image.2 ⟨⟨_, hz⟩, hD.2 hzC, by simp [f]⟩)
    have hXc : IsCompact (Knot.levelPoint a ⁻¹' S) := by
      have hpc : Continuous Knot.planeCoord := by
        rw [show Knot.planeCoord = fun p : EuclideanSpace ℝ (Fin 3) =>
          Complex.equivRealProdCLM.symm (p 1, p 2) from
            funext fun p => Complex.ext (by simp [Knot.planeCoord]) (by simp [Knot.planeCoord])]
        fun_prop
      refine (hc.image hpc).of_isClosed_subset (hc.isClosed.preimage
        (Knot.continuous_levelPoint a)) fun z hz => ⟨_, hz, Knot.planeCoord_levelPoint a z⟩
    obtain ⟨𝒞, hfin, hU, hd, h𝒞⟩ := PlaneCurve.exists_circles hXc fun z hz =>
      (hregA z hz).isCurveAt hS hz
    refine (Sweep.hasLift_dichotomy hX hf (a := a)
      (hfin.image fun K => (Subtype.val ⁻¹' (Knot.levelPoint a '' K) : Set S)) ?_ ?_ ?_
      (fun x hx => (hreg x fun hxD => ha (Finset.mem_image.2 ⟨x, hxD, hx⟩)).1)
      (fun x hx => (hreg x fun hxD => ha (Finset.mem_image.2 ⟨x, hxD, hx⟩)).2.1)).resolve_left
        fun h' => hP fun j => h' _ (he j)
    · rintro _ ⟨K, hK, rfl⟩
      obtain ⟨⟨γ, hγ, hγi, rfl⟩, hsm⟩ := h𝒞 K hK
      obtain ⟨F, hF, hFs⟩ := hno a γ hregA hγ hγi
        ((subset_sUnion_of_mem hK).trans hU.subset) hsm
      have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
      refine ⟨fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then F ⟨z, hz⟩ else F ⟨0, h0⟩,
        ⟨?_, fun a ha b hb hab => ?_⟩, ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        exact hF.continuous.congr fun z => by simp only [Set.domRestrict_apply, dif_pos z.2]
      · simp only [dif_pos ha, dif_pos hb] at hab
        exact congrArg Subtype.val (hF.injective hab)
      · show _ = Subtype.val ⁻¹' (Knot.levelPoint a '' range γ)
        rw [← hFs]
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz,
            (by simp only [dif_pos (sphere_subset_closedBall hz)])⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, mem_sphere_zero_iff_norm.2 hz, by simp only [dif_pos z.2]⟩
    · rintro _ ⟨K, hK, rfl⟩ _ ⟨K', hK', rfl⟩ hne
      exact ((disjoint_image_iff (Knot.levelPoint_injective a)).2
        (hd hK hK' fun hKK => hne (by rw [hKK]))).preimage _
    · ext x
      constructor
      · rintro ⟨_, ⟨K, hK, rfl⟩, z, -, hz⟩
        show (x : EuclideanSpace ℝ (Fin 3)) 0 = a
        rw [← hz, Knot.levelPoint_apply_zero]
      · intro hx
        have hlp : Knot.levelPoint a (Knot.planeCoord x) = x := by
          rw [← show (x : EuclideanSpace ℝ (Fin 3)) 0 = a from hx]
          exact Knot.levelPoint_planeCoord _
        obtain ⟨K, hK, hxK⟩ := hU.superset
          (show Knot.levelPoint a (Knot.planeCoord x) ∈ S from hlp.symm ▸ x.2)
        exact ⟨_, ⟨K, hK, rfl⟩, _, hxK, hlp⟩
  obtain ⟨lo, hlo⟩ := (isCompact_range hf).bddBelow
  obtain ⟨hi, hhi⟩ := (isCompact_range hf).bddAbove
  have hout : ∀ t, (t < lo ∨ hi < t) → t ∉ V := fun t ht hV => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hV
    rcases ht with ht | ht
    exacts [not_le.2 ht (hlo ⟨x, rfl⟩), not_le.2 ht (hhi ⟨x, rfl⟩)]
  obtain ⟨x₀⟩ := ‹ConnectedSpace S›.toNonempty
  have hlohi : lo ≤ hi := (hlo ⟨x₀, rfl⟩).trans (hhi ⟨x₀, rfl⟩)
  have hsingle : ∀ j : Fin 2, Sweep.combination e (Pi.single j 1) = e j := fun j =>
    funext fun x => by
      rw [Sweep.combination, Finset.prod_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
        (by simp), Pi.single_eq_same, zpow_one]
  obtain ⟨a, b, hab, ha, hb, hPa, hPb, hbetween⟩ :=
    exists_change (V := V) (P := fun t => ∀ j, Sweep.HasLift (e j) {x | t ≤ f x})
      (a := lo - 1) (b := hi + 1) (by linarith) (hout _ (Or.inl (by linarith)))
      (hout _ (Or.inr (by linarith)))
      (fun hl => hind (Pi.single (0 : Fin 2) 1) (by simp) (by
        rw [hsingle]
        exact (hl 0).mono fun x _ => show lo - 1 ≤ f x by linarith [hlo ⟨x, rfl⟩]))
      fun j => ⟨0, continuousOn_const, fun x (hx : hi + 1 ≤ f x) =>
        absurd (hhi ⟨x, rfl⟩) (by linarith)⟩
  obtain ⟨a', ha', ha'V⟩ : ∃ a' < a, ∀ v ∈ V, a' < v → a < v := by
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds
      (V.finite_toSet.isClosed.isOpen_compl.mem_nhds ha) (exists_lt a)
    exact ⟨l, hl, fun v hv hlv => not_le.1 fun hva => hsub ⟨hlv, hva⟩ hv⟩
  choose L hL hLe using hPb
  have hk : (D.filter fun x => a' < f x ∧ f x ≤ b).card ≤ 1 := by
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    simp only [Finset.mem_filter] at hx hy
    have hval : ∀ z ∈ D, a' < f z → f z ≤ b → f z ∈ V.filter fun v => a < v ∧ v < b :=
      fun z hz h1 h2 => Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f hz,
        ha'V _ (Finset.mem_image_of_mem f hz) h1,
        h2.lt_of_ne fun he => hb (Finset.mem_image.2 ⟨z, hz, he⟩)⟩
    exact Subtype.ext (h.injOn (hD.1 hx.1) (hD.1 hy.1) (Finset.card_le_one.1 hbetween _
      (hval x hx.1 hx.2.1 hx.2.2) _ (hval y hy.1 hy.2.1 hy.2.2)))
  obtain ⟨n, g', hn, hg', -⟩ := Sweep.exists_lifts_superlevel hf he D
    (fun x hx => h.twoPieces x.1 x.2 (hD.1 hx)) (ha'.trans hab).le
    (fun x hx _ _ => ⟨(hreg x hx).1, (hreg x hx).2.2⟩) (d := 1) hk
    (⟨fun i => Pi.single i 1, L, by
        simpa using Pi.linearIndependent_single_one (Fin 2) ℤ,
      fun i => ⟨(hL i).mono fun y (hy : b < f y) => show b ≤ f y from hy.le,
        fun y hy => (hLe i y (show b ≤ f y from hy.le)).trans (congrFun (hsingle i) y).symm⟩,
      fun x hx => hx.elim⟩)
  exact hind (n 0) (hn.ne_zero 0) (hdich a ha hPa _ (Sweep.continuous_combination he _)
    ⟨g' 0, (hg' 0).1.mono fun x (hx : a ≤ f x) => ha'.trans_le hx,
      fun x hx => (hg' 0).2 x (ha'.trans_le hx)⟩)

end Manifold3
