/-
Micro-support of an inverse image along the projection from a product with the line, cut off to
the closure of an interval of the last coordinate: the estimate for systems.
-/
import Canon.Lemmas.MicrolocalSheaf.Bootstrap
import Canon.Lemmas.MicrolocalSheaf.Estimates.Pullback
import Canon.Lemmas.MicrolocalSheaf.SystemBridge

/-!
# Systems pulled back and cut off by an interval

Let `B` be a system on `E × ℝ` whose classes near a point with last coordinate in the closure of
the interval `J` come from `E`, and whose classes near the other points vanish. Then restriction
to `E × J` is bijective, and `B` is non-characteristic at the covectors `(x, u; ξ, υ)` with `(x, ξ)`
in the non-characteristic set of the base, or `u` outside the closure of `J`, or `J` on the side
of `u` to which `υ` points downwards.

## Main results

* `TopCat.SheafComplex.resBijective_of_forall_restrictionAcyclicAt`.
* `TopCat.CohomologicalSystem.restrictionAcyclicAt_of_germSurjective`.
* `TopCat.CohomologicalSystem.isNonCharacteristic_cutPullback`.
-/

universe v w u

open CategoryTheory Limits TopologicalSpace Set Function Filter Topology Microlocal.Estimates

noncomputable section

namespace TopCat.CohomologicalSystem

section Topological

variable {X : Type u} [TopologicalSpace X] {A : CohomologicalSystem.{w} X} {U Ω : Opens X} {x : X}

/-- Restriction to an open set is acyclic at its points. -/
theorem restrictionAcyclicAt_of_mem (hx : x ∈ U) : A.RestrictionAcyclicAt U x := by
  intro i V hV
  have hle : V ⊓ U ⊓ ⊤ ≤ V ⊓ ⊤ ⊓ U := fun p hp => ⟨⟨hp.1.1, True.intro⟩, hp.1.2⟩
  refine ⟨fun a ha => ⟨V ⊓ U, inf_le_left, ⟨hV, hx⟩, ?_⟩,
    fun b => ⟨V ⊓ U, inf_le_left, ⟨hV, hx⟩, A.res i hle b, A.res_res i _ _ b⟩⟩
  rw [← A.res_res i hle inf_le_left, ha, map_zero]

/-- If classes near a point outside the closure of an open set die near the point, restriction to
the open set is acyclic there. -/
theorem restrictionAcyclicAt_of_notMem_closure (hx : x ∉ closure (U : Set X))
    (h : ∀ (i : ℤ) (V : Opens X), x ∈ V → ∀ a : A.H i V,
      ∃ (W : Opens X) (hW : W ≤ V), x ∈ W ∧ A.res i hW a = 0) :
    A.RestrictionAcyclicAt U x := by
  intro i V hV
  refine ⟨fun a _ => ?_, fun b => ?_⟩
  · obtain ⟨W, hW, hxW, hWa⟩ := h i (V ⊓ ⊤) ⟨hV, True.intro⟩ a
    exact ⟨W, hW.trans inf_le_left, hxW,
      (A.res_res i (inf_le_left : W ⊓ ⊤ ≤ W) hW a).symm.trans (by rw [hWa, map_zero])⟩
  · let W : Opens X := V ⊓ ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    refine ⟨W, inf_le_left, ⟨hV, hx⟩, 0, ?_⟩
    have hbot : W ⊓ ⊤ ⊓ U = ⊥ := Opens.ext (eq_empty_of_forall_notMem
      fun p hp => hp.1.1.2 (subset_closure hp.2))
    generalize_proofs h₁ h₂
    revert h₁ h₂
    rw [hbot]
    intro h₁ h₂
    rw [A.eq_zero_bot i (A.res i h₁ 0), A.eq_zero_bot i (A.res i h₂ b)]

/-- If restriction to `U` is bijective on all open sets, acyclicity of restriction to `Ω` within
`U` gives acyclicity of restriction to `Ω`. -/
theorem RestrictionAcyclicWithin.restrictionAcyclicAt (h : A.RestrictionAcyclicWithin U Ω x)
    (hcut : ∀ Z : Opens X, A.ResBijective (inf_le_left : Z ⊓ U ≤ Z)) :
    A.RestrictionAcyclicAt Ω x := by
  intro i V hV
  obtain ⟨hinj, hsurj⟩ := h i V hV
  have hVU : V ⊓ U ≤ V ⊓ ⊤ := inf_le_inf_left V le_top
  refine ⟨fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨W, hW, hxW, hWa⟩ := hinj (A.res i hVU a) <| by
      rw [A.res_res, ← A.res_res i (inf_le_inf_right Ω hVU) inf_le_left, ha, map_zero]
    refine ⟨W, hW, hxW, (hcut (W ⊓ ⊤) i).injective ?_⟩
    rw [map_zero, A.res_res, ← A.res_res i (inf_le_inf_right U inf_le_left : W ⊓ ⊤ ⊓ U ≤ W ⊓ U)
      ((inf_le_inf_right U hW).trans hVU), ← A.res_res i (inf_le_inf_right U hW) hVU, hWa,
      map_zero]
  · obtain ⟨W, hW, hxW, a, ha⟩ := hsurj (A.res i (inf_le_inf_right Ω hVU) b)
    obtain ⟨c, hc⟩ := (hcut (W ⊓ ⊤) i).surjective
      (A.res i (inf_le_inf_right U inf_le_left : W ⊓ ⊤ ⊓ U ≤ W ⊓ U) a)
    refine ⟨W, hW, hxW, c, (hcut (W ⊓ ⊤ ⊓ Ω) i).injective ?_⟩
    have hle : W ⊓ ⊤ ⊓ Ω ⊓ U ≤ W ⊓ ⊤ ⊓ U := inf_le_inf_right U inf_le_left
    have hle' : W ⊓ ⊤ ⊓ Ω ⊓ U ≤ W ⊓ U ⊓ Ω := fun p hp => ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
    have e₁ := congrArg (A.res i hle) hc
    have e₂ := congrArg (A.res i hle') ha
    simp only [A.res_res] at e₁ e₂ ⊢
    exact e₁.trans e₂

end Topological

variable {E : Type u} [TopologicalSpace E] {A : CohomologicalSystem.{w} E}
  {B : CohomologicalSystem.{v} (E × ℝ)} {φ : Comparison A B ContinuousMap.fst} {O : Opens E}
  {J : Opens ℝ}

/-- At a point over the closure of `J` where classes come from the base, restriction to `E × J` is
acyclic. -/
theorem restrictionAcyclicAt_of_germSurjective (hφ : φ.IsFibrewiseBijective O J)
    (hJc : (J : Set ℝ).OrdConnected) {y : E × ℝ} (hyO : y.1 ∈ O)
    (hyJ : y.2 ∈ closure (J : Set ℝ)) (hgerm : ∀ i, φ.GermSurjective {y} i {y.1}) :
    B.RestrictionAcyclicAt (Opens.comap ContinuousMap.snd J) y := by
  let UJ : Opens (E × ℝ) := Opens.comap ContinuousMap.snd J
  -- products near `y` and their traces on `E × J`
  have hbox : ∀ (Z : Opens (E × ℝ)) (P : Opens E), y ∈ Z → y.1 ∈ P →
      ∃ (R : Opens E) (G : Opens (E × ℝ)) (hGR : G ≤ Opens.comap ContinuousMap.fst R),
        R ≤ P ∧ G ≤ Z ∧ y ∈ G ∧ ∀ i, Bijective fun c : A.H i R =>
          B.res i ((inf_le_left : G ⊓ UJ ≤ G).trans hGR) (φ.app i R c) := by
    intro Z P hZ hP
    obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.1 (Z.isOpen.mem_nhds hZ)
    obtain ⟨e, he, het⟩ := Metric.mem_nhds_iff.1 ht
    let R : Opens E := ⟨interior s, isOpen_interior⟩ ⊓ P ⊓ O
    let G : Opens (E × ℝ) := Opens.comap ContinuousMap.fst R ⊓
      Opens.comap ContinuousMap.snd ⟨Metric.ball y.2 e, Metric.isOpen_ball⟩
    have hyR : y.1 ∈ R := ⟨⟨mem_interior_iff_mem_nhds.2 hs, hP⟩, hyO⟩
    refine ⟨R, G, inf_le_left, inf_le_left.trans inf_le_right,
      fun p hp => hst ⟨interior_subset hp.1.1.1, het hp.2⟩,
      ⟨hyR, Metric.mem_ball_self he⟩, fun i => hφ i R inf_le_right _ _ inf_le_right ?_ ?_⟩
    · intro x hx
      obtain ⟨u, hu⟩ := mem_closure_iff_nhds.1 hyJ _ (Metric.ball_mem_nhds _ he)
      exact ⟨u, ⟨hx, hu.1⟩, hu.2⟩
    · intro x
      by_cases hx : x ∈ R
      · refine ⟨fun a ha b hb c hc => ⟨⟨hx, ?_⟩, hJc.out ha.2 hb.2 hc⟩⟩
        have h : (Metric.ball y.2 e).OrdConnected := by
          rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
        exact h.out ha.1.2 hb.1.2 hc
      · exact ⟨fun a ha => absurd ha.1.1 hx⟩
  intro i V hyV
  refine ⟨fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨V₁, hV₁, c, W', hW', hW'V, hyW', hca⟩ :=
      hgerm i (V ⊓ ⊤) (fun p hp => by rw [mem_singleton_iff.1 hp.1]; exact ⟨hyV, True.intro⟩) a
    obtain ⟨R, G, hGR, hRP, hGW, hyG, hbij⟩ := hbox W' V₁ (hyW' ⟨rfl, rfl⟩) (hV₁ rfl)
    have hGV : G ≤ V := (hGW.trans hW').trans inf_le_left
    have hc : A.res i hRP c = 0 := (hbij i).injective <| by
      have e := congrArg (B.res i (inf_le_left.trans hGW : G ⊓ UJ ≤ W')) hca
      simp only [B.res_res] at e
      simp only [φ.app_res, B.res_res, map_zero, e]
      rw [← B.res_res i (le_inf (le_inf (inf_le_left.trans hGV) le_top) inf_le_right :
        G ⊓ UJ ≤ V ⊓ ⊤ ⊓ UJ) inf_le_left, ha, map_zero]
    refine ⟨G, hGV, hyG, ?_⟩
    have e := congrArg (B.res i (inf_le_left.trans hGW : G ⊓ ⊤ ≤ W')) hca
    simp only [B.res_res] at e
    rw [← e, ← B.res_res i (inf_le_left.trans hGR : G ⊓ ⊤ ≤ Opens.comap ContinuousMap.fst R)
      (OrderHomClass.mono _ hRP), ← φ.app_res i hRP, hc, map_zero, map_zero]
  · obtain ⟨R, G, hGR, -, hGV, hyG, hbij⟩ := hbox V ⊤ hyV True.intro
    obtain ⟨c, hc⟩ := (hbij i).surjective
      (B.res i (le_inf (le_inf (inf_le_left.trans hGV) le_top) inf_le_right :
        G ⊓ UJ ≤ V ⊓ ⊤ ⊓ UJ) b)
    refine ⟨G, hGV, hyG, B.res i (inf_le_left.trans hGR) (φ.app i R c), ?_⟩
    have e := congrArg (B.res i (inf_le_inf_right UJ inf_le_left : G ⊓ ⊤ ⊓ UJ ≤ G ⊓ UJ)) hc
    simp only [B.res_res] at e ⊢
    exact e

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : CohomologicalSystem.{w} E}
  {B : CohomologicalSystem.{v} (E × ℝ)} {φ : Comparison A B ContinuousMap.fst}

/-- A system pulled back and cut off by `J` is non-characteristic at the covectors whose part on
`E` is non-characteristic, at those over points outside the closure of `J`, and at those whose
part on the line decreases towards `J`. -/
theorem isNonCharacteristic_cutPullback [FiniteDimensional ℝ E] {N : ℕ∞}
    {C : Set (E × (E →L[ℝ] ℝ))} (hA : A.IsDeformationInvariant) (hC : A.IsNonCharacteristic N C)
    (hCo : IsOpen C) (hN : 1 ≤ N) (hB : B.IsContinuous) (hφ : φ.IsFibrewiseBijective ⊤ J)
    (hJc : (J : Set ℝ).OrdConnected)
    (hcut : ∀ Z, B.ResBijective (inf_le_left : Z ⊓ Opens.comap ContinuousMap.snd J ≤ Z)) :
    B.IsNonCharacteristic N {p | (p.1.1, p.2.comp (ContinuousLinearMap.inl ℝ E ℝ)) ∈ C ∨
      p.1.2 ∉ closure (J : Set ℝ) ∨
      0 < p.2 (0, 1) ∧ (∀ e > 0, ((J : Set ℝ) ∩ Ioo (p.1.2 - e) p.1.2).Nonempty) ∨
      p.2 (0, 1) < 0 ∧ ∀ e > 0, ((J : Set ℝ) ∩ Ioo p.1.2 (p.1.2 + e)).Nonempty} := by
  intro W ψ hψ y hy hψy hd
  refine RestrictionAcyclicWithin.restrictionAcyclicAt ?_ hcut
  by_cases hyJ : y.2 ∈ closure (J : Set ℝ)
  · rcases hd with h | h | h
    · exact restrictionAcyclicWithin_of_slices hA hC hCo hN hB hφ hJc hψ hy hψy True.intro hyJ h
    · exact absurd hyJ h
    · exact restrictionAcyclicWithin_of_transversal hφ hJc (hψ.of_le (by exact_mod_cast hN)) hy
        hψy True.intro h
  · intro i V hV
    let V' : Opens (E × ℝ) := V ⊓
      Opens.comap ContinuousMap.snd ⟨(closure (J : Set ℝ))ᶜ, isClosed_closure.isOpen_compl⟩
    have hbot : V' ⊓ Opens.comap ContinuousMap.snd J = ⊥ := Opens.ext
      (eq_empty_of_forall_notMem fun p hp => hp.1.2 (subset_closure hp.2))
    refine ⟨fun a _ => ⟨V', inf_le_left, ⟨hV, hyJ⟩, ?_⟩,
      fun b => ⟨V', inf_le_left, ⟨hV, hyJ⟩, 0, ?_⟩⟩
    · generalize_proofs h
      revert h
      rw [hbot]
      exact fun h => B.eq_zero_bot i _
    · generalize_proofs h₁ h₂
      revert h₁ h₂
      rw [hbot, bot_inf_eq]
      exact fun h₁ h₂ => (B.eq_zero_bot i _).trans (B.eq_zero_bot i _).symm

end TopCat.CohomologicalSystem

namespace TopCat.SheafComplex

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} (hfl : ∀ i, (F.X i).IsFlasque)
  {n₀ : ℤ} (hb : ∀ i < n₀, IsZero (F.X i))

/-- Restriction to an open set that is acyclic at every point is bijective on all open sets. -/
theorem resBijective_of_forall_restrictionAcyclicAt {U : Opens X}
    (h : ∀ x, (sectionsSystem F hfl hb).RestrictionAcyclicAt U x) (Z : Opens X) :
    (sectionsSystem F hfl hb).ResBijective (inf_le_left : Z ⊓ U ≤ Z) := by
  have hac : ∀ k {Z : Opens X} (c : sec F k Z), IsRelCocycle U c → IsRelCoboundary U c :=
    fun k Z => isRelCoboundary_of_forall_relAcyclicAt hfl hb k Z le_top
      fun x _ => (restrictionAcyclicAt_iff hfl hb U x).1 (h x)
  refine fun i => ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun a => ?_⟩
  · obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    obtain ⟨e, -, he⟩ := (cohomologyClass_eq_zero_iff F (cocyclesRes F inf_le_left c)).1 ha
    have := hfl (i - 1)
    obtain ⟨e', he'⟩ := res_surjective (F := F) (inf_le_left : Z ⊓ U ≤ Z) e
    obtain ⟨b, -, hb'⟩ := hac i (c.1 - diff F (i - 1) i Z e')
      ⟨fun j => by rw [map_sub, c.2, diff_diff, sub_zero], by
        rw [IsRel, map_sub, res_diff, he', he]
        exact sub_self _⟩
    exact (cohomologyClass_eq_zero_iff F c).2
      ⟨b + e', isRel_bot _, by rw [map_add, hb', sub_add_cancel]⟩
  · obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    have := hfl i
    obtain ⟨c', hc'⟩ := res_surjective (F := F) (inf_le_left : Z ⊓ U ≤ Z) c.1
    obtain ⟨f, hf, hdf⟩ := (hac (i + 1) (diff F i (i + 1) Z c')
      ⟨fun j => diff_diff c', by rw [IsRel, res_diff, hc', c.2]⟩).exists_diff rfl
    have hz : c' - f ∈ cocycles F i Z := fun j => by
      by_cases hj : i + 1 = j
      · subst hj
        rw [map_sub, hdf, sub_self]
      · exact diff_of_ne hj _
    refine ⟨cohomologyClass F ⟨c' - f, hz⟩, congrArg (cohomologyClass F) (Subtype.ext ?_)⟩
    show res F inf_le_left (c' - f) = c.1
    rw [map_sub, hc', show res F inf_le_left f = 0 from hf, sub_zero]

end TopCat.SheafComplex
