/-
Moving a compact surface of three-space into Morse position.
-/
import Canon.Lemmas.Manifold3.SurfaceParam
import Canon.Lemmas.Manifold.MorseGeneric

/-!
# Morse position

A compact smooth surface of three-space is carried by a diffeomorphism of space to one on which
the height, the first coordinate, has finitely many critical points, each with two pieces above,
with pairwise different heights.  A generic linear height has only non-degenerate critical points
(`MorsePerturbation.ae_forall_nondegenerate`, read in parametrisations by two coordinates); a
small vertical shear, constant near the critical points, then separates their heights.

## Main results

* `Manifold3.IsSmoothSurface.image`: a diffeomorphism of space carries surfaces to surfaces.
* `Manifold3.IsSmoothSurface.exists_morsePosition`: Morse position.
-/

open Set Metric Function Filter Topology MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold3

/-- The height on `S` is regular off the finite set `C`, at each point of which it has two pieces
above, and it separates the points of `C`. -/
structure IsMorsePosition (S : Set (EuclideanSpace ℝ (Fin 3)))
    (C : Finset (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The exceptional points are points of the subset. -/
  subset : (C : Set (EuclideanSpace ℝ (Fin 3))) ⊆ S
  /-- The other points are regular. -/
  regular : ∀ x ∈ S, x ∉ C → IsHeightRegular S x
  /-- At the exceptional points there are two pieces above. -/
  twoPieces : ∀ (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ S), x ∈ C →
    Sweep.HasTwoPieces (fun w : S => (w : EuclideanSpace ℝ (Fin 3)) 0) ⟨x, hx⟩
  /-- Their heights are different. -/
  injOn : InjOn (fun x : EuclideanSpace ℝ (Fin 3) => x 0) C

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- A diffeomorphism of space carries a smooth surface to a smooth surface. -/
theorem IsSmoothSurface.image (hS : IsSmoothSurface S)
    (Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) :
    IsSmoothSurface (Ψ '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, himg⟩ := hS x hx
  let e := Ψ.toHomeomorph.symm.transOpenPartialHomeomorph Φ.toOpenPartialHomeomorph
  refine ⟨⟨e.toPartialEquiv, e.open_source, e.open_target,
    Φ.contMDiffOn_toFun.comp Ψ.symm.contMDiff.contMDiffOn fun y hy => hy,
    Ψ.contMDiff.comp_contMDiffOn Φ.contMDiffOn_invFun⟩, ?_, ?_⟩
  · show Ψ.symm (Ψ x) ∈ Φ.source
    rwa [Ψ.symm_apply_apply]
  · refine Eq.trans (Subset.antisymm ?_ ?_) himg
    · rintro _ ⟨_, ⟨hy, z, hz, rfl⟩, rfl⟩
      exact ⟨Ψ.symm (Ψ z), ⟨hy, (Ψ.symm_apply_apply z).symm ▸ hz⟩, rfl⟩
    · rintro _ ⟨z, ⟨hz, hzS⟩, rfl⟩
      refine ⟨Ψ z, ⟨show Ψ.symm (Ψ z) ∈ Φ.source by rwa [Ψ.symm_apply_apply],
        mem_image_of_mem _ hzS⟩, ?_⟩
      show Φ (Ψ.symm (Ψ z)) = Φ z
      rw [Ψ.symm_apply_apply]

/-- The degenerate linear heights of a compact piece of a parametrisation by two coordinates form
a closed set without interior. -/
theorem isClosed_and_interior_degenerate {k : Fin 3}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {U K : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P U)
    (hPk : ∀ y ∈ U, ∀ i, P y (k.succAbove i) = y i) (hK : IsCompact K) (hKU : K ⊆ U) :
    IsClosed {a : EuclideanSpace ℝ (Fin 3) | ∃ y ∈ K, fderiv ℝ (fun w => ⟪a, P w⟫) y = 0 ∧
        ∃ u, u ≠ 0 ∧ ∀ v, fderiv ℝ (fderiv ℝ fun w => ⟪a, P w⟫) y u v = 0} ∧
      interior {a : EuclideanSpace ℝ (Fin 3) | ∃ y ∈ K, fderiv ℝ (fun w => ⟪a, P w⟫) y = 0 ∧
        ∃ u, u ≠ 0 ∧ ∀ v, fderiv ℝ (fderiv ℝ fun w => ⟪a, P w⟫) y u v = 0} = ∅ := by
  set B := {a : EuclideanSpace ℝ (Fin 3) | ∃ y ∈ K, fderiv ℝ (fun w => ⟪a, P w⟫) y = 0 ∧
    ∃ u, u ≠ 0 ∧ ∀ v, fderiv ℝ (fderiv ℝ fun w => ⟪a, P w⟫) y u v = 0}
  have hG : ContDiffOn ℝ 2
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) => ⟪q.1, P q.2⟫) (univ ×ˢ U) :=
    (contDiffOn_fst.inner ℝ (hP.comp contDiffOn_snd fun q hq => hq.2)).of_le
      (WithTop.coe_le_coe.2 le_top)
  obtain ⟨h1, h2⟩ := Manifold.continuousOn_fderiv_snd hU hG
  refine ⟨MorsePerturbation.isClosed_setOf_exists_degenerate
    (G := fun a w => ⟪a, P w⟫) hU hK hKU h1 h2, ?_⟩
  by_contra hne
  -- a point of the interior with non-zero `k`-th coordinate
  obtain ⟨a₀, ha₀, hak⟩ : ∃ a₀ ∈ interior B, a₀ k ≠ 0 := by
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hne
    by_cases h : a k = 0
    · have hc : Continuous fun t : ℝ => a + t • EuclideanSpace.single k (1 : ℝ) := by fun_prop
      have ht : ∀ᶠ t in 𝓝 (0 : ℝ), a + t • EuclideanSpace.single k (1 : ℝ) ∈ interior B :=
        (hc.tendsto' 0 a (by simp)).eventually (isOpen_interior.mem_nhds ha)
      obtain ⟨t, ht, ht0⟩ := ((ht.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
        (eventually_mem_nhdsWithin)).exists
      exact ⟨_, ht, by simpa [h] using ht0⟩
    · exact ⟨a, ha, h⟩
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => P w k
  have hg : ContDiffOn ℝ ∞ g U :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hP
  -- the slice of heights with that coordinate
  set T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun a' =>
    a₀ k • EuclideanSpace.single k (1 : ℝ) +
      ∑ i, (a₀ k * a' i) • EuclideanSpace.single (k.succAbove i) (1 : ℝ) with hTdef
  have hTk : ∀ a', T a' k = a₀ k := fun a' => by
    simp [T, (Fin.succAbove_ne k _).symm]
  have hTi : ∀ a' i, T a' (k.succAbove i) = a₀ k * a' i := fun a' i => by
    simp [T, Fin.succAbove_ne k i]
    fin_cases i <;> simp
  have hT : Continuous T := by
    simp only [hTdef]
    fun_prop
  have hne' : (T ⁻¹' interior B).Nonempty := by
    refine ⟨WithLp.toLp 2 fun i => a₀ (k.succAbove i) / a₀ k, ?_⟩
    show T _ ∈ interior B
    convert ha₀
    ext j
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
    · rw [hTk]
    · rw [hTi]
      field_simp
  obtain ⟨a', ha', hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((isOpen_interior.preimage hT).measure_pos volume hne').ne'
    (ae_restrict_of_ae (MorsePerturbation.ae_forall_nondegenerate hU hg))
  obtain ⟨y, hy, h0, u, hu, huv⟩ := interior_subset ha'
  set G : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => g w + ⟪a', w⟫
  have hGd : ∀ w ∈ U, ContDiffAt ℝ ∞ G w := fun w hw =>
    (hg.contDiffAt (hU.mem_nhds hw)).add (contDiffAt_const.inner ℝ contDiffAt_id)
  have hev : (fun w => ⟪T a', P w⟫) =ᶠ[𝓝 y] fun w => a₀ k • G w := by
    filter_upwards [hU.mem_nhds (hKU hy)] with w hw
    simp only [G, g, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_succAbove _ k, hTk, hTi, hPk w hw, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hd : (fun w => fderiv ℝ (fun w => a₀ k • G w) w) =ᶠ[𝓝 y]
      fun w => a₀ k • fderiv ℝ G w := by
    filter_upwards [hU.mem_nhds (hKU hy)] with w hw
    exact fderiv_fun_const_smul ((hGd w hw).differentiableAt (by simp)) _
  rw [hev.fderiv_eq, hd.eq_of_nhds, smul_eq_zero] at h0
  obtain ⟨v, hv⟩ := hgood y (hKU hy) (h0.resolve_left hak) u hu
  refine hv ?_
  have := huv v
  rw [hev.fderiv.fderiv_eq, hd.fderiv_eq, fderiv_fun_const_smul
    (((hGd y (hKU hy)).fderiv_right (m := ∞) le_rfl).differentiableAt (by simp))] at this
  have h' : a₀ k • fderiv ℝ (fderiv ℝ G) y u v = 0 := this
  exact (smul_eq_zero.1 h').resolve_left hak

/-- Some linear height with non-zero gradient has only non-degenerate critical points on a compact
smooth surface of three-space. -/
theorem IsSmoothSurface.exists_linearHeight (hS : IsSmoothSurface S) (hc : IsCompact S) :
    ∃ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 ∧ ∀ x ∈ S, ∃ P U y, IsSurfaceParam S P U ∧ y ∈ U ∧
      P y = x ∧ (fderiv ℝ (fun w => ⟪a, P w⟫) y ≠ 0 ∨
        fderiv ℝ (fun w => ⟪a, P w⟫) y = 0 ∧
          ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ fun w => ⟪a, P w⟫) y u v ≠ 0) := by
  have key : ∀ x : S, ∃ (k : Fin 3) (P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (U : Set (EuclideanSpace ℝ (Fin 2))) (K : Set (EuclideanSpace ℝ (Fin 2)))
      (V : Set (EuclideanSpace ℝ (Fin 3))), IsSurfaceParam S P U ∧ IsCompact K ∧ K ⊆ U ∧
        (∀ y ∈ U, ∀ i, P y (k.succAbove i) = y i) ∧ IsOpen V ∧ (x : EuclideanSpace ℝ (Fin 3)) ∈ V ∧
        V ∩ S ⊆ P '' K := by
    intro x
    obtain ⟨k, P, U, hP, ⟨y, hy, hyx⟩, hPk⟩ := hS.exists_graphParam x.2
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hP.isOpen.mem_nhds hy)
    obtain ⟨V, hV, hVr⟩ := hP.exists_image_eq_of_subset isOpen_ball
      (ball_subset_closedBall.trans hsub)
    exact ⟨k, P, U, closedBall y r, V, hP, isCompact_closedBall y r, hsub, hPk, hV,
      (hVr.subset ⟨y, mem_ball_self hr, hyx⟩).1,
      hVr.superset.trans (image_mono ball_subset_closedBall)⟩
  choose k P U K V hP hK hKU hPk hV hxV hcov using key
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover V hV fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  set B : S → Set (EuclideanSpace ℝ (Fin 3)) := fun x => {a | ∃ y ∈ K x,
    fderiv ℝ (fun w => ⟪a, P x w⟫) y = 0 ∧
      ∃ u, u ≠ 0 ∧ ∀ v, fderiv ℝ (fderiv ℝ fun w => ⟪a, P x w⟫) y u v = 0}
  have hB : ∀ s : Finset S,
      IsClosed ({0} ∪ ⋃ x ∈ s, B x) ∧ interior ({0} ∪ ⋃ x ∈ s, B x) = ∅ := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s _ ih =>
      obtain ⟨h1, h2⟩ := isClosed_and_interior_degenerate (hP x).isOpen (hP x).contDiffOn (hPk x)
        (hK x) (hKU x)
      rw [Finset.set_biUnion_insert, union_left_comm]
      exact ⟨h1.union ih.1, (interior_union_isClosed_of_interior_empty h1 ih.2).trans h2⟩
  obtain ⟨a, ha⟩ : ∃ a, a ∉ {0} ∪ ⋃ x ∈ t, B x := by
    by_contra! h
    have := (hB t).2
    rw [eq_univ_of_forall h, interior_univ] at this
    exact univ_nonempty.ne_empty this
  simp only [mem_union, mem_singleton_iff, mem_iUnion₂, not_or, not_exists] at ha
  refine ⟨a, ha.1, fun z hz => ?_⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht hz)
  obtain ⟨y, hy, hyz⟩ := hcov x ⟨hzx, hz⟩
  refine ⟨P x, U x, y, hP x, hKU x hy, hyz, or_iff_not_imp_left.2 fun h0 => ⟨not_not.1 h0,
    fun u hu => ?_⟩⟩
  by_contra! hv
  exact ha.2 x hx ⟨y, hy, not_not.1 h0, u, hu, hv⟩

/-- **Morse position.**  A diffeomorphism of space carries a compact smooth surface to one in
Morse position. -/
theorem IsSmoothSurface.exists_morsePosition (hS : IsSmoothSurface S) (hc : IsCompact S) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
      (C : Finset (EuclideanSpace ℝ (Fin 3))), IsMorsePosition (Ψ '' S) C := by
  classical
  obtain ⟨a, ha, hloc⟩ := hS.exists_linearHeight hc
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! h
    exact ha (by ext i; simpa using h i)
  -- the linear change of coordinates
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ p, L₀ p = !₂[⟪a, p⟫, p (k.succAbove 0), p (k.succAbove 1)] :=
    ⟨((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] _).comp
      (ContinuousLinearMap.pi ![innerSL ℝ a, EuclideanSpace.proj (k.succAbove 0),
        EuclideanSpace.proj (k.succAbove 1)]), fun p => by ext i; fin_cases i <;> simp⟩
  have hinj : Injective L₀ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h := fun i => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hp
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp [hL₀] at h0 h1 h2
    rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ k, Fin.sum_univ_two, h1, h2] at h0
    simp [hk] at h0
    ext j
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
    · simpa using h0
    · fin_cases i
      exacts [h1, h2]
  set L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo L₀.toLinearMap hinj).toContinuousLinearEquiv
  set Λ := L.toDiffeomorph
  have hΛ0 : ∀ p, Λ p 0 = ⟪a, p⟫ := fun p => by
    show L₀ p 0 = _
    simp [hL₀]
  set S₁ := Λ '' S
  have hloc₁ : ∀ x ∈ S₁, ∃ P U y, IsSurfaceParam S₁ P U ∧ y ∈ U ∧ P y = x ∧
      (fderiv ℝ (fun w => P w 0) y ≠ 0 ∨ fderiv ℝ (fun w => P w 0) y = 0 ∧
        ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ fun w => P w 0) y u v ≠ 0) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨P, U, y, hP, hy, hyx, h⟩ := hloc x hx
    refine ⟨Λ ∘ P, U, y, hP.image Λ, hy, congrArg Λ hyx, ?_⟩
    simpa only [comp_apply, hΛ0] using h
  -- the critical points are finite in number
  set Z : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ S₁ | ¬ IsHeightRegular S₁ x}
  have hlocal : ∀ x ∈ S₁, ∃ V, IsOpen V ∧ x ∈ V ∧ Z ∩ V ⊆ {x} := by
    intro x hx
    obtain ⟨P, U, y, hP, hy, rfl, h⟩ := hloc₁ x hx
    have hev : ∀ᶠ w in 𝓝 y, w ≠ y → IsHeightRegular S₁ (P w) := by
      rcases h with h | ⟨h0, h2⟩
      · have hg : ContDiffOn ℝ ∞ (fun w => P w 0) U :=
          (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
            hP.contDiffOn
        filter_upwards [((hg.continuousOn_fderiv_of_isOpen hP.isOpen (by simp)).continuousAt
          (hP.isOpen.mem_nhds hy)).eventually_ne h, hP.isOpen.mem_nhds hy] with w hw hwU _
        exact hP.isHeightRegular hwU hw
      · exact (hP.hasTwoPieces hy h0 h2).2
    obtain ⟨W, hW, hWo, hyW⟩ := _root_.eventually_nhds_iff.1 (hev.and (hP.isOpen.mem_nhds hy))
    obtain ⟨V, hV, hVW⟩ := hP.exists_image_eq_of_subset hWo fun w hw => (hW w hw).2
    refine ⟨V, hV, (hVW.subset (mem_image_of_mem P hyW)).1, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hVW.superset ⟨hz.2, hz.1.1⟩
    by_contra hne
    exact hz.1.2 ((hW w hw).1 fun h => hne (h ▸ rfl))
  choose! V hV hxV hZV using hlocal
  have hc₁ : IsCompact S₁ := hc.image Λ.continuous
  obtain ⟨t, htS, htc⟩ := hc₁.elim_nhds_subcover V fun x hx => (hV x hx).mem_nhds (hxV x hx)
  have hZfin : Z.Finite := t.finite_toSet.subset fun z hz => by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (htc hz.1)
    rw [mem_singleton_iff.1 (hZV x (htS x hx) ⟨hz, hzx⟩)]
    exact hx
  set C := hZfin.toFinset
  have hCmem : ∀ {x}, x ∈ C ↔ x ∈ S₁ ∧ ¬ IsHeightRegular S₁ x := fun {x} => hZfin.mem_toFinset
  -- the shear
  set Q : Finset ℂ := C.image Knot.planeCoord
  obtain ⟨r, hr, hsep⟩ : ∃ r > 0, ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → r ≤ dist p q := by
    rcases (Q.offDiag).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp q hq hpq => absurd
        (show (p, q) ∈ Q.offDiag from Finset.mem_offDiag.2 ⟨hp, hq, hpq⟩)
        (he ▸ Finset.notMem_empty _)⟩
    · obtain ⟨pq, hpq, hmin⟩ := Q.offDiag.exists_min_image (fun z => dist z.1 z.2) hne
      exact ⟨dist pq.1 pq.2, dist_pos.2 (Finset.mem_offDiag.1 hpq).2.2, fun p hp q hq hpq' =>
        hmin (p, q) (Finset.mem_offDiag.2 ⟨hp, hq, hpq'⟩)⟩
  let χ : ∀ q : ℂ, ContDiffBump q := fun q => ⟨r / 4, r / 2, by linarith, by linarith⟩
  set n : Q → ℝ := fun q => (Q.equivFin q : ℕ)
  set ψ : ℂ → ℝ := fun w => ∑ q : Q, n q * χ q w with hψdef
  have hψ : ContDiff ℝ ∞ ψ := ContDiff.sum fun q _ => contDiff_const.mul (χ q).contDiff
  have hψQ : ∀ q : Q, ∀ w ∈ ball (q : ℂ) (r / 4), ψ w = n q := fun q w hw => by
    simp only [hψdef]
    rw [Finset.sum_eq_single q (fun p _ hpq => ?_) fun h => absurd (Finset.mem_univ q) h,
      (χ q).one_of_mem_closedBall (ball_subset_closedBall hw), mul_one]
    refine mul_eq_zero_of_right _ ((χ p).zero_of_le_dist ?_)
    have h1 := hsep p p.2 q q.2 fun h => hpq (Subtype.ext h)
    have h2 := dist_triangle (p : ℂ) w q
    rw [dist_comm (p : ℂ) w] at h2
    rw [mem_ball] at hw
    show r / 2 ≤ dist w p
    linarith
  set φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => ψ (Knot.planeCoord p)
  have hpc : ContDiff ℝ ∞ Knot.planeCoord := by
    have he : Knot.planeCoord = fun p : EuclideanSpace ℝ (Fin 3) =>
        Complex.equivRealProdCLM.symm ((EuclideanSpace.proj (1 : Fin 3) : _ →L[ℝ] ℝ) p,
          (EuclideanSpace.proj (2 : Fin 3) : _ →L[ℝ] ℝ) p) :=
      funext fun p => Complex.ext (by simp [Knot.planeCoord]) (by simp [Knot.planeCoord])
    rw [he]
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.prodMk
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)
  have hφ : ContDiff ℝ ∞ φ := hψ.comp hpc
  have hpc0 : ∀ p (s : ℝ), Knot.planeCoord (p + s • EuclideanSpace.single 0 1) = Knot.planeCoord p :=
    fun p s => Complex.ext (by simp [Knot.planeCoord]) (by simp [Knot.planeCoord])
  -- regularity of the sheared height persists for small shears
  have hkeep : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ S₁, x ∈ S₁ → x ∉ C → ∃ P U y, IsSurfaceParam S₁ P U ∧
      y ∈ U ∧ P y = x ∧ fderiv ℝ (fun w => P w 0 + ε * φ (P w)) y ≠ 0 := by
    refine hc₁.eventually_forall_of_forall_eventually fun x hx => ?_
    by_cases hxC : x ∈ C
    · set N := Knot.planeCoord ⁻¹' ball (Knot.planeCoord x) (r / 4)
      have hN : IsOpen N := isOpen_ball.preimage hpc.continuous
      refine eventually_of_mem (prod_mem_nhds univ_mem (hN.mem_nhds
        (mem_preimage.2 (mem_ball_self (by linarith))))) ?_
      rintro ⟨ε, x'⟩ ⟨-, hx'N⟩ hx'S hx'C
      obtain ⟨P, U, y, hP, hy, rfl, -⟩ := hloc₁ x' hx'S
      have hreg : IsHeightRegular S₁ (P y) := by
        by_contra h
        exact hx'C (hCmem.2 ⟨hx'S, h⟩)
      refine ⟨P, U, y, hP, hy, rfl, ?_⟩
      have hev : (fun w => P w 0 + ε * φ (P w)) =ᶠ[𝓝 y]
          fun w => P w 0 + ε * n ⟨_, Finset.mem_image_of_mem _ hxC⟩ := by
        filter_upwards [(hP.contDiffOn.contDiffAt (hP.isOpen.mem_nhds hy)).continuousAt
          |>.preimage_mem_nhds (hN.mem_nhds hx'N)] with w hw
        rw [show φ (P w) = n ⟨_, Finset.mem_image_of_mem _ hxC⟩ from hψQ _ _ hw]
      rw [hev.fderiv_eq, fderiv_add_const]
      exact hreg.fderiv_ne_zero hP hy
    · obtain ⟨P, U, y, hP, hy, rfl, -⟩ := hloc₁ x hx
      have hreg : IsHeightRegular S₁ (P y) := by
        by_contra h
        exact hxC (hCmem.2 ⟨hx, h⟩)
      obtain ⟨ρ, hρ, hρP⟩ := hP.exists_leftInverse
      obtain ⟨V', hV', hVU⟩ := hP.exists_image_eq
      set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => P w 0
      set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => φ (P w)
      have hg : ContDiffOn ℝ ∞ g U :=
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
          hP.contDiffOn
      have hf : ContDiffOn ℝ ∞ f U := hφ.comp_contDiffOn hP.contDiffOn
      set D : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        fun z => fderiv ℝ g (ρ z.2) + z.1 • fderiv ℝ f (ρ z.2)
      have hρy : ρ (P y) = y := hρP y hy
      have hD : ContinuousAt D (0, P y) := by
        have h2 : ContinuousAt (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => ρ z.2) (0, P y) :=
          (hρ.continuous.comp continuous_snd).continuousAt
        have hgc := (hg.continuousOn_fderiv_of_isOpen hP.isOpen (by simp)).continuousAt
          (hP.isOpen.mem_nhds hy)
        have hfc := (hf.continuousOn_fderiv_of_isOpen hP.isOpen (by simp)).continuousAt
          (hP.isOpen.mem_nhds hy)
        exact (hgc.comp_of_eq h2 hρy).add (continuousAt_fst.smul (hfc.comp_of_eq h2 hρy))
      have hD0 : D (0, P y) ≠ 0 := by
        simpa [D, hρy] using hreg.fderiv_ne_zero hP hy
      filter_upwards [hD.eventually_ne hD0, (continuous_snd.tendsto (0, P y)).eventually
        (hV'.mem_nhds (hVU.subset (mem_image_of_mem P hy)).1)] with z hz hzV hzS _
      obtain ⟨w, hw, hwz⟩ := hVU.superset ⟨hzV, hzS⟩
      refine ⟨P, U, w, hP, hw, hwz, ?_⟩
      simp only [D, ← hwz, hρP w hw] at hz
      have hgd := (hg.contDiffAt (hP.isOpen.mem_nhds hw)).differentiableAt (by simp)
      have hfd := (hf.contDiffAt (hP.isOpen.mem_nhds hw)).differentiableAt (by simp)
      rwa [show (fun w => P w 0 + z.1 * φ (P w)) = fun w => g w + z.1 • f w from rfl,
        fderiv_fun_add hgd (hfd.fun_const_smul z.1), fderiv_fun_const_smul hfd]
  -- small shears separate the critical heights
  have hdist : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ p ∈ C ×ˢ C, p.1 ≠ p.2 →
      p.1 0 + ε * φ p.1 ≠ p.2 0 + ε * φ p.2 := by
    refine (Filter.eventually_all_finset _).2 fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    by_cases h0 : p.1 0 = p.2 0
    · filter_upwards [eventually_mem_nhdsWithin] with ε hε hne heq
      have hpc' : Knot.planeCoord p.1 ≠ Knot.planeCoord p.2 := fun h => hne (by
        rw [← Knot.levelPoint_planeCoord p.1, ← Knot.levelPoint_planeCoord p.2, h, h0])
      have hn : ∀ c, ∀ hc : c ∈ C, φ c = n ⟨_, Finset.mem_image_of_mem _ hc⟩ := fun c hc =>
        hψQ ⟨_, Finset.mem_image_of_mem _ hc⟩ _ (mem_ball_self (by linarith))
      rw [h0, add_right_inj] at heq
      have := mul_left_cancel₀ (show ε ≠ 0 from hε) heq
      rw [hn _ hp1, hn _ hp2] at this
      simp only [n, Nat.cast_inj] at this
      exact hpc' (congrArg Subtype.val (Q.equivFin.injective (Fin.ext this)))
    · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      have hc' : Continuous fun ε : ℝ => p.1 0 + ε * φ p.1 - (p.2 0 + ε * φ p.2) := by fun_prop
      filter_upwards [(hc'.tendsto 0).eventually (isOpen_compl_singleton.mem_nhds
        (show p.1 0 + 0 * φ p.1 - (p.2 0 + 0 * φ p.2) ≠ 0 by simpa [sub_eq_zero] using h0))]
        with ε hε _ heq
      exact hε (sub_eq_zero.2 heq)
  obtain ⟨ε, hkeep, hdist⟩ := ((hkeep.filter_mono nhdsWithin_le_nhds).and hdist).exists
  have hφinv : ∀ p (s : ℝ), φ (p + s • EuclideanSpace.single 0 1) = φ p := fun p s => by
    simp only [φ, hpc0]
  have hsm : ∀ s : ℝ, ContMDiff (𝓡 3) (𝓡 3) ∞
      fun p => p + (s * φ p) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := fun s =>
    (contDiff_id.add ((contDiff_const.mul hφ).smul contDiff_const)).contMDiff
  let Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => p + (ε * φ p) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      invFun := fun p => p + (-ε * φ p) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      left_inv := fun p => by simp only [hφinv, add_assoc, ← add_smul]; simp
      right_inv := fun p => by simp only [hφinv, add_assoc, ← add_smul]; simp
      contMDiff_toFun := hsm ε
      contMDiff_invFun := hsm (-ε) }
  have hΨ0 : ∀ p, Ψ p 0 = p 0 + ε * φ p := fun p => by
    show (p + (ε * φ p) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = _
    simp
  have himg : Ψ '' S₁ = (Λ.trans Ψ) '' S := by
    simp only [S₁, image_image]
    rfl
  refine ⟨Λ.trans Ψ, C.image Ψ, ?_⟩
  rw [← himg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    exact image_mono fun x hx => (hCmem.1 hx).1
  · rintro _ ⟨x, hx, rfl⟩ hxC
    obtain ⟨P, U, y, hP, hy, rfl, h⟩ := hkeep x hx hx fun h => hxC (Finset.mem_image_of_mem _ h)
    exact (hP.image Ψ).isHeightRegular hy (by simpa only [comp_apply, hΨ0] using h)
  · intro x hx hxC
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hxC
    obtain ⟨P, U, y, hP, hy, rfl, h⟩ := hloc₁ c (hCmem.1 hc).1
    obtain ⟨h0, h2⟩ := h.resolve_left fun h => (hCmem.1 hc).2 (hP.isHeightRegular hy h)
    have hev : (fun w => (Ψ ∘ P) w 0) =ᶠ[𝓝 y]
        fun w => P w 0 + ε * n ⟨_, Finset.mem_image_of_mem _ hc⟩ := by
      have hN : IsOpen (Knot.planeCoord ⁻¹' ball (Knot.planeCoord (P y)) (r / 4)) :=
        isOpen_ball.preimage hpc.continuous
      filter_upwards [(hP.contDiffOn.contDiffAt (hP.isOpen.mem_nhds hy)).continuousAt
        |>.preimage_mem_nhds (hN.mem_nhds
          (mem_preimage.2 (mem_ball_self (by linarith))))] with w hw
      rw [comp_apply, hΨ0, show φ (P w) = n ⟨_, Finset.mem_image_of_mem _ hc⟩ from hψQ _ _ hw]
    refine ((hP.image Ψ).hasTwoPieces hy ?_ ?_).1
    · rw [hev.fderiv_eq, fderiv_add_const, h0]
    · intro u hu
      rw [hev.fderiv.fderiv_eq, show (fderiv ℝ fun w => P w 0 +
        ε * n ⟨_, Finset.mem_image_of_mem _ hc⟩) = fderiv ℝ fun w => P w 0 from
          funext fun w => fderiv_add_const _]
      exact h2 u hu
  · rintro _ hx₁ _ hx₂ heq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx₁)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx₂)
    by_contra hne
    refine hdist (c, d) (Finset.mem_product.2 ⟨hc, hd⟩) (fun h => hne (congrArg Ψ h)) ?_
    simpa only [hΨ0] using heq

end Manifold3
