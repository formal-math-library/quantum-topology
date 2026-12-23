/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndNormal.Vertical
import Canon.Lemmas.Skein.IntervalCollapse.Basic
import Canon.Lemmas.Skein.MarkedLinkMap
import Canon.Lemmas.Skein.MullerPosition.EndDirections
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.ThinIsotopic

/-!
# Tangles slide their ends into the points of a collapse

For a collapse `Φ` of the marked set `P` to `P₀` every `P₀`-tangle is a `P`-tangle, and every
`P`-tangle is isotopic to one of these: its ends are made transverse to the boundary, and then
the maps `Φ u × id` move it.

## Main results

* `Skein.IsTangleParam.of_subset_of_separated`: a tangle with ends over `X` has ends over a
  larger set whose components separate the points of `X`.
* `Skein.IsIntervalCollapse.isTangleGermFamily`: the moved germ.
* `Skein.IsIntervalCollapse.exists_isotopicB`: every `P`-tangle is isotopic to a `P₀`-tangle.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein.KRel

noncomputable section

namespace Skein

/-- A boundary tangle with end locus `X` is one with end locus `Y ⊇ X` when no component of `Y`
contains two points of `X`. -/
theorem IsTangleParam.of_subset_of_separated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {X Y : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (hXY : X ⊆ Y)
    (hsep : ∀ p ∈ X, ∀ q ∈ X, q ∈ connectedComponentIn Y p → q = p) :
    IsTangleParam I Y c a := by
  refine ⟨h.1, fun j t ht s hs => ⟨hXY (h.2.1 j t ht s hs).1, (h.2.1 j t ht s hs).2⟩, h.2.2.1,
    fun p hp q hq hpb hqb hcc he => h.2.2.2 p hp q hq hpb hqb ?_ he⟩
  obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hpb
  obtain ⟨j', t', ht', s', hs', rfl⟩ := h.exists_end_of_mem_boundary hq hqb
  have hq' := (h.2.1 j' t' ht' s' hs').1
  rw [hsep _ (h.2.1 j t ht s hs).1 _ hq' (hcc ▸ mem_connectedComponentIn (hXY hq'))]

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P P₀ : Set S} {Φ : ℝ → S → S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

namespace IsIntervalCollapse

variable (h : IsIntervalCollapse o P P₀ Φ)
include h

omit [T2Space S] in
/-- The thickened maps of a collapse have injective differential off the marked set. -/
theorem injective_mfderiv_prodMap (u : ℝ) {p : S × ℝ} (hp : p.1 ∉ P) :
    Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map (Φ u) (id : ℝ → ℝ)) p) := by
  refine injective_mfderiv_prodMap_id_real ((h.contMDiff_left u).mdifferentiableAt (by simp)) ?_
  obtain ⟨A, hA, -⟩ := h.preservesAt u p.1 hp
  exact (funext hA : ⇑A = _) ▸ A.injective

omit [T2Space S] in
/-- A point of the interior is not marked. -/
theorem notMem_of_notMem_boundary {x : S} (hx : x ∉ (𝓡∂ 2).boundary S) : x ∉ P :=
  fun hP => hx (h.subset_boundary hP)

omit [T2Space S] in
/-- The thickened maps of a collapse keep the boundary. -/
theorem prodMap_mem_boundary_iff (u : ℝ) (p : S × ℝ) :
    Prod.map (Φ u) (id : ℝ → ℝ) p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
  prodMap_id_real_mem_boundary_iff (h.mem_boundary_iff u)

omit [T2Space S] in
/-- **The moved germ.**  A germ of a `P`-tangle with transverse ends stays one under the thickened
maps of a collapse. -/
theorem isTangleGerm (hg : IsTangleGerm (𝓡∂ 2) P c a) (htr : IsTransverseEnds a) (u : ℝ) :
    IsTangleGerm (𝓡∂ 2) P (fun i => Prod.map (Φ u) (id : ℝ → ℝ) ∘ c i)
      (fun j => Prod.map (Φ u) (id : ℝ → ℝ) ∘ a j) := by
  set F : S × ℝ → S × ℝ := Prod.map (Φ u) id with hF
  have hFs : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ F :=
    (h.contMDiff_left u).prodMap contMDiff_id
  have hint : ∀ {x : S × ℝ}, x ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → x.1 ∉ P :=
    fun hx => h.notMem_of_notMem_boundary fun hb =>
      hx (TangleStack.mem_boundary_prod_real_iff.2 hb)
  have hcint : ∀ i s, (c i (s, 0)) ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun i s hb => by
    rw [← ModelWithCorners.compl_interior] at hb
    exact hb (hg.closed.2.2.2.2 i s)
  have hinj : ∀ {x y : S × ℝ}, x ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      y ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → F x = F y → x = y := fun hx hy he =>
    Prod.ext (h.injOn u (hint hx) (hint hy) (congrArg Prod.fst he)) (congrArg Prod.snd he :)
  have hbd : ∀ {x y : S × ℝ}, F x = F y → (x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      y ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) := fun he => by
    rw [← h.prodMap_mem_boundary_iff u, ← hF, he, hF, h.prodMap_mem_boundary_iff u]
  have hheight : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn P (Φ u (a j (t, 0)).1) =
        connectedComponentIn P (Φ u (a j' (t', 0)).1) →
      (a j (t, 0)).2 = (a j' (t', 0)).2 → j = j' ∧ t = t' := fun j j' t ht t' ht' hcc he => by
    refine hg.end_height j j' t ht t' ht' ?_ he
    rw [connectedComponentIn_eq (h.mapsTo_component u _ (hg.end_vertical j t ht 0).2),
      connectedComponentIn_eq (h.mapsTo_component u _ (hg.end_vertical j' t' ht' 0).2), hcc]
  refine ⟨⟨fun i => hFs.comp (hg.closed.1 i), fun i s t => congrArg F (hg.closed.2.1 i s t),
      fun i s => ?_, fun i i' s s' he => hg.closed.2.2.2.1 i i' s s'
        (hinj (hcint i s) (hcint i' s') he), fun i s => ?_⟩,
    fun j => hFs.comp_contMDiffOn (hg.contMDiffOn j), fun j t ht => ?_, fun j j' t ht t' ht' he => ?_,
    fun i s j t ht he => ?_, fun j t ht s => (h.prodMap_mem_boundary_iff u _).trans
      (hg.mem_boundary_iff j t ht s),
    fun j t ht s => ⟨congrArg (Φ u) (hg.end_vertical j t ht s).1,
      h.mapsTo u (hg.end_vertical j t ht s).2⟩,
    fun j t ht => hg.end_upward j t ht, hheight⟩
  · rw [mfderiv_comp _ (hFs.mdifferentiableAt (by simp))
      ((hg.closed.1 i).mdifferentiableAt (by simp))]
    exact (h.injective_mfderiv_prodMap u (hint (hcint i s))).comp (hg.closed.2.2.1 i s)
  · have : F (c i (s, 0)) ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun hb =>
      hcint i s ((h.prodMap_mem_boundary_iff u _).1 hb)
    rw [← ModelWithCorners.compl_interior] at this
    exact not_not.1 this
  · have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j)
        (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) :=
      (hg.contMDiffOn j _ ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp)
    have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) :=
      ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).uniqueMDiffOn (t, 0)
        ⟨ht, mem_univ _⟩
    rw [mfderiv_comp_mfderivWithin _ (hFs.mdifferentiableAt (by simp)) hd huniq]
    by_cases hb : a j (t, 0) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)
    swap
    · exact (h.injective_mfderiv_prodMap u (hint hb)).comp (hg.injective_mfderivWithin j t ht)
    have ht01 : t ∈ ({0, 1} : Set ℝ) := (hg.mem_boundary_iff j t ht 0).1 hb
    obtain ⟨b, rfl⟩ : ∃ b : Bool, fromEnd b 0 = t := by
      rcases ht01 with h0 | h1
      · exact ⟨false, by simp [h0]⟩
      · exact ⟨true, by simp [mem_singleton_iff.1 h1]⟩
    set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ)
        (fromEnd b 0, 0) with hL
    set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (Φ u) (a j (fromEnd b 0, 0)).1 with hD
    have hDF : ∀ x : EuclideanSpace ℝ (Fin 2) × ℝ,
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F (a j (fromEnd b 0, 0)) x =
          (D x.1, x.2) := fun x => by
      rw [hF, mfderiv_prodMap ((h.contMDiff_left u).mdifferentiableAt (by simp))
        mdifferentiableAt_id, mfderiv_id]
      rfl
    -- the differential of the band in the directions of the band
    obtain ⟨σ, hσ, hder⟩ := exists_hasDerivAt_fromEnd b
    have hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun τ : ℝ => (fromEnd b τ, (0 : ℝ)))
        (Icc (0 : ℝ) 1) 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((σ, 0) : ℝ × ℝ)) :=
      ((hder 0).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have hc := HasMFDerivWithinAt.comp (f := fun τ : ℝ => (fromEnd b τ, (0 : ℝ))) (0 : ℝ)
      hd.hasMFDerivWithinAt hγ fun τ hτ => ⟨fromEnd_mem_Icc b hτ, mem_univ _⟩
    have hvel : endVelocity a j b = (L (σ, 0)).1 := by
      have e := ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
        (a j (fromEnd b 0, 0))).comp_hasMFDerivWithinAt (0 : ℝ) hc).mfderivWithin
        ((uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).uniqueMDiffWithinAt)
      refine (DFunLike.congr_fun e (1 : ℝ)).trans ?_
      show (L ((1 : ℝ) • ((σ, 0) : ℝ × ℝ))).1 = (L (σ, 0)).1
      rw [one_smul]
    have h01 : (L (0, 1)).1 = 0 :=
      fst_mfderivWithin_eq_zero_of_forall_fst_eq ht hd fun s => (hg.end_vertical j _ ht01 s).1
    have hDv : D (L (σ, 0)).1 ≠ 0 := by
      intro hz
      have := h.transverse u _ (h.subset_boundary (hg.end_vertical j _ ht01 0).2) _
        (hvel ▸ htr.transverse j b)
      exact this (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hz)
    refine (injective_iff_map_eq_zero (_ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)).2
      fun v hv => ?_
    replace hv : ((D (L v).1, (L v).2) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0 :=
      (hDF (L v)).symm.trans hv
    have hv1 : D (L v).1 = 0 := congrArg Prod.fst hv
    have hv2 : (L v).2 = 0 := congrArg Prod.snd hv
    have hv1' : v.1 = 0 := by
      by_contra hne
      refine hDv ?_
      have e : ((σ, 0) : ℝ × ℝ) = (σ / v.1) • v - (σ / v.1 * v.2) • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp [div_mul_cancel₀ _ hne]
      rw [e, map_sub, map_smul, map_smul, Prod.fst_sub, Prod.smul_fst, Prod.smul_fst, h01,
        smul_zero, sub_zero, map_smul, hv1, smul_zero]
    have hLv : L v = 0 := by
      have e : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [hv1']) (by simp)
      refine Prod.ext ?_ hv2
      rw [e, map_smul, Prod.smul_fst, h01, smul_zero, Prod.fst_zero]
    exact hg.injective_mfderivWithin j _ ht (hLv.trans L.map_zero.symm)
  · by_cases hb : a j (t, 0) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)
    · have hb' := (hbd he).1 hb
      exact hheight j j' t ((hg.mem_boundary_iff j t ht 0).1 hb) t'
        ((hg.mem_boundary_iff j' t' ht' 0).1 hb')
        (congrArg (connectedComponentIn P) (congrArg Prod.fst he :)) (congrArg Prod.snd he :)
    · exact hg.arc_injective j j' t ht t' ht' (hinj hb (fun h' => hb ((hbd he).2 h')) he)
  · exact hg.closed_ne_arc i s j t ht
      (hinj (hcint i s) (fun h' => hcint i s ((hbd he).2 h')) he)

omit [T2Space S] in
/-- The family of moved germs. -/
theorem isTangleGermFamily (hg : IsTangleGerm (𝓡∂ 2) P c a) (htr : IsTransverseEnds a) :
    IsTangleGermFamily (𝓡∂ 2) P (fun u i => Prod.map (Φ u) (id : ℝ → ℝ) ∘ c i)
      (fun u j => Prod.map (Φ u) (id : ℝ → ℝ) ∘ a j) := by
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × (S × ℝ) => (Φ q.1 q.2.1, q.2.2) :=
    (h.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℝ × ℝ => q.1 :=
    contDiff_fst.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ => q.2 :=
    contDiff_snd.contMDiff
  exact ⟨fun i => hF.comp (h1.prodMk ((hg.closed.1 i).comp h2)),
    fun j => hF.comp_contMDiffOn
      (h1.contMDiffOn.prodMk ((hg.contMDiffOn j).comp h2.contMDiffOn fun q hq => hq.2)),
    fun u _ => h.isTangleGerm hg htr u⟩

/-- **Every tangle slides its ends into the points.**  A `P`-tangle is isotopic to a
`P₀`-tangle, read as a `P`-tangle. -/
theorem exists_isotopicB {L : Type*} (T : StatedTangle (𝓡∂ 2) P L) :
    ∃ (T₀ : StatedTangle (𝓡∂ 2) P₀ L) (hT₀ : IsStatedTangle (𝓡∂ 2) P L T₀.1.1 T₀.1.2),
      T.IsotopicB ⟨T₀.1, hT₀⟩ := by
  obtain ⟨n, m, c, a, σ, hg, hT⟩ := T.exists_isTangleGerm
  obtain ⟨c', a', -, hg', -, -, -, htr, hiso⟩ :=
    hg.exists_thinIsotopic_transverseEnds h.subset_boundary L
  have hfam := h.isTangleGermFamily hg' htr
  have hF0 : Prod.map (Φ 0) (id : ℝ → ℝ) = id :=
    funext fun x => Prod.ext (h.map_zero x.1) rfl
  have hiso₂ := hfam.thinIsotopic (L := L)
  simp only [hF0, id_comp] at hiso₂
  obtain ⟨w₀, hw₀, hiso⟩ := hiso.trans hg' hiso₂
  have hg₁ : IsTangleGerm (𝓡∂ 2) P₀ (fun i => Prod.map (Φ 1) (id : ℝ → ℝ) ∘ c' i)
      (fun j => Prod.map (Φ 1) (id : ℝ → ℝ) ∘ a' j) :=
    { h.isTangleGerm hg' htr 1 with
      end_vertical := fun j t ht s => ⟨((h.isTangleGerm hg' htr 1).end_vertical j t ht s).1,
        h.map_one_mem _ (hg'.end_vertical j t ht 0).2⟩
      end_height := fun j j' t ht t' ht' hcc he => by
        have hmem : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), Φ 1 (a' j (t, 0)).1 ∈ P₀ := fun j t ht =>
          h.map_one_mem _ (hg'.end_vertical j t ht 0).2
        refine (h.isTangleGerm hg' htr 1).end_height j j' t ht t' ht' ?_ he
        exact (connectedComponentIn_eq (connectedComponentIn_mono _ h.subset
          (hcc ▸ mem_connectedComponentIn (hmem j t ht)))).symm }
  obtain ⟨ε, hε, hε'⟩ := hg₁.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  set w := min w₀ (min ε (1 / 2)) with hw
  have hw0 : 0 < w := lt_min hw₀ (lt_min hε (by norm_num))
  have hP₀ := hε' 0 (left_mem_Icc.2 zero_le_one) w hw0 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hp, hTp⟩ := hT w hw0 ((min_le_right _ _).trans (min_le_right _ _))
  have hP := hP₀.of_subset_of_separated h.subset h.eq_of_mem_component
  refine ⟨StatedTangle.ofParam hP₀ σ, ⟨_, _, _, _, σ, hP, rfl, rfl⟩,
    hTp.trans (hiso w hw0 (min_le_left _ _) σ _ ⟨_, _, _, _, _, σ, hP, rfl, rfl⟩ rfl rfl)⟩

end IsIntervalCollapse

end Skein
