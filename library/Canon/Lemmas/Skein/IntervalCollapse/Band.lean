/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.IntervalCollapse.Algebra

/-!
# Vertical bands with transverse ends under a collapse

A collapse moves a tangle whose bands with ends stand vertically over their cores, leaving the
boundary transversally, through such tangles: no band needs to be thinned.  So the tangle is
isotopic to its image at the end of the collapse, which is a tangle with ends over the points.

## Main results

* `Skein.IsIntervalCollapse.isTangleParam_prodMap`, `Skein.IsIntervalCollapse.isTangleParam_one`.
* `Skein.IsIntervalCollapse.isotopicB_prodMap`.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein.KRel

noncomputable section

namespace Skein.IsIntervalCollapse

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P P₀ : Set S} {Φ : ℝ → S → S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- At an end the differential of a moved vertical band with transverse ends is injective. -/
theorem injective_mfderivWithin_end (h : IsIntervalCollapse o P P₀ Φ)
    (hp : IsTangleParam (𝓡∂ 2) P c a) {j : Fin m}
    (hvert : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 = (a j (t, 0)).1)
    {b : Bool} (htr : endVelocity a j b 0 ≠ 0) (u : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map (Φ u) (id : ℝ → ℝ) ∘ a j) bandRect (fromEnd b 0, s)) := by
  obtain ⟨⟨-, hsm, hder, -, hbd, -⟩, hends, -, -⟩ := hp
  set F : S × ℝ → S × ℝ := Prod.map (Φ u) id with hF
  set t := fromEnd b 0 with ht
  have ht01 : t ∈ ({0, 1} : Set ℝ) := by cases b <;> simp [ht]
  have ht' : t ∈ Icc (0 : ℝ) 1 := fromEnd_mem_Icc b ⟨le_rfl, zero_le_one⟩
  have hps : ((t, s) : ℝ × ℝ) ∈ bandRect := ⟨ht', hs⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hd := (hsm j).mdifferentiableOn (by simp) _ hps
  have hFd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F (a j (t, s)) :=
    ((h.contMDiff_left u).prodMap contMDiff_id).mdifferentiableAt (by simp)
  rw [mfderiv_comp_mfderivWithin _ hFd hd (TangleStack.uniqueMDiffOn_bandRect _ hps)]
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, s) with hL
  -- the shadow is the core read through the first variable
  set γ : ℝ → S := fun τ => (a j (τ, 0)).1 with hγ
  have hγd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t :=
    ((contMDiff_fst.comp_contMDiffOn ((hsm j).comp
      ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn) fun τ hτ => ⟨hτ, h0⟩))
      t ht').mdifferentiableWithinAt (by simp)
  set g : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t with hg
  have hfst : ∀ v, (L v).1 = g v.1 := by
    have e1 := (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (a j (t, s))).comp_hasMFDerivWithinAt
      (t, s) hd.hasMFDerivWithinAt
    have hpr : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) bandRect (t, s)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
      hasFDerivWithinAt_fst.hasMFDerivWithinAt
    have e2 := (HasMFDerivWithinAt.comp (f := (Prod.fst : ℝ × ℝ → ℝ)) (t, s)
      hγd.hasMFDerivWithinAt hpr fun q hq => hq.1).congr_of_eventuallyEq
      (f₁ := Prod.fst ∘ a j)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq => hvert q.1 hq.1 q.2 hq.2)
      (hvert t ht' s hs)
    have e3 := (e1.mfderivWithin (TangleStack.uniqueMDiffOn_bandRect _ hps)).symm.trans
      (e2.mfderivWithin (TangleStack.uniqueMDiffOn_bandRect _ hps))
    exact fun v => DFunLike.congr_fun e3 v
  obtain ⟨σ, hσ, hder'⟩ := exists_hasDerivAt_fromEnd b
  have hvel : endVelocity a j b = σ • g 1 := by
    have hc := HasMFDerivWithinAt.comp (f := fromEnd b) (0 : ℝ) hγd.hasMFDerivWithinAt
      ((hder' 0).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (s := Icc (0 : ℝ) 1))
      fun τ hτ => fromEnd_mem_Icc b hτ
    have e := hc.mfderivWithin
      ((uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).uniqueMDiffWithinAt)
    refine (DFunLike.congr_fun e (1 : ℝ)).trans ?_
    show g ((1 : ℝ) • σ) = σ • g 1
    rw [one_smul, ← map_smul, smul_eq_mul, mul_one]
  have hxb : (a j (t, s)).1 ∈ (𝓡∂ 2).boundary S :=
    TangleStack.mem_boundary_prod_real_iff.1 ((hbd j _ hps).2 ht01)
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (Φ u) (a j (t, s)).1 with hD
  have hDF : ∀ x : EuclideanSpace ℝ (Fin 2) × ℝ,
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F (a j (t, s)) x = (D x.1, x.2) :=
    fun x => by
      rw [hF, mfderiv_prodMap ((h.contMDiff_left u).mdifferentiableAt (by simp))
        mdifferentiableAt_id, mfderiv_id]
      rfl
  have hg0 : g 1 0 ≠ 0 := by
    intro hz
    apply htr
    rw [hvel, PiLp.smul_apply, hz, smul_zero]
  refine (injective_iff_map_eq_zero (_ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)).2
    fun v hv => ?_
  replace hv : ((D (L v).1, (L v).2) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0 :=
    (hDF (L v)).symm.trans hv
  have hv1 : D (L v).1 = 0 := congrArg Prod.fst hv
  have hv2 : (L v).2 = 0 := congrArg Prod.snd hv
  have hv1' : v.1 = 0 := by
    by_contra hne
    refine h.transverse u _ hxb (L v).1 ?_ (congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) hv1)
    rw [hfst, show g v.1 = v.1 • g 1 by rw [← map_smul, smul_eq_mul, mul_one], PiLp.smul_apply,
      smul_eq_mul]
    exact mul_ne_zero hne hg0
  have hLv : L v = 0 := Prod.ext (by rw [hfst, hv1', _root_.map_zero, Prod.fst_zero]) hv2
  exact hder j _ hps (hLv.trans L.map_zero.symm)

variable (h : IsIntervalCollapse o P P₀ Φ) (hp : IsTangleParam (𝓡∂ 2) P c a)
  (hvert : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 = (a j (t, 0)).1)
  (htr : ∀ j b, endVelocity a j b 0 ≠ 0)
include h hp hvert htr

/-- **A collapse keeps vertical bands with transverse ends a tangle.** -/
theorem isTangleParam_prodMap (u : ℝ) :
    IsTangleParam (𝓡∂ 2) P (fun i => Prod.map (Φ u) (id : ℝ → ℝ) ∘ c i)
      (fun j => Prod.map (Φ u) (id : ℝ → ℝ) ∘ a j) := by
  obtain ⟨⟨hc, hsm, hder, hemb, hbd, hdisj⟩, hends, hmono, hheight⟩ := hp
  set F : S × ℝ → S × ℝ := Prod.map (Φ u) id with hF
  have hFs : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ F :=
    (h.contMDiff_left u).prodMap contMDiff_id
  have hint : ∀ {x : S × ℝ}, x ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → x.1 ∉ P :=
    fun hx => h.notMem_of_notMem_boundary fun hb =>
      hx (TangleStack.mem_boundary_prod_real_iff.2 hb)
  have hbdF : ∀ {x y : S × ℝ}, F x = F y → (x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      y ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) := fun he => by
    rw [← h.prodMap_mem_boundary_iff u, ← hF, he, hF, h.prodMap_mem_boundary_iff u]
  have hinj : ∀ {x y : S × ℝ}, x ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → F x = F y → x = y :=
    fun hx he => Prod.ext
      (h.injOn u (hint hx) (hint fun hy => hx ((hbdF he).2 hy)) (congrArg Prod.fst he))
      (congrArg Prod.snd he :)
  have hcint : ∀ x ∈ bandSet c, x ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun x hx hb => by
    rw [← ModelWithCorners.compl_interior] at hb
    obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact hb (hc.2.2.2.2 i s t ht)
  have hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a := ⟨hc, hsm, hder, hemb, hbd, hdisj⟩
  -- two end points with one image have one component and one height
  have hend : ∀ x ∈ bandSystemSet c a, ∀ y ∈ bandSystemSet c a,
      x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → y ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      connectedComponentIn P (Φ u x.1) = connectedComponentIn P (Φ u y.1) → x.2 = y.2 → x = y := by
    intro x hx y hy hxb hyb hcc he
    have htp : IsTangleParam (𝓡∂ 2) P c a := ⟨hsys, hends, hmono, hheight⟩
    obtain ⟨j, t, ht, s, hs, rfl⟩ := htp.exists_end_of_mem_boundary hx hxb
    obtain ⟨j', t', ht', s', hs', rfl⟩ := htp.exists_end_of_mem_boundary hy hyb
    refine hheight _ hx _ hy hxb hyb ?_ he
    rw [connectedComponentIn_eq (h.mapsTo_component u _ (hends j t ht s hs).1),
      connectedComponentIn_eq (h.mapsTo_component u _ (hends j' t' ht' s' hs').1), hcc]
  have hmem : ∀ j, ∀ p ∈ bandRect, a j p ∈ bandSystemSet c a := fun j p hp' =>
    Or.inr (mem_iUnion.2 ⟨j, p, hp', rfl⟩)
  have hFinj : ∀ x ∈ bandSystemSet c a, ∀ y ∈ bandSystemSet c a, F x = F y → x = y := by
    intro x hx y hy he
    by_cases hxb : x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)
    · exact hend x hx y hy hxb ((hbdF he).1 hxb)
        (congrArg (connectedComponentIn P) (congrArg Prod.fst he :)) (congrArg Prod.snd he :)
    · exact hinj hxb he
  refine ⟨⟨?_, fun j => hFs.comp_contMDiffOn (hsm j), fun j p hp' => ?_,
      fun j j' p hp' q hq' he => hemb j j' p hp' q hq' (hFinj _ (hmem j p hp') _ (hmem j' q hq') he),
      fun j p hp' => (h.prodMap_mem_boundary_iff u _).trans (hbd j p hp'), ?_⟩,
    fun j t ht s hs => ⟨h.mapsTo u (hends j t ht s hs).1, congrArg (Φ u) (hends j t ht s hs).2⟩,
    hmono, ?_⟩
  · refine hc.comp_of_injOn hFs (fun x hx y hy => hFinj x (Or.inl hx) y (Or.inl hy))
      (fun x hx => h.injective_mfderiv_prodMap u (hint (hcint x hx))) fun x hx => ?_
    have := mt (h.prodMap_mem_boundary_iff u x).1 (hcint x hx)
    rw [← ModelWithCorners.compl_interior] at this
    exact not_not.1 this
  · by_cases hb : a j p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)
    swap
    · rw [mfderiv_comp_mfderivWithin _ (hFs.mdifferentiableAt (by simp))
        ((hsm j).mdifferentiableOn (by simp) p hp') (TangleStack.uniqueMDiffOn_bandRect p hp')]
      exact (h.injective_mfderiv_prodMap u (hint hb)).comp (hder j p hp')
    obtain ⟨t, s⟩ := p
    obtain ⟨b, rfl⟩ : ∃ b : Bool, fromEnd b 0 = t := by
      rcases (hbd j _ hp').1 hb with h0 | h1
      · exact ⟨false, by simpa using h0.symm⟩
      · exact ⟨true, by simpa using h1.symm⟩
    exact h.injective_mfderivWithin_end ⟨hsys, hends, hmono, hheight⟩ (hvert j) (htr j b) u hp'.2
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact disjoint_left.1 hdisj hx (hFinj y (Or.inr hy) x (Or.inl hx) he ▸ hy)
  · intro x hx y hy hxb hyb hcc he
    rw [TangleStack.bandSystemSet_comp] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    rw [hend x' hx' y' hy' ((h.prodMap_mem_boundary_iff u _).1 hxb)
      ((h.prodMap_mem_boundary_iff u _).1 hyb) hcc he]

/-- **At the end of a collapse the ends are over the points.** -/
theorem isTangleParam_one :
    IsTangleParam (𝓡∂ 2) P₀ (fun i => Prod.map (Φ 1) (id : ℝ → ℝ) ∘ c i)
      (fun j => Prod.map (Φ 1) (id : ℝ → ℝ) ∘ a j) :=
  (h.isTangleParam_prodMap hp hvert htr 1).mono h.subset fun j t ht =>
    h.map_one_mem _ (hp.2.1 j t ht 0 ⟨by norm_num, zero_le_one⟩).1

/-- **The tangle is isotopic to the end of the collapse.** -/
theorem isotopicB_prodMap {L : Type*} {σ : Fin m → Bool → L} {T T' : StatedTangle (𝓡∂ 2) P L}
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (hT' : T'.1 = (bandSystemSet (fun i => Prod.map (Φ 1) (id : ℝ → ℝ) ∘ c i)
        (fun j => Prod.map (Φ 1) (id : ℝ → ℝ) ∘ a j),
      bandEnds (fun j => Prod.map (Φ 1) (id : ℝ → ℝ) ∘ a j) σ)) :
    T.IsotopicB T' := by
  have hF0 : Prod.map (Φ 0) (id : ℝ → ℝ) = id :=
    funext fun x => Prod.ext (h.map_zero x.1) rfl
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × (S × ℝ) => (Φ q.1 q.2.1, q.2.2) :=
    (h.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℝ × ℝ => q.1 :=
    contDiff_fst.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ => q.2 :=
    contDiff_snd.contMDiff
  refine ⟨n, m, fun u i => Prod.map (Φ u) (id : ℝ → ℝ) ∘ c i,
    fun u j => Prod.map (Φ u) (id : ℝ → ℝ) ∘ a j, σ,
    ⟨fun i => hF.comp (h1.prodMk ((hp.1.1.1 i).comp h2)),
      fun j => hF.comp_contMDiffOn
        (h1.contMDiffOn.prodMk ((hp.1.2.1 j).comp h2.contMDiffOn fun q hq => hq.2))⟩,
    fun u _ => h.isTangleParam_prodMap hp hvert htr u, ?_, hT'⟩
  simp only [hF0, id_comp]
  exact hT

end Skein.IsIntervalCollapse
