/-
Links on a marked surface are homotopic when the official links are.
-/
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.Models

/-!
# Homotopies of links and official homotopies

An official homotopy of links is pushed off the boundary of the surface. The heights of a model of
its first link are carried along, which gives a family of links from a model of the first official
link to a model of the last one. So the links of `Canon.MarkedSurface.Link` are homotopic exactly
when the official links are.

## Main results

* `Published3.Links.MarkedLink.exists_family`: the family of an official homotopy.
* `Published3.Links.MarkedLink.isHomotopic_iff`: the two notions of homotopy agree.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface _root_.Skein.HomotopicMulticurves
open _root_.Skein (MulticurveLink)
open _root_.Skein.MulticurveLink (revParam strandAt)

/-- The plane has dimension two. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {S : Canon.MarkedSurface}

/-- The clock runs through the unit interval: its inverse is continuous. -/
theorem exists_clock_inverse : ∃ r : ℝ → ℝ, Continuous r ∧ r 0 = 0 ∧ r 1 = 1 ∧
    ∀ s ∈ Icc (0 : ℝ) 1, r s ∈ Icc (0 : ℝ) 1 ∧ clock (r s) = s := by
  refine ⟨fun s => Real.arccos (1 - 2 * s) / Real.pi, by fun_prop, by simp, ?_,
    fun s hs => ⟨?_, ?_⟩⟩
  · show Real.arccos (1 - 2 * 1) / Real.pi = 1
    rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num, Real.arccos_neg_one, div_self Real.pi_ne_zero]
  · exact ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
  · rw [clock, mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (by linarith [hs.2])
      (by linarith [hs.1])]
    ring

/-- A smooth family of curves run with the clock. -/
theorem contMDiffOn_comp_clock {a : Bool} {g : ℝ × ℝ → S.carrier}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ g (Icc 0 1 ×ˢ paramDomain a)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p => g (clock p.1, p.2))
      (univ ×ˢ paramDomain a) :=
  hg.comp ((contDiff_clock.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    fun p hp => ⟨clock_mem p.1, hp.2⟩

section Meeting

variable {n : ℕ} {isArc : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
  (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
    (univ ×ˢ paramDomain (isArc i)))
  (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s) {i j : Fin n}
include hΦ hT

/-- **Where two strands meet**, they meet along a path of parameters, over the unit interval of
times. -/
theorem exists_meetingPath {s₁ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) {t u : ℝ}
    (ht : t ∈ paramDomain (isArc i)) (hu : u ∈ paramDomain (isArc j)) (h : Φ i s₁ t = Φ j s₁ u) :
    ∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ γ s₁ = (t, u) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (γ s).1 ∈ paramDomain (isArc i) ∧ (γ s).2 ∈ paramDomain (isArc j) ∧
        Φ i s (γ s).1 = Φ j s (γ s).2 := by
  rcases mem_innerDomain_or_eq_endParam ht with ht' | ⟨hi, a, rfl⟩
  · have hu' : u ∈ innerDomain (isArc j) :=
      (mem_innerDomain_or_eq_endParam hu).resolve_right fun h' =>
        (hT s₁).notMem_marked ht' (h ▸ ((hT s₁).mem_marked_iff hu).2 h')
    by_cases hsame : i = j ∧ ∃ k : ℤ, u = t + k
    · obtain ⟨rfl, k, rfl⟩ := hsame
      refine ⟨fun _ => (t, t + k), continuous_const, rfl, fun s _ => ⟨ht, hu, ?_⟩⟩
      cases hi : isArc i
      · simpa using (((hT s).periodic hi).int_mul k t).symm
      · rw [hi] at ht' hu'
        have h1 : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht'.1, hu'.2]
        have h2 : (((-1) : ℤ) : ℝ) < k := by push_cast; linarith [ht'.2, hu'.1]
        rw [Int.cast_lt] at h1 h2
        obtain rfl : k = 0 := by omega
        simp
    · obtain ⟨γ, hγ, h0, hZ⟩ := exists_crossingPath hΦ hT hs₁ (y := (t, u))
        ⟨ht', hu', h.symm, hsame⟩
      exact ⟨γ, hγ, h0, fun s hs => ⟨innerDomain_subset _ (hZ s hs).1,
        innerDomain_subset _ (hZ s hs).2.1, (hZ s hs).2.2.1.symm⟩⟩
  · obtain ⟨hj, b, rfl⟩ := ((hT s₁).mem_marked_iff hu).1 (h ▸ (hT s₁).end_mem_marked hi a)
    refine ⟨fun _ => (endParam a, endParam b), continuous_const, rfl, fun s _ => ⟨ht, hu, ?_⟩⟩
    show Φ i s (endParam a) = Φ j s (endParam b)
    rw [family_end_eq hΦ hT hi a s s₁, h, family_end_eq hΦ hT hj b s₁ s]

end Meeting

/-- Curves with the same points, one of them perhaps run backwards, are both loops or both arcs. -/
theorem loop_eq_of_toFun_eq {x y : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    {r : Bool} (h : x.toFun = fun t => y.toFun (revParam r t)) : x.loop = y.loop := by
  have h0 : x.toFun 0 = y.toFun (revParam r 0) := congrFun h 0
  have hr : revParam r 0 = 0 ∨ revParam r 0 = 1 := by cases r <;> simp [revParam]
  have harc : ∀ {z : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}, z.loop = false →
      ∀ {t}, (t = 0 ∨ t = 1) → z.toFun t ∈ (S.marked : Set S.carrier) := by
    rintro z hz t (rfl | rfl)
    · exact (z.2.2.2.2.2.1 hz).1
    · exact (z.2.2.2.2.2.1 hz).2
  have hloop : ∀ {z : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}, z.loop = true →
      ∀ t, z.toFun t ∉ (S.marked : Set S.carrier) := fun {z} hz t => z.2.2.2.2.2.2 t (.inl hz)
  cases hx : x.loop <;> cases hy : y.loop
  · rfl
  · exact absurd (h0 ▸ harc hx (.inl rfl)) (hloop hy _)
  · exact absurd (h0.symm ▸ harc hy hr) (hloop hx _)
  · rfl

open Classical in
/-- **The family of an official homotopy**: it leads from a model of the first link to a model of
the last one. -/
theorem exists_family {Q : ℝ → S.carrier → S.carrier} (hQ : IsPush univ Q)
    {X Y : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier)} (h : X.Homotopic Y) :
    ∃ G : LinkFamily S, (∃ f r, IsModel (Q 1) X (G.link 0) f r) ∧
      ∃ f r, IsModel (Q 1) Y (G.link 1) f r := by
  obtain ⟨e, F, rev, hF, hFT, hO⟩ := h
  obtain ⟨K, f, hK⟩ := exists_isModel hQ X
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinj := hQ.injective 1 h1
  have hl : ∀ x s, (F x s).loop = x.1.loop := fun x s =>
    ((hF x).1.1 s).trans (congrArg MarkedCurve.loop (hF x).2.1)
  have hA : ∀ i s, K.isArc i = !(F (f i) s).loop := fun i s => by rw [hl, hK.isArc_eq]
  -- the curves of the homotopy, run with the clock
  let T : ℝ → unitInterval := fun s => ⟨clock s, clock_mem s⟩
  have hT0 : T 0 = 0 := Subtype.ext clock_zero
  have hT1 : T 1 = 1 := Subtype.ext clock_one
  let c : Fin K.numCurves → ℝ → ℝ → S.carrier := fun i s => (F (f i) (T s)).toFun
  have hc : IsRegularFamily S K.isArc c := by
    refine ⟨fun i => ?_, fun s => ?_⟩
    · have h2 := (hF (f i)).1.2.1
      rw [(show MarkedCurve.domain (F (f i) 0).loop = paramDomain (K.isArc i) by
        rw [hA i 0, ← domain_loop]), modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
      refine (contMDiffOn_comp_clock h2).congr fun p _ => ?_
      show (F (f i) (T p.1)).toFun p.2 = (F (f i) (projIcc 0 1 zero_le_one (clock p.1))).toFun p.2
      rw [projIcc_of_mem _ (clock_mem p.1)]
    · obtain ⟨m, hm⟩ := exists_equiv_map fun x => F x (T s)
      have h2 := isRegular_of_members (hFT (T s)) (f.trans m)
      have h3 : (fun i => !((f.trans m) i).1.loop) = K.isArc := funext fun i =>
        (congrArg (fun x => !x.loop) (hm (f i))).trans (hA i _).symm
      have h4 : (fun i => ((f.trans m) i).1.toFun) = fun i => c i s := funext fun i =>
        congrArg MarkedCurve.toFun (hm (f i))
      rwa [h3, h4] at h2
  have hc0 : ∀ i t, c i 0 t = (f i).1.toFun t := fun i t => by
    show (F (f i) (T 0)).toFun t = _
    rw [hT0, (hF (f i)).2.1]
  have hc1 : ∀ i t, c i 1 t = (e (f i)).1.toFun (revParam (rev (f i)) t) := fun i t => by
    show (F (f i) (T 1)).toFun t = _
    rw [hT1, (hF (f i)).2.2]
  -- the family pushed off the boundary
  let Φ : Fin K.numCurves → ℝ → ℝ → S.carrier := fun i s t => Q 1 (c i s t)
  have hΦ := (hQ.isRegularFamily hc (σ := fun _ => 1) contDiff_const fun _ => h1).contMDiffOn
  have hT := fun s => hQ.isTransverseMulticurve h1 (hc.isRegular s) (.inl one_pos)
  have hK0 : ∀ i, ∀ t ∈ paramDomain (K.isArc i), K.curve i t = Φ i 0 t := fun i t ht =>
    (hK.curve_eq i t ht).trans (congrArg (Q 1) (hc0 i t).symm)
  obtain ⟨h, hh, hcmp⟩ := exists_isFamilyHeight hΦ hT K.periodic_height fun i j t u hZ =>
    K.height_ne i j t hZ.1 u hZ.2.1 (((hK0 i t (innerDomain_subset _ hZ.1)).trans
      hZ.2.2.1.symm).trans (hK0 j u (innerDomain_subset _ hZ.2.1)).symm) hZ.2.2.2
  let G := hh.family (fun i => contMDiffOn_comp_clock ((hΦ i).mono (prod_mono (subset_univ _)
    subset_rfl))) fun s => hT (clock s)
  have hcmp' : ∀ i j, ∀ t ∈ paramDomain (K.isArc i), ∀ u ∈ paramDomain (K.isArc j),
      c i 0 t = c j 0 u → (h j 0 u ≤ h i 0 t ↔ X.Over (strandAt (f i) t) (strandAt (f j) u)) :=
    fun i j t ht u hu e => (hcmp i j t ht u hu (congrArg (Q 1) e)).trans
      (hK.height_le_iff i j t ht u hu (by rw [← hc0, ← hc0]; exact e))
  refine ⟨G, ⟨f, fun _ => false, hK.isArc_eq, fun (i : Fin K.numCurves) t _ => ?_,
    fun (i j : Fin K.numCurves) t ht u hu c => hcmp' i j t ht u hu
      ((hc0 i t).trans (Eq.trans c (hc0 j u).symm))⟩, f.trans e, fun i => rev (f i),
    fun (i : Fin K.numCurves) => ?_, fun (i : Fin K.numCurves) t _ => ?_,
    fun (i j : Fin K.numCurves) t ht u hu c => ?_⟩
  · exact congrArg (Q 1) ((congrArg (c i · t) clock_zero).trans (hc0 i t))
  · exact (hA i 1).trans (congrArg Bool.not (loop_eq_of_toFun_eq (hF (f i)).2.2))
  · exact congrArg (Q 1) ((congrArg (c i · t) clock_one).trans (hc1 i t))
  -- the strands which meet at the last time meet along a path
  have c1 : Φ i 1 t = Φ j 1 u :=
    congrArg (Q 1) ((hc1 i t).trans (Eq.trans c (hc1 j u).symm))
  obtain ⟨γ, hγ, hγ1, hm⟩ := exists_meetingPath hΦ hT h1 ht hu c1
  obtain ⟨r, hr, hr0, hr1, hrs⟩ := exists_clock_inverse
  have hcl := contDiff_clock.continuous
  have h2 := height_le_iff G (i := i) (j := j) (t := ⟨fun s => (γ (clock s)).1, by fun_prop⟩)
    (u := ⟨fun s => (γ (clock s)).2, by fun_prop⟩) (fun s => (hm _ (clock_mem s)).1)
    (fun s => (hm _ (clock_mem s)).2.1) fun s => (hm _ (clock_mem s)).2.2
  have h3 := hO (f i) (f j) ⟨fun s => (γ (r s)).1, by fun_prop⟩ ⟨fun s => (γ (r s)).2, by fun_prop⟩
    fun s => by
      obtain ⟨h4, h5⟩ := hrs s s.2
      have h6 : T (r s) = s := Subtype.ext h5
      have h7 : (F (f i) (T (r s))).toFun _ = (F (f j) (T (r s))).toFun _ := hinj (hm _ h4).2.2
      rw [h6] at h7
      have hd : ∀ k : Fin K.numCurves, MarkedCurve.domain (f k).1.loop = paramDomain (K.isArc k) :=
        fun k => (domain_loop _).trans (congrArg paramDomain (hK.isArc_eq k).symm)
      exact ⟨(hd i).ge (hm _ h4).1, (hd j).ge (hm _ h4).2.1, h7⟩
  simp only [ContinuousMap.coe_mk, Icc.coe_zero, Icc.coe_one, clock_zero, clock_one, hr0, hr1,
    hγ1] at h2 h3
  have h0 := hm 0 (left_mem_Icc.2 zero_le_one)
  exact h2.symm.trans ((hcmp' i j _ h0.1 _ h0.2.1 (hinj h0.2.2)).trans h3)

/-- Official links joined by official homotopies have homotopic models. -/
theorem isHomotopic_of_eqvGen {Q : ℝ → S.carrier → S.carrier} (hQ : IsPush univ Q)
    {X Y : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier)}
    (h : Relation.EqvGen MulticurveLink.Homotopic X Y) {K K' : Link S}
    (hK : ∃ f r, IsModel (Q 1) X K f r) (hK' : ∃ f r, IsModel (Q 1) Y K' f r) :
    K.IsHomotopic K' := by
  have hinj := hQ.injective 1 (right_mem_Icc.2 zero_le_one)
  have hsame : ∀ {X K K'}, (∃ f r, IsModel (Q 1) X K f r) → (∃ f r, IsModel (Q 1) X K' f r) →
      K.IsHomotopic K' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => h.isHomotopic hinj h'
  induction h generalizing K K' with
  | rel X Y h =>
    obtain ⟨G, h0, h1⟩ := exists_family hQ h
    exact .trans _ _ _ (hsame hK h0) (.trans _ _ _ (isHomotopic_family G) (hsame h1 hK'))
  | refl X => exact hsame hK hK'
  | symm X Y _ ih => exact .symm _ _ (ih hK' hK)
  | trans X Y Z _ _ ih ih' =>
    obtain ⟨K₁, f, h1⟩ := exists_isModel hQ Y
    exact .trans _ _ _ (ih hK ⟨f, _, h1⟩) (ih' ⟨f, _, h1⟩ hK')

/-- **Homotopy of links is official homotopy.** Two links on a marked surface are homotopic exactly
when official homotopies lead from one to the other. -/
theorem isHomotopic_iff {L L' : Link S} : L.IsHomotopic L' ↔
    Relation.EqvGen _root_.Skein.MulticurveLink.Homotopic (toLink L) (toLink L') := by
  refine ⟨eqvGen_homotopic, fun h => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_isPush S
  obtain ⟨K, hK, f, h1⟩ := exists_isModel_toLink hQ L
  obtain ⟨K', hK', f', h1'⟩ := exists_isModel_toLink hQ L'
  exact .trans _ _ _ hK (.trans _ _ _ (isHomotopic_of_eqvGen hQ h ⟨f, _, h1⟩ ⟨f', _, h1'⟩)
    (.symm _ _ hK'))

end Published3.Links.MarkedLink
