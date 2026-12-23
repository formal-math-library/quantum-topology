import Canon.Lemmas.Links3.Proofs.Tangle.SlabChart
import Canon.Lemmas.Tangle.RigidCollar
import Canon.Models.TangleStacking.IsotopyInverse

/-!
# Isotopy of tangles in the slab and of oriented tangles in a box

`Canon.Tangle.IsIsotopic` asks for an ambient isotopy of space that fixes every point outside the
open slab. The official isotopy `Published3.OrientedTangle.isotopySetoid` is a smooth family of
tangles in a box with fixed end points, after a rescaling of the box. Under the compression of the
slab to the box the two relations agree.

## Main results

* `Published3.Links.Slab.isIsotopic_iff`: the two isotopy relations agree.
* `Published3.Links.Slab.isIsotopicUnoriented_iff`: so do the relations of isotopy without
  orientation.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Published3.Links.Slab

variable {n m : ℕ}

/-! ### From ambient isotopies to families of tangles -/

/-- The stages of an ambient isotopy that fixes all points outside the open slab, followed by the
compression of space, place the slab in a box. -/
theorem isPlacement_stage (ψ : Canon.AmbientIsotopy)
    (hψ : ∀ t x, x 2 ∉ Ioo (0 : ℝ) 1 → ψ.toFun t x = x) (s : ℝ) :
    IsPlacement n m (max (n : ℝ) m + 1) fun p => chart n m (ψ.toFun s p) where
  contDiff := contDiff_chart.comp (ψ.smooth.comp (contDiff_const.prodMk contDiff_id))
  exists_inverse := by
    refine ⟨fun q => ψ.invFun s (chartInv n m q), fun p => ?_, fun p => ?_⟩
    · simp only [chartInv_chart, ψ.left_inv]
    · have h1 : Differentiable ℝ (ψ.invFun s) :=
        (ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      exact (h1 _).comp _ ((contDiffAt_chartInv (chart_mem_region _)).differentiableAt (by simp))
  mem_openBox p hp := by
    refine isPlacement_chart.mem_openBox _ ?_
    by_contra hcon
    have h1 := congrArg (ψ.invFun s) (hψ s _ hcon)
    rw [ψ.left_inv, ψ.left_inv] at h1
    rw [h1] at hcon
    exact hcon hp
  mem_endLines k := by
    rw [hψ s _ (by rcases k with k | k <;> simp [Canon.tangleBoundaryPoint])]
    exact isPlacement_chart.mem_endLines k

/-- A tangle in a box that belongs to the oriented tangle of `T` is the compressed tangle `T`, with
its components numbered anew. -/
theorem exists_equiv_of_toSigma_eq {T : Canon.Tangle n m} {a c : ℕ} {S : TangleB a c}
    (h : (toOriented T).toSigma = ⟨a, c, S⟩) :
    S.width = max (n : ℝ) m + 1 ∧ S.height = 1 ∧
      ∃ (e : Fin a ≃ Fin T.numArcs) (f : Fin c ≃ Fin T.numCircles),
        (∀ i t, S.arc i t = chart n m (T.arc (e i) t)) ∧
          ∀ j t, S.circle j t = chart n m (T.circle (f j) t) := by
  cases h
  exact ⟨rfl, rfl, Equiv.refl _, Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Isotopic tangles in boxes of the same size with the same set of end points are isotopic with
fixed end points: a rescaling of the box keeps the order of the end points, so it fixes them. -/
theorem fixedEndIsotopic_of_isotopicB {a c : ℕ} {S S' : TangleB a c} (hw : S.width = S'.width)
    (hh : S.height = S'.height) (hr : range S.endPoint = range S'.endPoint)
    (h : S.IsotopicB S') : S.FixedEndIsotopic S' := by
  obtain ⟨S₁, ⟨f, g, hvia⟩, hfix⟩ := h.exists_rescaling
  obtain ⟨σ, hσ⟩ := hfix.exists_perm_endPoint
  have hend : ∀ e : Fin a × Bool,
      S₁.endPoint e = (f (S.endPoint e).1, (S.endPoint e).2.1, g (S.endPoint e).2.2) :=
    fun e => hvia.arc_eq e.1 _
  have hmem : ∀ e, ∃ e', S.endPoint e' = S₁.endPoint e := fun e => by
    have : S₁.endPoint e ∈ range S'.endPoint := ⟨_, hσ e⟩
    rwa [← hr] at this
  choose π hπ using hmem
  have hinj : Injective π := fun e e' hee => by
    refine S₁.endPoint_injective ?_
    rw [← hπ, ← hπ, hee]
  have hf : ∀ e, f (S.endPoint e).1 = (S.endPoint e).1 :=
    hvia.diffeo_fst.strictMono.apply_eq_of_forall_apply_eq_perm (p := fun e => (S.endPoint e).1)
      (σ := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)) fun e => by
        have := congrArg Prod.fst (hπ e)
        rw [hend e] at this
        exact this.symm
  have hg : ∀ e, g (S.endPoint e).2.2 = (S.endPoint e).2.2 := fun ⟨i, b⟩ => by
    have hz : (S.endPoint (i, b)).2.2 = 0 ∨ (S.endPoint (i, b)).2.2 = S.height := by
      cases b
      exacts [(S.arc_zero_mem i).2.2.2, (S.arc_one_mem i).2.2.2]
    rcases hz with hz | hz
    · rw [hz, hvia.snd_zero]
    · rw [hz, hvia.snd_height, hfix.height_eq, hh]
  have hends : ∀ e, S₁.endPoint e = S.endPoint e := fun e => by rw [hend e, hf e, hg e]
  exact (hvia.fixedEndIsotopic (hfix.width_eq.trans hw.symm) (hfix.height_eq.trans hh.symm)
    fun i => ⟨hends (i, false), hends (i, true)⟩).trans hfix

/-- A tangle in a box that belongs to an oriented tangle ends in the standard points. -/
theorem range_endPoint_of_toSigma_eq {T : OrientedTangle n m} {a c : ℕ} {S : TangleB a c}
    (h : T.toSigma = ⟨a, c, S⟩) : range S.endPoint =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 n ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 m := by
  obtain ⟨_, _, _, _, h'⟩ := T
  cases h
  exact h'

/-- Isotopic tangles in the slab give isotopic oriented tangles. -/
theorem isotopic_of_isIsotopic {T T' : Canon.Tangle n m} (h : T.IsIsotopic T') :
    (OrientedTangle.isotopySetoid n m).r (toOriented T) (toOriented T') := by
  obtain ⟨e, f, ψ, g, h, hψ, harc, hcirc⟩ := h
  obtain ⟨S', hS'⟩ : ∃ S' : TangleB T.numArcs T.numCircles,
      (toOriented T').toSigma = ⟨_, _, S'⟩ := by
    have key : ∀ (x : Σ a c : ℕ, TangleB a c) {a c : ℕ}, a = x.1 → c = x.2.1 →
        ∃ S : TangleB a c, x = ⟨a, c, S⟩ := by
      rintro ⟨_, _, S⟩ _ _ rfl rfl
      exact ⟨S, rfl⟩
    exact key _ (Fin.equiv_iff_eq.1 ⟨e⟩) (Fin.equiv_iff_eq.1 ⟨f⟩)
  obtain ⟨hw, hh, a, b, ha, hb⟩ := exists_equiv_of_toSigma_eq hS'
  suffices h : (place T isPlacement_chart).FixedEndIsotopic S' from
    ⟨_, _, _, S', rfl, hS', h.isotopic⟩
  refine ⟨fun s => place T (isPlacement_stage ψ hψ s), ⟨fun _ => rfl, fun _ => rfl, fun i => ?_,
    fun j => ?_⟩, fun s i => ?_, ?_, ?_⟩
  · exact contDiff_chart.comp (ψ.smooth.comp
      (contDiff_fst.prodMk ((T.contDiff_arc i).comp contDiff_snd)))
  · exact contDiff_chart.comp (ψ.smooth.comp
      (contDiff_fst.prodMk ((T.contDiff_circle j).comp contDiff_snd)))
  · have key : ∀ b : Fin 2, ψ.toFun s (T.arc i ((b : ℕ) : ℝ)) =
        ψ.toFun 0 (T.arc i ((b : ℕ) : ℝ)) := fun b => by
      have hb : T.arc i ((b : ℕ) : ℝ) 2 ∉ Ioo (0 : ℝ) 1 := by
        rw [T.arc_endpoint]
        rcases T.endpoint (i, b) with k | k <;> simp [Canon.tangleBoundaryPoint]
      rw [hψ s _ hb, hψ 0 _ hb]
    exact ⟨congrArg (chart n m) (by simpa using key 0), congrArg (chart n m) (by simpa using key 1)⟩
  · refine TangleB.isReparam_of_eqOn rfl rfl (fun i t _ => ?_) fun j t => ?_
    · exact congrArg (chart n m) (ψ.map_zero _)
    · exact congrArg (chart n m) (ψ.map_zero _)
  · refine TangleB.IsReparam.symm ⟨a.trans e.symm, b.trans f.symm,
      fun i => (g (e.symm (a i))).toFun, fun j => (h (f.symm (b j))).toFun,
      TangleB.IsReparamVia.of_forall hw hh (fun i => ?_) fun j => ?_⟩
    · refine ⟨⟨(g _).smooth, (g _).deriv_pos, (g _).surjective⟩, (g _).map_zero, (g _).map_one,
        fun t ht => ?_⟩
      rw [ha]
      refine congrArg (chart n m) ((harc _ t ht).trans ?_)
      rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    · refine ⟨⟨(h _).smooth, (h _).deriv_pos, (h _).surjective⟩, (h _).map_add_one,
        fun t => ?_⟩
      rw [hb]
      refine congrArg (chart n m) ((hcirc _ t).trans ?_)
      rw [Equiv.trans_apply, Equiv.apply_symm_apply]

/-! ### From families of tangles to ambient isotopies -/

/-- An isotopy of space that is the identity outside a subset of the open box is read in the slab,
through the compression of space, as an ambient isotopy that fixes all points outside the open
slab. -/
theorem exists_ambientIsotopy {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : IsotopyExtension.IsAmbientIsotopyRel ∅ H)
    (hfix : ∀ u, ∀ q ∉ TangleB.openBox (max (n : ℝ) m + 1) 1, H u q = q) :
    ∃ ψ : Canon.AmbientIsotopy, (∀ t x, x 2 ∉ Ioo (0 : ℝ) 1 → ψ.toFun t x = x) ∧
      ∀ t x, chart n m (ψ.toFun t x) = H t (chart n m x) := by
  obtain ⟨χ, hχ, hl, hr⟩ := TangleStacking.exists_smooth_joint_inverse (φ := fun q => H q.1 q.2)
    hH.1 fun t => (hH.2.2 t).1
  have hbox : ∀ q ∉ region n m, q ∉ TangleB.openBox (max (n : ℝ) m + 1) 1 :=
    fun q hq h => hq ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1⟩
  have hreg : ∀ t, ∀ q ∈ region n m, H t q ∈ region n m := fun t q hq => by
    by_contra hcon
    have h1 : χ (t, H t (H t q)) = χ (t, H t q) := congrArg (fun p => χ (t, p))
      (hfix t _ (hbox _ hcon))
    rw [hl, hl] at h1
    rw [h1] at hcon
    exact hcon hq
  have hreg' : ∀ t, ∀ q ∈ region n m, χ (t, q) ∈ region n m := fun t q hq => by
    by_contra hcon
    have h1 := hfix t _ (hbox _ hcon)
    rw [hr] at h1
    rw [← h1] at hcon
    exact hcon hq
  have hsmooth : ∀ G : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ, ContDiff ℝ ∞ G →
      (∀ t, ∀ q ∈ region n m, G (t, q) ∈ region n m) →
      ContDiff ℝ ∞ (uncurry fun t x => chartInv n m (G (t, chart n m x))) := by
    intro G hG hGr
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    exact (contDiffAt_chartInv (hGr p.1 _ (chart_mem_region p.2))).comp p
      (hG.comp (contDiff_fst.prodMk (contDiff_chart.comp contDiff_snd))).contDiffAt
  refine ⟨⟨fun t x => chartInv n m (H t (chart n m x)),
    fun t x => chartInv n m (χ (t, chart n m x)), hsmooth _ hH.1 hreg, hsmooth _ hχ hreg',
    fun t x => ?_, fun t x => ?_, fun x => ?_⟩,
    fun t x hx => ?_, fun t x => chart_chartInv (hreg t _ (chart_mem_region x))⟩
  · rw [chart_chartInv (hreg t _ (chart_mem_region x)), hl, chartInv_chart]
  · rw [chart_chartInv (hreg' t _ (chart_mem_region x)), hr, chartInv_chart]
  · rw [hH.2.1, chartInv_chart]
  · show chartInv n m (H t (chart n m x)) = x
    rw [hfix t (chart n m x) fun h => hx h.2.2.2.2, chartInv_chart]

/-- The arcs of the oriented tangle of a tangle in the slab are vertical near their end points. -/
theorem hasVerticalEnds_of_toSigma_eq {T : Canon.Tangle n m} {a c : ℕ} {S : TangleB a c}
    (h : (toOriented T).toSigma = ⟨a, c, S⟩) : S.HasVerticalEnds := by
  obtain ⟨-, -, e, -, he, -⟩ := exists_equiv_of_toSigma_eq h
  intro i
  have key : ∀ b : Fin 2, ∃ ε > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < ε →
      (S.arc i t).1 = (S.arc i ((b : ℕ) : ℝ)).1 ∧
        (S.arc i t).2.1 = (S.arc i ((b : ℕ) : ℝ)).2.1 := fun b => by
    obtain ⟨ε, hε, h⟩ := T.vertical_near_endpoint (e i) b
    refine ⟨ε, hε, fun t ht htb => ?_⟩
    rw [he, he]
    exact ⟨congrArg (chartX n m) (h t ht htb).1, congrArg chartY (h t ht htb).2⟩
  obtain ⟨ε₀, hε₀, h₀⟩ := key 0
  obtain ⟨ε₁, hε₁, h₁⟩ := key 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero] at h₀ h₁
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (lt_min hε₀ hε₁) one_pos)
  simp only [lt_min_iff] at hlt
  have hd : Differentiable ℝ (S.arc i) := (S.arc_contDiff i).differentiable (by simp)
  refine ⟨ε, hε, fun t ht => ?_⟩
  rcases ht with ht | ht
  · have h := fun t (ht : t ∈ Icc 0 ε) => h₀ t ⟨ht.1, by linarith [ht.2]⟩ (by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2])
    exact TangleB.deriv_vertical_of_forall hd hε h ht
  · have h := fun t (ht : t ∈ Icc (1 - ε) 1) => h₁ t ⟨by linarith [ht.1], ht.2⟩ (by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
      linarith [ht.1])
    exact TangleB.deriv_vertical_of_forall hd (by linarith) h ht

/-- Tangles in the slab with isotopic oriented tangles are isotopic. -/
theorem isIsotopic_of_isotopic {T T' : Canon.Tangle n m}
    (h : (OrientedTangle.isotopySetoid n m).r (toOriented T) (toOriented T')) :
    T.IsIsotopic T' := by
  obtain ⟨a, c, S, S', hS, hS', hi⟩ := h
  obtain ⟨hw, hh, e, f, he, hf⟩ := exists_equiv_of_toSigma_eq hS
  obtain ⟨hw', hh', e', f', he', hf'⟩ := exists_equiv_of_toSigma_eq hS'
  obtain ⟨H, ρ, hρ, hH, hfix, himg⟩ := (fixedEndIsotopic_of_isotopicB (hw.trans hw'.symm)
    (hh.trans hh'.symm) ((range_endPoint_of_toSigma_eq hS).trans
      (range_endPoint_of_toSigma_eq hS').symm) hi).exists_isAmbientIsotopyRel_collar
    (hasVerticalEnds_of_toSigma_eq hS) (hasVerticalEnds_of_toSigma_eq hS')
  have hsub : Ioo ρ (S.width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (S.height - ρ)) ⊆
      TangleB.openBox S.width S.height := fun q hq => by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hB : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox S.width S.height) H :=
    hH.of_fixed_off hfix (by rwa [TangleB.interior_closedBox])
  have hre : S'.IsReparam (S.stageImage H hB 1) := TangleB.isReparam_iff_orientedCarrier_eq.2
    ⟨hw'.trans hw.symm, hh'.trans hh.symm,
      himg.symm.trans (S.orientedCarrier_stageImage H hB 1).symm⟩
  obtain ⟨ψ, hψ, hψH⟩ := exists_ambientIsotopy (n := n) (m := m) hH fun u q hq =>
    hfix u q fun h => hq (by rw [← hw, ← hh]; exact hsub h)
  obtain ⟨σ, τ, g, k, hst⟩ := hre
  refine ⟨e.symm.trans (σ.symm.trans e'), f.symm.trans (τ.symm.trans f'), ψ,
    fun i => ⟨g (σ.symm (e.symm i)), (hst.arc_diffeo _).contDiff, (hst.arc_diffeo _).deriv_pos,
      hst.arc_zero _, hst.arc_one _, (hst.arc_diffeo _).surjective⟩,
    fun j => ⟨k (τ.symm (f.symm j)), (hst.circle_diffeo _).contDiff,
      (hst.circle_diffeo _).deriv_pos, hst.circle_add_one _⟩, hψ,
    fun i t ht => chart_injective (n := n) (m := m) ?_,
    fun j t => chart_injective (n := n) (m := m) ?_⟩
  · have h1 := hst.arc_eq (σ.symm (e.symm i)) ht
    rw [Equiv.apply_symm_apply, he'] at h1
    rw [hψH]
    refine Eq.trans ?_ h1
    show _ = H 1 (S.arc (e.symm i) t)
    rw [he, Equiv.apply_symm_apply]
  · have h1 := hst.circle_eq (τ.symm (f.symm j)) t
    rw [Equiv.apply_symm_apply, hf'] at h1
    rw [hψH]
    refine Eq.trans ?_ h1
    show _ = H 1 (S.circle (f.symm j) t)
    rw [hf, Equiv.apply_symm_apply]

/-- **Isotopy.** Two tangles in the slab are isotopic, through an ambient isotopy that fixes all
points outside the open slab, exactly when their oriented tangles in a box are isotopic in the
official sense. -/
theorem isIsotopic_iff (T T' : Canon.Tangle n m) :
    T.IsIsotopic T' ↔ (OrientedTangle.isotopySetoid n m).r (toOriented T) (toOriented T') :=
  ⟨isotopic_of_isIsotopic, isIsotopic_of_isotopic⟩

/-- **Isotopy without orientation.** Two tangles in the slab are isotopic as unoriented tangles
exactly when their oriented tangles in a box are so in the official sense. -/
theorem isIsotopicUnoriented_iff (T T' : Canon.Tangle n m) :
    T.IsIsotopicUnoriented T' ↔ (toOriented T).IsotopicUnoriented (toOriented T') :=
  exists_congr fun r => exists_congr fun s => by
    rw [isIsotopic_iff, toOriented_reverseComponents]

end Published3.Links.Slab
