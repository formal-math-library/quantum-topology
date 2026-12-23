/-
A curve beside a chain of three curves and its crossings.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Duals

/-!
# The curve beside a chain

Let two disjoint curves `a` and `c` each cross a curve `e` once.  A parallel of `c`, slid along `e`
over `a`, misses all three and crosses the curves that miss `e` as often as `a` and `c` together.

## Main results

* `Canon.exists_beside_chain`
-/

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The slide, where the parallel comes before the curve on the way along `e`. -/
private theorem exists_beside_chain_of_lt (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {a e c c' : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (he : e.range ⊆ U)
    (hc' : c'.range ⊆ U) (h0 : a 0 = e 0) (hae : a.IsTransverse e)
    (h1 : ∀ s t, a s = e t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m) (hac : Disjoint a.range c.range)
    (hac' : Disjoint a.range c'.range) (hcc' : Disjoint c.range c'.range) (hce : c.MeetsOnce e)
    (hc'e : c'.MeetsOnce e) {ι : Type*} [Finite ι] {g : ι → SimpleClosedCurve (𝓡 2) F}
    (hag : ∀ i, a.IsTransverse (g i)) (hc'g : ∀ i, c'.IsTransverse (g i))
    (heg : ∀ i, Disjoint e.range (g i).range) {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hts : t < s) (htc : e t ∈ c'.range) (hsc : e s ∈ c.range) :
    ∃ b : SimpleClosedCurve (𝓡 2) F, b.range ⊆ U ∧ Disjoint a.range b.range ∧
      Disjoint e.range b.range ∧ Disjoint c.range b.range ∧ ∀ i, b.IsTransverse (g i) ∧
        (b.range ∩ (g i).range).ncard =
          (c'.range ∩ (g i).range).ncard + (a.range ∩ (g i).range).ncard := by
  -- each of the two curves is met only once on the way
  have huniq : ∀ {d : SimpleClosedCurve (𝓡 2) F}, d.MeetsOnce e → ∀ u ∈ Ico (0 : ℝ) 1,
      ∀ v ∈ Ico (0 : ℝ) 1, e u ∈ d.range → e v ∈ d.range → u = v := by
    intro d hd u hu v hv hud hvd
    obtain ⟨p, hp⟩ := ncard_eq_one.1 hd.2
    refine e.injOn_Ico 0 (by simpa using hu) (by simpa using hv) ?_
    exact (hp.subset ⟨hud, u, rfl⟩ : e u = p).trans (hp.subset ⟨hvd, v, rfl⟩ : e v = p).symm
  obtain ⟨b, hbU, hab, hbe, hlt, hb⟩ := exists_slide o hU (g := fun i : Option ι => i.elim c g)
    ha he hc' h0 hae h1 hac' (Option.rec (SimpleClosedCurve.isTransverse_of_disjoint hac) hag)
    hc'e.1 (Option.rec (SimpleClosedCurve.isTransverse_of_disjoint hcc'.symm) hc'g) ht htc
    (fun u hu h => hu.2.ne (huniq hc'e u ⟨hu.1.le, hu.2.trans ht.2⟩ t ⟨ht.1.le, ht.2⟩ h htc))
    (Option.rec (fun u hu h => (hu.2.trans_lt hts).ne
        (huniq hce u ⟨hu.1, (hu.2.trans_lt ht.2)⟩ s ⟨hs.1.le, hs.2⟩ h hsc))
      fun i u _ h => disjoint_left.1 (heg i) ⟨u, rfl⟩ h)
  rw [hc'e.2] at hlt
  refine ⟨b, hbU, hab, disjoint_iff_inter_eq_empty.2 ?_, disjoint_iff_inter_eq_empty.2 ?_,
    fun i => ⟨(hb (some i)).1, (hb (some i)).2.1⟩⟩
  · rw [inter_comm]
    exact (ncard_eq_zero (finite_inter_range o hbe)).1 (by omega)
  · rw [inter_comm]
    exact ((hb none).2.2 hac).trans hcc'.symm.inter_eq

/-- **The curve beside a chain.**  If the disjoint curves `a` and `c` each cross `e` once, some
curve misses all three and crosses the curves that miss `e` as often as `c` and `a` together. -/
theorem exists_beside_chain (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a e c : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (he : e.range ⊆ U) (hc : c.range ⊆ U)
    (hae : a.MeetsOnce e) (hce : c.MeetsOnce e) (hac : Disjoint a.range c.range) {ι : Type*}
    [Finite ι] {g : ι → SimpleClosedCurve (𝓡 2) F} (hag : ∀ i, a.IsTransverse (g i))
    (hcg : ∀ i, c.IsTransverse (g i)) (heg : ∀ i, Disjoint e.range (g i).range) :
    ∃ b : SimpleClosedCurve (𝓡 2) F, b.range ⊆ U ∧ Disjoint a.range b.range ∧
      Disjoint e.range b.range ∧ Disjoint c.range b.range ∧ ∀ i, b.IsTransverse (g i) ∧
        (b.range ∩ (g i).range).ncard =
          (c.range ∩ (g i).range).ncard + (a.range ∩ (g i).range).ncard := by
  obtain ⟨c', hc', -, hcc', -, -, hc'g⟩ := exists_parallel_curve o
    (hU.sdiff a.isCompact_range.isClosed) (subset_sdiff.2 ⟨hc, hac.symm⟩)
    (g := fun i : Option ι => i.elim e g) (Option.rec hce.1 hcg)
    (fun i : Empty => (i.elim : SimpleClosedCurve (𝓡 2) F)) finite_empty
  obtain ⟨hc'U, hac'⟩ := subset_sdiff.1 hc'
  have hc'e : c'.MeetsOnce e := ⟨(hc'g none).1, (hc'g none).2.trans hce.2⟩
  obtain ⟨a', e', hra, hre, h0, ht, h1⟩ := exists_shift_crossing hae.1 hae.2
  -- the parameter of a crossing with a curve which misses the first one
  have hpar : ∀ {d : SimpleClosedCurve (𝓡 2) F}, d.MeetsOnce e → Disjoint a.range d.range →
      ∃ t ∈ Ioo (0 : ℝ) 1, e' t ∈ d.range := by
    intro d hd had
    obtain ⟨p, hp⟩ := ncard_eq_one.1 hd.2
    obtain ⟨hpd, hpe⟩ : p ∈ d.range ∩ e.range := hp ▸ mem_singleton p
    obtain ⟨r, rfl⟩ : p ∈ e'.range := hre ▸ hpe
    obtain ⟨t, ht, hrt⟩ := e'.periodic.exists_mem_Ico₀ one_pos r
    refine ⟨t, ⟨ht.1.lt_of_ne fun h => ?_, ht.2⟩, ?_⟩
    · exact disjoint_left.1 had (hra ▸ ⟨0, h0⟩ : e' 0 ∈ a.range)
        (by rw [show e' 0 = e' r from h ▸ hrt.symm]; exact hpd)
    · rw [show e' t = e' r from hrt.symm]
      exact hpd
  obtain ⟨t, ht, htc⟩ := hpar hc'e hac'.symm
  obtain ⟨s, hs, hsc⟩ := hpar hce hac
  have key : ∀ e₁ : SimpleClosedCurve (𝓡 2) F, e₁.range = e.range → a' 0 = e₁ 0 →
      (∀ s t, a' s = e₁ t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m) → ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ s ∈ Ioo (0 : ℝ) 1, t < s → e₁ t ∈ c'.range → e₁ s ∈ c.range →
      ∃ b : SimpleClosedCurve (𝓡 2) F, b.range ⊆ U ∧ Disjoint a.range b.range ∧
        Disjoint e.range b.range ∧ Disjoint c.range b.range ∧ ∀ i, b.IsTransverse (g i) ∧
          (b.range ∩ (g i).range).ncard =
            (c.range ∩ (g i).range).ncard + (a.range ∩ (g i).range).ncard := by
    intro e₁ hr h0 h1 t ht s hs hts htc hsc
    have honce : ∀ {d : SimpleClosedCurve (𝓡 2) F}, d.MeetsOnce e → d.MeetsOnce e₁ :=
      fun hd => (hd.symm.of_range_eq hr.symm).symm
    obtain ⟨b, hbU, hab, heb, hcb, hb⟩ := exists_beside_chain_of_lt o hU (hra ▸ ha) (hr ▸ he)
      hc'U h0 (hae.1.of_range_eq hra hr) h1 (hra ▸ hac) (hra ▸ hac'.symm) hcc' (honce hce)
      (honce hc'e) (fun i => (hag i).of_range_eq hra rfl) (fun i => (hc'g (some i)).1)
      (fun i => hr ▸ heg i) ht hs hts htc hsc
    refine ⟨b, hbU, hra ▸ hab, hr ▸ heb, hcb, fun i => ⟨(hb i).1, (hb i).2.trans ?_⟩⟩
    rw [hra]
    exact congrArg (· + _) (hc'g (some i)).2
  rcases lt_trichotomy t s with h | rfl | h
  · exact key e' hre h0 h1 t ht s hs h htc hsc
  · exact absurd htc (disjoint_left.1 hcc' hsc)
  · -- run the curve backwards
    have hback : ∀ u, e'.reparam _ SimpleClosedCurve.isParameterChange_neg (1 - u) = e' u :=
      fun u => by
        show e' (-(1 - u)) = e' u
        rw [neg_sub]
        exact e'.periodic.sub_eq u
    refine key (e'.reparam _ SimpleClosedCurve.isParameterChange_neg)
      ((e'.range_reparam _).trans hre) ?_ (fun u v huv => ?_) (1 - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (by linarith) ((hback t).symm ▸ htc) ((hback s).symm ▸ hsc)
    · show a' 0 = e' (-0)
      rw [neg_zero, h0]
    · obtain ⟨hu, m, hm⟩ := h1 u (-v) huv
      exact ⟨hu, -m, by push_cast; linarith⟩

end Canon
