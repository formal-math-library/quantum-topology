import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LogTubeTurns
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffWeight
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonGenerators
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonTurn

/-!
# Ribbons without closed lifts are detected by weights

Let the core of a subdivision along flags be the curves of shifted tubes with disjoint collars. A
ribbon cycle in one collar, with a loop that has no closed lift, turns there, and the turns of the
chains near the core give an integer weight on the middle faces with a sum other than zero round
its dual cycle.

## Main results

* `Canon.SmoothTriangulation.RibbonCycle.exists_windingWeight`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.SmoothTriangulation.RibbonCycle

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [Nonempty M] [CompactSpace M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)} {δ : ℝ}

open Classical in
/-- A ribbon in a collar with a loop without closed lift has a weight on the middle faces with a
sum other than zero round its dual cycle. -/
theorem exists_windingWeight (R : RibbonCycle F C δ) {k : ℕ}
    {τ : ℕ → Finset (Fin T.numVertices)} {κ : Type*} (S : κ → ShiftedTube M)
    (hdisj : Pairwise fun i j => Disjoint (S i).fullCollar (S j).fullCollar)
    (hzero : ∀ q, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = 0 ↔ ∃ i, q ∈ (S i).core)
    {vtx : Finset (Fin T.numVertices) → Fin T'.numVertices} (h : T.IsFlagSubdivision T' F)
    (hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s)
    (hval : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ∀ lam (hlam : lam ∈ Icc (0 : ℝ) 1), lam ∈ Ioo a b →
      ∀ (A : Type) [AddCommGroup A] (Ψ : singularChains M 1 →+ A),
        (∀ d ∈ chainsWithin (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Ioo a b) 2, Ψ
            (singularBoundary M 1 d) = 0) →
        Ψ (pathSimplex ⟨fun t => R.loop lam t,
            (R.continuous_loop hlam).comp continuous_subtype_val⟩).toChain =
          -∑ j ∈ Finset.range k,
            (starWeight F C vtx lam (collarHom F C a b Ψ) (vtx (τ j ∩ τ (j + 1))) (vtx (τ j)) -
              starWeight F C vtx lam (collarHom F C a b Ψ) (vtx (τ j ∩ τ (j + 1)))
                (vtx (τ (j + 1)))))
    {i : κ} {e : ℝ} (hcol : ∀ a ∈ Ioc 0 e, a ≤ 1 ∧ ∀ t, R.loop a t ∈ (S i).collar)
    (hopen : ¬∀ a ∈ Ioc 0 e, ∃ Γ : ℝ → ℝ × ℝ × ℝ, Continuous Γ ∧ Γ 1 = Γ 0 ∧
      ∀ t, Γ t ∈ ShiftedTube.logDomain ∧ (S i).logTube (Γ t) = R.loop a t) :
    ∃ w : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℤ,
      (∀ x y z, IsMiddleFace T.complex.faces C x → y ∈ T.complex.faces → z ∈ T.complex.faces →
        x ⊆ y → y ⊆ z → w x z = w x y + w y z) ∧
      ∑ j ∈ Finset.range k, (w (τ j ∩ τ (j + 1)) (τ j) - w (τ j ∩ τ (j + 1)) (τ (j + 1))) ≠ 0 := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  push Not at hopen
  obtain ⟨a₀, ha₀, hno⟩ := hopen
  have hcf : ∀ j, (S j).collar ⊆ (S j).fullCollar := by
    rintro j _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨_, (ShiftedTube.norm_logPolar p).trans_lt hp, rfl⟩, rfl⟩
  -- low weights are in the collars
  obtain ⟨b, hb0, hb1, hlow⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ q, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q < b → ∃ j, q ∈ (S j).fullCollar :=
          by
    set W := (⋃ j, (S j).fullCollar)ᶜ
    have hW : IsCompact W :=
      (isOpen_iUnion fun j => (S j).isOpen_fullCollar).isClosed_compl.isCompact
    have hpos : ∀ q ∈ W, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q := fun q hq =>
      (offWeight_nonneg _ _).lt_of_ne' fun h0 => by
        obtain ⟨j, t, rfl⟩ := (hzero q).1 h0
        exact hq (mem_iUnion.2 ⟨j, (S j).tube_curve_mem_fullCollar t⟩)
    obtain ⟨b, hb, hb'⟩ := hW.exists_forall_le' (continuous_offWeight _).continuousOn hpos
    refine ⟨min b 1, lt_min hb one_pos, min_le_right _ _, fun q hq => ?_⟩
    by_contra hno'
    exact ((hb' q (fun h => hno' (mem_iUnion.1 h))).trans_lt'
      (hq.trans_le (min_le_left _ _))).false
  -- the turns on the low weights
  set U := T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Ioo 0 b
  let f : C(↥U, M) := subtypeInclusion U
  have hclosed : IsClosed (f ⁻¹' (S i).collar) := by
    refine ⟨?_⟩
    have e : (f ⁻¹' (S i).collar)ᶜ = ⋃ j : {j // j ≠ i}, f ⁻¹' (S j.1).fullCollar := by
      ext y
      simp only [mem_compl_iff, mem_preimage, mem_iUnion]
      refine ⟨fun hy => ?_, fun ⟨j, hj⟩ hy => (hdisj j.2).le_bot ⟨hj, hcf i hy⟩⟩
      obtain ⟨j, hj⟩ := hlow _ y.2.2
      refine ⟨⟨j, fun e => ?_⟩, hj⟩
      subst e
      refine ((S j).mem_collar_or_eq hj).elim hy fun ⟨t, ht⟩ => ?_
      exact y.2.1.ne' ((hzero _).2 ⟨j, t, ht.symm⟩)
    rw [e]
    exact isOpen_iUnion fun j => (S j.1).isOpen_fullCollar.preimage f.continuous
  obtain ⟨Φ, hΦ0, hΦ⟩ := (S i).exists_turnsHom f hclosed
  set lam := min b a₀ / 2
  have hlam : lam ∈ Ioo 0 b ∧ lam ≤ a₀ := by
    have := lt_min hb0 ha₀.1
    refine ⟨⟨by positivity, ?_⟩, ?_⟩ <;>
      linarith [min_le_left b a₀, min_le_right b a₀, (show lam = min b a₀ / 2 from rfl)]
  let Ψ := Φ.comp (chainRestriction U 1)
  have hΨ : ∀ d ∈ chainsWithin U 2, Ψ (singularBoundary M 1 d) = 0 := fun d hd => by
    rw [← pushChain_chainRestriction hd, ← pushChain_singularBoundary,
      AddMonoidHom.comp_apply, chainRestriction_pushChain]
    exact hΦ0 _
  have hlam01 : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.1.le, hlam.1.2.le.trans hb1⟩
  let w : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℤ × ℤ :=
    fun x y => starWeight F C vtx lam (collarHom F C 0 b Ψ) (vtx x) (vtx y)
  have hwadd : ∀ x y z, IsMiddleFace T.complex.faces C x → y ∈ T.complex.faces →
      z ∈ T.complex.faces → x ⊆ y → y ⊆ z → w x z = w x y + w y z := fun x y z hx hy hz hxy hyz =>
    h.starWeight_add hvtx hb1 hlam.1 le_rfl (fun d hd => collarHom_boundary hΨ hd)
      (by rw [hvtx x hx.mem]; exact hx.not_subset)
      (by rw [hvtx x hx.mem]; exact hx.inter_nonempty)
      (by rwa [hvtx x hx.mem, hvtx y hy]) (by rwa [hvtx y hy, hvtx z hz])
  -- the loops from there to the one without closed lift have one translation
  let cl : ℝ → ℝ := fun r => max lam (min a₀ r)
  have hcl : ∀ r, cl r ∈ Ioc 0 e := fun r =>
    ⟨hlam.1.1.trans_le (le_max_left _ _),
      (max_le hlam.2 (min_le_left _ _)).trans ha₀.2⟩
  obtain ⟨Γ, hΓ, hlift⟩ := (S i).exists_lift (γ := fun p : ℝ × ℝ => R.loop (cl p.1) p.2)
    (R.continuous_loop_uncurry (by fun_prop)
      (fun p => ⟨(hcl p.1).1.le, (hcol _ (hcl p.1)).1⟩) continuous_snd)
    fun p => (hcol _ (hcl p.1)).2 _
  obtain ⟨n, m, htr⟩ := (S i).exists_translation hΓ (fun p => (hlift p).1) fun r t => by
    rw [(hlift _).2, (hlift _).2]
    exact R.loop_add_one _ _
  have hnm : ¬(n = 0 ∧ m = 0) := fun hnm => by
    obtain ⟨t, ht⟩ := hno (fun t => Γ (a₀, t)) (hΓ.comp (by fun_prop))
      (by simpa [hnm.1, hnm.2, Prod.mk_zero_zero] using htr a₀ 0)
    refine ht (hlift (a₀, t)).1 ((hlift (a₀, t)).2.trans ?_)
    simp [cl, hlam.2]
  have hU : ∀ t, R.loop lam t ∈ U := fun t => by
    change T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) (R.loop lam t) ∈ Ioo 0 b
    rw [R.offWeight_loop hlam01]
    exact hlam.1
  let γ : C(unitInterval, ↥U) := ⟨fun t => ⟨R.loop lam t, hU t⟩,
    ((R.continuous_loop hlam01).comp continuous_subtype_val).subtype_mk _⟩
  have hpath : Ψ (pathSimplex ⟨fun t => R.loop lam t,
      (R.continuous_loop hlam01).comp continuous_subtype_val⟩).toChain = (n, m) := by
    change Φ (chainRestriction U 1 _) = _
    rw [chainRestriction, evalChain_toChain, dif_pos]
    swap
    · exact range_subset_iff.2 fun t => hU _
    refine (S i).turnsHom_pathSimplex hΦ γ (Γ := fun t => Γ (lam, t))
      (hΓ.comp (by fun_prop)) (fun t => ⟨(hlift _).1, (hlift _).2.trans ?_⟩)
      (by simpa using htr lam 0)
    change R.loop (cl lam) t = R.loop lam t
    rw [show cl lam = lam by simp [cl, hlam.2]]
  have key := hpath.symm.trans (hval 0 b le_rfl hb1 lam hlam01 hlam.1 _ Ψ hΨ)
  rw [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Prod.fst_sum, Prod.snd_sum] at key
  simp only [Prod.fst_sub, Prod.snd_sub] at key
  rcases not_and_or.1 hnm with h | h
  · exact ⟨fun x y => (w x y).1, fun x y z hx hy hz hxy hyz =>
      congrArg Prod.fst (hwadd x y z hx hy hz hxy hyz),
      fun h0 => h (key.1.trans (neg_eq_zero.2 h0))⟩
  · exact ⟨fun x y => (w x y).2, fun x y z hx hy hz hxy hyz =>
      congrArg Prod.snd (hwadd x y z hx hy hz hxy hyz),
      fun h0 => h (key.2.trans (neg_eq_zero.2 h0))⟩

end Canon.SmoothTriangulation.RibbonCycle

end
