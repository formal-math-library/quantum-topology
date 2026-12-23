/-
Moving a path of ribbon diagrams over a surface so that every stage can be sliced.
-/
import Canon.Lemmas.RibbonGraph.Surface.Generic.Contraction
import Canon.Lemmas.RibbonGraph.Surface.Generic.HeightPerturbation
import Canon.Lemmas.RibbonGraph.Surface.Generic.HeightShift
import Canon.Lemmas.RibbonGraph.Surface.Generic.Levels
import Canon.Lemmas.RibbonGraph.Surface.Generic.Regular

/-!
# Sliceable motions

Let the open subsets of a fine family be given, and a path of diagrams over `U` with finitely many
slabs at given times, each over an open set and between regular heights. There is a family of
motions of `M × ℝ`, starting at the identity and fixed outside a compact subset of `U × (0, 1)`,
through which the given slabs stay slabs, and after which the diagram at every time has finitely
many regular heights with the part between consecutive ones over a member of the family; at the
times of the given slabs these heights refine them.

The motion first shrinks the coupons almost to points and then changes the height, away from them,
by a small perturbation after which the height along each ribbon has finitely many critical points
at every time.

## Main statements

* `RibbonGraphB.IsDiagramPath.exists_sliceable_motion`.
-/

open Set Function Filter TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {Γ : RibbonGraphB} {U : Opens M}
  {γ : ℝ → Fin Γ.ribbons → ℝ → M × ℝ} {κ : ℝ → Fin Γ.coupons → ℝ × ℝ → M × ℝ}

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] in
/-- The composite of two maps with positive Jacobians has a positive Jacobian. -/
theorem det3_spaceMapDeriv_comp_pos {Θ Ψ : M × ℝ → M × ℝ} {q : M × ℝ}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Ψ)
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Θ)
    (h : 0 < det3 (spaceMapDeriv Ψ (Θ q) (1, 0, 0)) (spaceMapDeriv Ψ (Θ q) (0, 1, 0))
      (spaceMapDeriv Ψ (Θ q) (0, 0, 1)))
    (h' : 0 < det3 (spaceMapDeriv Θ q (1, 0, 0)) (spaceMapDeriv Θ q (0, 1, 0))
      (spaceMapDeriv Θ q (0, 0, 1))) :
    0 < det3 (spaceMapDeriv (fun y => Ψ (Θ y)) q (1, 0, 0))
      (spaceMapDeriv (fun y => Ψ (Θ y)) q (0, 1, 0))
      (spaceMapDeriv (fun y => Ψ (Θ y)) q (0, 0, 1)) := by
  simp only [spaceMapDeriv_comp (hΨ.mdifferentiableAt (by simp)) (hΘ.mdifferentiableAt (by simp)),
    ← spaceMapCLM_apply Ψ]
  rw [det3_map]
  exact mul_pos h h'

/-- **General position.** A path of diagrams over `U` can be moved, keeping finitely many given
slabs at given times, so that at every time it has cutting heights that refine them and bound
pieces over members of a fine family. -/
theorem IsDiagramPath.exists_sliceable_motion (hp : IsDiagramPath Γ U γ κ)
    {P : Opens M → Prop} (hP : IsFineBasisOn U P) {ι : Type*} [Finite ι] (τ a b : ι → ℝ)
    (O : ι → Opens M) (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) (hab : ∀ i, a i ≤ b i)
    (hra : ∀ i, IsRegularHeight (γ (τ i)) (κ (τ i)) (a i))
    (hrb : ∀ i, IsRegularHeight (γ (τ i)) (κ (τ i)) (b i))
    (hO : ∀ i, LiesOverBetween (γ (τ i)) (κ (τ i)) (a i) (b i) (O i)) :
    ∃ (Φ : ℝ → ℝ → M × ℝ → M × ℝ) (K : Set (M × ℝ)),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × ℝ × M × ℝ => Φ z.1 z.2.1 z.2.2) ∧
      IsCompact K ∧ K ⊆ (U : Set M) ×ˢ Ioo 0 1 ∧ (∀ t q, Φ 0 t q = q) ∧
      (∀ σ t, ∀ q ∉ K, Φ σ t q = q) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Bijective (Φ σ t) ∧
        (∀ q, 0 < det3 (spaceMapDeriv (Φ σ t) q (1, 0, 0)) (spaceMapDeriv (Φ σ t) q (0, 1, 0))
          (spaceMapDeriv (Φ σ t) q (0, 0, 1))) ∧
        ∀ c, ∀ q ∈ unitSquare, 0 < (spaceDeriv (fun y => Φ σ t (κ t c y)) q (0, 1)).2.2) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ i,
        IsRegularHeight (fun r s => Φ σ (τ i) (γ (τ i) r s))
          (fun c q => Φ σ (τ i) (κ (τ i) c q)) (a i) ∧
        IsRegularHeight (fun r s => Φ σ (τ i) (γ (τ i) r s))
          (fun c q => Φ σ (τ i) (κ (τ i) c q)) (b i) ∧
        LiesOverBetween (fun r s => Φ σ (τ i) (γ (τ i) r s))
          (fun c q => Φ σ (τ i) (κ (τ i) c q)) (a i) (b i) (O i)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ L : Finset ℝ, ↑L ⊆ Icc (0 : ℝ) 1 ∧ 0 ∈ L ∧ 1 ∈ L ∧
        (∀ i, τ i = t → a i ∈ L ∧ b i ∈ L) ∧
        (∀ h ∈ L, IsRegularHeight (fun r s => Φ 1 t (γ t r s))
          (fun c q => Φ 1 t (κ t c q)) h) ∧
        ∀ h ∈ L, ∀ h' ∈ L, h < h' → (∀ x ∈ L, x ∉ Ioo h h') → ∃ W : Opens M, P W ∧ W ≤ U ∧
          LiesOverBetween (fun r s => Φ 1 t (γ t r s)) (fun c q => Φ 1 t (κ t c q)) h h' W ∧
          ∀ i, τ i = t → Icc h h' ⊆ Icc (a i) (b i) → W ≤ O i := by
  classical
  -- where points may move at each time
  set N : Set (ℝ × M × ℝ) := ⋂ i, {z | z.1 ≠ τ i ∨
    (z.2.1 ∈ O i ∧ z.2.2 ∈ Ioo (a i) (b i)) ∨ z.2.2 ∉ Icc (a i) (b i)}
  have hNo : IsOpen N := isOpen_iInter_of_finite fun i =>
    (isOpen_ne_fun continuous_fst continuous_const).union
      ((((O i).isOpen.preimage continuous_snd.fst).inter
        (isOpen_Ioo.preimage continuous_snd.snd)).union
          (isClosed_Icc.isOpen_compl.preimage continuous_snd.snd))
  set N' : Set (ℝ × M × ℝ) := N ∩ univ ×ˢ ((U : Set M) ×ˢ Ioo 0 1)
  have hvalid : ∀ (Θ : M × ℝ → M × ℝ) (S : Set (M × ℝ)), ∀ t ∈ Icc (0 : ℝ) 1, IsClosed S →
      (∀ q ∈ S, (t, q) ∈ N') → (∀ q ∉ S, Θ q = q) → MapsTo Θ S S →
      (∀ top, IsRegularHeight (fun r s => Θ (γ t r s)) (fun c q => Θ (κ t c q)) (level top)) ∧
      (∀ i, τ i = t → IsRegularHeight (fun r s => Θ (γ t r s)) (fun c q => Θ (κ t c q)) (a i) ∧
        IsRegularHeight (fun r s => Θ (γ t r s)) (fun c q => Θ (κ t c q)) (b i) ∧
        LiesOverBetween (fun r s => Θ (γ t r s)) (fun c q => Θ (κ t c q)) (a i) (b i) (O i)) ∧
      ∀ h h', LiesOverBetween (fun r s => Θ (γ t r s)) (fun c q => Θ (κ t c q)) h h' U := by
    intro Θ S t ht hS hSN hid hmaps
    have hin : ∀ q ∈ S, ∀ i, τ i = t → q.2 ≠ a i ∧ q.2 ≠ b i ∧
        (q.2 ∈ Icc (a i) (b i) → q.1 ∈ O i) := by
      intro q hq i hi
      rcases mem_iInter.1 (hSN q hq).1 i with h | h | h
      · exact absurd hi.symm h
      · exact ⟨h.2.1.ne', h.2.2.ne, fun _ => h.1⟩
      · exact ⟨fun e => h (mem_of_eq_of_mem e (left_mem_Icc.2 (hab i))),
          fun e => h (mem_of_eq_of_mem e (right_mem_Icc.2 (hab i))), fun e => absurd e h⟩
    refine ⟨fun top => (hp.isRegularHeight_level ht top).map (hp.continuous_strand t) hS hid hmaps
      fun q hq e => ?_, fun i hi => ⟨?_, ?_, ?_⟩,
      fun h h' => (hp.liesOverBetween ht h h').map hid hmaps fun q hq _ => (hSN q hq).2.2.1⟩
    · have := (hSN q hq).2.2.2
      rw [e] at this
      cases top <;> simp [level] at this
    · exact (hi ▸ hra i).map (hp.continuous_strand t) hS hid hmaps fun q hq => (hin q hq i hi).1
    · exact (hi ▸ hrb i).map (hp.continuous_strand t) hS hid hmaps fun q hq => (hin q hq i hi).2.1
    · exact (hi ▸ hO i).map hid hmaps fun q hq => (hin q hq i hi).2.2
  have hκN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, (t, κ t c q) ∈ N := by
    intro t ht c q hq
    refine mem_iInter.2 fun i => ?_
    by_cases hti : t = τ i
    · subst hti
      by_cases hh : (κ (τ i) c q).2 ∈ Icc (a i) (b i)
      · exact Or.inr (Or.inl ⟨(hO i).2 c q hq hh,
          lt_of_le_of_ne hh.1 ((hra i).1 c q hq).symm, lt_of_le_of_ne hh.2 ((hrb i).1 c q hq)⟩)
      · exact Or.inr (Or.inr hh)
    · exact Or.inl hti
  -- contracting the coupons
  obtain ⟨Φ₁, Z, C, hΦ, hZ⟩ := hp.exists_couponContraction hNo hκN
  have hΦt : ∀ e t, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (Φ₁ e t) :=
    fun e t => hΦ.smooth.comp ((contMDiff_const (c := e)).prodMk
      ((contMDiff_const (c := t)).prodMk contMDiff_id))
  have hγt : ∀ t r, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (γ t r) := fun t r =>
    (hp.strand_contMDiff r).comp (contDiff_const.prodMk contDiff_id).contMDiff
  set c : Fin Γ.ribbons → ℝ × ℝ → M × ℝ := fun r z => Φ₁ (1, 1) z.1 (γ z.1 r z.2) with hc
  have hcs : ∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (c r) := fun r =>
    hΦ.smooth.comp ((contMDiff_const (c := ((1, 1) : ℝ × ℝ))).prodMk
      (contDiff_fst.contMDiff.prodMk (hp.strand_contMDiff r)))
  set E : Set (ℝ × M × ℝ) := Cᶜ ∩ N'
  have hEo : IsOpen E := hΦ.isCompact_C.isClosed.isOpen_compl.inter
    (hNo.inter (isOpen_univ.prod (U.isOpen.prod isOpen_Ioo)))
  obtain ⟨n, φ, hφ, hsupp, hclos⟩ := exists_height_perturbation hcs hEo fun r t ht s hs h0 => by
    have hnC : (t, c r (t, s)) ∉ C := fun h =>
      one_ne_zero ((hΦ.strand_mem t ht r s hs h 1 ⟨zero_le_one, le_rfl⟩).2 h0).1
    refine ⟨⟨hnC, ?_⟩, ?_⟩
    · by_cases hm : (t, γ t r s) ∈ Z
      · exact hZ (hΦ.mapsTo _ t _ hm)
      have hval := hvalid (Φ₁ (1, 1) t) (Prod.mk t ⁻¹' Z) t ht
        (hΦ.isCompact_Z.isClosed.preimage (Continuous.prodMk_right t)) (fun q hq => hZ hq)
        (hΦ.eq_of_notMem _ t) (hΦ.mapsTo _ t)
      refine ⟨mem_iInter.2 fun i => ?_, trivial, ?_⟩
      · by_cases hti : τ i = t
        · obtain ⟨h1, h2, h3⟩ := hval.2.1 i hti
          by_cases hh : (c r (t, s)).2 ∈ Icc (a i) (b i)
          · exact Or.inr (Or.inl ⟨h3.1 r s hs hh,
              lt_of_le_of_ne hh.1 fun e => h1.2 r s hs e.symm h0,
              lt_of_le_of_ne hh.2 fun e => h2.2 r s hs e h0⟩)
          · exact Or.inr (Or.inr hh)
        · exact Or.inl (Ne.symm hti)
      · have hγ' : c r (t, s) = γ t r s := hΦ.eq_of_notMem _ t _ hm
        rw [hγ']
        obtain ⟨hU, h | ⟨h, -⟩⟩ := hp.strand_cases ht r hs
        · exact ⟨hU, h⟩
        · rcases h with h | h
          · exact absurd h0 ((hval.1 false).2 r s hs (show (c r (t, s)).2 = _ from hγ' ▸ h))
          · exact absurd h0 ((hval.1 true).2 r s hs (show (c r (t, s)).2 = _ from hγ' ▸ h))
    · have hd := spaceDeriv_comp_space (Θ := Φ₁ (1, 1) t) (g := γ t r) (x := s)
        ((hΦt _ t).mdifferentiableAt (by simp)) ((hγt t r).mdifferentiableAt (by simp)) 1
      intro e
      refine hp.velocity_ne t ht r s hs
        (injective_of_det3_pos (spaceMapCLM (Φ₁ (1, 1) t) (γ t r s))
          ((hΦ.bijective 1 1 t one_pos).2 (γ t r s)) ?_)
      rw [map_zero]
      exact hd.symm.trans e
  obtain ⟨p, hgood, hsmall⟩ := ((mem_closure_iff_frequently.1 hclos).and_eventually
    (eventually_bijective_heightShift hφ fun i => (hsupp i).1)).exists
  -- both steps
  set S : Set (ℝ × M × ℝ) := ⋃ i, tsupport (φ i)
  have hSE : S ⊆ E := iUnion_subset fun i => (hsupp i).2
  set Z' : Set (ℝ × M × ℝ) := Z ∪ S with hZ'
  have hZ'c : IsCompact Z' := hΦ.isCompact_Z.union (isCompact_iUnion fun i => (hsupp i).1)
  have hZ'N : Z' ⊆ N' := union_subset hZ fun z hz => (hSE hz).2
  set Ψ : ℝ × ℝ → ℝ → M × ℝ → M × ℝ :=
    fun e t q => heightShift φ (e.1 • p) t (Φ₁ e t q) with hΨ
  have hΨs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : (ℝ × ℝ) × ℝ × M × ℝ => Ψ z.1 z.2.1 z.2.2) := by
    refine (contMDiff_heightShift hφ).comp (ContMDiff.prodMk
      (f := fun z : (ℝ × ℝ) × ℝ × M × ℝ => ((z.1.1 • p, z.2.1) : (Fin n → ℝ) × ℝ)) ?_ hΦ.smooth)
    exact (ContDiff.contMDiff (f := fun w : (ℝ × ℝ) × ℝ => ((w.1.1 • p, w.2) : (Fin n → ℝ) × ℝ))
      (by fun_prop)).comp (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))
  have hΨid : ∀ e t q, (t, q) ∉ Z' → Ψ e t q = q := by
    intro e t q hq
    simp only [hZ', mem_union, not_or] at hq
    simp only [hΨ, hΦ.eq_of_notMem e t q hq.1]
    exact heightShift_of_notMem hq.2
  have hΨmaps : ∀ e : ℝ × ℝ, e.1 ∈ Icc (0 : ℝ) 1 → ∀ t q, (t, q) ∈ Z' → (t, Ψ e t q) ∈ Z' := by
    intro e he t q hq
    have h1 : (t, Φ₁ e t q) ∈ Z' := by
      by_cases hm : (t, q) ∈ Z
      · exact Or.inl (hΦ.mapsTo e t q hm)
      · rwa [hΦ.eq_of_notMem e t q hm]
    by_cases hm : (t, Φ₁ e t q) ∈ S
    · refine Or.inr (by_contra fun h => h ?_)
      have h2 : Ψ e t q = Φ₁ e t q :=
        (hsmall e.1 he t).1.1 (heightShift_of_notMem h)
      rwa [h2]
    · rwa [show Ψ e t q = Φ₁ e t q from heightShift_of_notMem hm]
  have hΨvalid : ∀ e : ℝ × ℝ, e.1 ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (0 : ℝ) 1, _ := fun e he t ht =>
    hvalid (Ψ e t) (Prod.mk t ⁻¹' Z') t ht (hZ'c.isClosed.preimage (Continuous.prodMk_right t))
      (fun q hq => hZ'N hq) (hΨid e t) (hΨmaps e he t)
  have hfix : ∀ e t y, (t, y) ∈ C → ∀ᶠ q in 𝓝 y, heightShift φ e t q = q := fun e t y hy =>
    (eventually_heightShift_eq_self fun h => (hSE h).1 hy).mono fun q hq => hq e
  -- at the end finitely many critical points
  have hfin : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r,
      {s ∈ Icc (0 : ℝ) 1 | deriv (fun y => (Ψ (1, l) t (γ t r y)).2) s = 0}.Finite := by
    intro l hl t ht r
    refine (((finite_singleton (1 : ℝ)).insert 0).union (hgood r t ht)).subset ?_
    rintro s ⟨hs, h0⟩
    by_cases hC : (t, Φ₁ (1, 1) t (γ t r s)) ∈ C
    · obtain ⟨hmem, hspeed⟩ := hΦ.strand_mem t ht r s hs hC l hl
      have hev : (fun y => (Ψ (1, l) t (γ t r y)).2) =ᶠ[𝓝 s]
          fun y => (Φ₁ (1, l) t (γ t r y)).2 := by
        filter_upwards [((hΦt (1, l) t).comp (hγt t r)).continuous.continuousAt.eventually
          (hfix _ t _ hmem)] with y hy using congrArg Prod.snd hy
      rw [hev.deriv_eq] at h0
      rcases (hspeed h0).2 with h | h <;> simp [h]
    · refine Or.inr ⟨hs, ?_⟩
      have hev : (fun y => (Ψ (1, l) t (γ t r y)).2) =ᶠ[𝓝 s]
          fun y => (c r (t, y)).2 + ∑ i, p i * φ i (t, c r (t, y)) := by
        filter_upwards [hΦ.strand_notMem t ht r s hC l] with y hy
        simp only [hΨ, hy, one_smul, hc]
        rfl
      rwa [hev.deriv_eq] at h0
  -- cutting heights
  have hcont : ∀ {Y : Type} [TopologicalSpace Y] {f : Y → M × ℝ} {g : Y → ℝ × ℝ},
      Continuous f → Continuous g → Continuous fun y => Ψ (1, (g y).2) (g y).1 (f y) :=
    fun hf hg => hΨs.continuous.comp
      ((continuous_const.prodMk hg.snd).prodMk (hg.fst.prodMk hf))
  let Concl : ℝ → ℝ → Set ι → Prop := fun t l J => ∃ L : Finset ℝ, ↑L ⊆ Icc (0 : ℝ) 1 ∧
    0 ∈ L ∧ 1 ∈ L ∧ (∀ i ∈ J, a i ∈ L ∧ b i ∈ L) ∧
    (∀ h ∈ L, IsRegularHeight (fun r s => Ψ (1, l) t (γ t r s))
      (fun c q => Ψ (1, l) t (κ t c q)) h) ∧
    ∀ h ∈ L, ∀ h' ∈ L, h < h' → (∀ x ∈ L, x ∉ Ioo h h') → ∃ W : Opens M, P W ∧ W ≤ U ∧
      LiesOverBetween (fun r s => Ψ (1, l) t (γ t r s)) (fun c q => Ψ (1, l) t (κ t c q)) h h' W ∧
      ∀ i ∈ J, Icc h h' ⊆ Icc (a i) (b i) → W ≤ O i
  have key : ∀ T ∈ Icc (0 : ℝ) 1, ∀ J : Set ι, (∀ j ∈ J, τ j = T) →
      ∀ᶠ z in 𝓝 (T, (0 : ℝ)), z.1 ∈ Icc (0 : ℝ) 1 → z.2 ∈ Icc (0 : ℝ) 1 →
        (∀ j ∈ J, τ j = z.1) → Concl z.1 z.2 J := by
    intro T hT J hJ
    set L₀ : Finset ℝ := J.toFinite.toFinset.image a ∪ J.toFinite.toFinset.image b with hL₀
    have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hLV := eventually_exists_levels hP
      (γ := fun r (z : ℝ × ℝ) s => Ψ (1, z.2) z.1 (γ z.1 r s))
      (κ := fun c (z : ℝ × ℝ) q => Ψ (1, z.2) z.1 (κ z.1 c q)) (Λ₀ := {(T, 0)})
      (fun r => hcont ((hp.strand_contMDiff r).continuous.comp
        (continuous_fst.fst.prodMk continuous_snd)) continuous_fst)
      (fun c => hcont ((hp.plaque_contMDiff c).continuous.comp
        (continuous_fst.fst.prodMk continuous_snd)) continuous_fst)
      (by rintro _ rfl r; exact hfin 0 h00 T hT r)
      (by
        rintro _ rfl c q hq q' hq'
        simp only [hΨ, hΦ.plaque_point T hT c q hq q' hq'])
      (by
        rintro _ rfl r s hs
        exact ((hΨvalid (1, 0) h01 T hT).2.2 _ _).1 r s hs ⟨le_rfl, le_rfl⟩)
      (by
        rintro _ rfl c q hq
        exact ((hΨvalid (1, 0) h01 T hT).2.2 _ _).2 c q hq ⟨le_rfl, le_rfl⟩)
      (fun j : J => a j) (fun j : J => b j) (fun j : J => O j)
      (by rintro _ rfl ⟨j, hj⟩; exact ((hΨvalid (1, 0) h01 T hT).2.1 j (hJ j hj)).2.2.1)
      (by rintro _ rfl ⟨j, hj⟩; exact ((hΨvalid (1, 0) h01 T hT).2.1 j (hJ j hj)).2.2.2)
      L₀ (by
        intro x hx
        simp only [hL₀, Finset.coe_union, Finset.coe_image, Set.Finite.coe_toFinset] at hx
        rcases hx with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
        · exact ha j
        · exact hb j)
    rw [nhdsSet_singleton] at hLV
    filter_upwards [hLV] with z hz hz1 hz2 hzJ
    have hval := hΨvalid (1, z.2) h01 z.1 hz1
    obtain ⟨L, hL, hL0, hreg, hW⟩ := hz (hfin z.2 hz2 z.1 hz1) (by
      intro h hh
      simp only [hL₀, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Set.Finite.mem_toFinset] at hh
      rcases hh with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact hval.1 false
      · exact hval.1 true
      · exact (hval.2.1 j (hzJ j hj)).1
      · exact (hval.2.1 j (hzJ j hj)).2.1)
    refine ⟨L, hL, hL0 (by simp), hL0 (by simp), fun j hj => ⟨hL0 ?_, hL0 ?_⟩, hreg,
      fun h hh h' hh' hlt hno => ?_⟩
    · simp only [hL₀, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Set.Finite.mem_toFinset]
      exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
    · simp only [hL₀, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Set.Finite.mem_toFinset]
      exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))
    · obtain ⟨W, hPW, hWU, hγW, hκW, hWO⟩ := hW h hh h' hh' hlt hno
      exact ⟨W, hPW, hWU, ⟨hγW, hκW⟩, fun j hj => hWO ⟨j, hj⟩⟩
  -- one factor of contraction for all times
  have hA : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      -- the repeated hypothesis is needed at the nearby times
      t ∈ Icc (0 : ℝ) 1 → l ∈ Icc (0 : ℝ) 1 → Concl t l ∅ :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      ((continuous_swap.tendsto ((0 : ℝ), t)).eventually (key t ht ∅ (by simp))).mono
        fun z hz ht' hl => hz ht' hl (by simp)
  have hB : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ i, l ∈ Icc (0 : ℝ) 1 → Concl (τ i) l {j | τ j = τ i} :=
    eventually_all.2 fun i =>
      (((Continuous.prodMk_right (τ i)).tendsto 0).eventually
        (key (τ i) (hτ i) {j | τ j = τ i} fun _ h => h)).mono
        fun l hl hlI => hl (hτ i) hlI fun _ h => h
  obtain ⟨l₀, ⟨hlA, hlB⟩, hl₀⟩ := (((hA.and hB).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have hl₀I : l₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hl₀
  refine ⟨fun σ t => Ψ (σ, l₀) t, Prod.snd '' Z', ?_, hZ'c.image continuous_snd,
    image_subset_iff.2 fun z hz => (hZ'N hz).2.2, fun t q => ?_,
    fun σ t q hq => hΨid _ t q fun h => hq ⟨_, h, rfl⟩, fun σ hσ t ht => ⟨?_, fun q => ?_, ?_⟩,
    fun σ hσ i => (hΨvalid (σ, l₀) hσ (τ i) (hτ i)).2.1 i rfl, fun t ht => ?_⟩
  · exact hΨs.comp ((contMDiff_fst.prodMk_space (contMDiff_const (c := l₀))).prodMk
      contMDiff_snd)
  · simp only [hΨ, zero_smul, hΦ.zero]
    exact heightShift_zero t q
  · exact (hsmall σ hσ t).1.comp (hΦ.bijective σ l₀ t hl₀.1).1
  · exact det3_spaceMapDeriv_comp_pos
      ((contMDiff_heightShift hφ).comp ((contMDiff_const (c := (σ • p, t))).prodMk contMDiff_id))
      (hΦt _ t) ((hsmall σ hσ t).2 _) ((hΦ.bijective σ l₀ t hl₀.1).2 q)
  · intro k q hq
    have hev : (fun y => (Ψ (σ, l₀) t (κ t k y)).2) =ᶠ[𝓝 q]
        fun y => (Φ₁ (σ, l₀) t (κ t k y)).2 := by
      filter_upwards [((hΦt (σ, l₀) t).continuous.comp ((hp.plaque_contMDiff k).continuous.comp
        (Continuous.prodMk_right t))).continuousAt.eventually
          (hfix _ t _ (hΦ.plaque_mem (σ, l₀) t ht k q hq))] with y hy using congrArg Prod.snd hy
    show 0 < fderiv ℝ (fun y => (Ψ (σ, l₀) t (κ t k y)).2) q (0, 1)
    rw [hev.fderiv_eq]
    exact hΦ.upward σ l₀ hl₀.1 t ht k q hq
  · by_cases hex : ∃ i, τ i = t
    · obtain ⟨i, rfl⟩ := hex
      exact hlB i hl₀I
    · obtain ⟨L, hL, h0, h1, -, hreg, hW⟩ := hlA t ht ht hl₀I
      refine ⟨L, hL, h0, h1, fun i hi => absurd ⟨i, hi⟩ hex, hreg, fun h hh h' hh' hlt hno => ?_⟩
      obtain ⟨W, hPW, hWU, hLies, -⟩ := hW h hh h' hh' hlt hno
      exact ⟨W, hPW, hWU, hLies, fun i hi => absurd ⟨i, hi⟩ hex⟩

end RibbonGraphB

end
