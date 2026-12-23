import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.Covering
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Lifting a Seifert fibration to a regular covering

If no deck transformation other than `1` has a positive power carrying a point along its lifted
fibre, every fibred solid torus lifts to the covering, and the path components of the preimages of
fibres form a Seifert fibration of the covering space.

## Main results

* `Canon.SeifertCovering.isSeifertFibration_lift`
-/

noncomputable section

open Set Topology Function Filter

namespace Canon.SeifertCovering

variable {X N Γ : Type*} [TopologicalSpace X] [TopologicalSpace N] [Group Γ] [MulAction Γ X]
  {q : X → N} {F : Set (Set N)}

/-- The family of path components of the preimages of the fibres. -/
def liftedFibres (q : X → N) (F : Set (Set N)) : Set (Set X) :=
  {D | ∃ C ∈ F, ∃ x, q x ∈ C ∧ pathComponentIn (q ⁻¹' C) x = D}

/-- A fibred solid torus lifts to the covering as a fibred solid torus if the roots are trivial. -/
theorem exists_torus_lift (hq : IsQuotientCoveringMap q Γ)
    (huniq : ∀ C ∈ F, ∀ C' ∈ F, ∀ z ∈ C, z ∈ C' → C = C')
    (hroots : ∀ x, (fibreRoots q F x : Set Γ) ⊆ {1}) {p : ℤ} {k : ℕ} {φ : SolidTorus → N}
    (hk : 0 < k) (hφ : IsEmbedding φ) (hfib : ∀ t, φ '' fibredSolidTorusFiber p k t ∈ F) {x : X}
    {t₀ : SolidTorus} (hx : q x = φ t₀) :
    ∃ Φ : SolidTorus → X, IsEmbedding Φ ∧ (∀ t, q (Φ t) = φ t) ∧ Φ t₀ = x := by
  have hcov := hq.isCoveringMap
  obtain ⟨L, γ₀, s₀, hs₀, hL0, hLv, hint, hLroots⟩ :=
    exists_lift_turn hq huniq hk hφ hx.symm hfib
  obtain ⟨z₀, w₀⟩ := t₀
  obtain rfl : Circle.exp s₀ = z₀ := congrArg Prod.fst hs₀
  have hmem : γ₀ ∈ (fibreRoots q F (L (s₀, w₀)) : Set Γ) := by
    rw [hLroots]
    exact ⟨1, one_pos, 1, by simp⟩
  have hper : ∀ w, Periodic (fun s => L (s, w)) (2 * Real.pi) := fun w s => by
    simpa [show γ₀ = 1 from hroots _ hmem] using hint 1 s w
  let Φ : SolidTorus → X := fun t => L ((t.1 : ℂ).arg, t.2)
  have hΦL : Φ ∘ torusCover = L := funext fun ⟨s, w⟩ => by
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
    show L ((Circle.exp s : ℂ).arg, w) = L (s, w)
    rw [hj]
    exact (hper w).int_mul j s
  have hΦc : Continuous Φ := by
    have hquot : IsOpenQuotientMap torusCover :=
      ⟨Prod.map_surjective.2 ⟨Circle.exp_surjective, surjective_id⟩, continuous_torusCover,
        isLocalHomeomorph_circleExp.isOpenMap.prodMap IsOpenMap.id⟩
    rw [← hquot.continuous_comp_iff, hΦL]
    exact L.continuous
  have hΦq : ∀ t, q (Φ t) = φ t := fun t => by
    show q (L _) = _
    rw [hLv, torusCover, Circle.exp_arg]
  exact ⟨Φ, IsEmbedding.of_comp hΦc hcov.continuous (by
    rw [show q ∘ Φ = φ from funext hΦq]; exact hφ), hΦq, (congrFun hΦL (s₀, w₀)).trans hL0⟩

/-- With trivial roots the path components of the preimages of the fibres of a Seifert fibration
form a Seifert fibration of the covering space. -/
theorem isSeifertFibration_lift (hq : IsQuotientCoveringMap q Γ)
    (hroots : ∀ x, (fibreRoots q F x : Set Γ) ⊆ {1}) (hF : IsSeifertFibration F) :
    IsSeifertFibration (liftedFibres q F) := by
  have hcov := hq.isCoveringMap
  refine isSeifertFibration_of_charts ⟨?_, fun x => ?_⟩ ?_
  · rintro ⟨C, -, x, hx, h⟩
    exact (h ▸ mem_pathComponentIn_self (F := q ⁻¹' C) hx :)
  · obtain ⟨C, ⟨hC, hxC⟩, huniq⟩ := hF.1.2 (q x)
    refine ⟨_, ⟨⟨C, hC, x, hxC, rfl⟩, mem_pathComponentIn_self hxC⟩, ?_⟩
    rintro _ ⟨⟨C', hC', y, hy, rfl⟩, hxy⟩
    obtain rfl := huniq C' ⟨hC', show x ∈ q ⁻¹' C' from pathComponentIn_subset hxy⟩
    exact (pathComponentIn_congr hxy).symm
  rintro _ ⟨C, hC, x, hx, rfl⟩
  obtain ⟨p, k, φ, hk, hpk, hφ, hn, hfib⟩ := hF.2.2 C hC
  obtain ⟨t₀, ht₀⟩ := subset_of_mem_nhdsSet hn hx
  obtain ⟨Φ, hΦ, hΦq, hΦx⟩ := exists_torus_lift hq
    (fun C hC C' hC' z hz hz' => (hF.1.2 z).unique ⟨hC, hz⟩ ⟨hC', hz'⟩) hroots hk hφ hfib ht₀.symm
  -- the lifted fibres are the path components
  have hfibΦ : ∀ t, Φ '' fibredSolidTorusFiber p k t =
      pathComponentIn (q ⁻¹' (φ '' fibredSolidTorusFiber p k t)) (Φ t) := fun t => by
    apply Subset.antisymm
    · refine IsPathConnected.subset_pathComponentIn ?_ (mem_image_of_mem _
        (self_mem_fibredSolidTorusFiber t)) ?_
      · have hc : Continuous fun u : Circle =>
            ((u ^ k * t.1, rotateDisc (u ^ (-p)) t.2) : SolidTorus) :=
          ((continuous_pow k).mul continuous_const).prodMk
            (continuous_rotateDisc.comp ((continuous_zpow (-p)).prodMk continuous_const))
        have : PathConnectedSpace Circle :=
          Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
        exact (isPathConnected_range hc).image hΦ.continuous
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨s, hs, (hΦq s).symm⟩
    · rintro y ⟨β, hβ⟩
      have hr : ∀ s, q (β s) ∈ range φ := fun s => image_subset_range φ _ (hβ s)
      let b : C(unitInterval, SolidTorus) := ⟨fun s => hφ.toHomeomorph.symm ⟨q (β s), hr s⟩,
        hφ.toHomeomorph.symm.continuous.comp ((hcov.continuous.comp β.continuous).subtype_mk _)⟩
      have hb : ∀ s, φ (b s) = q (β s) := fun s =>
        congrArg Subtype.val (hφ.toHomeomorph.apply_symm_apply ⟨q (β s), hr s⟩)
      have h0 : Φ (b 0) = β 0 := by
        rw [β.source]
        exact congrArg Φ (hφ.injective (by rw [hb, β.source, hΦq]))
      have h := congrFun (hcov.eq_of_comp_eq (g₁ := Φ ∘ b) (g₂ := β)
        (hΦ.continuous.comp b.continuous) β.continuous
        (funext fun s => by simp only [Function.comp_apply, hΦq, hb]) 0 h0) 1
      rw [β.target] at h
      obtain ⟨s, hs, hsy⟩ := hβ 1
      exact ⟨b 1, hφ.injective (hsy.trans (hb 1).symm) ▸ hs, h⟩
  refine ⟨p, k, Φ, hk, hpk, hΦ, mem_nhdsSet_iff_forall.2 fun y hy => ?_, fun t =>
    ⟨_, hfib t, Φ t, ⟨t, self_mem_fibredSolidTorusFiber t, (hΦq t).symm⟩, (hfibΦ t).symm⟩⟩
  have hCt : φ '' fibredSolidTorusFiber p k t₀ = C :=
    (hF.1.2 (q x)).unique ⟨hfib _, t₀, self_mem_fibredSolidTorusFiber _, ht₀⟩ ⟨hC, hx⟩
  obtain ⟨t, -, rfl⟩ : y ∈ Φ '' fibredSolidTorusFiber p k t₀ := by
    rw [hfibΦ, hCt, hΦx]
    exact hy
  -- near `Φ t` every point is the lift of a point of the torus
  obtain ⟨e, het, he⟩ := hcov.isLocalHomeomorph (Φ t)
  have : Nonempty SolidTorus := ⟨t⟩
  have hint : ∀ᶠ z in 𝓝 (Φ t), q z ∈ range φ :=
    hcov.continuous.continuousAt.preimage_mem_nhds (by
      exact mem_nhdsSet_iff_forall.1 hn _ (show Φ t ∈ q ⁻¹' C from pathComponentIn_subset hy))
  have hback : ContinuousAt (fun z => invFun φ (q z)) (Φ t) := by
    rw [hφ.isInducing.continuousAt_iff]
    exact hcov.continuous.continuousAt.congr (hint.mono fun z hz => (invFun_eq hz).symm)
  have hmem : ∀ᶠ z in 𝓝 (Φ t), Φ (invFun φ (q z)) ∈ e.source :=
    (hΦ.continuous.continuousAt.comp hback).preimage_mem_nhds (e.open_source.mem_nhds (by
      show Φ (invFun φ (q (Φ t))) ∈ e.source
      rw [hΦq, Function.leftInverse_invFun hφ.injective t]
      exact het))
  filter_upwards [e.open_source.mem_nhds het, hmem, hint] with z hze hΦe hz
  exact ⟨_, e.injOn hΦe hze (by rw [← he, hΦq, invFun_eq hz])⟩

end Canon.SeifertCovering

end
