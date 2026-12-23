/-
The lower end of an exceptional slab.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.LevelGraph
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelAlign
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleDegree
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleEnd
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlabGraphs
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlabLevels

/-!
# The lower end of an exceptional slab

Below the lower saddle `v` of an exceptional slab there is a low arc and just above it all arcs
span. For small margins `ρ` and small radii `r` the band between `v - ρ` and the level
`v + r ^ 2` is a column: the arcs `k` and `k + 1` of the spanning level go into short caps on both
edges at `v - ρ`, whose classes are given by one path `L`, which conjugates the runs of the two
arcs, and a map to the circle counts the closed runs through them. The other arcs persist, with
their classes, and the crossings at `v - ρ` keep the seam. For the upper end take the slab
of the opposite height.

## Main results

* `Manifold3.SeifertIsotopy.IsCrossings.lt_add_of_period`
* `Manifold3.SeifertIsotopy.Thin.IsEventSlab.seam_crossings`
* `Manifold3.SeifertIsotopy.Thin.IsEventSlab.eventually_exists_lowerEnd`
-/

open Set Function Filter Topology Port Surface Bruschlinsky AlgebraicTopology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- **Neighbouring crossings are less than a period apart** where more crossings than periods
fill a unit of the line. -/
theorem IsCrossings.lt_add_of_period {f : ℝ → ℝ} {t : ℝ} {θ : ℤ → ℝ} (hθ : IsCrossings f t θ)
    {α n : ℕ} (hper : ∀ s, f (s + (α : ℝ)⁻¹) = f s) (hθn : ∀ i, θ (i + n) = θ i + 1) (hα : 0 < α)
    (hαn : α < n) (i : ℤ) : θ (i + 1) < θ i + (α : ℝ)⁻¹ := by
  have hmove : IsCrossings f t fun l => θ l + (α : ℝ)⁻¹ := by
    refine ⟨fun l l' hl => by simpa using hθ.mono hl, fun s => ⟨fun hs => ?_, ?_⟩⟩
    · obtain ⟨l, hl⟩ := (hθ.iff (s - (α : ℝ)⁻¹)).1 (by
        rw [← hper, sub_add_cancel]
        exact hs)
      exact ⟨l, by rw [hl, sub_add_cancel]⟩
    · rintro ⟨l, rfl⟩
      rw [hper]
      exact (hθ.iff _).2 ⟨l, rfl⟩
  obtain ⟨j, hj⟩ := hmove.exists_shift hθ
  have hmul : ∀ k : ℕ, θ i + k * (α : ℝ)⁻¹ = θ (i + k * j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ih, hj, add_assoc]
  have h1 := hmul α
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hα.ne'), ← hθn] at h1
  have h2 : (n : ℤ) = α * j := by
    have := hθ.mono.injective h1
    linarith
  have h3 : (1 : ℤ) < j := by
    by_contra hj1
    nlinarith [show (α : ℤ) < n from Int.ofNat_lt.2 hαn]
  rw [hj]
  exact hθ.mono (by linarith)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {γ : ℝ → M} {α : ℕ}
  {a : ℝ × ℝ → M} {U : Set ℝ} {t₀ v w t₁ : ℝ} {V V' : Set M} {Φ Φ' : C(SolidTorus, M)}
  {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' κ κ' : ℤ}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- **Crossings carried along the edges keep the seam.** Crossings of one level joined to those of
another by segments of the edges inside the slab match up across the seam as those do. -/
theorem Thin.IsEventSlab.seam_crossings (hs : IsEventSlab h γ α a U t₀ v w t₁)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a)
    (hseam : ∀ x, a (1, x) = a (-1, x + δ)) {c c' t : ℝ} (hc : Icc c c' ⊆ Icc t₀ t₁)
    {θ θ' θ₁ θ₁' : ℤ → ℝ} {e : ℤ} (he : ∀ i, θ' i + δ = θ (i + e))
    (h₁ : IsCrossings (fun s => h (a (-1, s))) t θ₁)
    (h₁' : IsCrossings (fun s => h (a (1, s))) t θ₁')
    (hedge : ∀ l, ({-1} ×ˢ uIcc (θ₁ l) (θ l) : Set (ℝ × ℝ)) ⊆ bandDomain (h ∘ a) c c' ∧
      ({1} ×ˢ uIcc (θ₁' l) (θ' l) : Set (ℝ × ℝ)) ⊆ bandDomain (h ∘ a) c c') (i : ℤ) :
    θ₁' i + δ = θ₁ (i + e) := by
  have hg : ContDiff ℝ ∞ (h ∘ a) := contMDiff_iff_contDiff.1 (hh.comp B.smooth)
  refine eq_of_uIcc_subset (f := fun s => (h ∘ a) (-1, s))
    (hg.continuous.comp (by fun_prop)) (S := Icc c c') (fun x hx hd0 => ?_) (x := θ (i + e))
    (fun x hx => ?_) (fun x hx => ?_) ?_
  · exact hs.edge_deriv_ne hh B (z := (-1, x)) (by simp) (hc hx)
      ((hasDerivAt_edge hg (-1) x).deriv ▸ hd0)
  · show h (a (-1, x)) ∈ Icc c c'
    rw [← sub_add_cancel x δ, ← hseam]
    refine ((hedge i).2 (mk_mem_prod (mem_singleton _) ?_)).2
    rw [← he, mem_uIcc] at hx
    rw [mem_uIcc]
    rcases hx with hx | hx
    exacts [Or.inr ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩]
  · exact ((hedge (i + e)).1 (mk_mem_prod (mem_singleton _)
      (uIcc_comm (θ (i + e)) (θ₁ (i + e)) ▸ hx))).2
  · show h (a (-1, θ₁' i + δ)) = h (a (-1, θ₁ (i + e)))
    rw [← hseam]
    exact ((h₁'.iff _).2 ⟨i, rfl⟩).trans ((h₁.iff _).2 ⟨_, rfl⟩).symm

/-- **The lower end of a slab.** The discs are on the side `V`, the band is pushed into `V'`. -/
theorem Thin.IsEventSlab.eventually_exists_lowerEnd (hs : IsEventSlab h γ α a U t₀ v w t₁)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a) (Gp : IsGeneralPosition h γ a)
    (hS : IsStripSide a V Φ ψ δ q κ) (hS' : IsStripSide a V' Φ' ψ' δ' q' κ')
    (hVV : Disjoint V V') (hcompl : V ∪ V' = (a '' strip)ᶜ) (hq : q ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ 2 < ρ ∧ ∀ {ta : ℝ}, ta = v + r ^ 2 →
      ∀ [ConnectedSpace {y : M // h y = ta}] {N : ℕ}, IsHomologyFinite {y : M // h y = ta} N →
      ∀ {n : ℕ} {τ : ℤ} {θ θ' : ℤ → ℝ} {u : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}}
        {cc : ZMod n → C(I, {y : M // h y = ta})} (G : IsBandGraph γ a h ta τ θ θ' u P cc),
      StrictMono θ → StrictMono θ' → IsArcGraph P cc → α < n → Even n →
      ∀ {e e' : ℤ}, (∀ i, θ' i + δ = θ (i + e)) → (∀ i, θ' i + δ' = θ (i + e')) →
        Even (τ + e) → Even (τ + e') →
        IsMeridianDiscSide ⟨Subtype.val, continuous_subtype_val⟩ (graph P cc) Φ
          (IsStripSide.liftArc ψ G.family.arc) (τ + e) n →
        (∀ (l : ℤ) (y : {y : M // h y = ta}), IsAdjacentFace
            ⟨Subtype.val, continuous_subtype_val⟩ Φ' (IsStripSide.liftArc ψ' G.family.arc) l
            (connectedComponentIn (graph P cc)ᶜ y) →
          eulerCharacteristic ↥(connectedComponentIn (graph P cc)ᶜ y) = 0) →
      ∀ {Θ : ℝ → M → M} {c d T : ℝ} {η : I}
        (hp : IsBandPushed h γ Θ a c d T Φ' ψ' (v - ρ) (w + ρ) η)
        (hp' : IsPushed h γ Θ c d T Φ' (IsStripSide.liftArc ψ' G.family.arc) (τ + e') κ' η)
        (hta : ta ∈ Icc (v - ρ) (w + ρ)),
        (∀ x, h (Φ' (coverMap x)) ∈ Icc (v - ρ) (w + ρ) → x ∈ pushDomain h Φ' c d η) →
        (∀ x, IsFreeGroup (FundamentalGroup (LevelOff h γ T) x)) →
      ∃ (k : ℤ) (θ₁ θ₁' : ℤ → ℝ) (L : Path (hp'.base k) (hp'.base (k + 1))) (Z : C(I, Cover))
        (f : C(LevelOff h γ T, Circle)),
        (IsCrossings (fun s => h (a (-1, s))) (v - ρ) θ₁ ∧
          IsCrossings (fun s => h (a (1, s))) (v - ρ) θ₁' ∧
          (∀ l, θ₁ (l + n) = θ₁ l + 1) ∧ (∀ l, θ₁' (l + n) = θ₁' l + 1) ∧
          ∀ l, ({-1} ×ˢ uIcc (θ₁ l) (θ l) : Set (ℝ × ℝ)) ⊆ bandDomain (h ∘ a) (v - ρ) ta ∧
            ({1} ×ˢ uIcc (θ₁' l) (θ' l) : Set (ℝ × ℝ)) ⊆ bandDomain (h ∘ a) (v - ρ) ta) ∧
        ((∀ s, Z s ∈ pushDomain h Φ' c d η) ∧ Z 0 = IsStripSide.liftArc ψ' G.family.arc k 0 ∧
          Z 1 = IsStripSide.liftArc ψ' G.family.arc (k + 1) 0 ∧
          ∀ s, ((L s : {y : M // h y = T}) : M) = pushProj h Θ T Φ' η (Z s)) ∧
        (∃ cap, IsSideArc (h ∘ a) (v - ρ) (-1) (θ₁ k) (θ₁ (k + 1)) cap ∧
          θ₁ (k + 1) < θ₁ k + (α : ℝ)⁻¹ ∧
          hp.IsArcClass cap (G.bandCorner hta k) (G.bandCorner hta (k + 1))
            (Path.Homotopic.Quotient.mk L)) ∧
        (∃ cap, IsSideArc (h ∘ a) (v - ρ) 1 (θ₁' (k + τ)) (θ₁' (k + 1 + τ)) cap ∧
          θ₁' (k + 1 + τ) < θ₁' (k + τ) + (α : ℝ)⁻¹ ∧
          hp.IsArcClass cap (G.bandCorner hta (k + (τ + e')))
            (G.bandCorner hta (k + 1 + (τ + e')))
            (((Path.Homotopic.Quotient.mk (hp'.arc k)).symm.trans
              (Path.Homotopic.Quotient.mk L)).trans
                (Path.Homotopic.Quotient.mk (hp'.arc (k + 1))))) ∧
        (∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + e') = n * jc → q' * jc + κ' * k' ≠ 0 →
          ∀ (el : hp'.base k = hp'.base (k + k' * (τ + e')))
            (el' : hp'.base (k + 1) = hp'.base (k + 1 + k' * (τ + e'))),
            ((L.trans ((hp'.run (k + 1) k').cast rfl el')).trans L.symm).Homotopic
              ((hp'.run k k').cast rfl el)) ∧
        (∀ k' : ℕ, 0 < k' → (∀ i : ℕ, i < k' → (n : ℤ) ∣ i * (τ + e') → i = 0) →
          ∀ jc : ℤ, (k' : ℤ) * (τ + e') = n * jc → ∀ l ∈ ({k, k + 1} : Set ℤ),
          ∀ el : hp'.base l = hp'.base (l + k' * (τ + e')),
          IsUnit (Multiplicative.toAdd (loopDegree (hp'.base l) f (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((hp'.run l k').cast rfl el)))))) ∧
        (∀ l : ℤ, (∀ i : ℕ, ¬(n : ℤ) ∣ l + i * (τ + e') - k ∧
            ¬(n : ℤ) ∣ l + i * (τ + e') - (k + 1)) →
          ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + e') = n * jc →
          ∀ el : hp'.base l = hp'.base (l + k' * (τ + e')),
          loopDegree (hp'.base l) f (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((hp'.run l k').cast rfl el))) = 1) ∧
        (∀ i, θ₁' i + δ' = θ₁ (i + e')) ∧
        ∀ l : ℤ, ¬(n : ℤ) ∣ l - k → ¬(n : ℤ) ∣ l - (k + 1) →
          ∃ wA, IsBandArc (h ∘ a) (v - ρ) wA ∧ wA (-1) = (-1, θ₁ l) ∧ wA 1 = (1, θ₁' (l + τ)) ∧
            hp.IsArcClass wA (G.bandCorner hta l) (G.bandCorner hta (l + (τ + e')))
              (Path.Homotopic.Quotient.mk (hp'.arc l)) := by
  obtain ⟨z, hz, hev⟩ := hs.exists_eventually_saddle_margin hh B Gp
  have hzs : |z.1| ≤ 1 := hz.inside.le
  have hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0 := hs.regular _ (by
    rw [show h (a z) = v from hz.value]
    exact ⟨hs.lower.le, by linarith [hs.lt, hs.upper]⟩)
  filter_upwards [hev, Ioo_mem_nhdsGT (sub_pos.2 hs.lt), Ioo_mem_nhdsGT (sub_pos.2 hs.lower)]
    with ρ hρ ⟨hρ₀, hρvw⟩ ⟨_, hρlow⟩
  obtain ⟨⟨c₀, A, A', cap₀, hlow, -⟩, hband, ch, rad, hB⟩ := hρ
  obtain ⟨-, hspan, hsimple⟩ := hband (v + ρ) (right_mem_Ioc.2 (by linarith))
  obtain ⟨η₁, hη₁, hcol⟩ := exists_saddleColumn hsimple hB hspan hlow
  obtain ⟨η₂, hη₂, W, W', hW, hchord⟩ := exists_saddleChord hh B hB hreg hS'.isOpen hS.isOpen
    hVV.symm ((union_comm _ _).trans hcompl) (hS'.band_subset_closure (mem_image_of_mem a hzs))
    (hS.band_subset_closure (mem_image_of_mem a hzs))
  obtain ⟨η₃, hη₃, hdeg⟩ := hS'.exists_saddleDegree hS hh B hVV.symm
    ((union_comm _ _).trans hcompl) hB hreg
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hη₁ hη₂) (lt_min hη₃
    (lt_min hB.pos (lt_min one_pos hρ₀))))] with r ⟨hr₀, hr⟩
  simp only [lt_min_iff] at hr
  obtain ⟨⟨hr₁, hr₂⟩, hr₃, hrb, hr1, hrρ⟩ := hr
  refine ⟨by nlinarith, ?_⟩
  intro ta hta_eq _ N hN n τ θ θ' u P cc G hmono hmono' hP hαn hn e e' he he' hsh hsh' hd hχ Θ c d T
    η hp hp' hta hdom hfree
  rw [← show h (a z) = v from hz.value] at hta_eq
  subst hta_eq
  have : NeZero n := ⟨by omega⟩
  have : CompactSpace {y : M // h y = h (a z) + r ^ 2} := isCompact_iff_compactSpace.1
    (isClosed_eq hh.continuous continuous_const : IsClosed {y | h y = _}).isCompact
  have hlevel : h (a z) + r ^ 2 ∈ Icc t₀ t₁ := by
    rw [show h (a z) = v from hz.value]
    constructor <;> nlinarith [hs.lower, hs.lt, hs.upper]
  obtain ⟨_⟩ := exists_chartedSpace_level hh fun y hy => hs.regular y (hy ▸ hlevel)
  have hθ := G.isCrossings_left hmono
  have hθ' := G.isCrossings_right hmono'
  obtain ⟨-, -, -, hcolumn⟩ := hcol r ⟨hr₀, hr₁⟩
  obtain ⟨k, m, ν, θ₁, θ₁', hC⟩ := hcolumn n τ θ θ' u G.family hθ hθ'
  obtain ⟨⟨H, -, hlev, hside, hone, hends, hins, hheight, hor⟩, -⟩ := hchord r ⟨hr₀, hr₂⟩
  have htaIoo : h (a z) + r ^ 2 ∈ Ioo (v - ρ) (w + ρ) := by
    rw [show h (a z) = v from hz.value]
    constructor <;> nlinarith [hs.lt]
  have hle : v - ρ ≤ h (a z) + r ^ 2 := htaIoo.1.le
  have hta₀ : h (a z) + r ^ 2 ∈ Icc c d := by
    have hm := hp.height _ (IsBandPushed.mem_bandDomain_arc G hta 0 0) 0 η.2.1
    rw [show pushPoint Φ' 0 (ψ' (u 0 (2 * ((0 : I) : ℝ) - 1))) =
      a (u 0 (2 * ((0 : I) : ℝ) - 1)) by
        rw [pushPoint, ContinuousMap.comp_apply, ContinuousMap.comp_apply, shrinkCover_zero]
        exact hS'.lift _ (G.mem_strip 0 0), ← G.arcs, (cc (0 : ℤ) 0).2] at hm
    exact hm
  have hmeet : ∀ x : {y : M // h y = h (a z) + r ^ 2},
      (connectedComponent x ∩ graph P cc).Nonempty := fun x =>
    ⟨cc 0 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      Or.inr (mem_iUnion.2 ⟨0, mem_range_self 0⟩)⟩
  obtain ⟨L, Z, hZ, ⟨cap, hcap, hclass⟩, ⟨cap', hcap', hclass'⟩, hconj⟩ :=
    hp.exists_saddleEnd hS' hS B hVV.symm ((union_comm _ _).trans hcompl) G he' he hp' hP htaIoo
      hdom hq hfree hN hmeet hχ hd hsh hn (g := h ∘ a) (bandDomain_mono le_rfl htaIoo.2.le) hle
      G.family hC hr₀.le
      (fun x hx => hB.disc _ (by simp only [sqRadius]; nlinarith [hx.1, hx.2, hB.pos]))
      (hW.imp And.left And.left) H hlev hside hone hends hins
      (fun p => Icc_subset_Icc (by linarith [show h (a z) = v from hz.value]) htaIoo.2.le
        (hheight p)) hor
  obtain ⟨f, hf₁, hf₀⟩ := hdeg r ⟨hr₀, hr₃⟩ rfl G he' he hP hsh' hsh hn hχ hd hC.sign hC.mem
    hC.mem' hp hta hta₀
    fun x hx => pushDomain_mem_nhds hh.continuous hdom htaIoo hx
  have hshort : ∀ (c₁ : ℝ) (φ : ℤ → ℝ), |c₁| = 1 →
      IsCrossings (fun s => h (a (c₁, s))) (v - ρ) φ → (∀ l, φ (l + n) = φ l + 1) → ∀ i,
      φ (i + 1) < φ i + (α : ℝ)⁻¹ := fun c₁ φ hc hφ hφn i =>
    hφ.lt_add_of_period (fun s => hsimple.edge_period c₁ s hc) hφn
      (by have := B.two_le; omega) hαn i
  exact ⟨k, θ₁, θ₁', L, Z, f, ⟨hC.crossings, hC.crossings', hC.period, hC.period',
      fun l => ⟨hC.edge l, hC.edge' l⟩⟩, hZ,
    ⟨cap, hcap, hshort _ _ (by simp) hC.crossings hC.period k, hclass⟩,
    ⟨cap', hcap', by
      have := hshort 1 θ₁' (by simp) hC.crossings' hC.period' (k + τ)
      rwa [add_right_comm] at this, hclass'⟩, hconj, hf₁, hf₀,
    hs.seam_crossings hh B hS'.band_seam (Icc_subset_Icc (by linarith) hlevel.2) he' hC.crossings
      hC.crossings' fun l => ⟨hC.edge l, hC.edge' l⟩,
    fun l h₁ h₂ => hp.exists_isArcClass_persist hS' G he' hp' hta
      (bandDomain_mono le_rfl htaIoo.2.le) hle G.family hC h₁ h₂⟩

end Manifold3.SeifertIsotopy

end
