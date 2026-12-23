import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreShiftDegree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.RibbonSpanningSetup
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.StageCollar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreEdges
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreHalfEdges
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CorrespondsSubdivide
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonDetection
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonNull
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonSetup
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonSpanned

/-!
# Spanning chains with equal degrees on a surgery

For new cores shifted onto a subcomplex a width can be fixed before the collar fields, the cut-off
and the reading, below which the following holds on all narrow tubes: each component bounds a
longitude with meridians by ribbons, a chain of high weight and one in the thin collar, off the
barycentres of the subdivision, on which the shifted singular field of the subdivision and the
turned shift of minus its hybrid have the same degree. The chains are spanned by the ribbons: these
are the same for all components, their ends and the other two parts are off the middle weights, and
only ribbons of dual cycles without closed lifts near the core are used.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_collarTurn`
* `Canon.Link.IsSurgeryGluing.exists_width_seifert_degree`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon

namespace SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  (T' : SmoothTriangulation 3 M)

/-- There are finitely many barycentres. -/
theorem finite_barycentres : T'.barycentres.Finite := by
  refine Finite.image _ (Finite.of_finite_image ?_ Subtype.val_injective.injOn)
  exact (Set.toFinite (range fun s : Finset (Fin T'.numVertices) => simplexBarycentre s)).subset
    fun _ ⟨_, ⟨s, _, hs⟩, e⟩ => ⟨s, hs.symm.trans e⟩

/-- A barycentre of positive weight on some vertices has weight at least one over their number. -/
theorem inv_le_offWeight_of_mem_barycentres (D : Finset (Fin T'.numVertices)) {q : M}
    (hq : q ∈ T'.barycentres) (h0 : 0 < T'.offWeight D q) :
    1 / ((T'.numVertices : ℝ) + 1) ≤ T'.offWeight D q := by
  classical
  obtain ⟨x, ⟨s, -, hx⟩, rfl⟩ := hq
  simp only [offWeight, Homeomorph.symm_apply_apply, hx] at h0 ⊢
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0.ne'
  have hnn : ∀ u, 0 ≤ simplexBarycentre s u := fun u => by
    unfold simplexBarycentre
    split_ifs <;> positivity
  refine le_trans ?_ (Finset.single_le_sum (fun u _ => hnn u) hv)
  have hvs : v ∈ s := by_contra fun h => hne (if_neg h)
  rw [simplexBarycentre, if_pos hvs, one_div]
  refine inv_anti₀ (by exact_mod_cast Finset.card_pos.2 ⟨v, hvs⟩) ?_
  exact_mod_cast (card_finset_fin_le s).trans (Nat.le_succ _)

end SmoothTriangulation

namespace Link.IsSurgeryGluing

open FieldDegree SphereThree SmoothTriangulation RibbonCycle

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link} {τ : Fin L.numComponents → ℝ × ℂ →
      (EuclideanSpace ℝ (Fin 3))}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M}

omit [T2Space M] in
/-- The weight of the turn lies between zero and one. -/
theorem turnWeight_mem_Icc (g : L.IsSurgeryGluing o τ ψ σ) (x : (EuclideanSpace ℝ (Fin 3))) :
    turnWeight τ x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ i p, τ i p = x
  · obtain ⟨i, p, rfl⟩ := h
    rw [g.tubes.turnWeight_apply]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · push Not at h
    rw [turnWeight, tubeExtend_of_notMem h]
    exact ⟨zero_le_one, le_rfl⟩

/-- What is left of the weight of the turn extends to a continuous function on the surgery, zero
off the new solid tori of radius three quarters. -/
theorem exists_collarTurn (g : L.IsSurgeryGluing o τ ψ σ) :
    ∃ ρ : M → ℝ, Continuous ρ ∧ (∀ y, ρ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ L.complement, ρ (ψ (toSphereThree x)) = 1 - turnWeight τ x) ∧
      ∀ y, ρ y ≠ 0 → ∃ i p, ‖p.2‖ ≤ 3 / 4 ∧ σ i p = y := by
  classical
  set ρ : M → ℝ := extend g.spatial (fun x => 1 - turnWeight τ x)
    fun y => if y ∈ tubeCores σ then 1 else 0
  have hρ : ∀ x : ↥L.complement, ρ (g.spatial x) = 1 - turnWeight τ x := fun x =>
    g.isOpenEmbedding_spatial.injective.extend_apply _ _ x
  have hρ' : ∀ y ∉ range g.spatial, ρ y = if y ∈ tubeCores σ then 1 else 0 := fun y hy =>
    extend_apply' _ _ _ hy
  have hout : ∀ y, ρ y ≠ 0 → ∃ i p, ‖p.2‖ ≤ 3 / 4 ∧ σ i p = y := fun y hy => by
    by_cases hr : y ∈ range g.spatial
    · obtain ⟨x, rfl⟩ := hr
      by_cases hx : (x : (EuclideanSpace ℝ (Fin 3))) ∈ thinCollar τ (3 / 4)
      · obtain ⟨i, p, hp, e⟩ := g.exists_solid_eq_of_mem_thinCollar hx
        exact ⟨i, p, hp.le, e⟩
      · refine absurd ?_ hy
        rw [hρ, (g.tubes.eventually_turnWeight_eq_one x.2 hx).self_of_nhds, sub_self]
    · rw [hρ' y hr] at hy
      split_ifs at hy with hc
      · obtain ⟨i, t, e⟩ := mem_iUnion.1 hc
        exact ⟨i, (t, 0), by norm_num, e⟩
      · exact absurd rfl hy
  have hN : ψ northPole ∉ range g.spatial := fun h => ((g.range_spatial).subset h).2 rfl
  have hNcore : ψ northPole ∉ tubeCores σ := fun h => by
    obtain ⟨i, t, e⟩ := mem_iUnion.1 h
    exact g.core_notMem i t ⟨_, L.northPole_notMem_sphereImage, e.symm⟩
  refine ⟨ρ, continuous_iff_continuousAt.2 fun y => ?_, fun y => ?_,
    fun x hx => hρ ⟨x, hx⟩, hout⟩
  · by_cases hr : y ∈ range g.spatial
    · obtain ⟨x, rfl⟩ := hr
      refine g.isOpenEmbedding_spatial.continuousAt_iff.1 ?_
      rw [show ρ ∘ g.spatial = fun x : ↥L.complement => 1 - turnWeight τ x from funext hρ]
      exact (continuous_const.sub
        (g.tubes.continuous_turnWeight.comp continuous_subtype_val)).continuousAt
    by_cases hc : y ∈ tubeCores σ
    · -- next to the cores the turn has not begun
      set V : Set M := ⋃ i, σ i '' {p | ‖p.2‖ < 1 / 4}
      have hV : IsOpen V := isOpen_iUnion fun i =>
        (IsLocalDiffeomorph.isLocalHomeomorph (g.solid_localDiffeomorph i)).isOpenMap _
          (isOpen_lt continuous_snd.norm continuous_const)
      have hyV : y ∈ V := by
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hc
        exact mem_iUnion.2 ⟨i, (t, 0), by norm_num, rfl⟩
      have hone : ∀ z ∈ V, ρ z = 1 := fun z hz => by
        obtain ⟨i, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 hz
        rcases eq_or_ne w 0 with rfl | hw0
        · have hm : σ i (t, 0) ∈ tubeCores σ := mem_iUnion.2 ⟨i, t, rfl⟩
          rw [hρ' _ fun h => ((g.range_spatial).subset h).1 hm, if_pos hm]
        · obtain ⟨p, hp, hpn, e⟩ := g.exists_tube_eq_solid i t hw0
          rw [← e]
          refine (hρ ⟨τ i p, g.tubes.apply_notMem_image p.1 hp⟩).trans ?_
          rw [g.tubes.turnWeight_eq_zero ⟨i, p, hp, hpn.trans_lt hw, rfl⟩, sub_zero]
      exact continuousAt_const.congr ((hV.eventually_mem hyV).mono fun z hz => (hone z hz).symm)
    -- the added point is apart from the closed tubes
    have hy : y = ψ northPole := by
      by_contra hne
      exact hr ((g.range_spatial).superset ⟨hc, hne⟩)
    set K : Set M := ⋃ i, σ i '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) (3 / 4))
    have hK : IsClosed K := (isCompact_iUnion fun i =>
      (isCompact_Icc.prod (isCompact_closedBall _ _)).image
        (continuous_iff_continuousAt.2 fun p =>
          (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt)).isClosed
    have hyK : y ∉ K := by
      subst hy
      intro h
      obtain ⟨i, ⟨t, w⟩, -, e⟩ := mem_iUnion.1 h
      rcases eq_or_ne w 0 with rfl | hw0
      · exact hNcore (mem_iUnion.2 ⟨i, t, e⟩)
      · obtain ⟨p, hp, -, e'⟩ := g.exists_tube_eq_solid i t hw0
        exact hN ⟨⟨τ i p, g.tubes.apply_notMem_image p.1 hp⟩, e'.trans e⟩
    refine continuousAt_const.congr ((hK.isOpen_compl.eventually_mem hyK).mono
      fun z hz => (?_ : (0 : ℝ) = ρ z))
    by_contra hne
    obtain ⟨i, ⟨t, w⟩, hw, rfl⟩ := hout z (Ne.symm hne)
    refine hz (mem_iUnion.2 ⟨i, (Int.fract t, w),
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, mem_closedBall_zero_iff.2 hw⟩, ?_⟩)
    have hper : Periodic (fun s => σ i (s, w)) 1 := fun s => g.solid_periodic i s w
    simpa [Int.self_sub_floor] using hper.sub_int_mul_eq ⌊t⌋ (x := t)
  · by_cases hr : y ∈ range g.spatial
    · obtain ⟨x, rfl⟩ := hr
      rw [hρ]
      exact ⟨sub_nonneg.2 (g.turnWeight_mem_Icc _).2, by linarith [(g.turnWeight_mem_Icc x).1]⟩
    · rw [hρ' y hr]
      split_ifs <;> norm_num

variable [CompactSpace M] [ConnectedSpace M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}

/-- **Equal degrees on ribbons.** There are a width and a property of the added point, met at
every weight, such that for collar fields, cut-off and reading below that width all narrow tubes
have spanning chains off the barycentres of the subdivision, spanned by ribbons, on which the
shifted singular field of the subdivision and the turned shift of minus its hybrid have the same
degree. -/
theorem exists_width_seifert_degree (g : L.IsSurgeryGluing o τ ψ σ)
    (hF : T.IsFlagSubdivision T' F) (S : Fin L.numComponents → ShiftedTube M)
    (hS : ∀ i, (S i).tube = σ i) (h : M ≃ₜ M)
    (hh : ∀ i x, h ((S i).tube x) = (S i).tube ((S i).shift x))
    (hK : h '' tubeCores σ = T.simplex C) {cf : Fin L.numComponents → Fin L.numComponents → ℤ}
    (h₀ : ∀ i {r : ℝ}, 0 < r → ∃ S₀ ∈ chainsWithin L.complement 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S₀ = tubeBoundary g.tubes i (cf i) r) :
    ∃ (ε₁ : ℝ) (P : M → Prop), 0 < ε₁ ∧
      (∀ w ∈ Ioo (0 : ℝ) 1, ∀ q, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = w → ∃ q',
          T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q' = w ∧ P q') ∧
      ∀ {A B : Finset (Fin T.numVertices) → Set M} {θ : ℝ} {χ : C(M, ℝ)} {ε : ℝ}
        {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {δ e c : ℝ} {b R : ∀ q : M, TangentSpace (𝓡 3) q},
        T.IsShiftRegions T' C F A B θ χ ε → 0 < e → 4 * e ≤ ε → 4 * e ≤ ε₁ → e < δ → 0 < c →
        P (φ (h (ψ northPole))) →
        T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) (φ (h (ψ northPole))) < 1 / 4 →
        (∀ q, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q < δ → ∀ᶠ y in 𝓝 q, φ y = y) →
        (∀ x ∈ L.complement,
          IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ h ∘ ψ ∘ toSphereThree) x) →
        InjOn (φ ∘ h ∘ ψ ∘ toSphereThree) L.complement →
        (φ ∘ h ∘ ψ ∘ toSphereThree) '' L.complement =
          {q | 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q} \ {φ (h (ψ northPole))} →
        (∀ i, ∀ p ∈ ShiftedTube.logDomain, ∃ β : ℝ, β ≠ 0 ∧ b ((S i).logTube p) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((β, 0, 0) : ℝ × ℝ × ℝ)) →
        (∀ i, ∀ p ∈ ShiftedTube.logDomain, ∃ γ : ℝ, 0 < γ ∧ R ((S i).logTube p) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((0, 0, γ) : ℝ × ℝ × ℝ)) →
        ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M))
          {q | 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q} →
        ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
          {q | 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q} →
        (∀ q, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q → T'.offWeight
            (Finset.univ.filter fun v => ¬F v ⊆ C) q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
          (1 - s) • b q + s • R q ≠ 0 ∧
            (1 - s) • R q + s • T'.pushField (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) q ≠
                0) →
        (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ c → T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
            (h (σ i p)) < e) →
        EqOn (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) b)
          (collarField fun i => τ i ∘ tubeScale c)
          (thinCollar (fun i => τ i ∘ tubeScale c) (3 / 4)) →
        (∀ d ∈ Ioc 0 c, EqOn (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) R)
          (collarRadial fun i => τ i ∘ tubeScale d)
          (thinCollar (fun i => τ i ∘ tubeScale d) (3 / 4))) →
        ∀ d (hd : d ∈ Ioc 0 c), ∀ r ∈ Ioo (0 : ℝ) (1 / 4),
          ∃ Ss : Fin L.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2,
            (∀ i, Ss i ∈ chainsWithin (L.complement \
              {x | (φ ∘ h ∘ ψ ∘ toSphereThree) x ∈ T'.barycentres}) 2) ∧
            (∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Ss i) =
              tubeBoundary (g.tubes.scale hd.1.ne') i (cf i) r) ∧
            T.IsRibbonSpanned T' F C S (φ ∘ h ∘ ψ ∘ toSphereThree) L.complement Ss ∧
            ∀ i, ∀ cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2,
              singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush
                  (collarField fun i => τ i ∘ tubeScale d) 1
                (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Ss i)) →
              sphereDegree (fieldPush (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree)
                  (T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C) e b R T'.stiefelField)) 2
                      (Ss i) - cb) =
                sphereDegree (fieldPush (FieldDegree.turnedField
                  (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree)
                      (T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C) e b R fun q =>
                    -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q))
                  (collarRadial fun i => τ i ∘ tubeScale d)
                  (turnWeight fun i => τ i ∘ tubeScale d)) 2 (Ss i) - cb) := by
  classical
  have hw : Continuous (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) :=
      continuous_offWeight _
  have hcurve : ∀ i t, h (σ i (t, 0)) = (S i).tube (t, (S i).curve t) := fun i t => by
    rw [← hS, hh, ShiftedTube.shift_apply, norm_zero, (S i).family_zero, zero_add]
  have heq : ∀ i j p q, (S i).tube p = (S j).tube q →
      i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := fun i j p q e =>
    g.solid_eq_imp (by rw [← hS, ← hS]; exact e)
  have hsimplex : T.simplex C = ⋃ a, (S a).core := by
    rw [← hK]
    simp only [tubeCores, image_iUnion, ← range_comp, comp_def, hcurve, ShiftedTube.core]
  have hzero : ∀ q, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = 0 ↔ q ∈ T.simplex C :=
      hF.offWeight_eq_zero_iff C
  have hdisj : Pairwise fun a b => Disjoint (S a).core (S b).core := fun a b hab =>
    Set.disjoint_left.2 fun _ ⟨t, ht⟩ ⟨u, hu⟩ => hab (heq a b _ _ (ht.trans hu.symm)).1
  have hC : ∀ s ∈ T.complex.faces, s ⊆ C → s.card ≤ 2 := fun s hs hsC =>
    ShiftedTube.card_le_two_of_subset (S := S) (fun i j p q _ _ e => (heq i j p q e).1)
      (fun q => by
        rw [T.offWeight_compl_eq_zero_iff, hsimplex]
        simp [ShiftedTube.core]) hs hsC
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanSpace ℝ (Fin 3)) M
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨κ, inst, Rb, kc, τc, vtx, hvtx, hRc', hcov, hval, hgen⟩ :=
    hF.exists_ribbonCycles_starWeight
    (isOrientableManifold_of_manifoldOrientation o)
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace) hC
    (δ := 1 / 4) (by norm_num)
  choose idx hidx hidx0 using fun k => (Rb k).exists_core hF S hsimplex hdisj
  choose e₁ he₁ hcol₁ hcase using fun k => (Rb k).exists_stripHomotopy (S (idx k)) hF
    (by norm_num) (hidx k) (hidx0 k)
  obtain ⟨d₁, hd₁, hd₁k⟩ : ∃ d : ℝ, 0 < d ∧ ∀ k, d ≤ e₁ k := by
    have : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ k, d ≤ e₁ k := eventually_all.2 fun k =>
      (eventually_le_nhds (he₁ k)).filter_mono nhdsWithin_le_nhds
    obtain ⟨d, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨d, h2, h1⟩
  refine ⟨min (min d₁ (1 / 2)) (1 / ((T'.numVertices : ℝ) + 1)),
    fun q => ∀ k, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, (Rb k).loop l t ≠ q,
    lt_min (lt_min hd₁ one_half_pos) (by positivity), fun w hw q hq => ?_, ?_⟩
  · obtain ⟨q', hq', hq''⟩ := exists_offWeight_eq_notMem_ribbons (F := F) (C := C)
      ⟨q, hq ▸ hw⟩ hw
    exact ⟨q', hq', fun k l hl t => hq'' (1 / 4) (by norm_num) (Rb k) l hl t⟩
  intro A B θ χ ε φ δ e c b R hR he he4 he1 heδ hc hpole hq4 hfix hf hinj him hlb hlR hbc hRc hbR
    hwc hcol hrad d hd r hr
  have he1' : 4 * e ≤ d₁ ∧ 4 * e ≤ 1 / 2 ∧ 4 * e ≤ 1 / ((T'.numVertices : ℝ) + 1) :=
    ⟨he1.trans ((min_le_left _ _).trans (min_le_left _ _)),
      he1.trans ((min_le_left _ _).trans (min_le_right _ _)), he1.trans (min_le_right _ _)⟩
  set Φ : M ≃ₜ M := h.trans φ.toHomeomorph
  set f := φ ∘ h ∘ ψ ∘ toSphereThree
  set q₀ := φ (h (ψ northPole))
  set g' := g.scale hd.1
  have hφ : ∀ q, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q < δ → φ q = q := fun q hq =>
      (hfix q hq).self_of_nhds
  have hcores' : tubeCores (fun i => σ i ∘ tubeScale d) = tubeCores σ := by simp [tubeCores]
  have hcoresΦ : ∀ q, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = 0 ↔
      q ∈ Φ '' tubeCores (fun i => σ i ∘ tubeScale d) := fun q => by
    rw [hcores', hzero, ← hK]
    have hid : ∀ y ∈ tubeCores σ, Φ y = h y := fun y hy => hφ _ (by
      rw [(hzero _).2 (hK ▸ mem_image_of_mem h hy)]
      exact he.trans heδ)
    rw [image_congr hid]
  have hpos : ∀ x ∈ L.complement, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) (f x) :=
      fun x hx =>
    (him.subset (mem_image_of_mem f hx)).1
  have hq₀ : 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q₀ :=
      (offWeight_nonneg _ _).lt_of_ne' fun h0 => by
    obtain ⟨y, hy, e'⟩ := (hcoresΦ _).1 h0
    rw [hcores'] at hy
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    exact g.core_notMem j t ⟨_, L.northPole_notMem_sphereImage, (Φ.injective e').symm⟩
  have hsolid : ∀ j (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 4 →
      T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) (Φ (σ j (tubeScale d p))) < e := fun j p
          hp => by
    have hp' := hwc j (tubeScale d p) (by
      rw [norm_tubeScale_snd hd.1.le]
      exact (mul_le_of_le_one_right hd.1.le (by linarith)).trans hd.2)
    rw [show Φ (σ j (tubeScale d p)) = h (σ j (tubeScale d p)) from hφ _ (hp'.trans heδ)]
    exact hp'
  have hthin : ∀ x ∈ thinCollar (fun i => τ i ∘ tubeScale d) (3 / 4),
      T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) (f x) < e := fun x hx => by
    obtain ⟨j, p, hp, e'⟩ := g'.exists_solid_eq_of_mem_thinCollar hx
    change T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) (Φ (ψ (toSphereThree x))) < e
    rw [← e']
    exact hsolid j p hp.le
  have hcold : EqOn (pullVector f b) (collarField fun i => τ i ∘ tubeScale d)
      (thinCollar (fun i => τ i ∘ tubeScale d) (3 / 4)) := by
    rw [g.tubes.collarField_scale hd.1, ← g.tubes.collarField_scale hc]
    refine hcol.mono ?_
    rw [thinCollar_scale hd.1, thinCollar_scale hc]
    exact thinCollar_mono (mul_le_mul_of_nonneg_right hd.2 (by norm_num))
  -- the zeros of the forward field
  obtain ⟨-, -, hmix, -⟩ := T.mixField_spec T' (fun v => simplexBarycentre (F v))
    hR.linear.exists_linear 1
  have hfin : {x | x ∈ L.complement ∧ f x ∈ T'.barycentres}.Finite :=
    Finite.of_finite_image (T'.finite_barycentres.subset (image_subset_iff.2 fun x hx => hx.2))
      (hinj.mono fun x hx => hx.1)
  have hbary : ∀ q ∈ T'.barycentres, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q → 4
      * e ≤ T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q :=
    fun q hq h0 => he1'.2.2.trans (T'.inv_le_offWeight_of_mem_barycentres _ hq h0)
  have hne : ∀ q, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q → q ∉ T'.barycentres →
      T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C) e b R T'.stiefelField q ≠ 0 := fun q h0
          hq => by
    rcases le_or_gt (4 * e) (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q) with h4 | h4
    · rw [coreShift_of_ge he h4]
      exact T'.stiefelField_ne_zero_of_notMem_barycentres hq
    · refine coreShift_ne_zero he (fun s hs => (hbR q h0 h4 s hs).1)
        (fun s hs => (hbR q h0 h4 s hs).2) fun s hs => ?_
      rw [← hmix]
      exact hR.segment_ne_zero q h0 (h4.trans_le he4) 1 ⟨zero_le_one, le_rfl⟩ s hs
  have hQ : ∀ x ∈ L.complement, x ∉ hfin.toFinset →
      pullVector f (T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C) e b R T'.stiefelField) x ≠
          0 := fun x hx hxQ h0 => by
    refine hne _ (hpos x hx) (fun hb' => hxQ (hfin.mem_toFinset.2 ⟨hx, hb'⟩)) ?_
    have e' := differential_pullVector (s := T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C) e
        b R T'.stiefelField) (hf x hx)
    rw [h0, map_zero] at e'
    exact e'.symm
  -- the weight of the turn on the surgery
  obtain ⟨ρ, hρc, hρI, hρτ, hρout⟩ := g'.exists_collarTurn
  set ρ' : M → ℝ := fun q => ρ (Φ.symm q)
  have hρf : ∀ x ∈ L.complement, ρ' (f x) = 1 - turnWeight (fun i => τ i ∘ tubeScale d) x :=
    fun x hx => (congrArg ρ (Φ.symm_apply_apply (ψ (toSphereThree x)))).trans (hρτ x hx)
  have hρe : ∀ q, e ≤ T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q → ρ' q = 0 := fun q hq
      => by
    by_contra h0
    obtain ⟨j, p, hp, e'⟩ := hρout _ h0
    have := hsolid j p hp
    rw [show σ j (tubeScale d p) = Φ.symm q from e', Φ.apply_symm_apply] at this
    linarith
  -- which ribbons are used and the outer weight
  have hcollar : ∀ j, (S j).collar ⊆ {q | 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
      q} := fun j => by
    rintro _ ⟨p, hp, rfl⟩
    refine (offWeight_nonneg _ _).lt_of_ne' fun h0 => ?_
    rw [hzero, hsimplex] at h0
    obtain ⟨k, t, e'⟩ := mem_iUnion.1 h0
    have e'' : h (σ k (t, 0)) = h (σ j (ShiftedTube.logPolar p)) :=
      (hcurve k t).trans (e'.trans (by rw [← hS, hh, ShiftedTube.logTube]))
    have := (g.solid_eq_imp (h.injective e'')).2.1
    exact (Real.exp_pos _).ne' (by rw [← ShiftedTube.norm_logPolar, this, norm_zero])
  set a : ℝ := max (max (1 - θ) (4 * e)) (3 / 4)
  have ha : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 3 / 4).trans_le (le_max_right _ _),
      max_lt (max_lt (by linarith [hR.margin_pos]) (by linarith [he1'.2.1])) (by norm_num)⟩
  have ha₀ : 3 / 4 ≤ a := le_max_right _ _
  have hha : 4 * e ≤ a ∧ 1 - θ ≤ a :=
    ⟨(le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
  let closed : κ → Prop := fun k => ∃ e₀ > (0 : ℝ), ∀ l ∈ Ioc 0 e₀, ∃ Γ : ℝ → ℝ × ℝ × ℝ,
    Continuous Γ ∧ Γ 1 = Γ 0 ∧
      ∀ t, Γ t ∈ ShiftedTube.logDomain ∧ (S (idx k)).logTube (Γ t) = (Rb k).loop l t
  obtain ⟨l₁, hl₁, hreading⟩ := g'.exists_seifert_of_reading (R := Rb) (cf := cf)
    (fun j r hr => by
      rw [g.tubes.tubeBoundary_scale hd.1.ne']
      exact h₀ j (mul_pos hd.1 hr))
    Φ hcoresΦ (fun k l hl t _ => hpole k l hl t) ha
    ((hq4.trans (by norm_num)).le.trans ha₀) hgen
    (P := fun k => ¬closed k)
    (fun k hk ε' hε' => by
      obtain ⟨e₀, he₀, hk'⟩ := not_not.1 hk
      exact (Rb k).exists_null_of_closed_lift (S (idx k)) (hidx k) (hidx0 k)
        (fun q hq => hcollar _ hq) he₀ hk' hε')
    he (by norm_num : (0 : ℝ) < 1 / 4)
    (fun x hx => hthin x (thinCollar_mono (by norm_num) hx)) r hr
  obtain ⟨ε', hε', hlow⟩ := g'.exists_thinCollar_of_lt (Φ := Φ) hw (offWeight_nonneg _) hcoresΦ
    (by norm_num : (0 : ℝ) < 1 / 4)
  set l₀ := min (min l₁ e) (ε' / 2)
  have hl₀ : 0 < l₀ ∧ l₀ ≤ l₁ ∧ l₀ ≤ e ∧ l₀ < ε' :=
    ⟨lt_min (lt_min hl₁ he) (half_pos hε'), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans_lt (half_lt_self hε')⟩
  obtain ⟨hl, lam, hlam, hlamI, -, hchains⟩ :=
    hreading l₀ ⟨hl₀.1, hl₀.2.1⟩ ↑hfin.toFinset hfin.toFinset.finite_toSet
  have hllam : l₀ ≤ lam := by linarith [hha.1, hlamI.1, hl₀.2.2.1]
  have hmem : ∀ k, ∀ l ∈ Icc l₀ lam, ∀ t, ∃ x ∈ L.complement, f x = (Rb k).loop l t :=
    fun k l hl' t => by
      have hl'' : l ∈ Icc (0 : ℝ) 1 := ⟨hl₀.1.le.trans hl'.1, hl'.2.trans hlam.2⟩
      have : (Rb k).loop l t ∈ f '' L.complement := by
        rw [him]
        refine ⟨?_, hpole k l hl'' t⟩
        change 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) _
        rw [(Rb k).offWeight_loop hl'']
        exact hl₀.1.trans_le hl'.1
      exact this
  have hρ₀ : ∀ k t, ρ' ((Rb k).loop l₀ t) = 1 := fun k t => by
    obtain ⟨x, hx, e'⟩ := hmem k l₀ ⟨le_rfl, hllam⟩ t
    have hx4 := hlow x hx (show T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) (f x) < ε' by
      rw [e', (Rb k).offWeight_loop hl]; exact hl₀.2.2.2)
    rw [← e', hρf x hx, g'.tubes.turnWeight_eq_zero hx4, sub_zero]
  have hstrip := fun k (hk : ¬closed k) => (hcase k).resolve_left
    (fun h' => hk ⟨4 * e₁ k, mul_pos four_pos (he₁ k), h'⟩) b R (hlb _) (hlR _)
    (hbc.mono (hcollar _)) (hRc.mono (hcollar _)) χ χ.continuous hR.cutOff_mem e
    ⟨he, by linarith [hd₁k k, he1'.1]⟩ (fun q hq => hR.cutOff_eq_zero q (hq.trans_le he4))
    ρ' (hρc.comp Φ.symm.continuous) (fun q => hρI _) hρe l₀ ⟨hl₀.1, hl₀.2.2.1⟩ (hρ₀ k) lam
    ⟨hha.1.trans_lt hlamI.1, hlamI.2.le⟩
  -- on a strip of positive weight there is no barycentre
  have hoff : ∀ k, ¬closed k → ∀ l ∈ Icc l₀ lam, ∀ t, (Rb k).loop l t ∉ T'.barycentres :=
    fun k hk l hl' t hb' => by
      obtain ⟨H, -, -, hne', h01, -, -⟩ := hstrip k hk
      have hl'' : l ∈ Icc (0 : ℝ) 1 := ⟨hl₀.1.le.trans hl'.1, hl'.2.trans hlam.2⟩
      have h4 : 4 * e ≤ T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ((Rb k).loop l t) :=
          hbary _ hb' (by
        rw [(Rb k).offWeight_loop hl'']
        exact hl₀.1.trans_le hl'.1)
      refine hne' 0 ⟨le_rfl, zero_le_one⟩ l hl' t ((h01 l hl' t).1.trans ?_)
      rw [forwardRibbonField, coreShift_of_ge he h4]
      exact T'.stiefelField_eq_zero_of_mem_barycentres hb'
  -- one lift of each ribbon, its ends at small and at large weight
  have hlamb : 3 / 4 < lam := ha₀.trans_lt hlamI.1
  have hl₀b : l₀ < 1 / 4 := by linarith [hl₀.2.2.1, he1'.2.1]
  set band : Set M := T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ)
      (3 / 4)
  have hlift : ∀ k, ∃ r₀ : singularChains ↥L.complement 2,
      r₀ ∈ chainsWithin (g'.readMap Φ ⁻¹' image2 (Rb k).loop (uIcc l₀ lam) (Icc 0 1)) 2 ∧
      singularBoundary ↥L.complement 1 r₀ ∈ chainsWithin (g'.readMap Φ ⁻¹' bandᶜ) 1 ∧
      pushChain (g'.readMap Φ) 2 r₀ = (Rb k).surface hl hlam := fun k => by
    have hsub : image2 (Rb k).loop (uIcc l₀ lam) (Icc 0 1) ⊆ range (g'.readMap Φ) := by
      rintro _ ⟨l, hl', t, -, rfl⟩
      rw [uIcc_of_le hllam] at hl'
      obtain ⟨x, hx, e'⟩ := hmem k l hl' t
      exact ⟨⟨x, hx⟩, e'⟩
    obtain ⟨r₀, hr₀, hr₀s⟩ := exists_pushChain_eq_of_subset_range isEmbedding_readMap hsub
      ((Rb k).surface_mem_chainsWithin hl hlam)
    refine ⟨r₀, hr₀, ?_, hr₀s⟩
    have hends : ∀ l (hl' : l ∈ Icc (0 : ℝ) 1), l ∈ uIcc l₀ lam → l ∉ Icc (1 / 4 : ℝ) (3 / 4) →
        (pathSimplex ((Rb k).loopEdge hl')).toChain ∈
          chainsWithin (image2 (Rb k).loop (uIcc l₀ lam) (Icc 0 1) ∩ bandᶜ) 1 :=
      fun l hl' hlu hlb => toChain_mem_chainsOf (by
        rintro _ ⟨u, rfl⟩
        refine ⟨mem_image2_of_mem hlu (Subtype.coe_prop _), fun hb' => hlb ?_⟩
        have hb'' : T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ((Rb k).loop l _) ∈ Icc
            (1 / 4 : ℝ) (3 / 4) := hb'
        rwa [(Rb k).offWeight_loop hl'] at hb'')
    obtain ⟨r₁, hr₁, hr₁e⟩ := exists_pushChain_eq_of_subset_range isEmbedding_readMap
      (inter_subset_left.trans hsub) (sub_mem (hends lam hlam right_mem_uIcc
        fun h' => h'.2.not_gt hlamb) (hends l₀ hl left_mem_uIcc fun h' => h'.1.not_gt hl₀b))
    have hbd : singularBoundary ↥L.complement 1 r₀ = r₁ :=
      pushChain_injective_of_isEmbedding (isEmbedding_readMap (g := g') (Φ := Φ)) 1 (by
        rw [pushChain_singularBoundary, hr₀s, hr₁e, (Rb k).singularBoundary_surface])
    exact hbd ▸ chainsWithin_mono (preimage_mono inter_subset_right) hr₁
  choose rib₀ hrib₀ hrib₀b hrib₀s using hlift
  suffices hall : ∀ i, ∃ Ss ∈ chainsWithin (L.complement \ {x | f x ∈ T'.barycentres}) 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 Ss = tubeBoundary (g.tubes.scale hd.1.ne') i
          (cf i) r ∧
      (∃ n : κ → ℤ, (∀ k, n k ≠ 0 → ¬closed k) ∧
        ∃ S₀ ∈ chainsWithin (L.complement \ {x | f x ∈ band}) 2,
          Ss = ∑ k, n k • pushChain (subtypeInclusion L.complement) 2 (rib₀ k) + S₀) ∧
      ∀ cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2,
        singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush
            (collarField fun i => τ i ∘ tubeScale d) 1
          (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 Ss) →
        sphereDegree (fieldPush (pullVector f (T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C)
            e b R T'.stiefelField)) 2 Ss - cb) =
          sphereDegree (fieldPush (FieldDegree.turnedField
            (pullVector f (T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C) e b R fun q =>
              -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q))
            (collarRadial fun i => τ i ∘ tubeScale d)
            (turnWeight fun i => τ i ∘ tubeScale d)) 2 Ss - cb) by
    choose Ss hSsL hSsb hdec hdegree using hall
    choose n hn S₀ hS₀ hsum using hdec
    refine ⟨Ss, hSsL, hSsb, ⟨κ, inst, Rb, kc, τc, hRc', hcov, hgen, fun k i => n i k,
      fun k => pushChain (subtypeInclusion L.complement) 2 (rib₀ k), S₀, fun k => ?_, fun k => ?_,
      fun i => ?_, hsum, ?_, ?_⟩, hdegree⟩
    · refine pushChain_mem_chainsWithin (subtypeInclusion L.complement) ?_ (hrib₀ k)
      rintro x ⟨l, hl', t, ht, e'⟩
      exact ⟨x.2, l, uIcc_subset_Icc hl hlam hl', t, ht, e'⟩
    · rw [← pushChain_singularBoundary]
      refine pushChain_mem_chainsWithin (subtypeInclusion L.complement) ?_ (hrib₀b k)
      exact fun x hx hx' => hx hx'.2
    · refine chainsWithin_mono ?_ (hS₀ i)
      exact fun x hx hx' => hx.2 hx'.2
    · intro k hk
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
      rintro ⟨j, e₀, he₀, hj, hlift'⟩
      obtain rfl : j = idx k := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hne) (hj 0) (hidx k 0)
      exact hn i k hi ⟨e₀, he₀, hlift'⟩
    · intro k hk
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
      refine (Rb k).exists_windingWeight S ?_
        (fun q => by rw [hzero, hsimplex, mem_iUnion]) hF hvtx
        (fun a b ha hb' lam hlam hlam' A _ Ψ hΨ => hval a b ha hb' lam hlam hlam' A Ψ hΨ k)
        (i := idx k) (e := min (4 * e₁ k) 1)
        (fun l hl => ⟨hl.2.trans (min_le_right _ _),
          hcol₁ k l ⟨hl.1, hl.2.trans (min_le_left _ _)⟩⟩)
        fun h' => hn i k hi ⟨_, lt_min (mul_pos four_pos (he₁ k)) one_pos, h'⟩
      exact fun a b hab => Set.disjoint_left.2 fun _ ⟨x, _, hx⟩ ⟨y, _, hy⟩ =>
        hab (heq a b x y (hx.trans hy.symm)).1
  intro i
  obtain ⟨n, hn, rib, hrib, Sout, hSout, Din, hDin, hb⟩ := hchains i
  refine ⟨(∑ k, n k • pushChain (subtypeInclusion L.complement) 2 (rib k)) + Sout + Din, ?_, hb,
    ⟨n, fun k hk h' => hk (hn k (not_not.2 h')), Sout + Din,
      add_mem (chainsWithin_mono ?_ hSout) (chainsWithin_mono ?_ hDin), ?_⟩,
    fun cb hcb hcbS => ?_⟩
  · refine add_mem (add_mem (sum_mem fun k _ => ?_) (chainsWithin_mono ?_ hSout))
      (chainsWithin_mono ?_ hDin)
    · by_cases hk : closed k
      · rw [hn k (not_not.2 hk), zero_smul]
        exact zero_mem _
      refine zsmul_mem ?_ _
      refine pushChain_mem_chainsWithin (subtypeInclusion L.complement) ?_ (hrib k).1
      intro x hx
      refine ⟨x.2, fun hb' => ?_⟩
      obtain ⟨l, hl', t, -, e'⟩ := hx
      rw [uIcc_of_le hllam] at hl'
      exact hoff k hk l hl' t (e' ▸ hb')
    · exact fun x hx => ⟨hx.1.1, fun hb' => hx.2 (hfin.mem_toFinset.2 ⟨hx.1.1, hb'⟩)⟩
    · intro x hx
      have hxL := g'.tubes.thinCollar_subset_complement hx.1
      refine ⟨hxL, fun hb' => ?_⟩
      have h4 := hbary _ hb' (hpos x hxL)
      have hxe : T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) (f x) < e := hx.2
      linarith
  · exact fun x hx => ⟨hx.1.1, fun hb' => (hb'.2.trans ha₀).not_gt hx.1.2⟩
  · intro x hx
    refine ⟨g'.tubes.thinCollar_subset_complement hx.1, fun hb' => ?_⟩
    have hxe : T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) (f x) < e := hx.2
    have hx4 : 1 / 4 ≤ T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) (f x) := hb'.1
    linarith [he1'.2.1]
  · rw [add_assoc]
    refine congrArg (· + (Sout + Din)) (Finset.sum_congr rfl fun k _ => ?_)
    by_cases hk : closed k
    · rw [hn k (not_not.2 hk), zero_smul, zero_smul]
    · rw [show rib k = rib₀ k from pushChain_injective_of_isEmbedding isEmbedding_readMap 2
        (((hrib k).2 hk).trans (hrib₀s k).symm)]
  refine hR.sphereDegree_turned_coreShift_eq_of_ribbons g'.tubes rfl hf hinj hpos he hbc hRc hbR
    (fun x hx => (hthin x hx).le) hcold (hrad d hd) hρf hQ
    L.isCompact_image.isClosed.isOpen_compl subset_rfl (g := g'.readMap Φ) (fun _ => rfl)
    (P := fun k => ¬closed k) hl hlam hllam hha.1 hha.2 hlamI.1.le
    (fun x hx hle => hlow x hx (hle.trans_lt hl₀.2.2.2)) ?_ ?_ hstrip hn
    (fun k hk => (hrib k).2 hk) hSout (chainsWithin_mono inter_subset_left hDin) rfl ?_ hcb hcbS
  · rintro k - _ ⟨l, hl', t, -, rfl⟩
    rw [uIcc_of_le hllam] at hl'
    obtain ⟨x, hx, e'⟩ := hmem k l hl' t
    exact ⟨⟨x, hx⟩, e'⟩
  · intro k hk x hxQ t _ e'
    exact hoff k hk lam ⟨hllam, le_rfl⟩ t (e' ▸ (hfin.mem_toFinset.1 hxQ).2)
  · rw [hb]
    exact g'.tubes.tubeBoundary_mem_thinCollar i (cf i) hr.1 hr.2

end Link.IsSurgeryGluing

end Canon

end
