import Canon.Lemmas.Skein.SLnCut.SweepCoords
import Canon.Lemmas.Skein.SLnCut.TurnData
import Canon.Lemmas.Skein.SLnCut.TurnUnique

/-!
# Turnings of webs in transverse position

At a crossing of a drawing in transverse position the velocity crosses the planes parallel to the
wall, all oriented framed points over the crossing are representatives of one framing, and some
angle turns it upward.  So a web in transverse position with crossings in the chart has turnings.

## Main results

* `Skein.SLnCut.fibreCoord_zero_ne_zero`: transversality in coordinates.
* `Skein.SLnCut.exists_framedPoint`: the framed point over a crossing.
* `Skein.SLnCut.exists_isTurning_of_isTransversePosition`: turnings exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

/-- Some angle turns a nonzero part in the plane upward. -/
theorem exists_upPart_pos {v f : Coords} (hz : planePart v f ≠ 0) : ∃ a : ℝ, 0 < upPart a v f := by
  obtain ⟨y, h, hyh⟩ : ∃ y h : ℝ, planePart v f = (y, h) := ⟨_, _, rfl⟩
  suffices ∃ a : ℝ, 0 < Real.sin a * y + Real.cos a * h by
    simpa [upPart, turnLin, hyh] using this
  rw [hyh] at hz
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · exact ⟨Real.pi, by simp [hh]⟩
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact ⟨-(Real.pi / 2), by simp [hy]⟩
    · exact absurd rfl hz
    · exact ⟨Real.pi / 2, by simp [hy]⟩
  · exact ⟨0, by simp [hh]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE : ℕ}
  {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}

/-- A curve crossing the wall transversally in the chart has velocity off the planes parallel to
the wall. -/
theorem fibreCoord_zero_ne_zero (hψ : IsWallChart o A ch ψ)
    {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (F t).proj) s)
    (hr : (F t).proj ∈ range ψ) (hA : (F t).proj.1 ∈ A)
    (h : IsTransverseAtB I A (fun t => (F t).proj.1) t) :
    fibreCoord ψ (F t).proj (curveVelocity F s t) 0 ≠ 0 := by
  have hψF := hψ.isFibreChart
  obtain ⟨U, hU, φ, hφ, hcU, d, hd, hder⟩ := h
  obtain ⟨q, hq⟩ := hr
  set γ : ℝ → Coords := fun r => fibreInv ψ (F r).proj
  set g : Coords → ℝ := fun p => φ (ψ p).1
  have hγ : HasDerivAt γ (fibreCoord ψ (F t).proj (curveVelocity F s t)) t :=
    (hasDerivWithinAt_fibreInv hψF ((hF.contMDiffAt hs).mdifferentiableAt (by simp)
      |>.mdifferentiableWithinAt) ⟨q, hq⟩).hasDerivAt hs
  have hγt : γ t = q := by
    show fibreInv ψ (F t).proj = q
    rw [← hq, hψF.fibreInv_apply]
  have hgd : DifferentiableAt ℝ g q := by
    have h1 : ContMDiffAt 𝓘(ℝ, Coords) 𝓘(ℝ) ∞ g q :=
      (hφ.contMDiffAt (by rw [hq]; exact hU)).comp q
        ((contMDiff_fst.comp hψF.contMDiff) q)
    exact h1.contDiffAt.differentiableAt (by simp)
  have hgγ : HasDerivAt (φ ∘ fun r => (F r).proj.1)
      (fderiv ℝ g q (fibreCoord ψ (F t).proj (curveVelocity F s t))) t := by
    refine (((hgd.hasFDerivAt.comp_hasDerivAt_of_eq t hγ hγt.symm))).congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun r => (F r).proj) t := (hF.contMDiffAt hs).continuousAt
    filter_upwards [hcont.preimage_mem_nhds (hψF.isOpen_range.mem_nhds ⟨q, hq⟩)] with r hr'
    show φ (F r).proj.1 = φ (ψ (fibreInv ψ (F r).proj)).1
    rw [hψF.apply_fibreInv hr']
  have hqA : (ψ q).1 ∈ A := by rw [hq]; exact hA
  have hq0 : q 0 = 0 := by
    have := (hψ.mem_wall_iff _ (hψF.proj_mem_source q)).1 hqA
    rw [hψF.chart_proj] at this
    simpa using this
  -- along the wall the defining function vanishes
  have hz : ∀ i : Fin 3, i ≠ 0 → fderiv ℝ g q (EuclideanSpace.single i 1) = 0 := by
    intro i hi
    have h1 : HasDerivAt (fun u : ℝ => g (q + u • EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ g q (EuclideanSpace.single i 1)) 0 :=
      hgd.hasFDerivAt.hasLineDerivAt _
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have hc : Continuous fun u : ℝ => (ψ (q + u • EuclideanSpace.single i (1 : ℝ))).1 :=
      (contMDiff_fst.comp hψF.contMDiff).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    filter_upwards [hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ))
      (show U ∈ 𝓝 ((ψ (q + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))).1) by
        simpa [hq] using hU)] with u hu
    have hw : (ψ (q + u • EuclideanSpace.single i (1 : ℝ))).1 ∈ A := by
      rw [hψ.mem_wall_iff _ (hψF.proj_mem_source _), hψF.chart_proj]
      simp [hq0, hi.symm]
    exact (show _ ∈ {z ∈ U | φ z = 0} from hcU ▸ ⟨hw, hu⟩).2
  intro h0
  refine hd (hder.unique hgγ ▸ ?_)
  set w : Coords := fibreCoord ψ (F t).proj (curveVelocity F s t)
  have hw : w = w 1 • EuclideanSpace.single 1 1 + w 2 • EuclideanSpace.single 2 1 := by
    ext j
    fin_cases j
    · simpa using h0
    · simp
    · simp
  rw [hw, map_add, map_smul, map_smul, hz 1 (by decide), hz 2 (by decide)]
  simp

variable {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **The framed point over a crossing.**  All oriented framed points of a drawing in transverse
position over one crossing are representatives of one of them, whose velocity crosses the planes
parallel to the wall. -/
theorem exists_framedPoint (hψ : IsWallChart o A ch ψ) (hp : IsWebParam n c e)
    (hT : IsTransversePosition A c e) {q : Coords} (hq : ψ q ∈ Sigma.fst '' webFrames c e)
    (hA : (ψ q).1 ∈ A) :
    ∃ v f : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (ψ q), LinearIndependent ℝ ![v, f] ∧
      fibreCoord ψ (ψ q) v 0 ≠ 0 ∧ ∀ x ∈ webFrames c e, x.1 = ψ q →
        ∃ a b d : ℝ, 0 < a ∧ 0 < b ∧ x = ⟨ψ q, a • v, b • f + d • v⟩ := by
  have hend : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj = ψ q → t ∈ Ioo (0 : ℝ) 1 := by
    intro j t ht htq
    refine ⟨lt_of_le_of_ne ht.1 fun h => hT.end_notMem (j, false) ?_,
      lt_of_le_of_ne ht.2 fun h => hT.end_notMem (j, true) ?_⟩
    · show (e j 0).proj.1 ∈ A
      rw [h, htq]
      exact hA
    · show (e j 1).proj.1 ∈ A
      rw [← h, htq]
      exact hA
  rcases mem_fst_webFrames_iff.1 hq with ⟨i₀, t₀, h₀⟩ | ⟨j₀, t₀, ht₀, h₀⟩
  · obtain ⟨⟨x₀, v, f⟩, hx₀, rfl, hv, hf⟩ : ∃ x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
        x = ⟨(c i₀ t₀).proj, curveVelocity (c i₀) univ t₀, (c i₀ t₀).2⟩ ∧ x.1 = ψ q ∧
          LinearIndependent ℝ ![x.2.1, x.2.2] ∧ fibreCoord ψ x.1 x.2.1 0 ≠ 0 :=
      ⟨_, rfl, h₀, (hp.1 i₀).1.2.2 t₀ trivial, fibreCoord_zero_ne_zero hψ univ_mem (hp.1 i₀).1.1
        ⟨q, h₀.symm⟩ (h₀ ▸ hA) (hT.circle i₀ t₀ (h₀ ▸ hA))⟩
    refine ⟨v, f, hv, hf, ?_⟩
    rintro x (hx | hx) hxq <;> obtain ⟨i, t, ht, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hx
    · obtain ⟨rfl, k, rfl⟩ := hp.2.2.1 i₀ i t₀ t (h₀.trans hxq.symm)
      refine ⟨a, b, d, ha, hb, ?_⟩
      have hper : Function.Periodic (fun t => (⟨(c i₀ t).proj, curveVelocity (c i₀) univ t,
          (c i₀ t).2⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) 1 := fun t => by
        refine tangentPair_ext (congrArg Bundle.TotalSpace.proj ((hp.1 i₀).2.1 t)) ?_ ?_
        · exact curveVelocity_add_period ((contMDiffOn_univ.1 (hp.1 i₀).1.1).mdifferentiable
            (by simp)) (hp.1 i₀).2.1 t
        · exact congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
            ((hp.1 i₀).2.1 t)
      have h1 : (⟨ψ q, v, f⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) =
          ⟨(c i₀ (t₀ + k)).proj, curveVelocity (c i₀) univ (t₀ + k), (c i₀ (t₀ + k)).2⟩ := by
        rw [hx₀]
        have h2 := hper.int_mul k t₀
        rw [mul_one] at h2
        exact h2.symm
      exact (congrArg (fun z : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        (⟨z.1, a • z.2.1, b • z.2.2 + d • z.2.1⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) h1).symm
    · exact absurd (h₀.trans hxq.symm) (hp.2.2.2.1 i₀ i t₀ t ht)
  · have hio := hend j₀ t₀ ht₀ h₀
    obtain ⟨⟨x₀, v, f⟩, hx₀, rfl, hv, hf⟩ : ∃ x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
        x = ⟨(e j₀ t₀).proj, curveVelocity (e j₀) (Icc 0 1) t₀, (e j₀ t₀).2⟩ ∧ x.1 = ψ q ∧
          LinearIndependent ℝ ![x.2.1, x.2.2] ∧ fibreCoord ψ x.1 x.2.1 0 ≠ 0 :=
      ⟨_, rfl, h₀, (hp.2.1 j₀).1.2.2 t₀ ht₀, fibreCoord_zero_ne_zero hψ
        (Icc_mem_nhds hio.1 hio.2) (hp.2.1 j₀).1.1
        ⟨q, h₀.symm⟩ (h₀ ▸ hA) (hT.edge j₀ t₀ hio (h₀ ▸ hA))⟩
    refine ⟨v, f, hv, hf, ?_⟩
    rintro x (hx | hx) hxq <;> obtain ⟨i, t, ht, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hx
    · exact absurd (hxq.trans h₀.symm) (hp.2.2.2.1 i j₀ t t₀ ht₀)
    · rcases hp.2.2.2.2.1 j₀ i t₀ ht₀ t ht (h₀.trans hxq.symm) with ⟨rfl, rfl⟩ | ⟨h1, -, -⟩
      · refine ⟨a, b, d, ha, hb, ?_⟩
        exact (congrArg (fun z : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
          (⟨z.1, a • z.2.1, b • z.2.2 + d • z.2.1⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)))
          hx₀).symm
      · rcases h1 with h1 | h1
        · exact absurd h1 hio.1.ne'
        · exact absurd h1 hio.2.ne

/-- **Turnings exist.**  A web in transverse position with its crossings in the chart has a
turning, supported in any open set containing the crossings. -/
theorem exists_isTurning_of_isTransversePosition [T2Space S] (hψ : IsWallChart o A ch ψ)
    (hA : IsClosed A) (hp : IsWebParam n c e) (hT : IsTransversePosition A c e)
    (hran : ∀ p ∈ Sigma.fst '' webFrames c e, p.1 ∈ A → p ∈ range ψ) {N : Set Coords}
    (hN : IsOpen N) (hNQ : ∀ q, ψ q ∈ Sigma.fst '' webFrames c e → (ψ q).1 ∈ A → q ∈ N) :
    ∃ K β θ, IsTurning A ψ K β θ (webFrames c e) (webVertices e) ∧ K ⊆ N := by
  classical
  have hfin : {q | ψ q ∈ Sigma.fst '' webFrames c e ∧ (ψ q).1 ∈ A}.Finite :=
    (finite_webPoints_over hA hp hT.circle fun j t ht htA => by
      have h0 : t ≠ 0 := fun h => hT.end_notMem (j, false) (by subst h; exact htA)
      have h1 : t ≠ 1 := fun h => hT.end_notMem (j, true) (by subst h; exact htA)
      have hio : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩
      exact ⟨hio, hT.edge j t hio htA⟩).preimage hψ.isFibreChart.injective.injOn
  have hex : ∀ q ∈ hfin.toFinset, ∃ a : ℝ, ∀ x ∈ webFrames c e, x.1 = ψ q →
      fibreCoord ψ x.1 x.2.1 0 ≠ 0 ∧
        0 < upPart a (fibreCoord ψ x.1 x.2.1) (fibreCoord ψ x.1 x.2.2) := by
    intro q hq
    obtain ⟨hqW, hqA⟩ := hfin.mem_toFinset.1 hq
    obtain ⟨v, f, hvf, hv, hall⟩ := exists_framedPoint hψ hp hT hqW hqA
    have hne : planePart (fibreCoord ψ (ψ q) v) (fibreCoord ψ (ψ q) f) ≠ 0 := fun h0 => by
      have h1 := (planePart_eq_zero_iff hv).1 h0
      have h2 := (linearIndependent_fibreCoord_iff hψ.isFibreChart (mem_range_self q)).2 hvf
      have h3 := LinearIndependent.pair_iff.1 h2
        (fibreCoord ψ (ψ q) f 0 / fibreCoord ψ (ψ q) v 0) (-1)
        (by rw [neg_one_smul, ← h1, add_neg_cancel])
      simp at h3
    obtain ⟨a, ha⟩ := exists_upPart_pos hne
    refine ⟨a, fun x hx hxq => ?_⟩
    obtain ⟨r, b, d, hr, hb, rfl⟩ := hall x hx hxq
    have hsm : fibreCoord ψ (ψ q) (r • v) = r • fibreCoord ψ (ψ q) v := by
      simp [fibreCoord]; rfl
    have hlin : fibreCoord ψ (ψ q) (b • f + d • v) =
        b • fibreCoord ψ (ψ q) f + d • fibreCoord ψ (ψ q) v := by
      simp [fibreCoord]; rfl
    simp only [hsm, hlin]
    refine ⟨by simp [hr.ne', hv], ?_⟩
    rw [upPart_smul_add hv hr.ne']
    exact mul_pos hb ha
  choose! w hw using hex
  obtain ⟨g, hg, hgw⟩ := exists_continuous_eq_on_finset hfin.toFinset w
  obtain ⟨K, β, θ, h, hKN, -⟩ := exists_isTurning hψ hA hp hT hran hg (fun x hx hxA q hq => by
      have hqQ : q ∈ hfin.toFinset :=
        hfin.mem_toFinset.2 ⟨hq ▸ ⟨x, hx, rfl⟩, hq ▸ hxA⟩
      rw [hgw q hqQ]
      exact hw q hqQ x hx hq.symm)
    hN hNQ
  exact ⟨K, β, θ, h, hKN⟩

end Skein.SLnCut
