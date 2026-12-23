import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Stabilisation
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.RationalValue
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Formula
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpMorse
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Invariance
import Canon.Other.Proofs.Lemmas.FiniteType.RationalSeries

/-!
# Rationality of the renormalised integral

The preliminary integral of a small model of a closed braid is the glued value of the KZ
associator on its word, so it is rational. A model of the hump on more than one strand then makes
the
integral of the hump rational, so the renormalised integral of every model is rational, and by
invariance that of every Morse link.

## Main results

* `Canon.Kontsevich.isRenormalizedKontsevichIntegral_mem_span`: rationality.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Kontsevich

open FiniteType ClosedBraid
open UnframedCircleSeries (mk component connectSumAt)

variable {n n' m : ℕ}

/-- Renaming the circles keeps rational combinations rational. -/
theorem mapCircles_mem_span (e : Fin n ≃ Fin n') {x : ChordSpace ℂ (Skeleton.circles n) m}
    (hx : x ∈ Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ))) :
    ChordSpace.mapCircles e x ∈ Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ)) := by
  refine (Submodule.span_le (p := (Submodule.span ℚ _).comap
    ((ChordSpace.mapCircles e).toLinearMap.restrictScalars ℚ))).2 ?_ hx
  rintro _ ⟨D, rfl⟩
  exact Submodule.subset_span ⟨D.mapCircles e, (ChordSpace.mapCircles_ofDiagram e D).symm⟩

/-- Every word has small Morse models with rational integrals. -/
theorem exists_isSmall_mem_span (w : BraidWord n) :
    ∃ ε, ∃ h : IsSmall w ε, ∀ Z, (modelLink w h.pos.ne').IsKontsevichIntegral Z →
      ∀ m, Z m ∈ Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ)) := by
  obtain ⟨ε, hm, hs⟩ := ((eventually_hasTerm_eq_glue w).and (eventually_isSmall w)).exists
  refine ⟨ε, hs, fun Z hZ m => ?_⟩
  rw [hm m (Z m) (hZ.2 m)]
  exact CupTree.ofFramed_glue_component_braidValue_kzAssociator_mem_span w
    (isGluing_closureGluing w) m

/-- The number of strands of a model with one circle is the number of turns of that circle. -/
theorem turns_eq_of_subsingleton (w : BraidWord n) [Subsingleton (Fin (numCircles w))]
    (c : Fin (numCircles w)) : turns w c = n := by
  have h := Fintype.card_congr (orbitEquiv w)
  rw [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_subsingleton _ c, Fintype.card_fin] at h
  exact h

/-- A small model has two critical points for each turn. -/
theorem criticalCount_modelCurves {w : BraidWord n} {ε : ℝ} (h : IsSmall w ε)
    (c : Fin (numCircles w)) : criticalCount (modelCurves w ε) c = 2 * turns w c := by
  have hc := h.isCriticalMesh
  have hset : {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ modelCurves w ε c) s = 0} =
      range fun k : Fin (2 * turns w c) => (modelMesh w).point c k.castSucc := by
    ext s
    constructor
    · rintro ⟨hs, h0⟩
      obtain ⟨k, rfl⟩ := (hc.critical c s (Ico_subset_Icc_self hs)).1 h0
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (show k ≠ Fin.last _ from fun e => by
        rw [e, (modelMesh w).point_last] at hs
        exact lt_irrefl _ hs.2)
      exact ⟨j, rfl⟩
    · rintro ⟨k, rfl⟩
      have h₀ : (0 : ℝ) ≤ (modelMesh w).point c k.castSucc := by
        rw [← (modelMesh w).point_zero c]
        exact ((modelMesh w).strictMono_point c).monotone (Fin.zero_le _)
      have h₁ : (modelMesh w).point c k.castSucc < 1 := by
        rw [← (modelMesh w).point_last c]
        exact (modelMesh w).strictMono_point c (Fin.castSucc_lt_last k)
      exact ⟨⟨h₀, h₁⟩, (hc.critical c _ ⟨h₀, h₁.le⟩).2 ⟨_, rfl⟩⟩
  rw [criticalCount, hset]
  exact (ncard_range_of_injective fun a b e => Fin.castSucc_injective _
    (((modelMesh w).strictMono_point c).injective e)).trans (Nat.card_fin _)

/-- The integral of the hump is rational. -/
theorem hump_mem_span {H : ∀ m, ChordSpace ℂ Skeleton.circle m}
    (hH : hump.IsKontsevichIntegral H) (m : ℕ) :
    H m ∈ Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ)) := by
  obtain ⟨n, w, hw⟩ := exists_word_isIsotopic_modelLink hump.1
  obtain ⟨e₀, -⟩ := hw 1 one_pos
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    subst h0
    let E₀ : Fin 1 ≃ Fin (numCircles w) := e₀
    exact (orbitEquiv w ⟨E₀ 0, ⟨0, turns_pos w _⟩⟩).elim0
  let w' : BraidWord (k + 2) := BraidWord.addInnermost w ++ [BraidWord.lastLetter k true]
  obtain ⟨ε, hs, hrat⟩ := exists_isSmall_mem_span w'
  have hiso : hump.1.IsIsotopic (modelLink w' hs.pos.ne') :=
    (hw ε hs.pos).trans ((isIsotopic_modelLink w hs.pos).symm.trans
      ((BraidWord.isIsotopic_closedLink_addInnermost w true).symm.trans
        (isIsotopic_modelLink w' hs.pos)))
  obtain ⟨e, he⟩ := exists_equiv_renormalized_of_isIsotopic hs.isMorse isMorse_hump hiso.symm
  obtain ⟨Zt, Z, H', hZ, hH', hcorr⟩ := Link.exists_isRenormalizedKontsevichIntegral hs.isMorse
  obtain rfl := isKontsevichIntegral_unique hH hH'
  have hH₀ := Link.mk_zero_of_isKontsevichIntegral hH
  let one : ∀ m, ChordSpace ℂ Skeleton.circle m := fun m => component ℂ m 1
  have hone : hump.1.IsRenormalizedKontsevichIntegral one := by
    refine ⟨H, H, ⟨isMorse_hump, hH.2⟩, hH, ?_⟩
    funext l
    refine ((UnframedCircleSeries.component_mk _ l).symm.trans (congrArg (component ℂ l)
      (curveCorrection_circle (fun _ : Fin 1 => hump.curve) (mk H) one))).trans ?_
    rw [show criticalCount (fun _ : Fin 1 => hump.curve) 0 = 4 from numCriticalPoints_hump,
      show mk one = 1 from UnframedCircleSeries.ext fun l => UnframedCircleSeries.component_mk _ l,
      one_mul, pow_one, UnframedCircleSeries.component_mk]
  have hZt : (fun l => ChordSpace.mapCircles e (Zt l)) = one :=
    Link.isRenormalizedKontsevichIntegral_unique _
      (he Zt ⟨Z, H, hZ, hH, hcorr⟩) hone
  let E : Fin (numCircles w') ≃ Fin 1 := e
  let δ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun j => modelCurves w' ε (E.symm j)
  have hcount : criticalCount δ 0 = 2 * (k + 2) := by
    have : Subsingleton (Fin (numCircles w')) := E.injective.subsingleton
    exact (criticalCount_modelCurves hs (E.symm 0)).trans
      (congrArg (2 * ·) (turns_eq_of_subsingleton w' _))
  have hmap : (fun l => ChordSpace.mapCircles E (Z l)) = curveCorrection δ (mk H) one := by
    have hδ : (fun i => δ (E i)) = modelCurves w' ε :=
      funext fun i => congrArg (modelCurves w' ε) (E.symm_apply_apply i)
    have h := mapCircles_curveCorrection E (δ := δ) (mk H) Zt
    rw [hδ] at h
    exact (congrArg (fun Z' l => ChordSpace.mapCircles E (Z' l)) hcorr.symm).trans
      (h.trans (congrArg (curveCorrection δ (mk H)) hZt))
  have hpow : ∀ l, component ℂ l (mk H ^ (k + 1)) ∈
      Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ)) := fun l => by
    have h1 := congrArg (component ℂ l) (curveCorrection_circle δ (mk H) one)
    rw [UnframedCircleSeries.component_mk, ← congrFun hmap l, hcount,
      show mk one = 1 from UnframedCircleSeries.ext fun l => UnframedCircleSeries.component_mk _ l,
      one_mul, show 2 * (k + 2) / 2 - 1 = k + 1 by omega] at h1
    rw [← h1]
    exact mapCircles_mem_span E (hrat Z hZ l)
  have := UnframedCircleSeries.mem_span_of_pow k.succ_ne_zero hH₀ hpow m
  rwa [UnframedCircleSeries.component_mk] at this

/-- Every part of a renormalised integral is rational. -/
theorem isRenormalizedKontsevichIntegral_mem_span {L : Link} (hL : L.IsMorse)
    {Zt : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m}
    (hZt : L.IsRenormalizedKontsevichIntegral Zt) (m : ℕ) :
    Zt m ∈ Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ)) := by
  obtain ⟨n, w, hw⟩ := exists_word_isIsotopic_modelLink L
  obtain ⟨ε, hs, hrat⟩ := exists_isSmall_mem_span w
  obtain ⟨e, he⟩ := exists_equiv_renormalized_of_isIsotopic hs.isMorse hL (hw ε hs.pos).symm
  obtain ⟨Zt', Z, H, hZ, hH, hcorr⟩ := Link.exists_isRenormalizedKontsevichIntegral hs.isMorse
  rw [L.isRenormalizedKontsevichIntegral_unique hZt (he Zt' ⟨Z, H, hZ, hH, hcorr⟩)]
  refine mapCircles_mem_span e ?_
  have hH₀ := Link.mk_zero_of_isKontsevichIntegral hH
  have hHr : ∀ l, component ℂ l (mk H) ∈ Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ)) :=
    fun l => by
      rw [UnframedCircleSeries.component_mk]
      exact hump_mem_span hH l
  have key : ∀ (l : List (Fin (modelLink w hs.pos.ne').numComponents)),
      (∀ j, (l.foldr (fun i => connectSumAt (.inl i)
        (mk H ^ ((modelLink w hs.pos.ne').numCriticalPoints i / 2 - 1))) Zt') j ∈
          Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ))) →
      ∀ j, Zt' j ∈ Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ)) := by
    intro l
    induction l with
    | nil => exact fun h => h
    | cons i l ih =>
      exact fun h => ih (UnframedCircleSeries.mem_span_of_connectSumAt _
        (UnframedCircleSeries.component_zero_pow hH₀ _)
        (fun j => UnframedCircleSeries.component_pow_mem_span (m := j) (fun a _ => hHr a) _ j
            le_rfl)
        h)
  exact key _ (fun j => (congrFun hcorr j).symm ▸ hrat Z hZ j) m

end Canon.Kontsevich
