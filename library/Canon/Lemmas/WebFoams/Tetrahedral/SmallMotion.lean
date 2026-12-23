/-
Cone maps from the cone on a tetrahedron to those near it.
-/
import Canon.Lemmas.FurtherNotions.FoamSeams.SectorImage
import Canon.Lemmas.FurtherNotions.FoamSeams.Tetrahedron
import Canon.Lemmas.WebFoams.Tetrahedral.LocalMotions

/-!
# Small motions of tetrahedra

Four points of the sphere joined by six arcs may be moved a little.  The cone on the new arcs is the
image of the old one under a cone map: near the rays it is the radial extension of a Lorentz map,
near the rest of each sector it is linear, and elsewhere it is the identity.  The pieces are near
the identity, so that they are glued to a homeomorphism.

## Main result

* `WebFoams.exists_isConeMap_near`
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace NNReal
open Set Filter InstantonWeb FurtherNotions.FoamSeams GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

variable {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space}

/-- An open cone about the ray of a point that avoids the sectors of the other points and the
middles. -/
def nearRay (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space) (i : Fin 4) : Set SpaceTime :=
  {x | 0 < ⟪v i, x.2⟫ ∧ (∀ k, i ≠ k → x ≠ (0, ⟪middle mid i k, x.2⟫ • middle mid i k)) ∧
    ∀ j l, j ≠ l → i ≠ j → i ≠ l → ¬ (x.1 = 0 ∧ x.2 ∈ sector v mid j l)}

/-- The complement of all sectors but one; for `i = k` that of all sectors. -/
def nearSector (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space) (i k : Fin 4) : Set SpaceTime :=
  {x | ∀ j l, j ≠ l → (min i k, max i k) ≠ (min j l, max j l) →
    ¬ (x.1 = 0 ∧ x.2 ∈ sector v mid j l)}

theorem isClosed_sector (h : IsTetrahedralData v mid) {j l : Fin 4} (hjl : j ≠ l) :
    IsClosed {x : SpaceTime | x.1 = 0 ∧ x.2 ∈ sector v mid j l} :=
  (isClosed_eq continuous_fst continuous_const).inter
    ((isArc h hjl).isClosed_arcSector.preimage continuous_snd)

theorem isOpen_nearRay (h : IsTetrahedralData v mid) (i : Fin 4) : IsOpen (nearRay v mid i) := by
  simp only [nearRay, ofPred_and, ofPred_forall]
  refine (isOpen_lt continuous_const (by fun_prop)).inter (.inter ?_ ?_)
  · exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun continuous_id (by fun_prop)
  · exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun l =>
      isOpen_iInter_of_finite fun hjl => isOpen_iInter_of_finite fun _ =>
        isOpen_iInter_of_finite fun _ => (isClosed_sector h hjl).isOpen_compl

theorem isOpen_nearSector (h : IsTetrahedralData v mid) (i k : Fin 4) :
    IsOpen (nearSector v mid i k) := by
  simp only [nearSector, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun l =>
    isOpen_iInter_of_finite fun hjl => isOpen_iInter_of_finite fun _ =>
      (isClosed_sector h hjl).isOpen_compl

theorem smul_mem_sector_iff_of_pos {r : ℝ} (hr : 0 < r) {x : SpaceTime} {j l : Fin 4} :
    ((r • x).1 = 0 ∧ (r • x).2 ∈ sector v mid j l) ↔ (x.1 = 0 ∧ x.2 ∈ sector v mid j l) := by
  refine and_congr (by simp [hr.ne']) ⟨fun h => ?_, smul_mem_arcSector hr.le⟩
  have h1 := smul_mem_arcSector (inv_nonneg.2 hr.le) h
  rwa [Prod.smul_snd, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h1

/-- The open cones near the rays and near the sectors. -/
def nearCone (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space) :
    Fin 4 ⊕ Fin 4 × Fin 4 → Set SpaceTime :=
  Sum.elim (nearRay v mid) fun p => nearSector v mid p.1 p.2

theorem smul_mem_nearCone (i : Fin 4 ⊕ Fin 4 × Fin 4) (r : ℝ) (hr : 0 < r) (x : SpaceTime)
    (hx : x ∈ nearCone v mid i) : r • x ∈ nearCone v mid i := by
  rcases i with i | ⟨i, k⟩
  · obtain ⟨h1, h2, h3⟩ := hx
    refine ⟨?_, fun k hk e => h2 k hk ?_, fun j l hjl hj hl => ?_⟩
    · rw [Prod.smul_snd, real_inner_smul_right]
      positivity
    · have h4 := congrArg (r⁻¹ • ·) e
      simpa [smul_smul, hr.ne', real_inner_smul_right] using h4
    · rw [smul_mem_sector_iff_of_pos hr]
      exact h3 j l hjl hj hl
  · intro j l hjl hne
    rw [smul_mem_sector_iff_of_pos hr]
    exact hx j l hjl hne

/-- The open cones cover space-time without the origin. -/
theorem exists_mem_nearCone (h : IsTetrahedralData v mid) {x : SpaceTime} (hx : x ≠ 0) :
    ∃ i, x ∈ nearCone v mid i := by
  by_cases hr : ∃ n, ∃ r : ℝ, 0 < r ∧ x = (0, r • v n)
  · obtain ⟨n, r, hr, rfl⟩ := hr
    refine ⟨.inl n, ?_, fun k hk e => ?_, fun j l hjl hj hl hm => ?_⟩
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, h.1 n]
      simpa using hr
    · exact hr.ne' (LinearIndependent.pair_iff.1 (isArc h hk).linearIndependent r
        (-⟪middle mid n k, r • v n⟫) (by
          rw [neg_smul]
          exact add_neg_eq_zero.2 (congrArg Prod.snd e))).1
    · exact ((smul_mem_sector_iff h hjl hr).1 hm.2).elim hj hl
  by_cases hm : ∃ i k, i ≠ k ∧ x.1 = 0 ∧ x.2 ∈ sector v mid i k
  · obtain ⟨i, k, hik, h0, hm⟩ := hm
    refine ⟨.inr (i, k), fun j l hjl hne hm' => ?_⟩
    have hx2 : x.2 ≠ 0 := fun e => hx (Prod.ext h0 e)
    obtain ⟨n, -, -, e⟩ := exists_common_end h hik hjl hne hx2 hm hm'.2
    exact hr ⟨n, ‖x.2‖, norm_pos_iff.2 hx2, Prod.ext h0 e⟩
  · exact ⟨.inr (0, 0), fun j l hjl _ hm' => hm ⟨j, l, hjl, hm'⟩⟩

/-- **Small motions of tetrahedra.**  Four points of the sphere and six middles near given ones are
tetrahedral data again, and there is a cone map from the given cone to theirs. -/
theorem eventually_exists_isConeMap (h : IsTetrahedralData v mid) :
    ∀ᶠ p : (Fin 4 → Space) × (Fin 4 → Fin 4 → Space) in 𝓝 (v, mid), (∀ i, ‖p.1 i‖ = 1) →
      (∀ j k, j < k → ‖p.2 j k‖ = 1 ∧ ⟪p.1 j - p.1 k, p.2 j k⟫ = 0 ∧
        p.1 j + p.1 k = ‖p.1 j + p.1 k‖ • p.2 j k) →
      IsTetrahedralData p.1 p.2 ∧ ∃ G, IsConeMap v mid p.1 p.2 G := by
  obtain ⟨η, hη, glue⟩ := ConicalPartition.exists_glued (U := nearCone v mid)
    (Sum.rec (isOpen_nearRay h) fun p => isOpen_nearSector h p.1 p.2) smul_mem_nearCone
    fun x hx => exists_mem_nearCone h hx
  have hmid (i k : Fin 4) (hik : i ≠ k) (s : ℝ) : middle mid i k ≠ s • v i := fun e => by
    refine one_ne_zero (LinearIndependent.pair_iff.1 (isArc h hik).linearIndependent (-s) 1 ?_).2
    rw [one_smul, e, neg_smul, neg_add_cancel]
  have hne (i : Fin 4) (l : Fin 3) : i ≠ i.succAbove l := (Fin.succAbove_ne i l).symm
  have hc (i k : Fin 4) :
      Continuous fun p : (Fin 4 → Space) × (Fin 4 → Fin 4 → Space) => middle p.2 i k := by
    unfold middle
    fun_prop
  have hc1 (i : Fin 4) : Continuous fun p : (Fin 4 → Space) × (Fin 4 → Fin 4 → Space) =>
      (p.1 i, fun l => middle p.2 i (i.succAbove l)) := by fun_prop
  have hray := eventually_all.2 fun i => ((hc1 i).tendsto (v, mid)).eventually
    (eventually_exists_rayMotion (h.1 i) (fun l s => hmid i _ (hne i l) s)
      (fun k l hkl s t ht => middle_ne h (hne i k) (hne i l)
        (fun e => hkl (Fin.succAbove_right_injective e)) ht) hη)
  have hsec (i k : Fin 4) : ∀ᶠ p : (Fin 4 → Space) × (Fin 4 → Fin 4 → Space) in 𝓝 (v, mid),
      ∃ T : SpaceTime →L[ℝ] SpaceTime, LipschitzWith η (fun x => T x - x) ∧ (i ≠ k →
        T (0, middle mid i k) = (0, middle p.2 i k) ∧ ∀ s t : ℝ, ∃ s' t' : ℝ,
          T (0, s • v i + t • middle mid i k) = (0, s' • p.1 i + t' • middle p.2 i k)) := by
    by_cases hik : i = k
    · exact .of_forall fun p => ⟨ContinuousLinearMap.id ℝ SpaceTime, by
        simpa using LipschitzWith.const' (0 : SpaceTime), fun h' => absurd hik h'⟩
    have hc2 : Continuous fun p : (Fin 4 → Space) × (Fin 4 → Fin 4 → Space) =>
        (p.1 i, middle p.2 i k) := by fun_prop
    refine ((hc2.tendsto (v, mid)).eventually (eventually_exists_planeMotion
      (isArc h hik).norm_middle (fun t e => ?_) hη)).mono fun p ⟨T, hT⟩ => ⟨T, hT.1, fun _ => hT.2⟩
    refine one_ne_zero (LinearIndependent.pair_iff.1 (isArc h hik).linearIndependent 1 (-t) ?_).1
    rw [one_smul, neg_smul]
    exact add_neg_eq_zero.2 e
  filter_upwards [hray, eventually_all.2 fun i => eventually_all.2 fun k => hsec i k] with
    ⟨v', mid'⟩ hK hT h1 h2
  choose K hKL hKr hKd hKp hKs using fun i => hK i (h1 i)
  choose T hTL hTm using hT
  obtain ⟨G, hGc, hGb, hGr, hGV, hGn, hGd⟩ := glue (Sum.elim K fun p => T p.1 p.2)
    (Sum.rec hKL fun p => hTL p.1 p.2) (Sum.rec hKr fun p r _ x => map_smul _ r x)
  dsimp only at h1 h2 hKp hKs hTm ⊢
  have hv0 (i : Fin 4) : ((0 : ℝ), v i) ≠ 0 := fun e => by
    simpa [show v i = 0 from congrArg Prod.snd e] using h.1 i
  have hmem (i l : Fin 4) : v i ∈ sector v mid i l := ⟨1, 0, 0, by simp⟩
  have hGray (i : Fin 4) : G =ᶠ[𝓝 (0, v i)] K i := by
    refine hGn _ (hv0 i) (.inl i) fun j hj => ?_
    rcases j with j | ⟨j, k⟩
    · by_contra hij
      obtain ⟨l, hl, hl'⟩ := (by decide : ∀ i j : Fin 4, ∃ l, i ≠ l ∧ j ≠ l) i j
      exact hj.2.2 i l hl (fun e => hij (congrArg Sum.inl e)) hl' ⟨rfl, hmem i l⟩
    · obtain ⟨l, hl, hl'⟩ := (by decide : ∀ i j k : Fin 4, ∃ l, i ≠ l ∧
        (min j k, max j k) ≠ (min i l, max i l)) i j k
      exact (hj i l hl hl' ⟨rfl, hmem i l⟩).elim
  have hG0 : G 0 = 0 := by simpa using hGr 0 le_rfl 0
  have hGv (i : Fin 4) : G (0, v i) = (0, v' i) := by
    obtain ⟨A, A', L, -, -, -, e⟩ := hKs i
    have e0 := e 0
    rw [map_zero, add_zero, show radial L 0 = 0 by simp [radial], map_zero, add_zero] at e0
    exact (hGray i).self_of_nhds.trans e0
  have hinj : Function.Injective v' := fun i j e => h.2.1 <| congrArg Prod.snd <| hGb.1 <|
    (hGv i).trans <| (congrArg (Prod.mk 0) e).trans (hGv j).symm
  -- the open cones that meet a sector
  have hact {i k : Fin 4} (hik : i ≠ k) {x : Space} (hx : x ∈ sector v mid i k)
      {j : Fin 4 ⊕ Fin 4 × Fin 4} (hj : ((0 : ℝ), x) ∈ nearCone v mid j) :
      j = .inl i ∨ j = .inl k ∨ j = .inr (i, k) ∨ j = .inr (k, i) := by
    rcases j with j | ⟨j, l⟩
    · by_contra hn
      simp only [Sum.inl.injEq, reduceCtorEq, or_false, not_or] at hn
      exact hj.2.2 i k hik hn.1 hn.2 ⟨rfl, hx⟩
    · have e : (min j l, max j l) = (min i k, max i k) := by
        by_contra e
        exact hj i k hik e ⟨rfl, hx⟩
      exact .inr <| .inr <| (by decide : ∀ i k j l : Fin 4, i ≠ k →
        (min j l, max j l) = (min i k, max i k) → (j, l) = (i, k) ∨ (j, l) = (k, i)) i k j l hik e
          |>.imp (congrArg Sum.inr) (congrArg Sum.inr)
  have hcomm (m : Fin 4 → Fin 4 → Space) (i k : Fin 4) : middle m k i = middle m i k := by
    rw [middle, min_comm, max_comm]
    rfl
  have hKi {i k : Fin 4} (hik : i ≠ k) {x : Space} (hx : x ∈ sector v mid i k) :
      ∃ s t : ℝ, K i (0, x) = (0, s • v' i + t • middle mid' i k) := by
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hik.symm
    obtain ⟨s, t, rfl, ht, -⟩ := (isArc h hik).mem_arcSector_iff.1 hx
    exact hKp i l s t ht
  have hTi {i k : Fin 4} (hik : i ≠ k) {x : Space} (hx : x ∈ sector v mid i k) :
      ∃ s t : ℝ, T i k (0, x) = (0, s • v' i + t • middle mid' i k) := by
    obtain ⟨s, t, rfl, -, -⟩ := (isArc h hik).mem_arcSector_iff.1 hx
    exact (hTm i k hik).2 s t
  have hswap {i k : Fin 4} (hik : i ≠ k) {p : SpaceTime}
      (hp : ∃ s t : ℝ, p = (0, s • v' k + t • middle mid' k i)) :
      ∃ s t : ℝ, p = (0, s • v' i + t • middle mid' i k) := by
    obtain ⟨s, t, rfl⟩ := hp
    rw [(isArc_of_middle h1 hinj h2 hik).eq_sub, hcomm]
    exact ⟨-s, s * (2 * (‖v' i + v' k‖ / 2)) + t, Prod.ext rfl (by module)⟩
  have hplane {i k : Fin 4} (hik : i ≠ k) {x : Space} (hx : x ∈ sector v mid i k) :
      ∃ s t : ℝ, G (0, x) = (0, s • v' i + t • middle mid' i k) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · refine ⟨0, 0, ?_⟩
      rw [zero_smul, zero_smul, add_zero]
      exact hG0
    have hx' := hx
    rw [sector_comm] at hx'
    refine hGV (0, x) (by simpa using hx0) {p | ∃ s t : ℝ, p = (0, s • v' i + t • middle mid' i k)}
      ?_ fun j hj => ?_
    · rintro _ ⟨s, t, rfl⟩ _ ⟨s', t', rfl⟩ a b - - -
      exact ⟨a * s + b * s', a * t + b * t', Prod.ext (by simp) (by
        simp only [Prod.snd_add, Prod.smul_snd]
        module)⟩
    · rcases hact hik hx hj with rfl | rfl | rfl | rfl
      exacts [hKi hik hx, hswap hik (hKi hik.symm hx'), hTi hik hx, hswap hik (hTi hik.symm hx')]
  have hGm {i k : Fin 4} (hik : i ≠ k) : G (0, middle mid i k) = (0, middle mid' i k) := by
    have hm : middle mid i k ∈ sector v mid i k := ⟨0, 0, 1, by simp⟩
    have h3 := (isArc h hik).norm_middle
    have h0 : middle mid i k ≠ 0 := fun e => by simp [e] at h3
    refine hGV _ (by simpa using h0) {(0, middle mid' i k)} (convex_singleton _) fun j hj => ?_
    rcases hact hik hm hj with rfl | rfl | rfl | rfl
    · exact (hj.2.1 k hik (by simp [h3])).elim
    · exact (hj.2.1 i hik.symm (by rw [hcomm mid i k]; simp [h3])).elim
    · exact (hTm i k hik).1
    · rw [← hcomm mid i k, ← hcomm mid' i k]
      exact (hTm k i hik.symm).1
  have hG2 {i k : Fin 4} (hik : i ≠ k) {x : Space} (hx : x ∈ sector v mid i k) :
      G (0, x) = (0, (G (0, x)).2) := by
    obtain ⟨s, t, e⟩ := hplane hik hx
    rw [e]
  have himg {i k : Fin 4} (hik : i ≠ k) :
      (fun x => (G (0, x)).2) '' sector v mid i k = sector v' mid' i k := by
    refine image_arcSector (isArc h hik) (isArc_of_middle h1 hinj h2 hik)
      (hGc.comp (.prodMk_right 0)).snd.continuousOn (fun x hx y hy e => ?_) (fun r hr x hx => ?_)
      (fun x hx => ?_) ?_ ?_ ?_
    · have e' : ((0 : ℝ), x) = (0, y) := hGb.1 <| by
        rw [hG2 hik hx, hG2 hik hy]
        exact congrArg (Prod.mk 0) e
      exact congrArg Prod.snd e'
    · have e : ((0 : ℝ), r • x) = r • ((0 : ℝ), x) := Prod.ext (by simp) rfl
      rw [e, hGr r hr, Prod.smul_snd]
    · obtain ⟨s, t, e⟩ := hplane hik hx
      exact ⟨s, t, congrArg Prod.snd e⟩
    · exact congrArg Prod.snd (hGv i)
    · exact congrArg Prod.snd (hGv k)
    · exact congrArg Prod.snd (hGm hik)
  have hsub {i k : Fin 4} (hik : i ≠ k) {y : Space} (hy : y ∈ sector v' mid' i k) :
      ∃ x ∈ sector v mid i k, G (0, x) = (0, y) := by
    rw [← himg hik] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, hG2 hik hx⟩
  refine ⟨⟨h1, hinj, h2, fun j k l m hjk hlm hne x hx hx1 => ?_⟩, G, hGc, hGb, hGr, fun p => ?_,
    fun p hp => ?_, fun i => ?_⟩
  · have hlt {j k : Fin 4} (hjk : j < k) :
        arcSector (v' j) (v' k) (mid' j k) = sector v' mid' j k := by
      rw [sector, middle, min_eq_left hjk.le, max_eq_right hjk.le]
    rw [hlt hjk, hlt hlm] at hx
    obtain ⟨y, hy, ey⟩ := hsub hjk.ne hx.1
    obtain ⟨z, hz, ez⟩ := hsub hlm.ne hx.2
    obtain rfl : y = z := congrArg Prod.snd (hGb.1 (ey.trans ez.symm))
    have hy0 : y ≠ 0 := fun e => by
      rw [e] at ey
      have hx0 : x = 0 := congrArg Prod.snd (ey.symm.trans hG0)
      simp [hx0] at hx1
    have hlt' {j k : Fin 4} (hjk : j < k) : (min j k, max j k) = (j, k) := by
      rw [min_eq_left hjk.le, max_eq_right hjk.le]
    obtain ⟨n, hn, hn', e⟩ := exists_common_end h hjk.ne hlm.ne (by rwa [hlt' hjk, hlt' hlm])
      hy0 hy hz
    have hxn : x = ‖y‖ • v' n := by
      have e1 : ((0 : ℝ), y) = ‖y‖ • ((0 : ℝ), v n) := Prod.ext (by simp) e
      rw [e1, hGr _ (norm_nonneg _), hGv] at ey
      exact (congrArg Prod.snd ey).symm
    have hy1 : ‖y‖ = 1 := by
      rw [← hx1, hxn, norm_smul, h1, mul_one, norm_norm]
    rw [hy1, one_smul] at hxn
    rw [hxn]
    exact ⟨hn.imp (congrArg v') (congrArg v'), hn'.imp (congrArg v') (congrArg v')⟩
  · rw [mem_tetrahedralModel, mem_tetrahedralModel]
    constructor
    · rintro ⟨hp0, i, k, hik, hp⟩
      obtain ⟨x, hx, ex⟩ := hsub hik hp
      have e : G p = (0, (G p).2) := Prod.ext hp0 rfl
      obtain rfl : p = (0, x) := hGb.1 (e.trans ex.symm)
      exact ⟨rfl, i, k, hik, hx⟩
    · obtain ⟨t, x⟩ := p
      rintro ⟨rfl, i, k, hik, hp⟩
      refine ⟨congrArg Prod.fst (hG2 hik hp), i, k, hik, ?_⟩
      rw [← himg hik]
      exact ⟨_, hp, rfl⟩
  · have hW : IsOpen {p : SpaceTime | ∀ i, ∀ r : ℝ, 0 ≤ r → p ≠ (0, r • v i)} := by
      have e : {p : SpaceTime | ∀ i, ∀ r : ℝ, 0 ≤ r → p ≠ (0, r • v i)} =
          ⋂ i, {p : SpaceTime | p ≠ (0, ⟪v i, p.2⟫ • v i)} ∪ {p | ⟪v i, p.2⟫ < 0} := by
        ext p
        refine Iff.trans ⟨fun hp i => or_iff_not_imp_right.2 fun hn => hp i _ (not_lt.1 hn),
          fun hp i r hr e => ?_⟩ mem_iInter.symm
        · have h3 : ⟪v i, p.2⟫ = r := by
            rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq, h.1 i, one_pow, mul_one]
          rcases hp i with h' | h'
          · exact h' (by rw [h3, e])
          · exact (h3 ▸ h' : r < 0).not_ge hr
      rw [e]
      exact isOpen_iInter_of_finite fun i => (isOpen_ne_fun continuous_id (by fun_prop)).union
        (isOpen_lt (by fun_prop) continuous_const)
    refine hGd _ hW (fun h0 => h0 0 0 le_rfl (Prod.ext rfl (zero_smul ℝ _).symm))
      (fun x hx j hj => ?_) p hp
    rcases j with j | ⟨j, k⟩
    · refine hKd j x fun s e => ?_
      have hj0 := hj.1
      rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq, h.1 j, one_pow, mul_one] at hj0
      exact hx j s hj0.le e
    · exact (T j k).contDiff.contDiffAt
  · obtain ⟨A, A', L, hA, hA', hL, e⟩ := hKs i
    refine ⟨A, A', L, hA, hA', hL, ?_⟩
    have h3 : Tendsto (fun y => ((0 : ℝ), v i) + A y) (𝓝 0) (𝓝 (0, v i)) :=
      (continuous_const.add A.continuous_of_finiteDimensional).tendsto' _ _ (by simp)
    filter_upwards [h3.eventually (hGray i)] with y hy
    rw [hy, e]

/-- **Small motions of tetrahedra,** with a distance. -/
theorem exists_isConeMap_near (h : IsTetrahedralData v mid) : ∃ ε > 0,
    ∀ (v' : Fin 4 → Space) (mid' : Fin 4 → Fin 4 → Space), (∀ i, ‖v' i‖ = 1) →
      (∀ j k, j < k → ‖mid' j k‖ = 1 ∧ ⟪v' j - v' k, mid' j k⟫ = 0 ∧
        v' j + v' k = ‖v' j + v' k‖ • mid' j k) →
      (∀ i, dist (v' i) (v i) < ε) → (∀ j k, j < k → dist (mid' j k) (mid j k) < ε) →
      IsTetrahedralData v' mid' ∧ ∃ G, IsConeMap v mid v' mid' G := by
  obtain ⟨ε, hε, key⟩ := Metric.eventually_nhds_iff.1 (eventually_exists_isConeMap h)
  refine ⟨ε, hε, fun v' mid' h1 h2 h3 h4 => ?_⟩
  -- only the middles in the order of the indices matter
  let m (j k : Fin 4) : Space := if j < k then mid' j k else mid j k
  have hm {j k : Fin 4} (hjk : j < k) : m j k = mid' j k := if_pos hjk
  have hdist : dist (v', m) (v, mid) < ε := by
    refine max_lt ((dist_pi_lt_iff hε).2 h3) ((dist_pi_lt_iff hε).2 fun j =>
      (dist_pi_lt_iff hε).2 fun k => ?_)
    by_cases hjk : j < k
    · simpa only [hm hjk] using h4 j k hjk
    · simpa only [m, if_neg hjk, dist_self] using hε
  obtain ⟨h5, G, hG⟩ := key hdist h1 fun j k hjk => by simpa only [hm hjk] using h2 j k hjk
  refine ⟨⟨h5.1, h5.2.1, h2, fun j k l n hjk hln => ?_⟩, G, { hG with mem_iff := fun p => ?_ }⟩
  · simpa only [hm hjk, hm hln] using h5.2.2.2 j k l n hjk hln
  · rw [← hG.mem_iff]
    refine and_congr_right fun _ => exists_congr fun j => exists_congr fun k =>
      and_congr_right fun hjk => ?_
    change _ ↔ (G p).2 ∈ arcSector (v' j) (v' k) (m j k)
    rw [hm hjk]

end WebFoams
