/-
Loops of the collar of a closed arc, seen in a level off the knot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.HomotopicOff
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PuncturedSurface
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunFoot
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedRun
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunGauge
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TwistPath
import Canon.Lemmas.Topology.PeriodicLoop

/-!
# Loops of the collar of a closed arc

A collar in a face of a closed arc with a lift along the chain gives, at every height, a loop of
the face. Pushing less while going into the collar joins the run of the arc to the projection of
this loop, along a track that continues the germ of the arc to the radius of the collar. In a face
of Euler characteristic zero two such loops are carried to conjugate loops, and the tracks and any
path between the collars turn this into the classes of a twist: every class that conjugates the one
run to the other, which winds once for some map to the circle, is that of a twisted path.

## Main results

* `Manifold3.SeifertIsotopy.IsPushed.exists_faceMap`
* `Manifold3.SeifertIsotopy.IsPushed.exists_collarTrack`
* `Manifold3.SeifertIsotopy.IsGraphSide.homotopic_conj_turns`
* `Manifold3.SeifertIsotopy.exists_zpow_twist`
* `Manifold3.SeifertIsotopy.IsPushed.exists_twistFoot`
* `Manifold3.SeifertIsotopy.IsPushed.loopDegree_run_eq`
-/

open Set Function Filter Topology Port Surface AlgebraicTopology Bruschlinsky
open scoped Manifold unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- Standing still at a last point off `P` is homotopic off `P` to no wait. -/
theorem IsHomotopicOff.trans_refl {X : Type*} [TopologicalSpace X] {P : Set X} {x y : X}
    (p : Path x y) (hin : IsOffInside P p) (hy : y ∉ P) :
    IsHomotopicOff P p (p.trans (Path.refl y)) := by
  let f : I × I → I := fun z => ⟨(1 - (z.1 : ℝ)) * z.2 + z.1 * min (2 * (z.2 : ℝ)) 1,
    (convex_Icc (0 : ℝ) 1) z.2.2 ⟨le_min (by linarith [z.2.2.1]) zero_le_one, min_le_right _ _⟩
      (by linarith [z.1.2.2]) z.1.2.1 (by ring)⟩
  refine ⟨{ toFun := fun z => p (f z)
            continuous_toFun := p.continuous.comp (by fun_prop)
            map_zero_left := fun u => congrArg p (Subtype.ext (by simp [f]))
            map_one_left := fun u => ?_
            prop' := fun s u hu => ?_ }, fun s u h0 h1 => ?_⟩
  · rw [Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs with h
    · exact congrArg p (Subtype.ext (by simp [f, min_eq_left (show 2 * (u : ℝ) ≤ 1 by linarith)]))
    · rw [Path.refl_apply, show f (1, u) = 1 from Subtype.ext (by
        simp [f, min_eq_right (show 1 ≤ 2 * (u : ℝ) by linarith)]), p.target]
  · rcases hu with rfl | rfl <;> refine congrArg p (Subtype.ext ?_) <;> norm_num [f]
  · show p (f (s, u)) ∉ P
    have hpos : (0 : ℝ) < f (s, u) := by
      have h0' : (0 : ℝ) < u := h0
      show 0 < (1 - (s : ℝ)) * u + s * min (2 * (u : ℝ)) 1
      have := s.2.1
      have := s.2.2
      have := u.2.2
      nlinarith [le_min (show (u : ℝ) ≤ 2 * u by linarith) (show (u : ℝ) ≤ 1 from u.2.2)]
    rcases eq_or_ne (f (s, u)) 1 with he | he
    · rwa [he, p.target]
    · exact hin _ hpos (unitInterval.lt_one_iff_ne_one.2 he)

namespace IsGraphSide

variable {S : Type} [TopologicalSpace S] {M : Type*} [TopologicalSpace M]
  {n : ℕ} {j : C(S, M)} {P : Finset S} {c : ZMod n → C(I, S)} {U : Set M}
  {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t : ℤ}

/-- The lift of the collar of a closed arc moves on by the turns of the arc. -/
theorem loopCollar_lift_one (h : IsGraphSide j P c U Φ b sh q t) {l jc : ℤ} (hsh : sh = n * jc)
    {Q : C(ℝ × I, S)} {L : C(ℝ × I, Cover)} (hper : ∀ x s, Q (x + 1, s) = Q (x, s))
    (hL : ∀ p, Φ (coverMap (L p)) = j (Q p)) (hL0 : ∀ x, L (x, 0) = chainArc b sh t l x)
    (hLo : ∀ x (s : I), 0 < s → coverMap (L (x, s)) ∈ openSolidTorus) (s : I) :
    L (1, s) = shift (q * jc + t) (L (0, s)) := by
  set i := q * jc + t
  have h0 : L (1, 0) = shift i (L (0, 0)) := by
    have h1 := chainArc_eq h.glue l 1 0
    have h2 := chainArc_eq h.glue l 0 0
    simp only [Int.cast_one, Int.cast_zero, Icc.coe_zero, add_zero, one_mul, zero_mul,
      shift_zero] at h1 h2
    rw [hL0, hL0, h1, h2, hsh, mul_comm (n : ℤ), h.period_mul, shift_shift]
    congr 2
    simp only [i]
    ring
  have hcov : ∀ s : I, coverMap (L (1, s)) = coverMap (L (0, s)) := fun s => by
    rcases eq_or_ne s 0 with rfl | hs
    · rw [h0, coverMap_shift]
    · have hs' := unitInterval.pos_iff_ne_zero.2 hs
      refine congrArg Subtype.val (h.isOpenEmbedding.injective (a₁ := ⟨_, hLo 1 s hs'⟩)
        (a₂ := ⟨_, hLo 0 s hs'⟩) ?_)
      show Φ (coverMap (L (1, s))) = Φ (coverMap (L (0, s)))
      rw [hL, hL, ← hper 0 s, zero_add]
  have hfst : (fun s : I => (L (1, s)).1) = fun s : I => (L (0, s)).1 + i * (2 * π) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun s => ?_) 0 (congrArg Prod.fst h0)
    simp only [comp_apply, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact (congrArg Prod.fst (hcov s) :)
  exact Prod.ext (congrFun hfst s) ((congrArg Prod.snd (hcov s)).trans rfl)

end IsGraphSide

variable {S : Type} [TopologicalSpace S] {M : Type} [TopologicalSpace M]
  {n : ℕ} {j : C(S, M)} {P : Finset S} {cc : ZMod n → C(I, S)} {U : Set M}
  {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t' : ℤ}

section Level

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {c d t t₀ : ℝ} {η : I}

namespace IsPushed

variable (hp : IsPushed h γ Θ c d t Φ b sh t' η)
include hp

/-- A set of a level that misses the knot projects to the level off the knot. -/
theorem exists_faceMap {F : Set S} (ht₀ : t₀ ∈ Icc c d) (hjt : ∀ z, h (j z) = t₀)
    (hF : ∀ z ∈ F, j z ∉ range γ) :
    ∃ μ : C(↥F, LevelOff h γ t),
      ∀ z, ((μ z : {y : M // h y = t}) : M) = levelProj h Θ t (j z) := by
  have hI : ∀ z : ↥F, h (j z) ∈ Icc c d := fun z => (hjt z).symm ▸ ht₀
  exact ⟨⟨fun z => ⟨⟨_, hp.flow.height_levelProj hp.level (hI z)⟩, fun hm =>
    hF z z.2 ((hp.flow.levelProj_mem_range_iff hp.level (hI z)).1 hm)⟩,
    (((hp.flow.continuous_levelProj hp.continuous).comp
      (j.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩, fun z => rfl⟩

/-- **The track of a collar.** It runs from the beginning of the arc to the projection of the
loop of the collar at the height `a`, conjugates this to the run, and continues the germ to the
radius. -/
theorem exists_collarTrack (hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ)
    (hs : IsGraphSide j P cc U Φ b sh q t') (hjt : ∀ z, h (j z) = t₀)
    (hdom : ∀ x, h (Φ (coverMap x)) = t₀ → x ∈ pushDomain h Φ c d η) {l jc : ℤ}
    (hsh : sh = n * jc) {F : Set S} {Q : C(ℝ × I, S)} (hQ : IsHalfCollar Q F)
    {L : C(ℝ × I, Cover)} (hL : ∀ p, Φ (coverMap (L p)) = j (Q p))
    (hL0 : ∀ x, L (x, 0) = chainArc b sh t' l x)
    (hLo : ∀ x (s : I), 0 < s → coverMap (L (x, s)) ∈ openSolidTorus) {μ : C(↥F, LevelOff h γ t)}
    (hμ : ∀ z, ((μ z : {y : M // h y = t}) : M) = levelProj h Θ t (j z)) {a : I} (ha : 0 < a)
    (T : Path (μ ⟨Q (0, a), hQ.mem 0 a ha⟩) (μ ⟨Q (0, a), hQ.mem 0 a ha⟩))
    (hT : ∀ u : I, T u = μ ⟨Q (u, a), hQ.mem u a ha⟩)
    (e : hp.base l = hp.base (l + (1 : ℕ) * sh))
    (r : Path (hp.corner l) (μ ⟨Q (0, a), hQ.mem 0 a ha⟩ : {y : M // h y = t}))
    (hr : ∀ u, (r u : M) = levelProj h Θ t (j (IsHalfCollar.radius Q a u))) :
    ∃ ρ : Path (hp.base l) (μ ⟨Q (0, a), hQ.mem 0 a ha⟩),
      ((ρ.trans T).trans ρ.symm).Homotopic ((hp.run l 1).cast rfl e) ∧
      IsHomotopicOff {y : {y : M // h y = t} | (y : M) ∈ range γ}
        ((hp.germ l).trans (ρ.map continuous_subtype_val)) r := by
  have hmem : ∀ p : ℝ × I, L p ∈ pushDomain h Φ c d η := fun p =>
    hdom _ (by rw [hL, hjt])
  have hle : ∀ r : I, r * η ≤ η := fun r => mul_le_of_le_one_left η.2.1 r.2.2
  -- the pushes of the collar
  have hsh' : Continuous fun z : I × Cover => pushPoint Φ z.1 z.2 := by
    show Continuous fun z : I × Cover => Φ (coverMap (z.2.1, _))
    refine Φ.continuous.comp (coverMap.continuous.comp
      (continuous_snd.fst.prodMk (Continuous.subtype_mk ?_ _)))
    fun_prop
  let pt : I × I × ℝ → {y : M // h y = t} := fun z =>
    ⟨pushProj h Θ t Φ (z.1 * η) (L (z.2.2, z.2.1)),
      hp.flow.height_levelProj hp.level (hmem _ _ (hle _))⟩
  have hptc : Continuous pt :=
    ((hp.flow.continuous_levelProj hp.continuous).comp (hsh'.comp
      (f := fun z : I × I × ℝ => (z.1 * η, L (z.2.2, z.2.1))) (by fun_prop))).subtype_mk _
  have hpoff : ∀ z : I × I × ℝ, 0 < z.1 ∨ 0 < z.2.1 → (pt z : M) ∉ range γ := fun z hz hm => by
    have hm' := (hp.flow.levelProj_mem_range_iff hp.level (hmem _ _ (hle _))).1 hm
    by_cases h1 : 0 < z.1
    · exact pushPoint_notMem hoff (mul_pos (show (0 : ℝ) < z.1 from h1)
        (show (0 : ℝ) < η from hp.pos)) _ hm'
    · have h0 : z.1 = 0 := le_antisymm (not_lt.1 h1) z.1.2.1
      rw [h0, zero_mul, pushPoint] at hm'
      simp only [ContinuousMap.comp_apply, shrinkCover_zero] at hm'
      exact hoff _ (hLo _ _ (hz.resolve_left h1)) hm'
  let z₀ : C(I × ℝ, I × I × ℝ) := ⟨fun z => (σ z.1, z.1 * a, z.2), by fun_prop⟩
  have hz₀ : ∀ z, 0 < (z₀ z).1 ∨ 0 < (z₀ z).2.1 := fun z => by
    by_cases h1 : z.1 = 1
    · exact Or.inr (by simp [z₀, h1, ha])
    · refine Or.inl ?_
      show (0 : ℝ) < 1 - (z.1 : ℝ)
      linarith [show (z.1 : ℝ) < 1 from unitInterval.lt_one_iff_ne_one.2 h1]
  let G : C(I × ℝ, LevelOff h γ t) := ⟨fun z => ⟨pt (z₀ z), hpoff _ (hz₀ z)⟩,
    (hptc.comp z₀.continuous).subtype_mk _⟩
  have hlev : ∀ {x x' : LevelOff h γ t},
      ((x : {y : M // h y = t}) : M) = ((x' : {y : M // h y = t}) : M) → x = x' :=
    fun hx => Subtype.ext (Subtype.ext hx)
  have hG1 : ∀ x, G (1, x) = μ ⟨Q (x, a), hQ.mem x a ha⟩ := fun x => hlev (by
    rw [hμ]
    show pushProj h Θ t Φ (σ 1 * η) (L (x, 1 * a)) = _
    rw [unitInterval.symm_one, zero_mul, one_mul, pushProj, pushPoint]
    simp only [ContinuousMap.comp_apply, shrinkCover_zero, hL])
  have hG0 : ∀ x, ((G (0, x) : {y : M // h y = t}) : M) =
      pushProj h Θ t Φ η (chainArc b sh t' l x) := fun x => by
    show pushProj h Θ t Φ (σ 0 * η) (L (x, 0 * a)) = _
    rw [unitInterval.symm_zero, one_mul, zero_mul, hL0]
  have hGper : ∀ r, G (r, 1) = G (r, 0) := fun r => hlev (by
    show pushProj h Θ t Φ _ (L (1, r * a)) = pushProj h Θ t Φ _ (L (0, r * a))
    rw [hs.loopCollar_lift_one hsh hQ.periodic hL hL0 hLo, pushProj, pushPoint_shift]
    rfl)
  have hG00 : G (0, 0) = hp.base l := hlev (by
    rw [hG0]
    have h2 := chainArc_eq hp.glue l 0 0
    simp only [Int.cast_zero, Icc.coe_zero, add_zero, zero_mul, shift_zero] at h2
    rw [h2]
    rfl)
  let ρ : Path (hp.base l) (μ ⟨Q (0, a), hQ.mem 0 a ha⟩) :=
    ⟨⟨fun r => G (r, 0), by fun_prop⟩, hG00, hG1 0⟩
  refine ⟨ρ, ?_, ?_⟩
  · let p : Path (hp.base l) (hp.base (l + (1 : ℕ) * sh)) :=
      ⟨⟨fun x : I => G (0, (x : ℝ)), by fun_prop⟩, hG00, by
        show G (0, ((1 : I) : ℝ)) = _
        rw [Icc.coe_one, hGper, hG00, e]⟩
    obtain ⟨Fc, hFc, hrun⟩ := hp.exists_chain hoff l
    let τ : Path (0 : ℝ) ((1 : ℕ) : ℝ) := ⟨⟨fun x => (x : ℝ), by fun_prop⟩, rfl, by simp⟩
    have hp' : p.Homotopic (hp.run l 1) := hrun 1 τ p fun x => hlev (by
      show (((G (0, (x : ℝ))) : {y : M // h y = t}) : M) = _
      rw [hG0, hFc]
      rfl)
    refine Path.Homotopic.trans ?_ (hp'.pathCast rfl e)
    obtain ⟨H, -⟩ := isHomotopicOff_of_square (P := (∅ : Set (LevelOff h γ t)))
      ⟨fun z : I × I => G (z.1, (z.2 : ℝ)), by fun_prop⟩ (p.cast rfl e) T ρ ρ
      (fun x => rfl) (fun x => by rw [hT, ← hG1]; rfl) (fun r => rfl)
      (fun r => by
        show G (r, 0) = G (r, ((1 : I) : ℝ))
        rw [Icc.coe_one, hGper]) fun _ _ _ => notMem_empty _
    exact ⟨H⟩
  · have hcl : ∀ u : I, 0 < a * u ↔ 0 < u := fun u =>
      ⟨fun hu => unitInterval.pos_iff_ne_zero.2 fun h0 => by simp [h0] at hu,
        fun hu => mul_pos (show (0 : ℝ) < a from ha) hu⟩
    let G₂ : C(I × I, {y : M // h y = t}) :=
      ⟨fun z => pt (z.1 * σ z.2, z.2 * a, 0), hptc.comp (by fun_prop)⟩
    have hoff₂ : ∀ s u : I, (0 < s ∨ (0 < u ∧ u < 1)) →
        G₂ (s, u) ∉ {y : {y : M // h y = t} | (y : M) ∈ range γ} := fun s u hsu => by
      refine hpoff _ ?_
      by_cases hu : u = 0
      · refine Or.inl ?_
        show 0 < s * σ u
        rw [hu, unitInterval.symm_zero, mul_one]
        exact hsu.resolve_right fun h2 => h2.1.ne' hu
      · exact Or.inr (mul_pos (show (0 : ℝ) < u from unitInterval.pos_iff_ne_zero.2 hu)
          (show (0 : ℝ) < a from ha))
    have hrel : IsHomotopicOff {y : {y : M // h y = t} | (y : M) ∈ range γ}
        (((hp.germ l).trans (ρ.map continuous_subtype_val)).trans (Path.refl _).symm) r := by
      refine isHomotopicOff_of_square G₂ r (ρ.map continuous_subtype_val) (hp.germ l) (Path.refl _)
        (fun u => Subtype.ext ?_) (fun u => Subtype.ext ?_) (fun s => Subtype.ext ?_)
        (fun s => Subtype.ext ?_) hoff₂
      · rw [hr, IsHalfCollar.radius_apply, ← hL]
        show _ = pushProj h Θ t Φ (0 * σ u * η) (L (0, u * a))
        rw [zero_mul, zero_mul, pushProj, pushPoint, mul_comm a u]
        simp only [ContinuousMap.comp_apply, shrinkCover_zero]
      · show pushProj h Θ t Φ (σ u * η) (L (0, u * a)) =
          pushProj h Θ t Φ (1 * σ u * η) (L (0, u * a))
        rw [one_mul]
      · show pushProj h Θ t Φ (s * η) (b l 0) = pushProj h Θ t Φ (s * σ 0 * η) (L (0, 0 * a))
        have h2 := chainArc_eq hp.glue l 0 0
        simp only [Int.cast_zero, Icc.coe_zero, add_zero, zero_mul, shift_zero] at h2
        rw [unitInterval.symm_zero, mul_one, zero_mul, hL0, h2]
      · show ((μ ⟨Q (0, a), hQ.mem 0 a ha⟩ : {y : M // h y = t}) : M) =
          pushProj h Θ t Φ (s * σ 1 * η) (L (0, 1 * a))
        rw [hμ, unitInterval.symm_one, mul_zero, zero_mul, one_mul, pushProj, pushPoint]
        simp only [ContinuousMap.comp_apply, shrinkCover_zero, hL]
    rw [Path.refl_symm] at hrel
    refine (IsHomotopicOff.trans_refl _ (fun u h0 _ => ?_) ?_).trans hrel
    · rw [Path.trans_apply]
      split_ifs
      · exact hp.germ_notMem l (show (0 : ℝ) < 2 * (u : ℝ) by
          linarith [show (0 : ℝ) < u from h0])
      · exact (ρ _).2
    · exact (μ _).2

end IsPushed

end Level

namespace IsGraphSide

/-- **Collar loops of a face of characteristic zero.** With a map to the circle of degree not zero
on the side, the images in a space with free groups of the loops of two collars are conjugate by
every path between them. -/
theorem homotopic_conj_turns (hs : IsGraphSide j P cc U Φ b sh q t')
    (hg : HasCircleMap j (graph P cc) Φ) {Y : Type*} [TopologicalSpace Y]
    (hfree : ∀ w : Y, IsFreeGroup (FundamentalGroup Y w)) [T2Space S] {F : Set S}
    (hFG : F ⊆ (graph P cc)ᶜ) [ConnectedSpace ↥F] [NoncompactSpace ↥F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥F] {N : ℕ} (hN : IsHomologyFinite ↥F N)
    (hχ : eulerCharacteristic ↥F = 0) (μ : C(↥F, Y)) {l l' jc : ℤ} (hsh : sh = n * jc)
    (hw : q * jc + t' ≠ 0) {Q Q' : C(ℝ × I, S)} (hQ : IsHalfCollar Q F) (hQ' : IsHalfCollar Q' F)
    {L L' : C(ℝ × I, Cover)} (hL : ∀ p, Φ (coverMap (L p)) = j (Q p))
    (hL0 : ∀ x, L (x, 0) = chainArc b sh t' l x)
    (hLo : ∀ x (s : I), 0 < s → coverMap (L (x, s)) ∈ openSolidTorus)
    (hL' : ∀ p, Φ (coverMap (L' p)) = j (Q' p)) (hL0' : ∀ x, L' (x, 0) = chainArc b sh t' l' x)
    (hLo' : ∀ x (s : I), 0 < s → coverMap (L' (x, s)) ∈ openSolidTorus)
    {a a' : I} (ha : 0 < a) (ha' : 0 < a')
    {X : ↥F} (T : Path X X) (hT : ∀ u : I, (T u : S) = Q (u, a))
    {X' : ↥F} (T' : Path X' X') (hT' : ∀ u : I, (T' u : S) = Q' (u, a')) (z : Path X X') :
    (((z.trans T').trans z.symm).map μ.continuous).Homotopic (T.map μ.continuous) := by
  obtain ⟨gc, m, R, hgc, hm, hR, hgcx⟩ := hg
  let φ : C(↥F, Circle) :=
    ⟨fun x => gc x, (hgc.mono hFG).comp_continuous continuous_subtype_val fun x => x.2⟩
  have key : ∀ {l : ℤ} {Q : C(ℝ × I, S)} {L : C(ℝ × I, Cover)},
      IsHalfCollar Q F → (∀ p, Φ (coverMap (L p)) = j (Q p)) →
      (∀ x, L (x, 0) = chainArc b sh t' l x) →
      (∀ x (s : I), 0 < s → coverMap (L (x, s)) ∈ openSolidTorus) →
      ∀ {a : I}, 0 < a → ∀ {X : ↥F} (T : Path X X), (∀ u : I, (T u : S) = Q (u, a)) →
      loopDegree X φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T)) =
        Multiplicative.ofAdd (m * (q * jc + t')) := by
    intro l Q L hQ hL hL0 hLo a ha X T hT
    have hc : Continuous fun u : I => R (coverMap (L ((u : ℝ), a))) :=
      hR.comp_continuous (coverMap.continuous.comp (L.continuous.comp (by fun_prop)))
        fun u => hLo _ _ ha
    refine loopDegree_eq_of_lift φ T
      ⟨fun u => m * (L ((u : ℝ), a)).1 + R (coverMap (L ((u : ℝ), a))),
        ((continuous_const.mul (continuous_fst.comp (L.continuous.comp (by fun_prop))))).add hc⟩
      (fun u => ?_) ?_
    · show _ = gc (T u : S)
      rw [hT, hgcx (L ((u : ℝ), a)) _ (hLo _ _ ha) (hL _).symm]
      rfl
    · show m * (L (((1 : I) : ℝ), a)).1 + R (coverMap (L (((1 : I) : ℝ), a))) =
        m * (L (((0 : I) : ℝ), a)).1 + R (coverMap (L (((0 : I) : ℝ), a))) + _
      rw [Icc.coe_one, Icc.coe_zero, hs.loopCollar_lift_one hsh hQ.periodic hL hL0 hLo,
        coverMap_shift, shift_apply]
      push_cast
      ring
  set A := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T)
  set B := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((z.trans T').trans z.symm))
  have hAB : loopDegree X φ B = loopDegree X φ A :=
    (loopDegree_conj_path φ z T').trans
      ((key hQ' hL' hL0' hLo' ha' T' hT').trans (key hQ hL hL0 hLo ha T hT).symm)
  have hne : loopDegree X φ B ≠ 1 := by
    rw [hAB, key hQ hL hL0 hLo ha T hT, ne_eq, ofAdd_eq_one]
    exact mul_ne_zero hm hw
  have := hfree (μ X)
  have heq := IsFreeGroup.map_eq_of_hom_mul_comm
    (hom_mul_comm_of_eulerCharacteristic_eq_zero hN hχ X) (FundamentalGroup.map μ X)
    (loopDegree X φ) hAB hne
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_map]
  exact heq

end IsGraphSide

/-- **The exponent of a twist.** A path that conjugates one loop to the other, where the first
winds once for some map to the circle, is homotopic to the route with that many turns. -/
theorem exists_zpow_twist {Y : Type*} [TopologicalSpace Y] {A B X X' : Y}
    [IsFreeGroup (FundamentalGroup Y X)] {ρ : Path A X} {ρ' : Path B X'} {T : Path X X}
    {T' : Path X' X'} {z : Path X X'} {RA : Path A A} {RB : Path B B} {L : Path A B}
    (h₁ : ((ρ.trans T).trans ρ.symm).Homotopic RA)
    (h₂ : ((ρ'.trans T').trans ρ'.symm).Homotopic RB)
    (h₃ : ((z.trans T').trans z.symm).Homotopic T)
    (h₄ : ((L.trans RB).trans L.symm).Homotopic RA) (u : C(Y, Circle))
    (hu : IsUnit (Multiplicative.toAdd (loopDegree A u
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk RA))))) :
    ∃ m : ℤ, ∀ p : Path X X, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T) ^ m →
      L.Homotopic ((ρ.trans p).trans (z.trans ρ'.symm)) := by
  have hA : loopDegree X u (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T)) =
      loopDegree A u (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk RA)) := by
    rw [← loopDegree_conj_path u ρ T, Path.Homotopic.Quotient.eq.2 h₁]
  have e₁ := Path.Homotopic.Quotient.eq.2 h₁
  have e₂ := Path.Homotopic.Quotient.eq.2 h₂
  have e₃ := Path.Homotopic.Quotient.eq.2 h₃
  have e₄ := Path.Homotopic.Quotient.eq.2 h₄
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e₁ e₂ e₃ e₄
  generalize hr : Path.Homotopic.Quotient.mk ρ = r at e₁
  generalize hr' : Path.Homotopic.Quotient.mk ρ' = r' at e₂
  generalize hz : Path.Homotopic.Quotient.mk z = zq at e₃
  generalize hl : Path.Homotopic.Quotient.mk L = lq at e₄
  generalize hT : Path.Homotopic.Quotient.mk T = τ at e₁ e₃ hA
  generalize hT' : Path.Homotopic.Quotient.mk T' = τ' at e₂ e₃
  generalize Path.Homotopic.Quotient.mk RA = ra at e₁ e₄
  generalize Path.Homotopic.Quotient.mk RB = rb at e₂ e₄
  subst e₁ e₂ e₃
  have hc₁ : ∀ {a b c : Y} (p : Path.Homotopic.Quotient b a) (p' : Path.Homotopic.Quotient a c),
      p.symm.trans (p.trans p') = p' := fun p p' => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have hc₂ : ∀ {a b c : Y} (p : Path.Homotopic.Quotient a b) (p' : Path.Homotopic.Quotient a c),
      p.trans (p.symm.trans p') = p' := fun p p' => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  set C := FundamentalGroup.fromPath ((r.symm.trans lq).trans (r'.trans zq.symm))
  have e₅ := congrArg (fun p => r.symm.trans (p.trans
    ((lq.trans r').trans zq.symm))) e₄
  simp only [Path.Homotopic.Quotient.trans_assoc, hc₁] at e₅
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      C = FundamentalGroup.fromPath ((zq.trans τ').trans zq.symm) ^ m := by
    refine ⟨_, IsFreeGroup.eq_zpow_of_commute_of_isUnit (loopDegree X u) (hA ▸ hu) ?_⟩
    show C * _ = _ * C
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
    simp only [C, Path.Homotopic.Quotient.trans_assoc, hc₁]
    exact e₅.symm
  refine ⟨m, fun p hp => Path.Homotopic.Quotient.eq.1 ?_⟩
  have hp' : Path.Homotopic.Quotient.mk p = (r.symm.trans lq).trans (r'.trans zq.symm) := by
    show FundamentalGroup.fromPath _ = C
    rw [hp, hm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hr, hr', hz, hl,
    hp', Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, hc₁, hc₂]

section Foot

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {c d t t₀ : ℝ} {η : I}

/-- **The foot of a twist.** In a face of characteristic zero with collars of two closed arcs at
different vertices, a class that conjugates the run of the one to that of the other, the first
winding once for some map to the circle, has a simple foot through the face. -/
theorem IsPushed.exists_twistFoot (hp : IsPushed h γ Θ c d t Φ b sh t' η) [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ)
    (hs : IsGraphSide j P cc U Φ b sh q t') (hj : IsEmbedding j) (ht₀ : t₀ ∈ Icc c d)
    (hjt : ∀ z, h (j z) = t₀) (hdom : ∀ x, h (Φ (coverMap x)) = t₀ → x ∈ pushDomain h Φ c d η)
    (hg : HasCircleMap j (graph P cc) Φ)
    (hfree : ∀ w, IsFreeGroup (FundamentalGroup (LevelOff h γ t) w)) {F : Set S} (hFo : IsOpen F)
    (hFc : IsPreconnected F) (hFG : F ⊆ (graph P cc)ᶜ) (hFk : ∀ z ∈ F, j z ∉ range γ)
    [NoncompactSpace ↥F] {N : ℕ} (hN : IsHomologyFinite ↥F N)
    (hχ : eulerCharacteristic ↥F = 0) {l l' jc : ℤ} (hsh : sh = n * jc) (hw : q * jc + t' ≠ 0)
    {Q Q' : C(ℝ × I, S)} (hQ : IsHalfCollar Q F) (hQ' : IsHalfCollar Q' F)
    (hdisj : ∀ x x', Q (x, 0) ≠ Q' (x', 0))
    {Lc Lc' : C(ℝ × I, Cover)} (hL : ∀ p, Φ (coverMap (Lc p)) = j (Q p))
    (hL0 : ∀ x, Lc (x, 0) = chainArc b sh t' l x)
    (hLo : ∀ x (s : I), 0 < s → coverMap (Lc (x, s)) ∈ openSolidTorus)
    (hL' : ∀ p, Φ (coverMap (Lc' p)) = j (Q' p)) (hL0' : ∀ x, Lc' (x, 0) = chainArc b sh t' l' x)
    (hLo' : ∀ x (s : I), 0 < s → coverMap (Lc' (x, s)) ∈ openSolidTorus)
    (e : hp.base l = hp.base (l + (1 : ℕ) * sh)) (e' : hp.base l' = hp.base (l' + (1 : ℕ) * sh))
    (L : Path (hp.base l) (hp.base l'))
    (hconj : ((L.trans ((hp.run l' 1).cast rfl e')).trans L.symm).Homotopic
      ((hp.run l 1).cast rfl e))
    (u : C(LevelOff h γ t, Circle)) (hu : IsUnit (Multiplicative.toAdd (loopDegree (hp.base l) u
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run l 1).cast rfl e)))))) :
    ∃ x : Path (hp.corner l) (hp.corner l'), Injective x ∧
      (∀ s : I, 0 < s → s < 1 → ∃ z ∈ F, (x s : M) = levelProj h Θ t (j z)) ∧
      IsHomotopicOff {y : {y : M // h y = t} | (y : M) ∈ range γ}
        (((hp.germ l).trans (L.map continuous_subtype_val)).trans (hp.germ l').symm) x := by
  set K := {y : {y : M // h y = t} | (y : M) ∈ range γ}
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : ConnectedSpace ↥F := isConnected_iff_connectedSpace.1 ⟨⟨_, hQ.mem 0 1 zero_lt_one⟩, hFc⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥F :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2))
      (⟨F, hFo⟩ : TopologicalSpace.Opens S))
  obtain ⟨μ, hμ⟩ := hp.exists_faceMap (t₀ := t₀) ht₀ hjt hFk
  obtain ⟨a, a', z₀, ha, ha', -, hz₀, htw⟩ := hQ.exists_twistPath hQ' hFo hFc hdisj
  -- in the face and in the level off the knot
  let z : Path (⟨Q (0, a), hQ.mem 0 a ha⟩ : ↥F) ⟨Q' (0, a'), hQ'.mem 0 a' ha'⟩ :=
    { toFun := fun s => ⟨z₀ s, hz₀ s⟩
      continuous_toFun := z₀.continuous.subtype_mk _
      source' := Subtype.ext z₀.source
      target' := Subtype.ext z₀.target }
  let g : C(ℝ, LevelOff h γ t) :=
    μ.comp ⟨fun x => ⟨Q (x, a), hQ.mem x a ha⟩, (Q.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hgper : Periodic g 1 := fun x =>
    congrArg μ (Subtype.ext (hQ.periodic x a))
  let T : Path (⟨Q (0, a), hQ.mem 0 a ha⟩ : ↥F) ⟨Q (0, a), hQ.mem 0 a ha⟩ :=
    { toFun := fun s => ⟨Q ((s : ℝ), a), hQ.mem _ a ha⟩
      continuous_toFun := (Q.continuous.comp (by fun_prop)).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by
        show Q (((1 : I) : ℝ), a) = Q (0, a)
        rw [Icc.coe_one, ← hQ.periodic 0 a, zero_add]) }
  let T' : Path (⟨Q' (0, a'), hQ'.mem 0 a' ha'⟩ : ↥F) ⟨Q' (0, a'), hQ'.mem 0 a' ha'⟩ :=
    { toFun := fun s => ⟨Q' ((s : ℝ), a'), hQ'.mem _ a' ha'⟩
      continuous_toFun := (Q'.continuous.comp (by fun_prop)).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by
        show Q' (((1 : I) : ℝ), a') = Q' (0, a')
        rw [Icc.coe_one, ← hQ'.periodic 0 a', zero_add]) }
  let p : ℤ → Path (μ ⟨Q (0, a), hQ.mem 0 a ha⟩) (μ ⟨Q (0, a), hQ.mem 0 a ha⟩) := fun m =>
    { toFun := fun s => g ((m : ℝ) * s)
      continuous_toFun := g.continuous.comp (by fun_prop)
      source' := by simp [g]
      target' := by
        show g ((m : ℝ) * ((1 : I) : ℝ)) = g 0
        rw [Icc.coe_one, mul_one, ← zero_add (m : ℝ)]
        simpa using (hgper.int_mul m) 0 }
  -- the projection of the surface to the level
  have hjI : ∀ y, h (j y) ∈ Icc c d := fun y => (hjt y).symm ▸ ht₀
  let π₀ : C(S, {y : M // h y = t}) := ⟨fun y =>
    ⟨levelProj h Θ t (j y), hp.flow.height_levelProj hp.level (hjI y)⟩,
    ((hp.flow.continuous_levelProj hp.continuous).comp j.continuous).subtype_mk _⟩
  have hπ₀ : Injective π₀ := fun y y' he => hj.injective (by
    have := congrArg (fun w : {y : M // h y = t} => levelProj h Θ t₀ w) he
    rwa [ContinuousMap.coe_mk, hp.flow.levelProj_levelProj hp.level (hjI y),
      hp.flow.levelProj_levelProj hp.level (hjI y'), levelProj_of_eq hp.flow.map_zero (hjt y),
      levelProj_of_eq hp.flow.map_zero (hjt y')] at this)
  have hπμ : ∀ y : ↥F, π₀ y = (μ y : {y : M // h y = t}) := fun y => Subtype.ext (hμ y).symm
  have hπK : ∀ y, y ∉ Fᶜ → π₀ y ∉ K := fun y hy => by
    rw [show π₀ y = _ from hπμ ⟨y, not_not.1 hy⟩]
    exact (μ ⟨y, not_not.1 hy⟩).2
  have hcorner : ∀ {l : ℤ} {Q : C(ℝ × I, S)} {Lc : C(ℝ × I, Cover)},
      (∀ p, Φ (coverMap (Lc p)) = j (Q p)) → (∀ x, Lc (x, 0) = chainArc b sh t' l x) →
      hp.corner l = π₀ (Q (0, 0)) := fun {l Q Lc} hL hL0 => Subtype.ext (by
    show levelProj h Θ t (pushPoint Φ 0 (b l 0)) = levelProj h Θ t (j (Q (0, 0)))
    have h2 := chainArc_eq hp.glue l 0 0
    simp only [Int.cast_zero, Icc.coe_zero, add_zero, zero_mul, shift_zero] at h2
    rw [← hL, hL0, h2, pushPoint]
    simp only [ContinuousMap.comp_apply, shrinkCover_zero])
  let r : Path (hp.corner l) (μ ⟨Q (0, a), hQ.mem 0 a ha⟩ : {y : M // h y = t}) :=
    ((IsHalfCollar.radius Q a).map π₀.continuous).cast (hcorner hL hL0) (hπμ ⟨_, _⟩).symm
  let r' : Path (hp.corner l') (μ ⟨Q' (0, a'), hQ'.mem 0 a' ha'⟩ : {y : M // h y = t}) :=
    ((IsHalfCollar.radius Q' a').map π₀.continuous).cast (hcorner hL' hL0') (hπμ ⟨_, _⟩).symm
  obtain ⟨ρ, hρ, hρr⟩ := hp.exists_collarTrack hoff hs hjt hdom hsh hQ hL hL0 hLo hμ ha
    (T.map μ.continuous) (fun s => rfl) e r fun s => rfl
  obtain ⟨ρ', hρ', hρr'⟩ := hp.exists_collarTrack hoff hs hjt hdom hsh hQ' hL' hL0' hLo' hμ ha'
    (T'.map μ.continuous) (fun s => rfl) e' r' fun s => rfl
  have hTT := hs.homotopic_conj_turns hg hfree hFG hN hχ μ hsh hw hQ hQ' hL hL0 hLo hL' hL0' hLo'
    ha ha' T (fun s => rfl) T' (fun s => rfl) z
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at hTT
  have := hfree (μ ⟨Q (0, a), hQ.mem 0 a ha⟩)
  obtain ⟨m, hm⟩ := exists_zpow_twist hρ hρ' hTT hconj u hu
  have hpm := hgper.fromPath_eq_zpow p (fun k s => rfl) m
  have hp1 : p 1 = T.map μ.continuous := Path.ext (funext fun s => by
    show g ((1 : ℤ) * (s : ℝ)) = _
    simp [g, T])
  rw [hp1] at hpm
  have hclass := hm (p m) hpm
  obtain ⟨x₀, hx₀, hx₀F, hx₀tw⟩ := htw m
  refine ⟨(x₀.map π₀.continuous).cast (hcorner hL hL0) (hcorner hL' hL0'), hπ₀.comp hx₀,
    fun s h0 h1 => ⟨x₀ s, hx₀F s h0 h1, rfl⟩, ?_⟩
  -- put together off the knot
  have hout : IsHomotopicOff K
      ((x₀.map π₀.continuous).cast (hcorner hL hL0) (hcorner hL' hL0'))
      ((r.trans ((p m).map continuous_subtype_val)).trans
        ((z.map μ.continuous |>.map continuous_subtype_val).trans r'.symm)) := by
    obtain ⟨H, hH⟩ := hx₀tw
    have h1 : IsHomotopicOff K (x₀.map π₀.continuous) ((((IsHalfCollar.radius Q a).trans
        (hQ.turns a m)).trans (z₀.trans (IsHalfCollar.radius Q' a').symm)).map π₀.continuous) :=
      ⟨H.map π₀, fun s w h0 h1 => hπK _ (hH s w h0 h1)⟩
    convert h1.cast (hcorner hL hL0) (hcorner hL' hL0') using 1
    ext s
    simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> first | rfl | exact congrArg Subtype.val (hπμ ⟨_, _⟩).symm
  have hgerm : ∀ m, ∀ v : I, 0 < v → hp.germ m v ∉ K := fun m v hv => hp.germ_notMem m hv
  have hin : ∀ {x y : LevelOff h γ t} (q : Path x y),
      IsOffInside K (q.map continuous_subtype_val) := fun q =>
    IsOffInside.of_forall fun v => (q v).2
  have hμK : ∀ y : ↥F, (μ y : {y : M // h y = t}) ∉ K := fun y => (μ y).2
  have hgi : ∀ m, IsOffInside K (hp.germ m) := fun m v h0 _ => hgerm m v h0
  have hbase : ∀ m, (hp.base m : {y : M // h y = t}) ∉ K := fun m => (hp.base m).2
  set G := hp.germ l
  set G' := hp.germ l'
  set A := ρ.map continuous_subtype_val
  set B := (p m).map continuous_subtype_val
  set Z := (z.map μ.continuous).map continuous_subtype_val
  set A' := ρ'.map continuous_subtype_val
  have h2 : IsHomotopicOff K ((r.trans B).trans (Z.trans r'.symm))
      (((G.trans A).trans B).trans (Z.trans (A'.symm.trans G'.symm))) := by
    rw [← Path.trans_symm]
    exact (hρr.symm.trans_congr (IsHomotopicOff.refl (hin _)) (hμK _)).trans_congr
      ((IsHomotopicOff.refl (hin _)).trans_congr hρr'.symm.symm₂ (hμK _)) (hμK _)
  have oGA := (hgi l).trans (hin ρ) (hbase l)
  have oAB := (hin ρ).trans (hin (p m)) (hμK _)
  have oZA := (hin (z.map μ.continuous)).trans (hin ρ').symm (hμK _)
  have h3 : IsHomotopicOff K (((G.trans A).trans B).trans (Z.trans (A'.symm.trans G'.symm)))
      ((G.trans (A.trans B)).trans ((Z.trans A'.symm).trans G'.symm)) :=
    (IsHomotopicOff.trans_assoc ((hgi l).trans oAB (hbase l))).trans_congr
      (IsHomotopicOff.trans_assoc ((hin _).trans ((hin ρ').symm.trans (hgi l').symm (hbase l'))
        (hμK _))).symm (hμK _)
  have h4 : IsHomotopicOff K ((G.trans (A.trans B)).trans ((Z.trans A'.symm).trans G'.symm))
      ((G.trans ((A.trans B).trans (Z.trans A'.symm))).trans G'.symm) := by
    refine (IsHomotopicOff.trans_assoc ?_).symm.trans
      ((IsHomotopicOff.trans_assoc ?_).trans_congr (IsHomotopicOff.refl (hgi l').symm) (hbase l'))
    · exact ((hgi l).trans oAB (hbase l)).trans (oZA.trans (hgi l').symm (hbase l')) (hμK _)
    · exact (hgi l).trans (oAB.trans oZA (hμK _)) (hbase l)
  have h5 : IsHomotopicOff K ((G.trans ((A.trans B).trans (Z.trans A'.symm))).trans G'.symm)
      ((G.trans (L.map continuous_subtype_val)).trans G'.symm) := by
    have := isHomotopicOff_conj (fun y (hy : y ∉ K) => hy) G G' (hgerm l) (hgerm l') hclass.symm
    simpa only [Path.map_trans, ← Path.map_symm] using this
  exact (hout.trans (h2.trans (h3.trans (h4.trans h5)))).symm

/-- Runs of closed arcs with collars in one face of characteristic zero wind equally often. -/
theorem IsPushed.loopDegree_run_eq (hp : IsPushed h γ Θ c d t Φ b sh t' η) [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ)
    (hs : IsGraphSide j P cc U Φ b sh q t') (ht₀ : t₀ ∈ Icc c d)
    (hjt : ∀ z, h (j z) = t₀) (hdom : ∀ x, h (Φ (coverMap x)) = t₀ → x ∈ pushDomain h Φ c d η)
    (hg : HasCircleMap j (graph P cc) Φ)
    (hfree : ∀ w, IsFreeGroup (FundamentalGroup (LevelOff h γ t) w)) {F : Set S} (hFo : IsOpen F)
    (hFc : IsPreconnected F) (hFG : F ⊆ (graph P cc)ᶜ) (hFk : ∀ z ∈ F, j z ∉ range γ)
    [NoncompactSpace ↥F] {N : ℕ} (hN : IsHomologyFinite ↥F N)
    (hχ : eulerCharacteristic ↥F = 0) {l l' jc : ℤ} (hsh : sh = n * jc) (hw : q * jc + t' ≠ 0)
    {Q Q' : C(ℝ × I, S)} (hQ : IsHalfCollar Q F) (hQ' : IsHalfCollar Q' F)
    {Lc Lc' : C(ℝ × I, Cover)} (hL : ∀ p, Φ (coverMap (Lc p)) = j (Q p))
    (hL0 : ∀ x, Lc (x, 0) = chainArc b sh t' l x)
    (hLo : ∀ x (s : I), 0 < s → coverMap (Lc (x, s)) ∈ openSolidTorus)
    (hL' : ∀ p, Φ (coverMap (Lc' p)) = j (Q' p)) (hL0' : ∀ x, Lc' (x, 0) = chainArc b sh t' l' x)
    (hLo' : ∀ x (s : I), 0 < s → coverMap (Lc' (x, s)) ∈ openSolidTorus)
    (e : hp.base l = hp.base (l + (1 : ℕ) * sh)) (e' : hp.base l' = hp.base (l' + (1 : ℕ) * sh))
    (u : C(LevelOff h γ t, Circle)) :
    loopDegree (hp.base l) u
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run l 1).cast rfl e))) =
      loopDegree (hp.base l') u
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run l' 1).cast rfl e'))) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : ConnectedSpace ↥F := isConnected_iff_connectedSpace.1 ⟨⟨_, hQ.mem 0 1 zero_lt_one⟩, hFc⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥F :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2))
      (⟨F, hFo⟩ : TopologicalSpace.Opens S))
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) ↥F
  have : PathConnectedSpace ↥F := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨μ, hμ⟩ := hp.exists_faceMap (t₀ := t₀) ht₀ hjt hFk
  have hjI : ∀ y, h (j y) ∈ Icc c d := fun y => (hjt y).symm ▸ ht₀
  let π₀ : C(S, {y : M // h y = t}) := ⟨fun y =>
    ⟨levelProj h Θ t (j y), hp.flow.height_levelProj hp.level (hjI y)⟩,
    ((hp.flow.continuous_levelProj hp.continuous).comp j.continuous).subtype_mk _⟩
  have key : ∀ {l : ℤ} {Q : C(ℝ × I, S)} {Lc : C(ℝ × I, Cover)} (hQ : IsHalfCollar Q F),
      (∀ p, Φ (coverMap (Lc p)) = j (Q p)) → (∀ x, Lc (x, 0) = chainArc b sh t' l x) →
      (∀ x (s : I), 0 < s → coverMap (Lc (x, s)) ∈ openSolidTorus) →
      ∀ (T : Path (⟨Q (0, 1), hQ.mem 0 1 zero_lt_one⟩ : ↥F) ⟨Q (0, 1), hQ.mem 0 1 zero_lt_one⟩)
        (_ : ∀ s : I, (T s : S) = Q (s, 1)) (e : hp.base l = hp.base (l + (1 : ℕ) * sh)),
        loopDegree (hp.base l) u
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run l 1).cast rfl e))) =
        loopDegree (μ ⟨Q (0, 1), hQ.mem 0 1 zero_lt_one⟩) u
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.map μ.continuous))) := by
    intro l Q Lc hQ hL hL0 hLo T hT e
    let r : Path (hp.corner l)
        (μ ⟨Q (0, 1), hQ.mem 0 1 zero_lt_one⟩ : {y : M // h y = t}) :=
      ((IsHalfCollar.radius Q 1).map π₀.continuous).cast (Subtype.ext (by
        show levelProj h Θ t (pushPoint Φ 0 (b l 0)) = levelProj h Θ t (j (Q (0, 0)))
        have h2 := chainArc_eq hp.glue l 0 0
        simp only [Int.cast_zero, Icc.coe_zero, add_zero, zero_mul, shift_zero] at h2
        rw [← hL, hL0, h2, pushPoint]
        simp only [ContinuousMap.comp_apply, shrinkCover_zero]))
        (Subtype.ext (hμ _))
    obtain ⟨ρ, hρ, -⟩ := hp.exists_collarTrack hoff hs hjt hdom hsh hQ hL hL0 hLo hμ zero_lt_one
      (T.map μ.continuous) (fun s => congrArg μ (Subtype.ext (hT s))) e r fun s => rfl
    rw [← Path.Homotopic.Quotient.eq.2 hρ, loopDegree_conj_path]
  have hloop : ∀ {Q : C(ℝ × I, S)} (hQ : IsHalfCollar Q F),
      ∃ T : Path (⟨Q (0, 1), hQ.mem 0 1 zero_lt_one⟩ : ↥F) ⟨Q (0, 1), hQ.mem 0 1 zero_lt_one⟩,
        ∀ s : I, (T s : S) = Q (s, 1) := fun {Q} hQ =>
    ⟨{ toFun := fun s => ⟨Q ((s : ℝ), 1), hQ.mem _ 1 zero_lt_one⟩
       continuous_toFun := (Q.continuous.comp (by fun_prop)).subtype_mk _
       source' := rfl
       target' := Subtype.ext (by
         show Q (((1 : I) : ℝ), 1) = Q (0, 1)
         rw [Icc.coe_one, ← hQ.periodic 0 1, zero_add]) }, fun s => rfl⟩
  obtain ⟨T, hT⟩ := hloop hQ
  obtain ⟨T', hT'⟩ := hloop hQ'
  let z : Path (⟨Q (0, 1), hQ.mem 0 1 zero_lt_one⟩ : ↥F) ⟨Q' (0, 1), hQ'.mem 0 1 zero_lt_one⟩ :=
    PathConnectedSpace.somePath _ _
  have hTT := hs.homotopic_conj_turns hg hfree hFG hN hχ μ hsh hw hQ hQ' hL hL0 hLo hL' hL0' hLo'
    zero_lt_one zero_lt_one T hT T' hT' z
  rw [key hQ hL hL0 hLo T hT e, key hQ' hL' hL0' hLo' T' hT' e',
    ← Path.Homotopic.Quotient.eq.2 hTT, Path.map_trans, Path.map_trans, ← Path.map_symm,
    loopDegree_conj_path]

end Foot

end Manifold3.SeifertIsotopy

end
