/-
Opposite points of a field modified in a small neighbourhood of a closed set.
-/
import Canon.Lemmas.SingularHomology.OppositeIndex
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Opposite points of a modified field

Let `w` be a field with `ℓ w > 0`.  A field `u` without zeros which agrees with `w` outside a
neighbourhood `G` of a closed set `C` is opposite to `ν` only in `G`.  So, when `G` is small, its
opposite points on a level are near the points of `C` on that level, and the index of these points
is unchanged when the level and `ν` move, as long as the points of `C` on the moving level stay
inside the domain.

## Main results

* `AlgebraicTopology.exists_nhd_oppositeSet_subset`: the opposite points are near `C`.
* `AlgebraicTopology.exists_nhd_oppositeIndex_eq`: invariance under motions of the level.
* `AlgebraicTopology.exists_nhd_oppositeIndex_eq_linear`: invariance under changes of coordinates.
-/

open Module Set Filter
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

/-- The field `u` has no zero on `V` and agrees with `w` there outside `G`. -/
def IsModificationOn {X : Type*} [TopologicalSpace X] (V G : Set X) (w u : X → Fin 3 → ℝ) :
    Prop :=
  ContinuousOn u V ∧ (∀ q ∈ V, u q ≠ 0) ∧ ∀ q ∈ V, q ∉ G → u q = w q

/-- A modification in a set is one in any larger set. -/
theorem IsModificationOn.mono {X : Type*} [TopologicalSpace X] {V V' G G' : Set X}
    {w u : X → Fin 3 → ℝ} (h : IsModificationOn V G w u) (hV : V' ⊆ V) (hG : G ⊆ G') :
    IsModificationOn V' G' w u :=
  ⟨h.1.mono hV, fun q hq => h.2.1 q (hV hq), fun q hq hq' => h.2.2 q (hV hq) fun h' => hq' (hG h')⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [LocallyCompactSpace M]
  {C V W : Set M} {w : M → Fin 3 → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- **The opposite points are near `C`.**  For a family of levels on `V`, let the points of `C`
in the closure of `W` on the levels lie in the open subset `W'` of `W`.  Then for every
modification of `w` in a small neighbourhood of `C` the opposite points in `W` lie in a compact
subset of `W'`. -/
theorem exists_nhd_exists_compact (hC : IsClosed C)
    (hcl : IsCompact (closure W)) (hclV : closure W ⊆ V) {Ψ : ℝ × M → ℝ}
    {N : ℝ × M → Fin 3 → ℝ} {L : ℝ × M → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hΨ : ContinuousOn Ψ (univ ×ˢ V))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ W, 0 < L (s, q) (N (s, q)))
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ W, 0 < L (s, q) (w q))
    {W' : Set M} (hW' : IsOpen W')
    (hlevel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ C, q ∈ closure W → Ψ (s, q) = 0 → q ∈ W') :
    ∃ (G₀ K : Set M), IsOpen G₀ ∧ C ⊆ G₀ ∧ IsCompact K ∧ K ⊆ W' ∧
      ∀ u, IsModificationOn V G₀ w u →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ W, Ψ (s, q) = 0 →
          ∀ c : ℝ, c < 0 → u q = c • N (s, q) → q ∈ K := by
  set Y : Set (ℝ × M) := Icc (0 : ℝ) 1 ×ˢ closure W ∩ Ψ ⁻¹' {0} with hYdef
  have hY : IsCompact Y := by
    refine (isCompact_Icc.prod hcl).of_isClosed_subset ?_ inter_subset_left
    exact (hΨ.mono fun p hp => ⟨mem_univ _, hclV hp.2⟩).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_closure) isClosed_singleton
  set Λ : Set M := Prod.snd '' Y with hΛdef
  have hΛ : IsCompact Λ := hY.image continuous_snd
  have hCΛ : C ∩ Λ ⊆ W' := by
    rintro q ⟨hq, ⟨s, q'⟩, ⟨⟨hs, hq'⟩, h0⟩, rfl⟩
    exact hlevel s hs _ hq hq' h0
  obtain ⟨K, hK, hCK, hKW⟩ := exists_compact_between (hΛ.inter_left hC) hW' hCΛ
  refine ⟨(Λ \ interior K)ᶜ, K, (hΛ.diff isOpen_interior).isClosed.isOpen_compl,
    fun q hq h => h.2 (hCK ⟨hq, h.1⟩), hK, hKW, fun u hu s hs q hq h0 c hc he => ?_⟩
  have hqΛ : q ∈ Λ := ⟨(s, q), ⟨⟨hs, subset_closure hq⟩, h0⟩, rfl⟩
  by_contra hqK
  have hqG : q ∉ (Λ \ interior K)ᶜ := fun h => h ⟨hqΛ, fun h' => hqK (interior_subset h')⟩
  have h1 := hw s hs q hq
  rw [← hu.2.2 q (hclV (subset_closure hq)) hqG, he, map_smul, smul_eq_mul] at h1
  exact absurd h1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hc.le (hpos s hs q hq).le))

/-- The data on `V` have `ℓ ν` and `ℓ w` positive. -/
def IsPositiveData (V : Set M) (w : M → Fin 3 → ℝ) (ψ : M → ℝ) (ν : M → Fin 3 → ℝ)
    (ℓ : M → (Fin 3 → ℝ) →L[ℝ] ℝ) : Prop :=
  IsOpen V ∧ ContinuousOn ψ V ∧ ContinuousOn ν V ∧ ContinuousOn ℓ V ∧
    ∀ q ∈ V, 0 < ℓ q (ν q) ∧ 0 < ℓ q (w q)

omit [LocallyCompactSpace M] [T2Space M] in
/-- Positive data restrict to open subsets. -/
theorem IsPositiveData.mono {ψ : M → ℝ} {ν : M → Fin 3 → ℝ} {ℓ : M → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (h : IsPositiveData V w ψ ν ℓ) {V' : Set M} (hV' : IsOpen V') (hsub : V' ⊆ V) :
    IsPositiveData V' w ψ ν ℓ :=
  ⟨hV', h.2.1.mono hsub, h.2.2.1.mono hsub, h.2.2.2.1.mono hsub, fun q hq => h.2.2.2.2 q (hsub hq)⟩

variable {ψ : M → ℝ} {ν : M → Fin 3 → ℝ} {ℓ : M → (Fin 3 → ℝ) →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- For positive data on `V` and a modification of `w` near `C`, the opposite points in `W` form
a compact subset of `W'` when the points of `C` on the level in the closure of `W` lie there. -/
theorem exists_nhd_oppositeSet_subset (hC : IsClosed C) (h : IsPositiveData V w ψ ν ℓ)
    (hW : IsOpen W) (hcl : IsCompact (closure W)) (hclV : closure W ⊆ V)
    (hclI : ∀ q ∈ closure W, I.IsInteriorPoint q) {W' : Set M} (hW' : IsOpen W')
    (hlevel : ∀ q ∈ C, q ∈ closure W → ψ q = 0 → q ∈ W') (hsub : W' ⊆ W) :
    ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧ ∀ u, IsModificationOn V G₀ w u →
      oppositeSet W ψ ν u ⊆ W' ∧ HasCompactOpposite I W ψ ν u ℓ := by
  obtain ⟨hV, hψ, hν, hℓ, hpos⟩ := h
  have hWV : W ⊆ V := subset_closure.trans hclV
  obtain ⟨G₀, K, hG₀, hCG, hK, hKW, hu⟩ := exists_nhd_exists_compact (w := w) hC hcl hclV
    (Ψ := fun p => ψ p.2) (N := fun p => ν p.2) (L := fun p => ℓ p.2)
    (hψ.comp continuousOn_snd fun p hp => hp.2) (fun s _ q hq => (hpos q (hWV hq)).1)
    (fun s _ q hq => (hpos q (hWV hq)).2) hW' fun s _ => hlevel
  refine ⟨G₀, hG₀, hCG, fun u hmod => ?_⟩
  have hsubK : oppositeSet W ψ ν u ⊆ K := fun q hq =>
    hu u hmod 0 (by simp) q hq.1 hq.2.1 _ hq.2.2.choose_spec.1 hq.2.2.choose_spec.2
  have hdata : IsOppositeData W ψ ν u ℓ :=
    ⟨hW, hψ.mono hWV, hν.mono hWV, hmod.1.mono hWV, hℓ.mono hWV, fun q hq => (hpos q (hWV hq)).1⟩
  exact ⟨hsubK.trans hKW, hdata, hdata.isCompact_oppositeSet hK (hKW.trans hsub)
    (fun q hq _ => hmod.2.1 q (hWV (hsub (hKW hq)))) hsubK,
    fun q hq => hclI q (subset_closure hq.1)⟩

variable (hE : finrank ℝ E = 3) (o : Manifold.Orientation I M)

/-- **Motion of the level.**  Let a family of data be positive on `V`, and let the points of `C`
on the moving level in the closure of `W` stay in `W`.  For every modification of `w` near `C`
the ends have the same index on `W`. -/
theorem exists_nhd_oppositeIndex_eq (hC : IsClosed C) {Ψ : ℝ × M → ℝ}
    {N : ℝ × M → Fin 3 → ℝ} {L : ℝ × M → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hΨ : ContinuousOn Ψ (univ ×ˢ V)) (hN : ContinuousOn N (univ ×ˢ V))
    (hL : ContinuousOn L (univ ×ˢ V))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ W, 0 < L (s, q) (N (s, q)) ∧ 0 < L (s, q) (w q))
    (hW : IsOpen W) (hcl : IsCompact (closure W)) (hclV : closure W ⊆ V)
    (hclI : ∀ q ∈ closure W, I.IsInteriorPoint q)
    (hlevel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ C, q ∈ closure W → Ψ (s, q) = 0 → q ∈ W) :
    ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧ ∀ u, IsModificationOn V G₀ w u →
      oppositeIndex hE o W (fun q => Ψ (0, q)) (fun q => N (0, q)) u (fun q => L (0, q)) =
        oppositeIndex hE o W (fun q => Ψ (1, q)) (fun q => N (1, q)) u (fun q => L (1, q)) := by
  have hWV : W ⊆ V := subset_closure.trans hclV
  obtain ⟨G₀, K, hG₀, hCG, hK, hKW, hu⟩ := exists_nhd_exists_compact (w := w) hC hcl hclV hΨ
    (fun s hs q hq => (hpos s hs q hq).1) (fun s hs q hq => (hpos s hs q hq).2) hW hlevel
  refine ⟨G₀, hG₀, hCG, fun u hmod => ?_⟩
  have hm : (univ : Set ℝ) ×ˢ W ⊆ univ ×ˢ V := prod_mono subset_rfl hWV
  exact oppositeIndex_eq_of_homotopy_subset hE o hW (hΨ.mono hm) (hN.mono hm)
    (U := fun p => u p.2) ((hmod.1.mono hWV).comp continuousOn_snd fun p hp => hp.2) (hL.mono hm)
    (fun s hs q hq => (hpos s hs q hq).1) hK hKW (fun q hq => hclI q (subset_closure (hKW hq)))
    (fun s _ q hq _ => hmod.2.1 q (hWV (hKW hq))) (hu u hmod)

/-- **Shrinking.**  If the points of `C` on the level in the closure of `W` lie in `W'`, the
index on `W` is that on `W'` for every modification near `C`. -/
theorem exists_nhd_oppositeIndex_eq_subset (hC : IsClosed C) (h : IsPositiveData V w ψ ν ℓ)
    (hW : IsOpen W) (hcl : IsCompact (closure W)) (hclV : closure W ⊆ V)
    (hclI : ∀ q ∈ closure W, I.IsInteriorPoint q) {W' : Set M} (hW' : IsOpen W')
    (hlevel : ∀ q ∈ C, q ∈ closure W → ψ q = 0 → q ∈ W') (hsub : W' ⊆ W) :
    ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧ ∀ u, IsModificationOn V G₀ w u →
      oppositeIndex hE o W ψ ν u ℓ = oppositeIndex hE o W' ψ ν u ℓ := by
  obtain ⟨G₀, hG₀, hCG, hu⟩ :=
    exists_nhd_oppositeSet_subset hC h hW hcl hclV hclI hW' hlevel hsub
  refine ⟨G₀, hG₀, hCG, fun u hmod => ?_⟩
  obtain ⟨hsubW, hc⟩ := hu u hmod
  exact (oppositeIndex_eq_of_subset hE o hc hW' hsub (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) hsubW).symm

/-- **Change of coordinates.**  Let `A` be coordinate changes of positive determinant on `V` and
let the level meet `C` in the closure of `W` only in `p`.  For every modification near `C` the
index on `W` does not change. -/
theorem exists_nhd_oppositeIndex_eq_linear (hC : IsClosed C) (h : IsPositiveData V w ψ ν ℓ)
    (hW : IsOpen W) (hcl : IsCompact (closure W)) (hclV : closure W ⊆ V)
    (hclI : ∀ q ∈ closure W, I.IsInteriorPoint q) {p : M} (hp : p ∈ W)
    (hlevel : ∀ q ∈ C, q ∈ closure W → ψ q = 0 → q = p)
    (A : M → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (hA : ContinuousOn A V)
    (hA' : ∀ q ∈ V, 0 < (A q).det)
    {w' ν' : M → Fin 3 → ℝ} {ℓ' : M → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hν : ∀ q ∈ V, ν' q = A q (ν q)) (hw' : ∀ q ∈ V, w' q = A q (w q))
    (hℓ : ∀ q ∈ V, ∀ v, ℓ' q (A q v) = ℓ q v) :
    ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧ ∀ u, IsModificationOn V G₀ w u →
      IsModificationOn V G₀ w' (fun q => A q (u q)) ∧
        oppositeIndex hE o W ψ ν' (fun q => A q (u q)) ℓ' = oppositeIndex hE o W ψ ν u ℓ := by
  have hWV : W ⊆ V := subset_closure.trans hclV
  let W' : Set M := W ∩ {q | ∀ s ∈ Icc (0 : ℝ) 1, ((1 - s) • A q + s • A p).det ≠ 0}
  have hW' : IsOpen W' := by
    refine isOpen_iff_mem_nhds.2 fun q hq => inter_mem (hW.mem_nhds hq.1) ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : ContinuousAt (fun z : M × ℝ => ((1 - z.2) • A z.1 + z.2 • A p).det) (q, s) := by
      refine ContinuousLinearMap.continuous_det.continuousAt.comp ?_
      refine ((continuousAt_const.sub continuousAt_snd).smul ?_).add
        (continuousAt_snd.smul continuousAt_const)
      exact ((hA.continuousAt (h.1.mem_nhds (hWV hq.1))).comp continuousAt_fst)
    exact hc.eventually_ne (hq.2 s hs)
  have hpW' : p ∈ W' := ⟨hp, fun s _ => by
    rw [← add_smul, sub_add_cancel, one_smul]
    exact (hA' p (hWV hp)).ne'⟩
  obtain ⟨G₀, hG₀, hCG, hu⟩ := exists_nhd_oppositeSet_subset hC h hW hcl hclV hclI hW'
    (fun q hq hqW h0 => hlevel q hq hqW h0 ▸ hpW') inter_subset_left
  refine ⟨G₀, hG₀, hCG, fun u hmod => ?_⟩
  obtain ⟨hsubW, hc⟩ := hu u hmod
  refine ⟨⟨hA.clm_apply hmod.1, fun q hq h0 => hmod.2.1 q hq ?_, fun q hq hqG => ?_⟩,
    oppositeIndex_eq_of_linear hE o hc A (hA.mono hWV) (fun q hq => (hA' q (hWV hq)).ne') (A p)
      (hA' p (hWV hp)) (fun q hq => (hsubW hq).2) (fun q hq => hν q (hWV hq)) (fun _ _ => rfl)
      fun q hq => hℓ q (hWV hq)⟩
  · exact ((A q).toContinuousLinearEquivOfDetNeZero (hA' q hq).ne').map_eq_zero_iff.1 h0
  · show A q (u q) = w' q
    rw [hmod.2.2 q hq hqG, hw' q hq]

end AlgebraicTopology
