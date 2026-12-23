/-
Tight curves cross the edges of an ideal triangulation as rarely as possible.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.CrossingWords
import Canon.Lemmas.QuantumTrace.SLn.Classical.TightRouteValue
import Canon.Lemmas.QuantumTrace.SLn.Tighten.Clause
import Canon.Lemmas.QuantumTrace.SLn.Tighten.GenericRepresentative

/-!
# Tight curves are in minimal position

The word of the edges that a tight closed curve crosses is cyclically reduced, so it is the
shortest in its conjugacy class; freely homotopic curves have conjugate words.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.isTightLoop_minimalPosition`: no curve that is freely
  homotopic to a tight one and transverse to the edges crosses them less often.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FreeGroup

/-- A cyclically reduced word is no longer than any word of a conjugate element. -/
theorem IsCyclicallyReduced.length_le_of_isConj {α : Type*} {L L' : List (α × Bool)}
    (hL : IsCyclicallyReduced L) (h : IsConj (mk L) (mk L')) : L.length ≤ L'.length := by
  classical
  have hc := reduceCyclically.conj_conjugator_reduceCyclically (reduce L')
  have hlen := congrArg List.length hc
  have hconj : IsConj (mk L) (mk (reduceCyclically (reduce L'))) := by
    refine h.trans (isConj_iff.2 ⟨(mk (reduceCyclically.conjugator (reduce L')))⁻¹, ?_⟩)
    have h1 : mk L' = mk (reduceCyclically.conjugator (reduce L')) *
        mk (reduceCyclically (reduce L')) * (mk (reduceCyclically.conjugator (reduce L')))⁻¹ := by
      rw [inv_mk, mul_mk, mul_mk, hc, reduce.self]
    rw [h1]
    group
  have h2 := (hL.isRotated_of_isConj (reduceCyclically.isCyclicallyReduced
    (isReduced_iff_reduce_eq.2 reduce.idem)) hconj).perm.length_eq
  have h3 : (reduce L').length ≤ L'.length := (reduce.red (L := L')).length_le
  simp only [List.length_append] at hlen
  omega

end FreeGroup

namespace Surface.IdealTriangulation

open Skein.SnakePaths

/-- A set of points of the circle which cut it into `m` pieces has `m` elements. -/
private theorem ncard_eq_of_cut {X : Set (AddCircle (1 : ℝ))} {m : ℕ} {t : ℕ → ℝ}
    (ht : ∀ j, t j < t (j + 1)) (hm : t m = t 0 + 1)
    (hX : ∀ s ∈ Ico (t 0) (t 0 + 1), (s : AddCircle (1 : ℝ)) ∈ X ↔ ∃ j < m, s = t j) :
    X.ncard = m := by
  have hmono : StrictMono t := strictMono_nat_of_lt_succ ht
  have hmem : ∀ j < m, t j ∈ Ico (t 0) (t 0 + 1) := fun j hj =>
    ⟨hmono.monotone (Nat.zero_le j), hm ▸ hmono hj⟩
  have himage : X = (fun j : ℕ => (t j : AddCircle (1 : ℝ))) '' Iio m := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, rfl⟩ : x ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico (t 0) (t 0 + 1) :=
        AddCircle.coe_image_Ico_eq (1 : ℝ) (t 0) ▸ mem_univ x
      obtain ⟨j, hj, rfl⟩ := (hX s hs).1 hx
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hX _ (hmem j hj)).2 ⟨j, hj, rfl⟩
  have hinj : InjOn (fun j : ℕ => (t j : AddCircle (1 : ℝ))) (Iio m) := fun i hi j hj h =>
    hmono.injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem i hi) (hmem j hj)).1 h)
  rw [himage, hinj.ncard_image, ← Finset.coe_range, ncard_coe_finset, Finset.card_range]

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- A tight curve meets the edges once for every step of its itinerary. -/
theorem IsTightLoop.ncard_crossings {β : C(AddCircle (1 : ℝ), S)} {l : List (F × Fin 3 × Bool)}
    (hl : lam.IsTightLoop β l) : {x | ∃ e, β x ∈ lam.edgeSet e}.ncard = l.length := by
  have : NeZero l.length := ⟨fun h0 => hl.1 (List.length_eq_zero_iff.1 h0)⟩
  obtain ⟨t, y, hlift, -, hpos⟩ := hl.exists_isLiftedLoop
  refine ncard_eq_of_cut hlift.lt hlift.t_m fun s hs => ⟨?_, ?_⟩
  · rintro ⟨e, he⟩
    have hmono : StrictMono t := strictMono_nat_of_lt_succ hlift.lt
    rw [← hlift.t_m] at hs
    obtain ⟨j, hj, hsj⟩ : ∃ j < l.length, s ∈ Ico (t j) (t (j + 1)) := by
      have hex : ∃ k, s < t (k + 1) := ⟨l.length, hs.2.trans (hlift.lt _)⟩
      classical
      refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
      · by_contra hlt
        have h1 := Nat.find_min hex (m := l.length - 1) (by have := NeZero.pos l.length; omega)
        rw [Nat.sub_add_cancel (NeZero.pos l.length)] at h1
        exact h1 hs.2
      · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
        · rw [h0]
          exact hs.1
        · have h1 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
          rw [Nat.sub_add_cancel h0] at h1
          exact not_lt.1 h1
    refine ⟨j, hj, by_contra fun hne => ?_⟩
    obtain ⟨hy, hγ⟩ := hlift.lift j s ⟨hsj.1, hsj.2.le⟩
    exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨_, hy⟩)
      (hpos j s ⟨lt_of_le_of_ne hsj.1 (Ne.symm hne), hsj.2⟩) e (hγ ▸ he)
  · rintro ⟨j, -, rfl⟩
    obtain ⟨hy, hγ⟩ := hlift.lift j (t j) ⟨le_rfl, (hlift.lt j).le⟩
    exact ⟨_, hγ ▸ lam.faceMap_mem_edgeSet (x := ⟨_, hy⟩) (hlift.start j)⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **A tight curve is in minimal position**: no smooth closed curve that is freely homotopic to it
and transverse to the edges of the ideal triangulation crosses them less often. -/
theorem IsSmooth.isTightLoop_minimalPosition {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {β β' : C(AddCircle (1 : ℝ), S)} {l : List (F × Fin 3 × Bool)}
    (hl : lam.IsTightLoop β l) (hβ' : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun s : ℝ => β' s)
    (htr : lam.IsEdgeTransverse fun s : ℝ => β' s) (hh : β.Homotopic β') :
    {x | ∃ e, β x ∈ lam.edgeSet e}.ncard ≤ {x | ∃ e, β' x ∈ lam.edgeSet e}.ncard := by
  have := lam.finite_faces
  have := Fintype.ofFinite F
  rw [hl.ncard_crossings]
  obtain ⟨β₀, hββ₀, hgen, hl₀⟩ := h.exists_generic_isTightLoop hl
  have hM : IsPairing lam.IsMate := ⟨IsMate.symm, fun hh => hh.1, IsMate.unique⟩
  obtain ⟨lab, hlab, hwords⟩ := lam.exists_isSideLabel_crossingWord
  obtain ⟨L, t, f, a, b, y, hlift, -, hsteps, hchain, -, hentry, -, -⟩ :=
    h.exists_tightRoute hgen hl₀ (n := 1) (fun _ => (1 : ℤˣ)) (fun _ _ => 1) fun v => by simp
  have hred := isCyclicallyReduced_entryWord hM hlab L hchain fun s hs => by
    obtain ⟨⟨g, c, left⟩, -, hgc⟩ :=
      List.mem_map.1 (hsteps ▸ List.mem_map_of_mem (f := Prod.fst) hs)
    rw [← hgc]
    exact (by decide : ∀ (c : Fin 3) (left : Bool), c ≠ exitSide c left) c left
  have hlen : (entryWord lab L).length = l.length := by
    simpa [entryWord] using congrArg List.length hsteps
  have hloop := AddCircle.loopHomotopic_of_homotopic (hββ₀.symm.trans hh)
  rw [← hlen]
  by_cases hm : ∃ (s : ℝ) (e : E), β' s ∈ lam.edgeSet e
  · obtain ⟨m, t', f', a', b', y', hcut⟩ := htr.exists_isCutStructure h hβ' (fun s => by simp) hm
    have hlift' := hcut.isLiftedLoop hβ'.continuous fun s => by simp
    have hconj := (hwords hlift).1 hlift' hloop
    rw [← hentry] at hconj
    have hle := hred.length_le_of_isConj hconj
    have hcount : {x | ∃ e, β' x ∈ lam.edgeSet e}.ncard = m := by
      refine ncard_eq_of_cut hlift'.lt hlift'.t_m fun s hs =>
        (hcut.mem_edgeSet_iff s).trans ⟨?_, fun ⟨j, _, hj⟩ => ⟨j, hj.symm⟩⟩
      rintro ⟨k, rfl⟩
      rw [← hlift'.t_m] at hs
      have h1 : (0 : ℤ) ≤ k := hcut.strictMono.le_iff_le.1 (by simpa using hs.1)
      have h2 : k < m := hcut.strictMono.lt_iff_lt.1 hs.2
      exact ⟨k.toNat, by omega, by rw [Int.toNat_of_nonneg h1]⟩
    rw [hcount]
    simpa [steps] using hle
  · have hone := (hwords hlift).2.2 (fun s : ℝ => β' s) hβ'.continuous
      (fun s e he => hm ⟨s, e, he⟩) hloop
    rw [← hentry] at hone
    have hle := hred.length_le_of_isConj (L' := []) (by
      rw [hone, ← FreeGroup.one_eq_mk])
    exact (Nat.le_zero.1 hle).trans_le (Nat.zero_le _)

end Surface.IdealTriangulation
