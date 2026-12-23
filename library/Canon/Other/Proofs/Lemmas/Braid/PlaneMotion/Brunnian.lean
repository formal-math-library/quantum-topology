import Canon.Other.Proofs.FiniteType.Goussarov.BrunnianMove
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.ClaspMotion
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Laws
import Canon.Other.Proofs.Lemmas.Knot.SameImage

/-!
# The motion of a Brunnian word

The motion of `Bₙ` is the iterated commutator of twists of neighbouring slots. Its tracks are
homotopic to the strands of the word, so a move `Mₙ` takes the knot with the tracks of the motion
to the knot with straight lines.

## Main results

* `Canon.PlaneMotion.homotopic_brunnian`
* `Canon.BrunnianMove.exists_insert`
-/

noncomputable section

open Set Filter
open scoped Topology commutatorElement

namespace Canon.PlaneMotion

open BraidWord (Layer brunnianWord box geometricBraid)
open BraidWord.Layer

/-- The motion of `Bₙ` on the slots `1, …, n + 2`: the twist of the first slot round the second,
then the commutator with the twist of the last two slots. -/
def brunnian : ℕ → PlaneMotion
  | 0 => claspMotion 0
  | n + 1 => (brunnian n).commutator (claspMotion (n + 1))

variable {m : ℕ}

lemma brunnian_toFun_one : ∀ n p : ℕ, (brunnian n).toFun 1 (slotPoint p) = slotPoint p
  | 0, p => claspMotion_toFun_one 0 p
  | n + 1, p => by
    have hi : ∀ (F : PlaneMotion) (q : ℂ), F.toFun 1 q = q → F.invFun 1 q = q :=
      fun F q h => F.injective 1 (by rw [F.right_inv, h])
    rw [brunnian, commutator_toFun_one, hi _ _ (claspMotion_toFun_one _ p),
      hi _ _ (brunnian_toFun_one n p), claspMotion_toFun_one, brunnian_toFun_one]

lemma supportedIn_brunnian : ∀ n, n + 2 ≤ m → (brunnian n).SupportedIn (rect m)
  | 0, h => supportedIn_claspMotion h
  | n + 1, h => (supportedIn_brunnian n (by omega)).commutator (supportedIn_claspMotion (by omega))

/-- The motion of `Bₙ` gives tracks. -/
theorem isTracks_brunnian {n : ℕ} (h : n + 2 ≤ m) :
    IsTracks (rect m) (slots m) (brunnian n).tracks :=
  isTracks_tracks (supportedIn_brunnian n h) slots_subset fun _ hq => by
    obtain ⟨p, rfl⟩ := hq
    exact brunnian_toFun_one n p

/-- The strands of the word of `Bₙ` are homotopic to the tracks of its motion. -/
theorem homotopic_brunnian : ∀ n (h : n + 2 ≤ m),
    Homotopic (rect m) (slots m) (layerTracks (widen h (brunnianWord n))) (brunnian n).tracks
  | 0, h => by
    have e : widen h (brunnianWord 0) = clasp ⟨0, by omega⟩ 1 := by
      simp [widen, brunnianWord, ofWord, clasp]
    rw [e]
    exact homotopic_clasp _
  | k + 1, h => by
    have hk : k + 2 ≤ m := by omega
    set W := widen hk (brunnianWord k) with hWdef
    set A := clasp (⟨k + 1, by omega⟩ : Fin (m - 1)) 1 with hA
    set F := brunnian k
    set G := claspMotion (k + 1)
    have hWb : bottom W = 1 := bottom_widen_brunnianWord k hk
    have hAb : bottom A = 1 := by simp [hA, clasp, bottom, perm]
    have hWs : IsSigned W := isSigned_ofWord _
    have hAs : IsSigned A := isSigned_clasp _ (by simp)
    have hWn : W ≠ [] := by
      rcases k with _ | k <;> simp [hWdef, widen, brunnianWord, ofWord]
    have hAn : A ≠ [] := by simp [hA, clasp]
    have hWin : inv W ≠ [] := by simpa [← List.length_pos_iff, length_inv] using hWn
    have hAin : inv A ≠ [] := by simpa [← List.length_pos_iff, length_inv] using hAn
    have hW : Homotopic (rect m) (slots m) (layerTracks W) F.tracks := homotopic_brunnian k hk
    have hA' : Homotopic (rect m) (slots m) (layerTracks A) G.tracks := homotopic_clasp _
    have hi : ∀ {l : List (Layer m)} {M : PlaneMotion}, bottom l = 1 → IsSigned l →
        (∀ q ∈ slots m, M.toFun 1 q = q) → Homotopic (rect m) (slots m) (layerTracks l) M.tracks →
        Homotopic (rect m) (slots m) (layerTracks (inv l)) M.symm.tracks := fun hb hs hM hh =>
      ((Homotopic.of_eq (isTracks_layerTracks (by simp [bottom_inv, hb]) hs.inv) (by
          rintro _ ⟨p, rfl⟩
          exact layerTracks_inv hb p)).trans hh.reverse).trans
        (Homotopic.of_eq hh.reverse.right fun q hq => (tracks_symm _ (hM q hq)).symm)
    have htrans : ∀ {l l' : List (Layer m)} {M M' : PlaneMotion}, bottom l = 1 → bottom l' = 1 →
        IsSigned l → IsSigned l' → l ≠ [] → l' ≠ [] → (∀ q ∈ slots m, M.toFun 1 q = q) →
        Homotopic (rect m) (slots m) (layerTracks l) M'.tracks →
        Homotopic (rect m) (slots m) (layerTracks l') M.tracks →
        Homotopic (rect m) (slots m) (layerTracks (l ++ l')) (M.trans M').tracks :=
      fun hb hb' hs hs' hl hl' hM hh hh' =>
        ((homotopic_layerTracks_append hb hb' hs hs' hl hl').trans
          (hh'.concat hh ⟨by norm_num, by norm_num⟩)).trans
          (Homotopic.of_eq (hh'.concat hh ⟨by norm_num, by norm_num⟩).right
            fun q hq => (tracks_trans _ _ (hM q hq)).symm)
    have hF1 : ∀ q ∈ slots m, F.toFun 1 q = q := by
      rintro _ ⟨p, rfl⟩; exact brunnian_toFun_one k p
    have hG1 : ∀ q ∈ slots m, G.toFun 1 q = q := by
      rintro _ ⟨p, rfl⟩; exact claspMotion_toFun_one _ p
    have hGi : ∀ q ∈ slots m, G.symm.toFun 1 q = q := fun q hq => by
      rw [symm_toFun_one]; exact G.injective 1 (by rw [G.right_inv, hG1 q hq])
    have hFi : ∀ q ∈ slots m, F.symm.toFun 1 q = q := fun q hq => by
      rw [symm_toFun_one]; exact F.injective 1 (by rw [F.right_inv, hF1 q hq])
    have h₂ : ∀ q ∈ slots m, (G.symm.trans F.symm).toFun 1 q = q := fun q hq => by
      rw [trans_toFun_one, hGi q hq, hFi q hq]
    have h₃ : ∀ q ∈ slots m, ((G.symm.trans F.symm).trans G).toFun 1 q = q := fun q hq => by
      rw [trans_toFun_one, h₂ q hq, hG1 q hq]
    have e₂ := htrans (l := inv W) (l' := inv A) (by simp [bottom_inv, hWb])
      (by simp [bottom_inv, hAb]) hWs.inv hAs.inv hWin hAin hGi (hi hWb hWs hF1 hW)
      (hi hAb hAs hG1 hA')
    have e₃ := htrans hAb (by simp [bottom_append, bottom_inv, hWb, hAb]) hAs
      (hWs.inv.append hAs.inv) hAn (by simp [hWin]) h₂ hA' e₂
    have e₄ := htrans hWb (by simp [bottom_append, bottom_inv, hWb, hAb]) hWs
      (hAs.append (hWs.inv.append hAs.inv)) hWn (by simp [hAn]) h₃ hW e₃
    rw [widen_brunnianWord_succ h, List.append_assoc, List.append_assoc]
    exact e₄

/-- The clasp of the slots `i` and `i + 1` gives tracks. -/
theorem isTracks_claspMotion {i : ℕ} (h : i + 2 ≤ m) :
    IsTracks (rect m) (slots m) (claspMotion i).tracks :=
  isTracks_tracks (supportedIn_claspMotion h) slots_subset fun _ hq => by
    obtain ⟨p, rfl⟩ := hq
    exact claspMotion_toFun_one i p

/-- The class of `Bₙ₊₁` is a conjugate of the commutator of the next clasp with that of `Bₙ`. -/
theorem mk_brunnian_succ {n : ℕ} (h : n + 1 + 2 ≤ m) :
    (TrackGroup.mk (isTracks_brunnian h) : TrackGroup (slots_subset (m := m))) =
      (TrackGroup.mk (isTracks_brunnian (show n + 2 ≤ m by omega)) *
          TrackGroup.mk (isTracks_claspMotion h))⁻¹ *
        ⁅(TrackGroup.mk (isTracks_claspMotion h) : TrackGroup (slots_subset (m := m))),
          TrackGroup.mk (isTracks_brunnian (show n + 2 ≤ m by omega))⁆ *
        (TrackGroup.mk (isTracks_brunnian (show n + 2 ≤ m by omega)) *
          TrackGroup.mk (isTracks_claspMotion h)) := by
  refine (TrackGroup.mk_commutator (F := brunnian n) (G := claspMotion (n + 1))
    (isTracks_brunnian (show n + 2 ≤ m by omega)) (isTracks_claspMotion h)
    (isTracks_brunnian (n := n + 1) h)).trans ?_
  have key : ∀ x a : TrackGroup (slots_subset (m := m)),
      ⁅a⁻¹, x⁻¹⁆ = (x * a)⁻¹ * ⁅a, x⁆ * (x * a) := fun x a => by
    simp only [commutatorElement_def]
    group
  exact key _ _

end Canon.PlaneMotion

namespace Canon

open PlaneMotion BraidWord
open BraidWord.Layer

/-- A move `Mₙ` leads from a knot with the tracks of the motion of `Bₙ` in the box to the knot
with straight lines there. -/
theorem BrunnianMove.exists_insert {n : ℕ} {a b : KnotType} (hab : BrunnianMove n a b) :
    ∃ (K : Knot) (h : MeetsInLines K (rect (n + 2)) (slots (n + 2))),
      K.type = b ∧ (h.insert (isTracks_brunnian le_rfl)).type = a := by
  obtain ⟨K, K', rfl, rfl, hw, h₀, hout, hray⟩ := hab
  have h := meetsInLines_of_box h₀
  set w := brunnianWord n
  have hwd : widen le_rfl w = Layer.ofWord w := by simp [widen]
  have hom := homotopic_brunnian n (le_refl (n + 2))
  refine ⟨K', h, rfl, (hom.isotopicNear_insert h).type_eq.symm.trans ?_⟩
  set γ := layerTracks (widen le_rfl w)
  have hbraid :
      (⋃ q ∈ slots (n + 2), (fun z => point (γ q z) z) '' Icc 0 1) = geometricBraid w := by
    simp only [slots, biUnion_range, geometricBraid, γ, point_layerTracks, hwd]
    refine iUnion_congr fun p => image_congr fun z _ => ?_
    ext j
    fin_cases j <;> simp [strand, Layer.strands, Layer.graph, x_ofWord, y_ofWord,
      show (Layer.ofWord w).length = w.length by simp [Layer.ofWord]]
  have hrange : range (h.insert hom.left).curve = range K.curve := by
    rw [h.range_insert, slab_rect, hbraid, ← hout, ← hw, sdiff_union_inter]
  obtain ⟨t₀, ht₀⟩ := h.exists_notMem
  rw [slab_rect] at ht₀
  obtain ⟨⟨s₀, hs₀⟩, -⟩ := hout.symm.subset
    (show K'.curve t₀ ∈ range K'.curve \ box (n + 2) from ⟨mem_range_self t₀, ht₀⟩)
  have hev : insertCurve (rect (n + 2)) γ K'.curve =ᶠ[𝓝 t₀] K'.curve := by
    filter_upwards [K'.contDiff_curve.continuous.continuousAt.eventually
      ((isCompact_box _).isClosed.isOpen_compl.mem_nhds ht₀)] with t ht
    exact insertCurve_of_notMem (by rwa [slab_rect])
  refine Knot.type_eq_of_range_eq hrange (s₀ := t₀) (t₀ := s₀) ?_ ?_
  · rw [MeetsInLines.insert_curve, hev.eq_of_nhds, hs₀]
  · rw [MeetsInLines.insert_curve, hev.deriv_eq]
    exact (hray s₀ t₀ hs₀ (hs₀ ▸ ht₀)).symm

end Canon
