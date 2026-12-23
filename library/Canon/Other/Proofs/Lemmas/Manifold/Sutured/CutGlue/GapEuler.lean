import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.GapRimGraph
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.GapSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.GapSutures
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite

/-!
# The zeros in a thin gap

For every small width the zeros of the suture function of the gap have the Euler characteristic of
the sheet less the number of points in which the rim meets the sutures, and each of their
components goes to the edge or holds a pushed copy of a circle of the rim that misses the sutures.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_gap`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N} {φ : N → ℂ}

namespace CutCollar

variable (C : CutCollar P φ)

/-- The part of the rim over an interval of small values of the suture function is the product of
the crossing points with the interval. -/
theorem hasEulerChar_rim_band (hfin : (P.rim φ ∩ P.sutures).Finite) {a b : ℝ} (ha : -1 ≤ a)
    (hab : a < b) (hb : b ≤ 1) :
    HasEulerChar ↥{l : P.rim φ | P.sign l.1 ∈ Ioo (C.margin * a) (C.margin * b)}
      (P.rim φ ∩ P.sutures).ncard := by
  have hm := C.margin_pos
  have hfix : ∀ (q : P.sutures) (u : Ioo (-1 : ℝ) 1), φ q.1 = 1 → φ (C.band (q, u)).1 = 1 :=
    fun q u h => (C.apply_band q u (Or.inl (by simp [h, C.width_pos]))).trans h
  set A : Set P.sutures := {q | φ q.1 = 1}
  let e : A ≃ ↥(P.rim φ ∩ P.sutures) :=
    { toFun := fun q => ⟨q.1.1, ⟨q.1.2.1, q.2⟩, q.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := hfin.to_subtype
  have : Finite A := Finite.of_equiv _ e.symm
  have h1 : HasEulerChar A (Nat.card A * 1) :=
    ((hasEulerChar_of_contractible (X := Unit)).prod_finite A).of_homeomorph
      (Homeomorph.uniqueProd Unit A)
  rw [Nat.card_congr e, mul_one, Nat.card_coe_set_eq] at h1
  set K : Set (Ioo (-1 : ℝ) 1) := Subtype.val ⁻¹' Ioo a b
  have hK : OrdConnected K :=
    ⟨fun x hx y hy z hz => ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩⟩
  have hKne : K.Nonempty :=
    ⟨⟨(a + b) / 2, by linarith, by linarith⟩, show a < _ by linarith, show _ < b by linarith⟩
  let ι : P.rim φ → P.edge := fun l => ⟨l.1, l.2.1⟩
  have hι : IsEmbedding ι := IsEmbedding.inclusion (s := P.rim φ) (t := P.edge) fun _ hx => hx.1
  have himage : ι '' {l : P.rim φ | P.sign l.1 ∈ Ioo (C.margin * a) (C.margin * b)} =
      C.band '' A ×ˢ K := by
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨⟨q, u⟩, hu⟩ := C.mem_range_band (ι l) (show |P.sign l.1| < C.margin from abs_lt.2
        ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩)
      have h : φ (C.band (q, u)).1 = 1 := by rw [hu]; exact l.2.2
      have hw : C.band (q, u) ∈ range C.window :=
        C.mem_range_window _ (by simp [h, C.width_pos]) (by simp [h])
      refine ⟨(q, u), ⟨(C.apply_band q u (Or.inr hw)).symm.trans h, ?_⟩, hu⟩
      have e : P.sign l.1 = C.margin * u := by
        rw [← C.sign_band q u, hu]
      rw [mem_ofPred_eq, e] at hl
      exact ⟨lt_of_mul_lt_mul_left hl.1 hm.le, lt_of_mul_lt_mul_left hl.2 hm.le⟩
    · rintro ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩
      refine ⟨⟨(C.band (q, u)).1, (C.band (q, u)).2, hfix q u hq⟩, ?_, rfl⟩
      show P.sign (C.band (q, u)).1 ∈ Ioo (C.margin * a) (C.margin * b)
      rw [C.sign_band]
      exact ⟨mul_lt_mul_of_pos_left hu.1 hm, mul_lt_mul_of_pos_left hu.2 hm⟩
  exact ((h1.image_prod C.isOpenEmbedding_band.isEmbedding hK hKne).of_homeomorph
    (Homeomorph.setCongr himage.symm)).of_homeomorph (hι.homeomorphImage _).symm

namespace Bounds.IsGapThin

variable {C} {B : C.Bounds} {L c δ : ℝ} (hB : B.IsGapThin L c δ)
include hB

/-- The zeros have the Euler characteristic of the sheet less the number of crossing points. -/
theorem hasEulerChar_gapSurface (hφ : P.IsSheet φ) {e : ℤ} (hS : HasEulerChar (P.sheet φ) e)
    (hrim : HasEulerChar (P.rim φ) 0) (hsut : HasEulerChar P.sutures 0)
    (hfin : (P.rim φ ∩ P.sutures).Finite) :
    HasEulerChar (P.gapSurface φ δ) (e - (P.rim φ ∩ P.sutures).ncard) := by
  have hm := C.margin_pos
  have hc := hB.height_pos
  set n : ℤ := Nat.cast (P.rim φ ∩ P.sutures).ncard
  have hσ : Continuous fun l : P.rim φ => P.sign l.1 :=
    P.continuous_sign.comp continuous_subtype_val
  -- the rim near the sutures and away from them
  set O₁ : Set (P.rim φ) := {l | |P.sign l.1| < 3 * C.margin / 8}
  set O₂ : Set (P.rim φ) := {l | |P.sign l.1| ∈ Ioi (C.margin / 4)}
  have hO₁ : IsOpen O₁ := isOpen_lt hσ.abs continuous_const
  have hO₂ : IsOpen O₂ := isOpen_lt continuous_const hσ.abs
  have h₁ : HasEulerChar O₁ n := by
    refine (C.hasEulerChar_rim_band hfin (a := -(3 / 8)) (b := 3 / 8) (by norm_num) (by norm_num)
      (by norm_num)).of_homeomorph (Homeomorph.setCongr (Set.ext fun l => ?_))
    simp only [O₁, mem_ofPred_eq, mem_Ioo, abs_lt]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have h₁₂ : HasEulerChar ↥{l : P.rim φ | |P.sign l.1| ∈ Ioo (C.margin / 4) (3 * C.margin / 8)}
      (n + n) := by
    set U : Set (P.rim φ) := {l | P.sign l.1 ∈ Ioo (C.margin * (1 / 4)) (C.margin * (3 / 8))}
    set V : Set (P.rim φ) :=
      {l | P.sign l.1 ∈ Ioo (C.margin * -(3 / 8)) (C.margin * -(1 / 4))}
    refine (HasEulerChar.union (U := U) (V := V) (isOpen_Ioo.preimage hσ) (isOpen_Ioo.preimage hσ)
      (Set.disjoint_left.2 fun l h h' => by
        have h1 : C.margin * (1 / 4) < P.sign l.1 := h.1
        have h2 : P.sign l.1 < C.margin * -(1 / 4) := h'.2
        linarith)
      (C.hasEulerChar_rim_band hfin (by norm_num) (by norm_num) (by norm_num))
      (C.hasEulerChar_rim_band hfin (by norm_num) (by norm_num) (by norm_num))).of_homeomorph
        (Homeomorph.setCongr (Set.ext fun l => ?_))
    simp only [U, V, mem_union, mem_ofPred_eq, mem_Ioo, abs_lt, lt_abs]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨Or.inl (by linarith), by linarith, by linarith⟩
      · exact ⟨Or.inr (by linarith), by linarith, by linarith⟩
    · rintro ⟨h | h, h', h''⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  have hinter : O₂ ∩ O₁ =
      {l : P.rim φ | |P.sign l.1| ∈ Ioo (C.margin / 4) (3 * C.margin / 8)} := rfl
  have hcover : O₂ ∪ O₁ = univ := eq_univ_of_forall fun l => by
    rcases lt_or_ge |P.sign l.1| (3 * C.margin / 8) with h | h
    · exact Or.inr h
    · exact Or.inl (show C.margin / 4 < |P.sign l.1| by linarith)
  obtain ⟨b, hb⟩ := HasEulerChar.exists_of_cover hO₂ hO₁ hcover hrim (c := n + n)
    (by rwa [hinter])
  have hbn : b = n := by
    have h := hb.of_cover hO₂ hO₁ hcover h₁ (c := n + n) (by rwa [hinter])
    have := h.eulerCharacteristic_eq.symm.trans hrim.eulerCharacteristic_eq
    linarith
  subst hbn
  -- the parts below the height
  set X := P.gapSurface φ δ
  have hW₁ := hB.hasEulerChar_gap_sutures hφ hsut
  have hW₂ := hB.hasEulerChar_gap_rim hφ (Or.inl rfl) hb
  have hW₁₂ := hB.hasEulerChar_gap_rim hφ (Or.inr rfl) h₁₂
  set W₁ : Set N := X ∩ {z | P.height z < c ∧ |P.sign z| < 3 * C.margin / 8}
  set W₂ : Set N := X ∩ {z | P.height z < c ∧ |P.sign z| ∈ Ioi (C.margin / 4)}
  set W : Set N := X ∩ {z | P.height z < c}
  have hW : HasEulerChar W (0 + n - (n + n)) := by
    refine (HasEulerChar.of_cover_subset (A := W) (U := W₁) (V := W₂)
      (isOpen_lt P.continuous_sign.abs continuous_const :
        IsOpen {z | |P.sign z| < 3 * C.margin / 8})
      (isOpen_lt continuous_const P.continuous_sign.abs : IsOpen {z | C.margin / 4 < |P.sign z|})
      (Set.ext fun z => ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩)
      (Set.ext fun z => ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩)
      (fun z hz => ?_) (c := n + n) ?_).1 hW₁ hW₂
    · rcases lt_or_ge |P.sign z| (3 * C.margin / 8) with h | h
      · exact Or.inl ⟨hz.1, hz.2, h⟩
      · exact Or.inr ⟨hz.1, hz.2, show C.margin / 4 < |P.sign z| by linarith⟩
    · exact hW₁₂.of_homeomorph (Homeomorph.setCongr (Set.ext fun z =>
        ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.2⟩, h.1, h.2.1, h.2.2.1⟩,
          fun h => ⟨h.1.1, h.1.2.1, h.2.2.2, h.1.2.2⟩⟩))
  -- the parts above and below
  obtain ⟨hU, hUW⟩ := hB.hasEulerChar_gap_above hφ hS hrim
  have hX := (HasEulerChar.of_cover_subset (A := X) (U := X ∩ {z | c / 2 < P.height z}) (V := W)
    (isOpen_lt continuous_const P.continuous_height : IsOpen {z | c / 2 < P.height z})
    (isOpen_lt P.continuous_height continuous_const : IsOpen {z | P.height z < c})
    (inter_comm _ _) (inter_comm _ _)
    (fun z hz => by
      rcases lt_or_ge (P.height z) c with h | h
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl ⟨hz, show c / 2 < P.height z by linarith⟩)
    (hUW.of_homeomorph (Homeomorph.setCongr (Set.ext fun z =>
      ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩)))).1 hU hW
  convert hX using 1
  ring

omit hB [T2Space N] in
/-- A point of the rim away from the sutures has a connected neighbourhood away from them that
comes near them, or lies on a circle of the rim that stays away from them. -/
theorem exists_near_or_subset [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] (hφ : P.IsSheet φ)
    {l : P.rim φ} (hl : C.margin / 4 ≤ |P.sign l.1|) :
    (∃ s : Set (P.rim φ), IsPreconnected s ∧ l ∈ s ∧ (∀ k ∈ s, C.margin / 4 ≤ |P.sign k.1|) ∧
        ∃ k ∈ s, |P.sign k.1| < 3 * C.margin / 8) ∨
      ∀ k ∈ connectedComponent l, C.margin / 4 < |P.sign k.1| := by
  have hm := C.margin_pos
  rcases lt_or_ge |P.sign l.1| (3 * C.margin / 8) with hsmall | hbig
  · exact Or.inl ⟨{l}, isPreconnected_singleton, rfl, fun k hk => hk ▸ hl, l, rfl, hsmall⟩
  have := hφ.hasArcs_rim.locallyConnectedSpace
  have hσ : Continuous fun l : P.rim φ => |P.sign l.1| :=
    (P.continuous_sign.comp continuous_subtype_val).abs
  set O : Set (P.rim φ) := {k | C.margin / 4 < |P.sign k.1|}
  have hlO : l ∈ O := show C.margin / 4 < |P.sign l.1| by linarith
  set K := connectedComponentIn O l
  have hKO : K ⊆ O := connectedComponentIn_subset _ _
  by_cases hcl : closure K ⊆ K
  · right
    intro k hk
    exact hKO (IsClopen.connectedComponent_subset
      ⟨closure_subset_iff_isClosed.1 hcl, (isOpen_lt continuous_const hσ).connectedComponentIn⟩
      (mem_connectedComponentIn hlO) hk)
  left
  obtain ⟨y, hy, hyK⟩ := not_subset.1 hcl
  have hyle : C.margin / 4 ≤ |P.sign y.1| :=
    closure_minimal (fun k hk => le_of_lt (hKO hk)) (isClosed_le continuous_const hσ) hy
  have hconn : IsPreconnected (insert y K) := isPreconnected_connectedComponentIn.subset_closure
    (subset_insert y K) (insert_subset hy subset_closure)
  refine ⟨insert y K, hconn, mem_insert_of_mem _ (mem_connectedComponentIn hlO), fun k hk => ?_,
    y, mem_insert _ _, ?_⟩
  · rcases hk with rfl | hk
    exacts [hyle, le_of_lt (hKO hk)]
  · have hyO : ¬ C.margin / 4 < |P.sign y.1| := fun hyO =>
      hyK (hconn.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hlO))
        (insert_subset hyO hKO) (mem_insert _ _))
    linarith

/-- If each component of the sheet meets the edge, each component of the zeros goes to the edge
or holds a pushed copy of a circle of the rim that misses the sutures. -/
theorem exists_mem_edge_or_circle [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
    (hφ : P.IsSheet φ) (hS : P.MeetsEdge φ) {z : N} (hz : z ∈ P.gapSurface φ δ) :
    (∃ y ∈ connectedComponentIn (P.gapSurface φ δ) z, P.height y = 0) ∨
      ∃ l : P.rim φ, (∀ k ∈ connectedComponent l, P.sign k.1 ≠ 0) ∧
        ∃ γ : connectedComponent l × I → N, Continuous γ ∧ (∀ k, γ (k, 0) = k.1.1) ∧
          (∀ p, γ p ∈ P.side) ∧
          ∀ k, γ (k, 1) ∈ connectedComponentIn (P.gapSurface φ δ) z := by
  have hm := C.margin_pos
  obtain ⟨y, hy, hyc⟩ := hB.exists_height_lt hφ hS hz
  have hyX := connectedComponentIn_subset _ _ hy
  have hcy := connectedComponentIn_eq hy
  rcases lt_or_ge |P.sign y| (3 * C.margin / 8) with hys | hys
  · obtain ⟨w, hw, hw0⟩ := hB.exists_mem_edge hφ hyX hyc hys
    exact Or.inl ⟨w, hcy ▸ hw, hw0⟩
  obtain ⟨S, T, hST, hmem, hjoin⟩ := hB.exists_section hφ
  obtain ⟨⟨l, hl⟩, hly⟩ := hjoin y hyX hyc (by linarith)
  rw [← hcy] at hly
  set X := P.gapSurface φ δ
  -- connected parts of the rim away from the sutures go into the component
  have hpush : ∀ s : Set (P.rim φ), IsPreconnected s → l ∈ s →
      ∀ hs : ∀ k ∈ s, C.margin / 4 ≤ |P.sign k.1|, ∀ k, ∀ hk : k ∈ s,
        C.collar (C.window (k, S ⟨k, hs k hk⟩), T ⟨k, hs k hk⟩) ∈
          connectedComponentIn X z := by
    intro s hsc hls hs k hk
    have : PreconnectedSpace s := Subtype.preconnectedSpace hsc
    let f : s → {l : P.rim φ // C.margin / 4 ≤ |P.sign l.1|} := fun k => ⟨k.1, hs _ k.2⟩
    have hr := isPreconnected_range (hST.comp (show Continuous f from
      continuous_subtype_val.subtype_mk fun k => hs _ k.2))
    rw [connectedComponentIn_eq hly]
    exact hr.subset_connectedComponentIn ⟨⟨l, hls⟩, rfl⟩
      (range_subset_iff.2 fun k => (hmem _).2.2) ⟨⟨k, hk⟩, rfl⟩
  rcases exists_near_or_subset (C := C) hφ hl with ⟨s, hsc, hls, hs, k, hk, hk'⟩ | hcirc
  · left
    have hin := hpush s hsc hls hs k hk
    obtain ⟨w, hw, hw0⟩ := hB.exists_mem_edge hφ (hmem ⟨k, hs k hk⟩).2.2
      (by rw [C.height_collar]; exact (hmem ⟨k, hs k hk⟩).2.1)
      (by
        rw [← not_le, C.le_abs_sign_line_iff (by linarith), not_le]
        exact hk')
    exact ⟨w, connectedComponentIn_eq hin ▸ hw, hw0⟩
  right
  refine ⟨l, fun k hk h0 => ?_, ?_⟩
  · have := hcirc k hk
    rw [h0, abs_zero] at this
    linarith
  let f : connectedComponent l → {l : P.rim φ // C.margin / 4 ≤ |P.sign l.1|} :=
    fun k => ⟨k.1, (hcirc _ k.2).le⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have h₁ : Continuous fun k => (C.window (k.1, S (f k)), T (f k)) :=
    C.isOpenEmbedding_collar.isEmbedding.continuous_iff.2 (hST.comp hf)
  have h₂ : Continuous fun k => (k.1, S (f k)) :=
    C.isOpenEmbedding_window.isEmbedding.continuous_iff.2 h₁.fst
  let scale : I → Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun s r =>
    ⟨s.1 * r.1, abs_lt.1 (by
      rw [abs_mul, abs_of_nonneg s.2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) s.2.2)
        (abs_lt.2 ⟨r.2.1, r.2.2⟩))⟩
  refine ⟨fun p => C.collar (C.window (p.1.1, scale p.2 (S (f p.1))), scale p.2 (T (f p.1))),
    ?_, fun k => ?_, fun p => ?_, fun k => ?_⟩
  · have hS' : Continuous fun p : connectedComponent l × I => S (f p.1) :=
      h₂.snd.comp continuous_fst
    have hT' : Continuous fun p : connectedComponent l × I => T (f p.1) :=
      h₁.snd.comp continuous_fst
    exact C.isOpenEmbedding_collar.continuous.comp
      ((C.isOpenEmbedding_window.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (((continuous_subtype_val.comp continuous_snd).mul
            (continuous_subtype_val.comp hS')).subtype_mk _))).prodMk
        (((continuous_subtype_val.comp continuous_snd).mul
          (continuous_subtype_val.comp hT')).subtype_mk _))
  · have h0 : ∀ r, scale 0 r = ⟨0, by norm_num⟩ := fun r => Subtype.ext (zero_mul _)
    show C.collar (C.window (k.1, scale 0 _), scale 0 _) = k.1.1
    rw [h0, h0, C.collar_zero, C.window_zero]
  · show 0 ≤ P.height (C.collar _)
    exact C.height_nonneg _ (mul_nonneg p.2.2.1 (hmem _).1)
  · have h1 : ∀ r, scale 1 r = r := fun r => Subtype.ext (one_mul _)
    show C.collar (C.window (k.1, scale 1 _), scale 1 _) ∈ _
    rw [h1, h1]
    exact hpush _ isPreconnected_connectedComponent mem_connectedComponent
      (fun k hk => (hcirc k hk).le) k.1 k.2

end Bounds.IsGapThin

end CutCollar

namespace Piece

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- For every small width the zeros in the gap have the Euler characteristic of the sheet less
the number of points in which the rim meets the sutures, and each component of theirs goes to the
edge or holds a pushed copy of a circle of the rim that misses the sutures. -/
theorem IsSheet.exists_gap (hφ : P.IsSheet φ) (hN : IsOrientableManifold 3 N)
    (hS : P.MeetsEdge φ) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
      HasEulerChar (P.gapSurface φ δ)
          (eulerCharacteristic (P.sheet φ) - (P.rim φ ∩ P.sutures).ncard) ∧
        ∀ z ∈ P.gapSurface φ δ,
          (∃ y ∈ connectedComponentIn (P.gapSurface φ δ) z, P.height y = 0) ∨
            ∃ l : P.rim φ, (∀ k ∈ connectedComponent l, P.sign k.1 ≠ 0) ∧
              ∃ γ : connectedComponent l × I → N, Continuous γ ∧ (∀ k, γ (k, 0) = k.1.1) ∧
                (∀ p, γ p ∈ P.side) ∧
                ∀ k, γ (k, 1) ∈ connectedComponentIn (P.gapSurface φ δ) z := by
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨L, c, δ₀, hδ₀, hthin⟩ := B.exists_isGapThin
  obtain ⟨e, he⟩ := hφ.exists_hasEulerChar hN
  refine ⟨δ₀, hδ₀, fun δ hδ => ⟨?_, fun z hz => (hthin δ hδ).exists_mem_edge_or_circle hφ hS hz⟩⟩
  rw [he.eulerCharacteristic_eq]
  exact (hthin δ hδ).hasEulerChar_gapSurface hφ he hφ.hasEulerChar_rim P.hasEulerChar_sutures
    hφ.finite_rim_inter_sutures

end Piece

end Canon.Sutured

end
