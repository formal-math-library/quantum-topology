import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Arcs

/-!
# Tracks of moving points put into a knot

Where a knot meets the slab over a closed set of the plane in the vertical lines over finitely
many inner points, the tracks of these points under a motion, or any tracks that never meet and
come back to their starting points, may take the place of the lines, as arcs that rise
monotonically (see `Canon.PlaneMotion.MeetsInLines.replace`). The result is a knot, and a
smooth family of tracks gives knots that are isotopic near the slab.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.PlaneMotion

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Tracks in `C` of the points of `S` that never meet and start and end where they are. -/
structure IsTracks (C S : Set ℂ) (γ : ℂ → ℝ → ℂ) : Prop where
  contDiff : ∀ q ∈ S, ContDiff ℝ ∞ (γ q)
  ends : ∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, γ q z = q
  mem : ∀ q ∈ S, ∀ z, γ q z ∈ C
  injective : ∀ q ∈ S, ∀ q' ∈ S, ∀ z, γ q z = γ q' z → q = q'

/-- The tracks of the points under a motion. -/
def tracks (F : PlaneMotion) (q : ℂ) (z : ℝ) : ℂ := F.toFun z q

lemma contDiff_tracks (F : PlaneMotion) (q : ℂ) : ContDiff ℝ ∞ (F.tracks q) :=
  F.contDiff_toFun_comp le_rfl contDiff_id contDiff_const

/-- A motion supported in `C` that brings the points back gives tracks. -/
theorem isTracks_tracks {F : PlaneMotion} {C S : Set ℂ} (hF : F.SupportedIn C) (hS : S ⊆ C)
    (h1 : ∀ q ∈ S, F.toFun 1 q = q) : IsTracks C S F.tracks where
  contDiff q _ := F.contDiff_tracks q
  ends q hq z hz := by
    rcases not_and_or.1 hz with h | h
    · exact F.before z (not_lt.1 h) q
    · exact (F.after z (not_lt.1 h) q).trans (h1 q hq)
  mem q hq z := hF.mem z (hS hq)
  injective q _ q' _ z h := F.injective z h

/-- The constant tracks. -/
theorem isTracks_const {C S : Set ℂ} (hS : S ⊆ C) : IsTracks C S fun q _ => q where
  contDiff _ _ := contDiff_const
  ends _ _ _ _ := rfl
  mem _ hq _ := hS hq
  injective _ _ _ _ _ h := h

/-- The arcs given by tracks. -/
theorem IsTracks.isArcs {C S : Set ℂ} {γ : ℂ → ℝ → ℂ} (hγ : IsTracks C S γ) :
    IsArcs C S fun q z => point (γ q z) z where
  contDiff q hq := contDiff_point.comp ((hγ.contDiff q hq).prodMk contDiff_id)
  ends q hq z hz := by rw [hγ.ends q hq z hz]
  mem q hq z hz := ⟨by simpa using hγ.mem q hq z, by simpa using hz⟩
  deriv_ne_zero q hq z _ h0 := by
    have hd : ContDiff ℝ ∞ fun z => point (γ q z) z :=
      contDiff_point.comp ((hγ.contDiff q hq).prodMk contDiff_id)
    have h2 := hasDerivAt_two (hd.differentiable (by simp) z).hasDerivAt
    rw [h0] at h2
    exact zero_ne_one (α := ℝ) (h2.unique (by simpa using hasDerivAt_id' z))
  injective q hq q' hq' z _ z' _ e := by
    obtain ⟨e₁, rfl⟩ := point_inj.1 e
    exact ⟨hγ.injective q hq q' hq' z e₁, rfl⟩

/-- A curve with the tracks in the place of the vertical segments of the slab. -/
def insertCurve (C : Set ℂ) (γ : ℂ → ℝ → ℂ) : (ℝ → V) → ℝ → V :=
  replaceCurve C fun q z => point (γ q z) z

lemma insertCurve_of_notMem {C : Set ℂ} {γ : ℂ → ℝ → ℂ} {c : ℝ → V} {t : ℝ} (h : c t ∉ slab C) :
    insertCurve C γ c t = c t := replaceCurve_of_notMem h

lemma insertCurve_of_mem {C : Set ℂ} {γ : ℂ → ℝ → ℂ} {c : ℝ → V} {t : ℝ} (h : c t ∈ slab C) :
    insertCurve C γ c t = point (γ (shadow (c t)) (c t 2)) (c t 2) := replaceCurve_of_mem h

lemma insertCurve_two (C : Set ℂ) (γ : ℂ → ℝ → ℂ) (c : ℝ → V) (t : ℝ) :
    insertCurve C γ c t 2 = c t 2 := by
  by_cases h : c t ∈ slab C
  · simp [insertCurve_of_mem h]
  · rw [insertCurve_of_notMem h]

namespace MeetsInLines

variable {K : Knot} {C S : Set ℂ} (h : MeetsInLines K C S) {γ : ℂ → ℝ → ℂ}
  (hγ : IsTracks C S γ)

include h hγ

/-- The knot with the tracks in the place of its segments in the slab. -/
def insert : Knot := h.replace hγ.isArcs

@[simp] lemma insert_curve : (h.insert hγ).curve = insertCurve C γ K.curve := rfl

/-- Outside the slab the knot is unchanged, inside it is the tracks. -/
theorem range_insert : range (h.insert hγ).curve =
    (range K.curve \ slab C) ∪ ⋃ q ∈ S, (fun z => point (γ q z) z) '' Icc 0 1 :=
  h.range_replace hγ.isArcs

omit hγ in
/-- A smooth family of tracks gives knots that are isotopic near the slab. -/
theorem isotopicNear_insert_family {γ : ℝ → ℂ → ℝ → ℂ}
    (hsm : ∀ q ∈ S, ContDiff ℝ ∞ fun x : ℝ × ℝ => γ x.1 q x.2)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, IsTracks C S (γ s)) :
    (h.insert (hγ 0 (by simp))).IsotopicNear (slab C) (h.insert (hγ 1 (by simp))) :=
  h.isotopicNear_replace_family (A := fun s q z => point (γ s q z) z)
    (fun q hq => contDiff_point.comp ((hsm q hq).prodMk contDiff_snd))
    fun s hs => (hγ s hs).isArcs

omit hγ in
/-- Tracks that agree on the points give the same knot. -/
theorem insert_congr {γ γ' : ℂ → ℝ → ℂ} (hγ : IsTracks C S γ) (hγ' : IsTracks C S γ')
    (e : ∀ q ∈ S, ∀ z ∈ Icc (0 : ℝ) 1, γ q z = γ' q z) :
    (h.insert hγ).curve = (h.insert hγ').curve :=
  h.replace_congr hγ.isArcs hγ'.isArcs fun q hq z hz => by rw [e q hq z hz]

omit hγ in
/-- The constant tracks give the knot back. -/
theorem insert_const : (h.insert (isTracks_const (h.subset.trans interior_subset))).curve =
    K.curve :=
  h.replace_point

end MeetsInLines

end Canon.PlaneMotion
