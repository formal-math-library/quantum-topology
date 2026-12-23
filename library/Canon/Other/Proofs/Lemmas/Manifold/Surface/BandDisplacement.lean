import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Topology.PathCharacter

/-!
# Displacement tracks along a band

A map that moves the points of a band along it by a height-dependent amount changes the value of a
character of paths by the increments of the values of the tracks of the points.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon.Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Q : Set M} {e : ℝ × ℝ → M}

/-- The point of a band, in a set containing the band. -/
def point (hQ : range e ⊆ Q) (q : ℝ × ℝ) : Q :=
  ⟨e q, hQ (mem_range_self q)⟩

/-- The point of a band depends continuously on its coordinates. -/
lemma continuous_point (he : IsAnnularBand I e) (hQ : range e ⊆ Q) : Continuous (point hQ) :=
  he.contMDiff.continuous.subtype_mk _

/-- The track of a point moved along the band by `δ` at its height. -/
def track (he : IsAnnularBand I e) (hQ : range e ⊆ Q) (δ : ℝ → ℝ) (q : ℝ × ℝ) :
    Path (point hQ q) (point hQ (q.1 + δ q.2, q.2)) where
  toFun t := point hQ (q.1 + t * δ q.2, q.2)
  continuous_toFun := (continuous_point he hQ).comp (by fun_prop)
  source' := by simp
  target' := by simp

/-- A band has period one in its first coordinate, also as a point of a set containing it. -/
lemma point_add_int (he : IsAnnularBand I e) (hQ : range e ⊆ Q) (x s : ℝ) (m : ℤ) :
    point hQ (x + m, s) = point hQ (x, s) :=
  Subtype.ext (he.apply_add_int x s m)

variable {G : Type*} [CommGroup G] {Φ : ∀ {a b : Q}, Quotient a b → G}

/-- The value of a track depends only on the point of the band. -/
lemma value_track_congr (he : IsAnnularBand I e) (hQ : range e ⊆ Q) (δ : ℝ → ℝ) {p q : ℝ × ℝ}
    (h : e p = e q) : Φ (mk (track he hQ δ p)) = Φ (mk (track he hQ δ q)) := by
  obtain ⟨h₂, m, h₁⟩ := he.injective_mod p q h
  refine (pathValue_congr (Φ := Φ) _ _ fun t => ?_).symm
  show point hQ (q.1 + t * δ q.2, q.2) = point hQ (p.1 + t * δ p.2, p.2)
  rw [← h₂, h₁, show p.1 + m + t * δ p.2 = p.1 + t * δ p.2 + m by ring, point_add_int he]

/-- A track of no length has value `1`. -/
lemma value_track_zero (hΦ : IsPathCharacter Φ) (he : IsAnnularBand I e) (hQ : range e ⊆ Q)
    {δ : ℝ → ℝ} {q : ℝ × ℝ} (h : δ q.2 = 0) : Φ (mk (track he hQ δ q)) = 1 :=
  hΦ.value_const _ fun t => by simp [track, h]

/-- The loop once along the band through one of its points. -/
def turn (he : IsAnnularBand I e) (hQ : range e ⊆ Q) (q : ℝ × ℝ) :
    Path (point hQ q) (point hQ q) where
  toFun t := point hQ (q.1 + t, q.2)
  continuous_toFun := (continuous_point he hQ).comp (by fun_prop)
  source' := by simp
  target' := by
    have := point_add_int he hQ q.1 q.2 1
    simpa using this

/-- All turns along a band have the value of the turn along its core. -/
lemma value_turn (hΦ : IsPathCharacter Φ) (he : IsAnnularBand I e) (hQ : range e ⊆ Q) (q : ℝ × ℝ) :
    Φ (mk (turn he hQ q)) = Φ (mk (turn he hQ (0, 0))) := by
  let F : C(unitInterval × unitInterval, Q) :=
    ⟨fun p => point hQ ((p.1 : ℝ) * q.1 + p.2, (p.1 : ℝ) * q.2),
      (continuous_point he hQ).comp (by fun_prop)⟩
  let side : Path (point hQ (0, 0)) (point hQ q) :=
    ⟨⟨fun t => point hQ ((t : ℝ) * q.1, (t : ℝ) * q.2),
      (continuous_point he hQ).comp (by fun_prop)⟩, by simp, by simp⟩
  have h := hΦ.value_square F (turn he hQ (0, 0)) (turn he hQ q) side side
    (fun s => by simp [F, turn]) (fun s => by simp [F, turn]) (fun t => by simp [F, side])
    (fun t => by
      have := point_add_int he hQ ((t : ℝ) * q.1) ((t : ℝ) * q.2) 1
      simpa [F, side] using this)
  rw [mul_comm] at h
  exact (mul_left_cancel h).symm

/-- A track of one full turn has the value of the core. -/
lemma value_track_one (hΦ : IsPathCharacter Φ) (he : IsAnnularBand I e) (hQ : range e ⊆ Q)
    {δ : ℝ → ℝ} {q : ℝ × ℝ} (h : δ q.2 = 1) :
    Φ (mk (track he hQ δ q)) = Φ (mk (turn he hQ (0, 0))) :=
  (pathValue_congr (Φ := Φ) (track he hQ δ q) (turn he hQ q) fun t => by
    simp [track, turn, h]).trans (value_turn hΦ he hQ q)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- A band is an open map. -/
lemma isOpenMap_band (he : IsAnnularBand I e) : IsOpenMap e :=
  IsLocalDiffeomorph.isOpenMap (I := 𝓘(ℝ, ℝ × ℝ)) (J := I) (n := ∞) fun q =>
    isLocalDiffeomorphAt_of_injOn (U := Ioo (q.1 - 1 / 4) (q.1 + 1 / 4) ×ˢ (univ : Set ℝ))
      (isOpen_Ioo.prod isOpen_univ) he.contMDiff.contMDiffOn
      (fun p hp p' hp' h => by
        obtain ⟨h₂, m, h₁⟩ := he.injective_mod p p' h
        have hp1 := hp.1
        have hp1' := hp'.1
        simp only [mem_Ioo] at hp1 hp1'
        have h3 : -1 < (m : ℝ) := by linarith
        have h4 : (m : ℝ) < 1 := by linarith
        have h5 : (-1 : ℤ) < m := by exact_mod_cast h3
        have h6 : m < (1 : ℤ) := by exact_mod_cast h4
        obtain rfl : m = 0 := by omega
        exact Prod.ext (by simpa using h₁.symm) h₂)
      (fun y _ => he.bijective_mfderiv y) ⟨⟨by linarith, by linarith⟩, trivial⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A quarter of a period to either side of `x₀`, at all heights: a band is injective there. -/
lemma injOn_box (he : IsAnnularBand I e) (x₀ : ℝ) :
    InjOn e (Ioo (x₀ - 1 / 4) (x₀ + 1 / 4) ×ˢ (univ : Set ℝ)) := fun p hp p' hp' h => by
  obtain ⟨h₂, m, h₁⟩ := he.injective_mod p p' h
  have hp1 := hp.1
  have hp1' := hp'.1
  simp only [mem_Ioo] at hp1 hp1'
  have h3 : -1 < (m : ℝ) := by linarith
  have h4 : (m : ℝ) < 1 := by linarith
  have h5 : (-1 : ℤ) < m := by exact_mod_cast h3
  have h6 : m < (1 : ℤ) := by exact_mod_cast h4
  obtain rfl : m = 0 := by omega
  exact Prod.ext (by simpa using h₁.symm) h₂

/-- Near a point of a band, a map moving the band's points along it changes the value of a path by
the increment of the values of the tracks. -/
theorem value_map_of_range_subset (hΦ : IsPathCharacter Φ) (he : IsAnnularBand I e)
    (hQ : range e ⊆ Q)
    {δ : ℝ → ℝ} (hδ : Continuous δ) (f : C(Q, Q))
    (hf : ∀ q, f (point hQ q) = point hQ (q.1 + δ q.2, q.2)) (D : Q → G)
    (hD : ∀ q, D (point hQ q) = Φ (mk (track he hQ δ q))) (x₀ : ℝ) {a b : Q} (p : Path a b)
    (hp : range p ⊆ Subtype.val ⁻¹' (e '' (Ioo (x₀ - 1 / 4) (x₀ + 1 / 4) ×ˢ univ))) :
    Φ (mk p) * D b = D a * Φ (mk (p.map f.continuous)) := by
  set U : Set (ℝ × ℝ) := Ioo (x₀ - 1 / 4) (x₀ + 1 / 4) ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  let g : U → M := U.domRestrict e
  have hg : Topology.IsOpenEmbedding g :=
    .of_continuous_injective_isOpenMap (he.contMDiff.continuous.comp continuous_subtype_val)
      (injOn_box he x₀).injective ((isOpenMap_band he).comp hU.isOpenMap_subtype_val)
  have hmem : ∀ s : unitInterval, (p s : M) ∈ range g := fun s => by
    obtain ⟨q, hq, he'⟩ := hp ⟨s, rfl⟩
    exact ⟨⟨q, hq⟩, he'⟩
  let l : C(unitInterval, ℝ × ℝ) :=
    ⟨fun s => (hg.isEmbedding.toHomeomorph.symm ⟨(p s : M), hmem s⟩ : ℝ × ℝ),
      continuous_subtype_val.comp (hg.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp p.continuous).subtype_mk _))⟩
  have hl : ∀ s, point hQ (l s) = p s := fun s => Subtype.ext (congrArg (fun z : range g => (z : M))
    (hg.isEmbedding.toHomeomorph.apply_symm_apply ⟨(p s : M), hmem s⟩))
  let F : C(unitInterval × unitInterval, Q) :=
    ⟨fun z => point hQ ((l z.2).1 + z.1 * δ (l z.2).2, (l z.2).2),
      (continuous_point he hQ).comp (by fun_prop)⟩
  have h0 : point hQ (l 0) = a := (hl 0).trans p.source
  have h1 : point hQ (l 1) = b := (hl 1).trans p.target
  have h0' : point hQ ((l 0).1 + δ (l 0).2, (l 0).2) = f a := (hf _).symm.trans (congrArg f h0)
  have h1' : point hQ ((l 1).1 + δ (l 1).2, (l 1).2) = f b := (hf _).symm.trans (congrArg f h1)
  have h := hΦ.value_square F p (p.map f.continuous)
    ((track he hQ δ (l 0)).cast h0.symm h0'.symm) ((track he hQ δ (l 1)).cast h1.symm h1'.symm)
    (fun s => by simp [F, hl]) (fun s => by simp [F, ← hl, hf]) (fun t => rfl) (fun t => rfl)
  rw [pathValue_congr (Φ := Φ) ((track he hQ δ (l 0)).cast h0.symm h0'.symm)
      (track he hQ δ (l 0)) fun _ => rfl,
    pathValue_congr (Φ := Φ) ((track he hQ δ (l 1)).cast h1.symm h1'.symm)
      (track he hQ δ (l 1)) fun _ => rfl, ← hD, ← hD, h0, h1] at h
  exact h

end Canon.Band

end
