/-
The wall itinerary of a cut curve which is a cyclic sequence of arcs in pairs of pants.
-/
import Canon.Lemmas.Surface.IdealRealization.PantsItinerary
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# The wall itinerary of a curve cut into arcs

Let `T` be a triangulation of a surface by a pants pattern `Q`, `lam` its restriction to the
complement of the vertices, and let a cut closed curve of `lam` be a cyclic sequence of arcs:
the arc `κ` starts at the cut index `J κ` on the loop at the port `iw κ` of the pair of pants
`pw κ`, runs through the faces `Surface.PantsPattern.arcFace` of this pair of pants, and ends
on the loop at another port `nw κ`, where the next arc starts.  Then the starts of the arcs
are a wall itinerary (`Surface.IsWallItinerary`) of the curve for the pants curves: the curve
crosses the curve `Q.curve (pw κ) (iw κ)` at the time `t (J κ)`, into the pair of pants `pw κ`.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.exists_faceMap_eq_of_mem_Icc`: a point of a cut
  curve between two cut times lies in the face of a piece between them.
* `Surface.IdealTriangulation.IsCutStructure.isWallItinerary_of_arcs`: the wall itinerary of a
  cut curve which is a cyclic sequence of arcs.
* `Surface.IdealTriangulation.IsCutStructure.exists_faceMap_eq_of_arcs`: the points of an arc
  lie in the faces of its pair of pants.
-/

open scoped Manifold ContDiff Topology
open Set Sum TopologicalSpace

noncomputable section

namespace Surface

namespace IdealTriangulation

/-- A point of a cut closed curve between two cut times lies in the face of a piece between
them: it is the image of the point of the lift of this piece. -/
theorem IsCutStructure.exists_faceMap_eq_of_mem_Icc {S : Type*} [TopologicalSpace S]
    {F E : Type*} {lam : IdealTriangulation S F E} {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} (h : lam.IsCutStructure γ m t f a b y)
    {j₁ j₂ : ℤ} (hj : j₁ < j₂) {u : ℝ} (hu : u ∈ Icc (t j₁) (t j₂)) :
    ∃ j, j₁ ≤ j ∧ j < j₂ ∧ ∃ hy : y j u ∈ idealTriangle, lam.faceMap (f j) ⟨y j u, hy⟩ = γ u := by
  rcases hu.2.eq_or_lt with heq | hlt
  · refine ⟨j₂ - 1, by omega, by omega, h.lift (j₂ - 1) u ⟨?_, ?_⟩⟩
    · rw [heq]
      exact (h.strictMono (by omega)).le
    · rw [heq, sub_add_cancel]
  · obtain ⟨j, hj', -⟩ := existsUnique_mem_Ico_of_add h.pos h.strictMono h.t_add u
    have h1 : j < j₂ := h.strictMono.lt_iff_lt.1 (lt_of_le_of_lt hj'.1 hlt)
    have h2 : j₁ < j + 1 := h.strictMono.lt_iff_lt.1 (lt_of_le_of_lt hu.1 hj'.2)
    exact ⟨j, by omega, h1, h.lift j u ⟨hj'.1, hj'.2.le⟩⟩

variable {P Γ : Type*} {S : Type*} [TopologicalSpace S] {V : Set S}
  {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {Q : PantsPattern P Γ} {γ : ℝ → U} {m : ℕ} {t : ℤ → ℝ}
  {f : ℤ → P × (Bool ⊕ Fin 3)} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- **The wall itinerary of a curve cut into arcs.**  A cut curve which is a cyclic sequence of
arcs crosses the pants curves at the starts of its arcs: the arc `κ` starts on the curve at the
port `iw κ` of the pair of pants `pw κ`, into which the curve crosses. -/
theorem IsCutStructure.isWallItinerary_of_arcs [DecidableEq Γ]
    (h : lam.IsCutStructure γ m t f a b y) (hside : lam.side = T.side)
    (hface : ∀ g (x : idealTriangle), (lam.faceMap g x : S) = T.faceMap g (toSimplex x))
    (hT : T.side = Q.side) {μ s : Γ → S → ℝ}
    (hμ : ∀ c g x, μ c (T.faceMap g x) = ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hs : ∀ c g x, 1 / 2 < μ c (T.faceMap g x) → s c (T.faceMap g x) =
      (if Q.colour g.1 then -1 else 1) * (1 - μ c (T.faceMap g x)))
    {mw : ℕ} {J : ℤ → ℤ} {pw : ℤ → P} {iw nw : ℤ → Fin 3} {rw sw : ℤ → ℕ}
    (hJ : ∀ κ, J (κ + mw) = J κ + m) (hpw : ∀ κ, pw (κ + mw) = pw κ)
    (hiw : ∀ κ, iw (κ + mw) = iw κ)
    (hJs : ∀ κ, J (κ + 1) = J κ + (4 * rw κ + 4 * sw κ + 3 : ℕ)) (ha : ∀ κ, a (J κ) = 1)
    (hf : ∀ κ (l : ℕ), l < 4 * rw κ + 4 * sw κ + 3 →
      f (J κ + l) = PantsPattern.arcFace (pw κ) (iw κ) (nw κ) (rw κ) l)
    (hne : ∀ κ, nw κ ≠ iw κ)
    (hcurve : ∀ κ, Q.curve (pw (κ + 1)) (iw (κ + 1)) = Q.curve (pw κ) (nw κ))
    (hall : ∀ j, (lam.side (f j) (a j)).isLeft → ∃ κ, J κ = j) :
    IsWallItinerary (fun c => {z | μ c z = 1}) s (fun u => (γ u : S)) mw (fun κ => t (J κ))
      (fun κ => Q.curve (pw κ) (iw κ)) (fun κ => !Q.colour (pw κ)) := by
  have hlam : lam.side = Q.side := hside.trans hT
  have hμ' : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0 := fun c g x => by
    rw [hface, hμ]
    rfl
  have hs' : ∀ c g (x : idealTriangle), 1 / 2 < μ c (lam.faceMap g x : S) →
      s c (lam.faceMap g x : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g x : S)) := fun c g x => by
    rw [hface]
    exact hs c g (toSimplex x)
  -- the face and the side at the start of an arc
  have hf0 : ∀ κ, f (J κ) = (pw κ, inr (iw κ)) := fun κ => by
    have h1 := hf κ 0 (by omega)
    rwa [Nat.cast_zero, add_zero, PantsPattern.arcFace_zero_right] at h1
  have hstart : ∀ κ, lam.side (f (J κ)) (a (J κ)) = inl (Q.curve (pw κ) (iw κ)) := fun κ => by
    rw [hlam, hf0, ha]
    rfl
  have hJmono : StrictMono J := strictMono_int_of_lt_succ fun κ => by
    rw [hJs]
    have : (0 : ℤ) < (4 * rw κ + 4 * sw κ + 3 : ℕ) := by exact_mod_cast Nat.succ_pos _
    omega
  have hmem : ∀ κ, (γ (t (J κ)) : S) ∈ {z | μ (Q.curve (pw κ) (iw κ)) z = 1} := fun κ =>
    (h.mass_eq_one_iff hlam hμ' _ ⟨le_rfl, h.strictMono (lt_add_one _)⟩).2 ⟨rfl, hstart κ⟩
  refine ⟨fun κ κ' hκ => h.strictMono (hJmono hκ), fun κ => ?_, fun κ => ?_, fun κ => ?_,
    fun x => ?_, hmem, fun κ => ?_, fun κ => ?_, fun κ hκ => ?_⟩
  · rw [hJ, h.t_add]
  · rw [hpw, hiw]
  · rw [hpw]
  · constructor
    · intro hx
      obtain ⟨c, hc⟩ := mem_iUnion.1 hx
      obtain ⟨j, hj, -⟩ := existsUnique_mem_Ico_of_add h.pos h.strictMono h.t_add x
      obtain ⟨rfl, hj'⟩ := (h.mass_eq_one_iff hlam hμ' c hj).1 hc
      obtain ⟨κ, rfl⟩ := hall j (by rw [hj']; rfl)
      exact ⟨κ, rfl⟩
    · rintro ⟨κ, rfl⟩
      exact mem_iUnion.2 ⟨_, hmem κ⟩
  · have hb : lam.side (f (J κ - 1)) (b (J κ - 1)) = inl (Q.curve (pw κ) (iw κ)) := by
      have h1 := h.side_eq (J κ - 1)
      rw [sub_add_cancel] at h1
      rw [h1, hstart κ]
    have hne' := h.side_ne (J κ - 1)
    rw [sub_add_cancel] at hne'
    have hc : Q.colour (f (J κ - 1)).1 ≠ Q.colour (f (J κ)).1 :=
      PantsPattern.colour_ne_of_side_eq_inl (by rw [← hlam]; exact hb)
        (by rw [← hlam]; exact hstart κ) hne'
    rw [hf0] at hc
    have hev := h.eventually_pos_iff_left hlam hμ' hs' hb
    rw [sub_add_cancel] at hev
    filter_upwards [hev] with x hx
    rw [hx]
    exact (by decide : ∀ u v : Bool, u ≠ v → (u = false ↔ (!v) = false)) _ _ hc
  · have hev := h.eventually_pos_iff_right hlam hμ' hs' (hstart κ)
    rw [hf0] at hev
    filter_upwards [hev] with x hx
    rw [hx]
    cases Q.colour (pw κ) <;> simp
  · rw [hcurve] at hκ
    exact absurd (Q.curve_injective rfl hκ).2 (hne κ)

/-- The points of an arc of a cut curve lie in the faces of the pair of pants of the arc. -/
theorem IsCutStructure.exists_faceMap_eq_of_arcs (h : lam.IsCutStructure γ m t f a b y)
    {J : ℤ → ℤ} {pw : ℤ → P} {iw nw : ℤ → Fin 3} {rw sw : ℤ → ℕ}
    (hJs : ∀ κ, J (κ + 1) = J κ + (4 * rw κ + 4 * sw κ + 3 : ℕ))
    (hf : ∀ κ (l : ℕ), l < 4 * rw κ + 4 * sw κ + 3 →
      f (J κ + l) = PantsPattern.arcFace (pw κ) (iw κ) (nw κ) (rw κ) l)
    (κ : ℤ) {u : ℝ} (hu : u ∈ Icc (t (J κ)) (t (J (κ + 1)))) :
    ∃ (g : Bool ⊕ Fin 3) (z : idealTriangle), lam.faceMap (pw κ, g) z = γ u := by
  have hpos : (0 : ℤ) < (4 * rw κ + 4 * sw κ + 3 : ℕ) := by exact_mod_cast Nat.succ_pos _
  obtain ⟨j, hj1, hj2, hy, hγ⟩ := h.exists_faceMap_eq_of_mem_Icc (by rw [hJs]; omega) hu
  rw [hJs] at hj2
  have hl : J κ + ((j - J κ).toNat : ℤ) = j := by
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  have hfj := hf κ (j - J κ).toNat (by omega)
  rw [hl] at hfj
  refine ⟨(PantsPattern.arcFace (pw κ) (iw κ) (nw κ) (rw κ) (j - J κ).toNat).2, ⟨y j u, hy⟩, ?_⟩
  rw [← hγ, hfj]
  congr 1
  exact Prod.ext (PantsPattern.arcFace_fst _ _ _ _ _).symm rfl

end IdealTriangulation

end Surface
