/-
The twists of a triangular curve system on a surface with a pants decomposition depend only on
its homotopy class.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Surface.IdealRealization.PantsArcItinerary
import Canon.Lemmas.Surface.IdealRealization.PantsSeams
import Canon.Lemmas.Surface.IdealRealization.PantsTwist
import Canon.Lemmas.Surface.IdealRealization.PantsWalls
import Canon.Lemmas.Surface.IdealRealization.SeamCount
import Canon.Lemmas.Surface.PantsPattern.ArcDecomposition
import Canon.Lemmas.Surface.PantsPattern.TwistSum
import Canon.Lemmas.Surface.VertexSlide.CutSystem

/-!
# The twists of triangular curve systems on a surface with a pants decomposition

Let `T` be a triangulation of a closed surface `S` by a pattern `Q` of pairs of pants and `lam`
its restriction to the complement of the vertices.  A normal curve system of `lam` whose corner
numbers `x` lie in the cone, are positive on the loops and satisfy the triangle inequalities in
every pair of pants, is cut by the pants curves into arcs: an arc crosses a pair of pants from
one port to another, turning `r` times around the curve at its first port and `s` times
backwards around the curve at its last port (`Surface.PantsPattern.arcFace`).  The *twist* of
the system at a pants curve is the front corner number at the port of the curve in its pair of
pants of the colour `false` minus the one in its pair of pants of the colour `true`.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.segOn_seam_arc`: the crossing cocycle of the seam
  wall at a port of an arc, towards the port which the arc does not use, counts the turns of
  the arc at this port.
* `Surface.IdealTriangulation.IsCutStructure.turns_sub_eq_of_loopHomotopic`: two cut curves
  made of arcs which are freely homotopic in the surface cross the pants curves at
  corresponding ports, and at corresponding crossings the number of turns of the arc after the
  crossing minus the number of backward turns of the arc before it is the same.
* `Surface.IdealTriangulation.IsNormalSystem.twist_eq_of_equiv_loopHomotopic`: two such curve
  systems whose curves correspond bijectively, each curve being freely homotopic in the
  surface to its partner run forwards or backwards, have the same twist at every pants curve.

## Route

At a crossing of a pants curve `c`, between the pair of pants before it and the pair of pants
after it, take in each of the two the front arc from the port of `c` to the port which the arc
of the curve there does not use, continued a little through its two ends
(`Surface.PuncturedIdealTriangulation.exists_seamWalls`), and the cocycles which count the
crossings of these two seams (`Separation.exists_crossing_cocycle_on`).  The two seams agree in
the collar of `c`, and each misses the collar of the curve at the far end of its arc; so the
product of the values of the two cocycles on the arc before and on the arc after the crossing
is the same for two freely homotopic curves
(`Surface.PuncturedIdealTriangulation.exists_int_forall_segOn_mul_segOn_eq_of_loopHomotopic`).
These values are minus the number of backward turns of the arc before the crossing and the
number of turns of the arc after it (`Surface.IdealTriangulation.IsCutStructure.segOn_seam_eq`),
and the twist of a system at `c` is the sum, over its crossings of `c`, of these differences
with the sign of the direction of the crossing
(`Surface.IdealTriangulation.IsCutCurveOf.sum_Ico_turns_sub_eq`).
-/

open Set VanKampen
open scoped Manifold ContDiff

namespace Surface

open IdealRealization

namespace IdealTriangulation

section Crossing

variable {P Γ : Type*} [DecidableEq Γ] {S : Type*} [TopologicalSpace S] {V : Set S}
  {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {U : TopologicalSpace.Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {Q : PantsPattern P Γ} {μ : Γ → S → ℝ} {γ γ' : ℝ → U} {m m' : ℕ} {t t' : ℤ → ℝ}
  {f f' : ℤ → P × (Bool ⊕ Fin 3)} {a a' b b' : ℤ → Fin 3} {y y' : ℤ → ℝ → Fin 3 → ℝ}
  {mw mw' : ℕ} {J J' : ℤ → ℤ} {pw pw' : ℤ → P} {iw iw' nw nw' : ℤ → Fin 3}
  {rw rw' sw sw' : ℤ → ℕ}

/-- The points of an arc of a cut curve lie in its pair of pants with the collars. -/
theorem IsCutStructure.mem_pantsCollar_of_mem_Icc (h : lam.IsCutStructure γ m t f a b y)
    (hface : ∀ g (x : idealTriangle), (lam.faceMap g x : S) = T.faceMap g (toSimplex x))
    (hμ : ∀ c g x, μ c (T.faceMap g x) = ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hJs : ∀ κ, J (κ + 1) = J κ + (4 * rw κ + 4 * sw κ + 3 : ℕ))
    (hf : ∀ κ (l : ℕ), l < 4 * rw κ + 4 * sw κ + 3 →
      f (J κ + l) = PantsPattern.arcFace (pw κ) (iw κ) (nw κ) (rw κ) l)
    (κ : ℤ) {p : P} (hp : pw κ = p) {u : ℝ} (hu : u ∈ Icc (t (J κ)) (t (J (κ + 1)))) :
    (γ u : S) ∈ T.pantsCollar Q μ p := by
  subst hp
  obtain ⟨g, z, hz⟩ := h.exists_faceMap_eq_of_arcs hJs hf κ hu
  rw [← hz, hface]
  exact T.faceMap_mem_pantsCollar hμ _ _ _

/-- The value on an arc of a cut curve of the crossing cocycle of a seam wall of its pair of
pants, at a port of the arc, towards the port which the arc does not use: the number of turns
of the arc if the port is its first one, minus the number of its backward turns if it is its
last one. -/
theorem IsCutStructure.segOn_seam_arc (h : lam.IsCutStructure γ m t f a b y)
    (hside : lam.side = T.side)
    (hface : ∀ g (x : idealTriangle), (lam.faceMap g x : S) = T.faceMap g (toSimplex x))
    (hT : T.side = Q.side)
    (hμ : ∀ c g x, μ c (T.faceMap g x) = ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hJs : ∀ κ, J (κ + 1) = J κ + (4 * rw κ + 4 * sw κ + 3 : ℕ)) (ha : ∀ κ, a (J κ) = 1)
    (hf : ∀ κ (l : ℕ), l < 4 * rw κ + 4 * sw κ + 3 →
      f (J κ + l) = PantsPattern.arcFace (pw κ) (iw κ) (nw κ) (rw κ) l)
    (κ : ℤ) {p : P} {i₀ n₀ : Fin 3} (hp : pw κ = p) (hi₀ : iw κ = i₀) (hn₀ : nw κ = n₀)
    {i k : Fin 3} {L N : Set S} {σ : S → ℝ} (hN : IsOpen N)
    (hσ : ∀ z ∈ N, σ z = 0 ↔ z ∈ L) (hLN : L ∩ T.pantsCollar Q μ p ⊆ N)
    (hLf : ∀ (g : Bool ⊕ Fin 3) (x : stdSimplex ℝ (Fin 3)), (∀ l, (x : Fin 3 → ℝ) l ≠ 1) →
      (T.faceMap (p, g) x ∈ L ↔
        ∃ l, Q.side (p, g) l = PuncturedIdealTriangulation.frontArc p i k ∧
          (x : Fin 3 → ℝ) (l + 2) = 0))
    (hfront : ∀ (l : Fin 3) (x : stdSimplex ℝ (Fin 3)),
      Q.side (p, .inl false) l = PuncturedIdealTriangulation.frontArc p i k →
      T.faceMap (p, .inl false) x ∈ N → (x : Fin 3 → ℝ) (l + 2) < 1 / 2 →
      if k = i + 2 then 0 ≤ σ (T.faceMap (p, .inl false) x)
      else σ (T.faceMap (p, .inl false) x) ≤ 0)
    (hhole : ∀ (j l : Fin 3) (x : stdSimplex ℝ (Fin 3)),
      Q.side (p, .inr j) l = PuncturedIdealTriangulation.frontArc p i k →
      T.faceMap (p, .inr j) x ∈ N → (x : Fin 3 → ℝ) (l + 2) < 1 / 2 →
      if k = i + 2 then σ (T.faceMap (p, .inr j) x) ≤ 0
      else 0 ≤ σ (T.faceMap (p, .inr j) x))
    {Θ : ∀ a b : S, Path a b → Multiplicative ℤ}
    (hΘ : IsCocycleOn (T.pantsCollar Q μ p) Θ)
    (hΘL : ∀ {a b : S} (q : Path a b), (∀ u, q u ∈ T.pantsCollar Q μ p) →
      (∀ u, q u ∉ L) → Θ _ _ q = 1)
    (hΘN : ∀ {a b : S} (q : Path a b), (∀ u, q u ∈ T.pantsCollar Q μ p) →
      (∀ u, q u ∈ N) →
      Θ _ _ q = Multiplicative.ofAdd ((if σ b < 0 then 0 else 1) - if σ a < 0 then 0 else 1 : ℤ))
    (hne₀ : n₀ ≠ i₀) (hki : k ≠ i₀) (hkn : k ≠ n₀) (hi : i = i₀ ∨ i = n₀) :
    segOn Θ (fun u => (γ u : S)) (t (J κ)) (t (J (κ + 1))) =
      Multiplicative.ofAdd (if i = i₀ then (rw κ : ℤ) else -sw κ) := by
  subst hp hi₀ hn₀
  have hlam : lam.side = Q.side := hside.trans hT
  have hstart : ∀ κ, (lam.side (f (J κ)) (a (J κ))).isLeft := fun κ => by
    have h0 := hf κ 0 (by omega)
    rw [Nat.cast_zero, add_zero, PantsPattern.arcFace_zero_right] at h0
    rw [h0, ha κ, hlam]
    rfl
  rw [hJs κ]
  refine h.segOn_seam_eq hside hface hT (T.faceMap_mem_pantsCollar hμ (pw κ)) hN hσ hLN hLf
    hfront hhole hΘ hΘL hΘN (hf κ) (hstart κ) ?_ hne₀ hki hkn hi
  have h1 := h.side_eq (J κ + (4 * rw κ + 4 * sw κ + 2 : ℕ))
  have e : J κ + (4 * rw κ + 4 * sw κ + 2 : ℕ) + 1 = J (κ + 1) := by
    rw [hJs κ]
    push_cast
    ring
  rw [e] at h1
  rw [h1]
  exact hstart (κ + 1)

variable [Finite Γ] [T2Space S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]

/-- **Homotopic curves have the same twist terms.**  Two cut curves of a surface triangulated
by a pants pattern, each a cyclic sequence of arcs, which are freely homotopic in the surface:
their crossings of the pants curves correspond, in order, and at corresponding crossings the
number of turns of the arc after the crossing minus the number of backward turns of the arc
before it is the same. -/
theorem IsCutStructure.turns_sub_eq_of_loopHomotopic (hX : SemilocallySimplyConnected S)
    (h : lam.IsCutStructure γ m t f a b y) (h' : lam.IsCutStructure γ' m' t' f' a' b' y')
    (hside : lam.side = T.side)
    (hface : ∀ g (x : idealTriangle), (lam.faceMap g x : S) = T.faceMap g (toSimplex x))
    (hT : T.side = Q.side)
    (hω : ∀ i, ∃ w : Γ → ℤ, w i ≠ 0 ∧
      ∀ p, w (Q.curve p 0) + w (Q.curve p 1) + w (Q.curve p 2) = 0)
    (hH : LoopHomotopic (fun u => (γ u : S)) fun u => (γ' u : S))
    (hJ : ∀ κ, J (κ + mw) = J κ + m) (hpw : ∀ κ, pw (κ + mw) = pw κ)
    (hiw : ∀ κ, iw (κ + mw) = iw κ)
    (hJs : ∀ κ, J (κ + 1) = J κ + (4 * rw κ + 4 * sw κ + 3 : ℕ)) (ha : ∀ κ, a (J κ) = 1)
    (hf : ∀ κ (l : ℕ), l < 4 * rw κ + 4 * sw κ + 3 →
      f (J κ + l) = PantsPattern.arcFace (pw κ) (iw κ) (nw κ) (rw κ) l)
    (hne : ∀ κ, nw κ ≠ iw κ)
    (hcurve : ∀ κ, Q.curve (pw (κ + 1)) (iw (κ + 1)) = Q.curve (pw κ) (nw κ))
    (hcol : ∀ κ, Q.colour (pw (κ + 1)) = !Q.colour (pw κ))
    (hall : ∀ j, (lam.side (f j) (a j)).isLeft → ∃ κ, J κ = j)
    (hJ' : ∀ κ, J' (κ + mw') = J' κ + m') (hpw' : ∀ κ, pw' (κ + mw') = pw' κ)
    (hiw' : ∀ κ, iw' (κ + mw') = iw' κ)
    (hJs' : ∀ κ, J' (κ + 1) = J' κ + (4 * rw' κ + 4 * sw' κ + 3 : ℕ))
    (ha' : ∀ κ, a' (J' κ) = 1)
    (hf' : ∀ κ (l : ℕ), l < 4 * rw' κ + 4 * sw' κ + 3 →
      f' (J' κ + l) = PantsPattern.arcFace (pw' κ) (iw' κ) (nw' κ) (rw' κ) l)
    (hne' : ∀ κ, nw' κ ≠ iw' κ)
    (hcurve' : ∀ κ, Q.curve (pw' (κ + 1)) (iw' (κ + 1)) = Q.curve (pw' κ) (nw' κ))
    (hall' : ∀ j, (lam.side (f' j) (a' j)).isLeft → ∃ κ, J' κ = j) :
    mw' = mw ∧ ∃ k₀ : ℤ, ∀ κ, pw' (κ + k₀) = pw κ ∧ iw' (κ + k₀) = iw κ ∧
      (rw' (κ + k₀) : ℤ) - sw' (κ + k₀ - 1) = (rw κ : ℤ) - sw (κ - 1) := by
  classical
  obtain ⟨μ, s, hμ, hs, hWall⟩ := T.exists_pantsWalls Q hT
  obtain ⟨L, N, σ, hseam⟩ := T.exists_seamWalls Q hT hμ
  have hYo : ∀ p, IsOpen (T.pantsCollar Q μ p) := fun p =>
    (T.isOpen_pantsInterior Q hT hμ p).union (isOpen_iUnion fun j => hWall.isOpen _)
  -- the itineraries
  have hI := h.isWallItinerary_of_arcs hside hface hT hμ hs hJ hpw hiw hJs ha hf hne hcurve hall
  have hI' := h'.isWallItinerary_of_arcs hside hface hT hμ hs hJ' hpw' hiw' hJs' ha' hf' hne'
    hcurve' hall'
  have hnej : ∀ κ, Q.curve (pw (κ + 1)) (iw (κ + 1)) ≠ Q.curve (pw κ) (iw κ) := fun κ hκ => by
    rw [hcurve] at hκ
    exact hne κ (Q.curve_injective rfl hκ).2
  have hnej' : ∀ κ, Q.curve (pw' (κ + 1)) (iw' (κ + 1)) ≠ Q.curve (pw' κ) (iw' κ) :=
    fun κ hκ => by
      rw [hcurve'] at hκ
      exact hne' κ (Q.curve_injective rfl hκ).2
  obtain ⟨hm, k₀, hk₀⟩ := T.exists_int_forall_segOn_mul_segOn_eq_of_loopHomotopic
    (A := Multiplicative ℤ) hX Q hT hμ hWall hω hH hI hI' hnej hnej'
  refine ⟨hm, k₀, ?_⟩
  -- corresponding crossings are at the same ports
  have hport : ∀ κ, pw' (κ + k₀) = pw κ ∧ iw' (κ + k₀) = iw κ := fun κ => by
    obtain ⟨h1, h2, -⟩ := hk₀ κ
    have hcolr : Q.colour (pw' (κ + k₀)) = Q.colour (pw κ) := by simpa using h2
    exact Q.curve_injective hcolr h1
  have hnw : ∀ κ, nw' (κ + k₀) = nw κ := fun κ => by
    have h1 := hcurve' (κ + k₀)
    have e : κ + k₀ + 1 = κ + 1 + k₀ := by ring
    rw [e, (hport (κ + 1)).1, (hport (κ + 1)).2, (hport κ).1, hcurve κ] at h1
    exact (Q.curve_injective rfl h1).2.symm
  have hthird : ∀ i n : Fin 3, n ≠ i → -(i + n) ≠ i ∧ -(i + n) ≠ n := by decide
  intro κ
  refine ⟨(hport κ).1, (hport κ).2, ?_⟩
  obtain ⟨-, -, hmain⟩ := hk₀ κ
  -- the pairs of pants and the ports before and after the crossing
  have e1 : κ - 1 + 1 = κ := by ring
  have e2 : κ + k₀ - 1 = κ - 1 + k₀ := by ring
  have e3 : κ - 1 + k₀ + 1 = κ + k₀ := by ring
  have hcur : Q.curve (pw κ) (iw κ) = Q.curve (pw (κ - 1)) (nw (κ - 1)) := by
    have := hcurve (κ - 1)
    rwa [e1] at this
  have hcolne : Q.colour (pw κ) ≠ Q.colour (pw (κ - 1)) := by
    have := hcol (κ - 1)
    rw [e1] at this
    rw [this]
    cases Q.colour (pw (κ - 1)) <;> simp
  obtain ⟨hk₁i, hk₁n⟩ := hthird (iw (κ - 1)) (nw (κ - 1)) (hne (κ - 1))
  obtain ⟨hk₂i, hk₂n⟩ := hthird (iw κ) (nw κ) (hne κ)
  -- the two seam walls and their cocycles
  obtain ⟨hL₂, hN₂, hσ₂c, hσ₂, hLN₂, hLf₂, hfr₂, hho₂, hdis₂, -, -⟩ :=
    hseam (pw κ) (pw (κ - 1)) (iw κ) (-(iw κ + nw κ)) (nw (κ - 1))
      (-(iw (κ - 1) + nw (κ - 1))) hk₂i hk₁n hcolne.symm hcur.symm
  obtain ⟨hL₁, hN₁, hσ₁c, hσ₁, hLN₁, hLf₁, hfr₁, hho₁, hdis₁, hagL, hagσ⟩ :=
    hseam (pw (κ - 1)) (pw κ) (nw (κ - 1)) (-(iw (κ - 1) + nw (κ - 1))) (iw κ)
      (-(iw κ + nw κ)) hk₁n hk₂i hcolne hcur
  obtain ⟨Θ₂, hΘ₂, hΘ₂L, hΘ₂N⟩ := Separation.exists_crossing_cocycle_on (hYo (pw κ)) hL₂ hN₂
    hLN₂ (hσ₂c.mono inter_subset_left) fun x hx => hσ₂ x hx.1
  obtain ⟨Θ₁, hΘ₁, hΘ₁L, hΘ₁N⟩ := Separation.exists_crossing_cocycle_on (hYo (pw (κ - 1))) hL₁
    hN₁ hLN₁ (hσ₁c.mono inter_subset_left) fun x hx => hσ₁ x hx.1
  -- a pants curve lies in its collar
  have hcollar : ∀ d {z : S}, μ d z = 1 → z ∈ {z : S | 1 / 2 < μ d z} := fun d z hz => by
    show 1 / 2 < μ d z
    rw [hz]
    norm_num
  have key := hmain (pw (κ - 1)) (pw κ) Θ₁ Θ₂ hΘ₁ hΘ₂
    (fun q hq => hΘ₁L q
      (fun u => PuncturedIdealTriangulation.setOf_lt_subset_pantsCollar (iw (κ - 1))
        (hcollar _ (hq u)))
      fun u hu => (hdis₁ (Q.curve (pw (κ - 1)) (iw (κ - 1)))
        (fun h => hne (κ - 1) (Q.curve_injective rfl h).2.symm)
        (fun h => hk₁i (Q.curve_injective rfl h).2.symm)).le_bot ⟨hu, hcollar _ (hq u)⟩)
    (fun q hq => hΘ₂L q
      (fun u => PuncturedIdealTriangulation.setOf_lt_subset_pantsCollar (nw κ)
        (by rw [← hcurve κ]; exact hcollar _ (hq u)))
      fun u hu => (hdis₂ (Q.curve (pw κ) (nw κ))
        (fun h => hne κ (Q.curve_injective rfl h).2)
        (fun h => hk₂n (Q.curve_injective rfl h).2.symm)).le_bot
          ⟨hu, by rw [← hcurve κ]; exact hcollar _ (hq u)⟩)
    (fun q hq => Separation.crossing_cocycle_eq_of_forall_mem
      (V := {z | 1 / 2 < μ (Q.curve (pw κ) (iw κ)) z})
      (by rw [hcur]; exact PuncturedIdealTriangulation.setOf_lt_subset_pantsCollar (nw (κ - 1)))
      (PuncturedIdealTriangulation.setOf_lt_subset_pantsCollar (iw κ)) hL₁
      (by rw [hcur]; exact hagL) (hN₁.inter hN₂) inter_subset_left inter_subset_right
      (fun z hz => ⟨hLN₁ ⟨hz.1, by
          rw [hcur] at hz
          exact PuncturedIdealTriangulation.setOf_lt_subset_pantsCollar (nw (κ - 1)) hz.2⟩,
        hLN₂ ⟨by
          have hz' := hz
          rw [hcur, hagL] at hz'
          exact hz'.1, PuncturedIdealTriangulation.setOf_lt_subset_pantsCollar (iw κ) hz.2⟩⟩)
      (fun z hz => hagσ z hz.1 (by rw [← hcur]; exact hz.2)) hΘ₁ hΘ₂ hΘ₁L hΘ₂L hΘ₁N hΘ₂N q
      fun u => hcollar _ (hq u))
    (fun u hu => h.mem_pantsCollar_of_mem_Icc hface hμ hJs hf (κ - 1) rfl (by rwa [e1]))
    (fun u hu => h.mem_pantsCollar_of_mem_Icc hface hμ hJs hf κ rfl hu)
    (fun u hu => h'.mem_pantsCollar_of_mem_Icc hface hμ hJs' hf' (κ - 1 + k₀)
      (hport (κ - 1)).1 (by rw [e3, ← e2]; exact hu))
    (fun u hu => h'.mem_pantsCollar_of_mem_Icc hface hμ hJs' hf' (κ + k₀) (hport κ).1 hu)
  -- the values of the cocycles on the four arcs
  have E₂ := h.segOn_seam_arc hside hface hT hμ hJs ha hf κ rfl rfl rfl hN₂ hσ₂ hLN₂ hLf₂ hfr₂
    hho₂ hΘ₂ hΘ₂L hΘ₂N (hne κ) hk₂i hk₂n (Or.inl rfl)
  have E₁ := h.segOn_seam_arc hside hface hT hμ hJs ha hf (κ - 1) rfl rfl rfl hN₁ hσ₁ hLN₁ hLf₁
    hfr₁ hho₁ hΘ₁ hΘ₁L hΘ₁N (hne (κ - 1)) hk₁i hk₁n (Or.inr rfl)
  have E₂' := h'.segOn_seam_arc hside hface hT hμ hJs' ha' hf' (κ + k₀) (hport κ).1 (hport κ).2
    (hnw κ) hN₂ hσ₂ hLN₂ hLf₂ hfr₂ hho₂ hΘ₂ hΘ₂L hΘ₂N (hne κ) hk₂i hk₂n (Or.inl rfl)
  have E₁' := h'.segOn_seam_arc hside hface hT hμ hJs' ha' hf' (κ - 1 + k₀) (hport (κ - 1)).1
    (hport (κ - 1)).2 (hnw (κ - 1)) hN₁ hσ₁ hLN₁ hLf₁ hfr₁ hho₁ hΘ₁ hΘ₁L hΘ₁N (hne (κ - 1)) hk₁i
    hk₁n (Or.inr rfl)
  rw [e1] at E₁
  rw [e3, ← e2] at E₁'
  rw [if_pos rfl] at E₂ E₂'
  rw [if_neg (hne (κ - 1))] at E₁ E₁'
  rw [E₁, E₂, E₁', E₂', ← ofAdd_add, ← ofAdd_add] at key
  have key' := Multiplicative.ofAdd.injective key
  linarith

end Crossing

section Twist

variable {P Γ : Type*} [DecidableEq Γ] [Finite Γ] {S : Type*} [TopologicalSpace S] [T2Space S]
  [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
  {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {U : TopologicalSpace.Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {Q : PantsPattern P Γ} {n n' : ℕ} {γ : Fin n → ℝ → U} {γ' : Fin n' → ℝ → U}
  {x x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- **The twists of a triangular system of the cone depend only on its homotopy class.**  Let
`T` be a triangulation of the closed surface `S` by a pants pattern `Q` whose restriction `lam`
to the complement of the vertices is smooth, and let every pants curve have integers on the
pants curves, not zero on it, which add up to zero around every pair of pants.  Let two normal
curve systems of `lam` have corner numbers `x` and `x'` in the cone, positive on the loops and
with the triangle inequalities in every pair of pants, and let their curves correspond
bijectively, each curve of the first being freely homotopic in `S` to its partner, run forwards
or backwards.  Then the two systems have the same twist at every pants curve: the front corner
number at the port of the curve in its pair of pants of the colour `false` minus the one in its
pair of pants of the colour `true`. -/
theorem IsNormalSystem.twist_eq_of_equiv_loopHomotopic
    (hST : IsSmoothClosedTriangulation o T lam) (hT : T.side = Q.side)
    (hω : ∀ i, ∃ w : Γ → ℤ, w i ≠ 0 ∧
      ∀ p, w (Q.curve p 0) + w (Q.curve p 1) + w (Q.curve p 2) = 0)
    (hn : lam.IsNormalSystem γ) (hn' : lam.IsNormalSystem γ')
    (hx : ∀ g k, ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side g k)).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, .inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, .inr j) (if Q.colour p then 1 else 2) ≤
      x (p, .inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, .inr (j + 2)) (if Q.colour p then 1 else 2))
    (hx' : ∀ g k, ((⋃ i, range (γ' i)) ∩ lam.edgeSet (lam.side g k)).ncard =
      x' g k + x' g (k + 1))
    (hcone' : ∀ p j, x' (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos' : ∀ p j, 0 < x' (p, .inr j) (if Q.colour p then 1 else 2))
    (htri' : ∀ p j, x' (p, .inr j) (if Q.colour p then 1 else 2) ≤
      x' (p, .inr (j + 1)) (if Q.colour p then 1 else 2) +
        x' (p, .inr (j + 2)) (if Q.colour p then 1 else 2))
    (σ : Fin n ≃ Fin n') {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hH : ∀ i, LoopHomotopic (fun τ => (γ i τ : S)) fun τ => (γ' (σ i) (ε i * τ) : S))
    {p p' : P} {i i' : Fin 3} (hp : Q.colour p = false) (hp' : Q.colour p' = true)
    (hc : Q.curve p i = Q.curve p' i') :
    (x (p, .inl false) i : ℤ) - x (p', .inl false) (-i') =
      (x' (p, .inl false) i : ℤ) - x' (p', .inl false) (-i') := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) S
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 2) S
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2) S
  have hlam : lam.side = Q.side := hST.side_eq.trans hT
  -- the cut curves of the two systems, the second one renumbered and reversed
  choose m t f a b y hcs using fun i =>
    (hn.isEdgeTransverse i).exists_isCutStructure hST.isSmooth (hn.contMDiff i) (hn.periodic i)
      (hn.exists_mem_edgeSet i)
  obtain ⟨m', t', f', a', b', y', hcc', hC', hdisj'⟩ :=
    hn'.exists_isCutCurveOf_comp_equiv_mul hST.isSmooth σ hε
  -- their arcs
  choose mw J pw iw nw rw sw hmw hJ hpw hiw hnw hrw hsw hJs ha hf hne hcurve hcol hall hr hs
    using fun i => (hn.isCutCurveOf hcs i).exists_arcs hlam hx hcone hpos htri
  choose mw' J' pw' iw' nw' rw' sw' hmw' hJ' hpw' hiw' hnw' hrw' hsw' hJs' ha' hf' hne' hcurve'
    hcol' hall' hr' hs' using fun i => (hcc' i).exists_arcs hlam hx' hcone' hpos' htri'
  -- corresponding crossings have the same twist terms
  choose hm k₀ hk₀ using fun i => (hcs i).turns_sub_eq_of_loopHomotopic hX (hcc' i).cut
    hST.side_eq hST.faceMap_eq hT hω (hH i) (hJ i) (hpw i) (hiw i) (hJs i) (ha i) (hf i) (hne i)
    (hcurve i) (hcol i) (hall i) (hJ' i) (hpw' i) (hiw' i) (hJs' i) (ha' i) (hf' i) (hne' i)
    (hcurve' i) (hall' i)
  -- the two twists as sums over the crossings
  have h0 : ∀ i κ, f i (J i κ) = (pw i κ, .inr (iw i κ)) := fun i κ => by
    have h := hf i κ 0 (by omega)
    rwa [Nat.cast_zero, add_zero, PantsPattern.arcFace_zero_right] at h
  have h0' : ∀ i κ, f' i (J' i κ) = (pw' i κ, .inr (iw' i κ)) := fun i κ => by
    have h := hf' i κ 0 (by omega)
    rwa [Nat.cast_zero, add_zero, PantsPattern.arcFace_zero_right] at h
  have hsum : ∀ (F : ℤ → ℤ) (k : ℤ) (N : ℕ),
      ∑ κ ∈ Finset.Ico k (k + N), F κ = ∑ κ ∈ Finset.range N, F (κ + k) := fun F k N => by
    rw [Int.Ico_eq_finset_map, Finset.sum_map, add_sub_cancel_left, Int.toNat_natCast]
    exact Finset.sum_congr rfl fun κ _ => by
      rw [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
        add_comm]
  rw [← IsCutCurveOf.sum_turns_sub_eq (fun i => hn.isCutCurveOf hcs i) rfl
      (fun i i' s s' h => (hn.eq_imp i i' s s' h).1) hlam hx hcone hpos hJ hJs ha h0 hcurve hcol
      hall hr hs hp hp' hc,
    ← IsCutCurveOf.sum_Ico_turns_sub_eq hcc' hC' hdisj' hlam hx' hcone' hpos' hJ' hJs' ha' h0'
      hcurve' hcol' hall' hr' hs' k₀ hp hp' hc]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [hsum _ (k₀ i₀) (mw' i₀), hm i₀]
  refine Finset.sum_congr rfl fun κ _ => ?_
  obtain ⟨e1, e2, e3⟩ := hk₀ i₀ κ
  rw [e1, e2, e3]

end Twist

end IdealTriangulation

end Surface

