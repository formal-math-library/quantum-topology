/-
Paths of edges through the seam of a triangulation glued along a prism.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.GluedSum
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.PathSpine

/-!
# Paths through a seam

In a triangulation glued from two parts and the prism between their rims, a path of the second
part to the rim, the upright edge over the rim and a path of the first part from there make one
path of edges.  Its steps lie in the two parts, except the upright one, which lies over one point
of the middle.

## Main definitions

* `gluedPath`: the path.

## Main results

* `gluedPath_of_le`, `gluedPath_of_lt`, `gluedPath_shared`, `gluedPath_ne`: its vertices.
* `IsPrismGlued.gluedPath_injective`, `IsPrismGlued.gluedPath_mem_faces`: it is a path of edges.
* `IsPrismGlued.gluedPath_point`: the points of its steps.
-/

open Set Function AbstractSimplicialComplex TriangulationB DefectTQFT
open ShortProofs.TuraevViro
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The path through the seam: the path `vR` of the second part, then the path `vA` of the
first. -/
def gluedPath {n nA nR mA mR : ℕ} (gA : Fin nA → Fin n) (gR : Fin nR → Fin n)
    (vA : Fin (mA + 1) → Fin nA) (vR : Fin (mR + 1) → Fin nR) :
    Fin (mR + mA + 1 + 1) → Fin n := fun c =>
  if hc : (c : ℕ) ≤ mR then gR (vR ⟨c, by omega⟩)
  else gA (vA ⟨(c : ℕ) - mR - 1, by omega⟩)

variable {n nA nR mA mR : ℕ} {gA : Fin nA → Fin n} {gR : Fin nR → Fin n}
  {vA : Fin (mA + 1) → Fin nA} {vR : Fin (mR + 1) → Fin nR}

/-- Up to the seam it is the path of the second part. -/
theorem gluedPath_of_le {c : Fin (mR + mA + 1 + 1)} {d : Fin (mR + 1)} (hc : (c : ℕ) = d) :
    gluedPath gA gR vA vR c = gR (vR d) := by
  rw [gluedPath, dif_pos (by omega)]
  exact congrArg (fun i => gR (vR i)) (Fin.ext hc)

/-- After the seam it is the path of the first part. -/
theorem gluedPath_of_lt {c : Fin (mR + mA + 1 + 1)} {d : Fin (mA + 1)}
    (hc : (c : ℕ) = mR + 1 + d) : gluedPath gA gR vA vR c = gA (vA d) := by
  rw [gluedPath, dif_neg (by omega)]
  exact congrArg (fun i => gA (vA i)) (Fin.ext (show (c : ℕ) - mR - 1 = d by omega))

/-- Two paths with one part before the seam share it and the first vertex after it. -/
theorem gluedPath_shared {vA' : Fin (mA + 1) → Fin nA} (h₀ : vA 0 = vA' 0)
    {c : Fin (mR + mA + 1 + 1)} (hc : (c : ℕ) ≤ mR + 1) :
    gluedPath gA gR vA vR c = gluedPath gA gR vA' vR c := by
  rcases Nat.lt_or_eq_of_le hc with hc | hc
  · rw [gluedPath_of_le (d := ⟨c, hc⟩) rfl, gluedPath_of_le (d := ⟨c, hc⟩) rfl]
  · rw [gluedPath_of_lt (d := 0) (by simpa using hc), gluedPath_of_lt (d := 0) (by simpa using hc),
      h₀]

/-- Where the vertices of the parts differ, those of the paths differ. -/
theorem gluedPath_ne {vA' : Fin (mA + 1) → Fin nA} {vR' : Fin (mR + 1) → Fin nR}
    (hgA : Injective gA) (hgR : Injective gR) (hlt : ∀ x y, gR y ≠ gA x)
    {c c' : Fin (mR + mA + 1 + 1)}
    (hR : ∀ d d' : Fin (mR + 1), (d : ℕ) = c → (d' : ℕ) = c' → vR d ≠ vR' d')
    (hA : ∀ d d' : Fin (mA + 1), mR + 1 + (d : ℕ) = c → mR + 1 + (d' : ℕ) = c' → vA d ≠ vA' d') :
    gluedPath gA gR vA vR c ≠ gluedPath gA gR vA' vR' c' := by
  intro e
  unfold gluedPath at e
  split_ifs at e with h₁ h₂ h₂
  · exact hR _ _ rfl rfl (hgR e)
  · exact hlt _ _ e
  · exact hlt _ _ e.symm
  · exact hA _ _ (by simp only; omega) (by simp only; omega) (hgA e)

end ShortProofs.TuraevViroExtended

namespace ShortProofs.TuraevViro.IsPrismGlued

open ShortProofs.TuraevViroExtended

variable {m : ℕ} {X XA XR Y : Type*} [TopologicalSpace X] [TopologicalSpace XA]
  [TopologicalSpace XR] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  {C : TriangulationB X} {A : TriangulationB XA} {R : TriangulationB XR} {T : TriangulationB Y}
  {a : Fin T.numVertices → Fin A.numVertices} {b : Fin T.numVertices → Fin R.numVertices}
  {jA : XA → X} {jR : XR → X} {jT : PrismSpace m Y → X}
  {gA : Fin A.numVertices → Fin C.numVertices} {gR : Fin R.numVertices → Fin C.numVertices}
  {mA mR : ℕ} {vA : Fin (mA + 1) → Fin A.numVertices} {vR : Fin (mR + 1) → Fin R.numVertices}
  (h : IsPrismGlued C A R T a b jA jR jT gA gR)
include h

/-- The vertices are different. -/
theorem gluedPath_injective (hA : Injective vA) (hR : Injective vR) :
    Injective (gluedPath gA gR vA vR) := by
  intro c c' e
  unfold gluedPath at e
  split_ifs at e with h₁ h₂ h₂
  · exact Fin.ext (congrArg Fin.val (hR (h.strictMono_right.injective e)) :)
  · exact absurd e (h.lt _ _).ne
  · exact absurd e (h.lt _ _).ne'
  · have := congrArg Fin.val (hA (h.strictMono_left.injective e))
    simp only at this
    exact Fin.ext (by omega)

variable {x : Fin T.numVertices} (hR₁ : vR (Fin.last mR) = b x) (hA₀ : vA 0 = a x)

/-- The upright edge over the seam. -/
theorem upright_mem_faces (hx : {x} ∈ T.faces) : ({gR (b x), gA (a x)} : Finset _) ∈ C.faces := by
  refine (h.faces_iff _).2 (Or.inr (Or.inr ⟨{Fin.natAdd _ x, Fin.castAdd _ x}, ⟨?_, ?_⟩, ?_⟩))
  · rw [Finset.image_insert, Finset.image_singleton, prismProj_natAdd, prismProj_castAdd,
      Finset.insert_eq_of_mem (Finset.mem_singleton_self x)]
    exact hx
  · intro u w hu hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with hu | hu <;> rcases hw with hw | hw
    · exact absurd (congrArg Fin.val hw) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
    · exact ((Fin.castAdd_injective _ _ hw).trans (Fin.natAdd_injective _ _ hu).symm).le
    · exact absurd (congrArg Fin.val hu) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
    · exact absurd (congrArg Fin.val hu) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
  · rw [Finset.image_insert, Finset.image_singleton]
    simp only [bandVertex, Fin.addCases_right, Fin.addCases_left, comp_apply]

include hR₁ hA₀ in
/-- The steps are edges. -/
theorem gluedPath_mem_faces (hx : {x} ∈ T.faces)
    (hAe : ∀ c : Fin mA, ({vA c.castSucc, vA c.succ} : Finset _) ∈ A.faces)
    (hRe : ∀ c : Fin mR, ({vR c.castSucc, vR c.succ} : Finset _) ∈ R.faces)
    (c : Fin (mR + mA + 1)) :
    ({gluedPath gA gR vA vR c.castSucc, gluedPath gA gR vA vR c.succ} : Finset _) ∈ C.faces := by
  rcases lt_trichotomy (c : ℕ) mR with hc | hc | hc
  · rw [gluedPath_of_le (d := (⟨c, hc⟩ : Fin mR).castSucc) rfl,
      gluedPath_of_le (d := (⟨c, hc⟩ : Fin mR).succ) rfl]
    exact (h.faces_iff _).2 (Or.inr (Or.inl ⟨_, hRe ⟨c, hc⟩, by simp⟩))
  · rw [gluedPath_of_le (d := Fin.last mR) (by simpa using hc),
      gluedPath_of_lt (d := 0) (by simpa using hc), hR₁, hA₀]
    exact h.upright_mem_faces hx
  · have := c.isLt
    rw [gluedPath_of_lt (d := (⟨(c : ℕ) - mR - 1, by omega⟩ : Fin mA).castSucc) (by simp; omega),
      gluedPath_of_lt (d := (⟨(c : ℕ) - mR - 1, by omega⟩ : Fin mA).succ) (by simp; omega)]
    exact (h.faces_iff _).2 (Or.inl ⟨_, hAe ⟨(c : ℕ) - mR - 1, by omega⟩, by simp⟩)

include hR₁ hA₀ in
/-- **The points of the steps**: on a step of a part, its points; on the upright step, points over
the vertex of the seam. -/
theorem gluedPath_point (hx : {x} ∈ T.faces)
    (hAe : ∀ c : Fin mA, ({vA c.castSucc, vA c.succ} : Finset _) ∈ A.faces)
    (hRe : ∀ c : Fin mR, ({vR c.castSucc, vR c.succ} : Finset _) ∈ R.faces)
    (c : Fin (mR + mA + 1)) {y : Fin C.numVertices → ℝ}
    (hy : y ∈ closedFace {gluedPath gA gR vA vR c.castSucc, gluedPath gA gR vA vR c.succ})
    (hyC : y ∈ C.complex.stdRealization) :
    (∃ d : Fin mR, ∃ u : stdSimplex ℝ (Fin R.numVertices),
      ∃ hu : (u : _ → ℝ) ∈ R.complex.stdRealization,
        (u : _ → ℝ) ∈ closedFace {vR d.castSucc, vR d.succ} ∧
        (stdSimplex.map gR u : _ → ℝ) = y ∧
        C.toHomeomorph ⟨y, hyC⟩ = jR (R.toHomeomorph ⟨_, hu⟩)) ∨
    (∃ s : unitInterval, ∃ hu : Pi.single x (1 : ℝ) ∈ T.complex.stdRealization,
      C.toHomeomorph ⟨y, hyC⟩ = jT (toPrismSpace m Y (s, T.toHomeomorph ⟨_, hu⟩))) ∨
    ∃ d : Fin mA, ∃ u : stdSimplex ℝ (Fin A.numVertices),
      ∃ hu : (u : _ → ℝ) ∈ A.complex.stdRealization,
        (u : _ → ℝ) ∈ closedFace {vA d.castSucc, vA d.succ} ∧
        (stdSimplex.map gA u : _ → ℝ) = y ∧
        C.toHomeomorph ⟨y, hyC⟩ = jA (A.toHomeomorph ⟨_, hu⟩) := by
  classical
  have hmem : ∀ {N : ℕ} {K : AbstractSimplicialComplex (Fin N)} {t : Finset (Fin N)},
      t ∈ K.faces → ∀ z ∈ (closedFace t : Set (Fin N → ℝ)), z ∈ K.stdRealization :=
    fun ht z hz => mem_iUnion₂.2 ⟨_, ht, hz⟩
  rcases lt_trichotomy (c : ℕ) mR with hc | hc | hc
  · refine Or.inl ⟨⟨c, hc⟩, ?_⟩
    rw [gluedPath_of_le (d := (⟨c, hc⟩ : Fin mR).castSucc) rfl,
      gluedPath_of_le (d := (⟨c, hc⟩ : Fin mR).succ) rfl] at hy
    obtain ⟨u, hu, e⟩ := DiscMoves.exists_affineImage_eq gR
      (s := {vR (⟨c, hc⟩ : Fin mR).castSucc, vR (⟨c, hc⟩ : Fin mR).succ})
      (by simpa [Finset.image_insert] using hy)
    subst e
    exact ⟨⟨u, hu.1⟩, hmem (hRe ⟨c, hc⟩) u hu, hu, rfl,
      h.point_right ⟨u, hu.1⟩ (hmem (hRe ⟨c, hc⟩) u hu) hyC⟩
  · refine Or.inr (Or.inl ?_)
    rw [gluedPath_of_le (d := Fin.last mR) (by simpa using hc),
      gluedPath_of_lt (d := 0) (by simpa using hc), hR₁, hA₀] at hy
    obtain ⟨u, hu, e⟩ := DiscMoves.exists_affineImage_eq (bandVertex gA gR a b)
      (s := {Fin.natAdd T.numVertices x, Fin.castAdd T.numVertices x})
      (by
        rw [Finset.image_insert, Finset.image_singleton]
        simpa only [bandVertex, Fin.addCases_right, Fin.addCases_left, comp_apply] using hy)
    subst e
    have hface : ({Fin.natAdd T.numVertices x, Fin.castAdd T.numVertices x} : Finset _) ∈
        T.prismFaces := by
      refine ⟨?_, fun p w hp hw => ?_⟩
      · rw [Finset.image_insert, Finset.image_singleton, prismProj_natAdd, prismProj_castAdd,
          Finset.insert_eq_of_mem (Finset.mem_singleton_self x)]
        exact hx
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castAdd,
          Fin.val_natAdd] at hp hw
        exact le_of_eq (Fin.ext (by omega))
    have hq : u ∈ T.prismComplex.stdRealization := hmem hface u hu
    have hbase : prismBase u = Pi.single x (1 : ℝ) := by
      have h0 : ∀ i, i ≠ x → u (Fin.castAdd _ i) = 0 ∧ u (Fin.natAdd _ i) = 0 := fun i hi =>
        ⟨hu.2 _ (by simp [Fin.ext_iff]; exact ⟨by omega, fun e => hi (Fin.ext e)⟩),
          hu.2 _ (by simp [Fin.ext_iff]; exact ⟨fun e => hi (Fin.ext e), by omega⟩)⟩
      funext i
      by_cases hi : i = x
      · subst hi
        rw [Pi.single_eq_same]
        have := hu.1.2
        rw [Fin.sum_univ_add, Finset.sum_eq_single i (fun j _ hj => (h0 j hj).1) (by simp),
          Finset.sum_eq_single i (fun j _ hj => (h0 j hj).2) (by simp)] at this
        exact this
      · show u (Fin.castAdd _ i) + u (Fin.natAdd _ i) = _
        rw [(h0 i hi).1, (h0 i hi).2, add_zero, Pi.single_eq_of_ne hi]
    have hx₀ : Pi.single x (1 : ℝ) ∈ T.complex.stdRealization :=
      hbase ▸ (T.prismMap ⟨u, hq⟩).1.2
    refine ⟨(T.prismMap ⟨u, hq⟩).2, hx₀, ?_⟩
    refine (h.point_band ⟨u, hu.1⟩ hq hyC).trans (congrArg jT ?_)
    show toPrismSpace m Y ((T.prismMap ⟨u, hq⟩).2, T.toHomeomorph (T.prismMap ⟨u, hq⟩).1) = _
    exact congrArg (fun v => toPrismSpace m Y ((T.prismMap ⟨u, hq⟩).2, T.toHomeomorph v))
      (Subtype.ext hbase)
  · refine Or.inr (Or.inr ⟨⟨(c : ℕ) - mR - 1, by omega⟩, ?_⟩)
    have := c.isLt
    rw [gluedPath_of_lt (d := (⟨(c : ℕ) - mR - 1, by omega⟩ : Fin mA).castSucc) (by simp; omega),
      gluedPath_of_lt (d := (⟨(c : ℕ) - mR - 1, by omega⟩ : Fin mA).succ) (by simp; omega)] at hy
    obtain ⟨u, hu, e⟩ := DiscMoves.exists_affineImage_eq gA
      (s := {vA (⟨(c : ℕ) - mR - 1, by omega⟩ : Fin mA).castSucc,
        vA (⟨(c : ℕ) - mR - 1, by omega⟩ : Fin mA).succ})
      (by simpa [Finset.image_insert] using hy)
    subst e
    exact ⟨⟨u, hu.1⟩, hmem (hAe _) u hu, hu, rfl,
      h.point_left ⟨u, hu.1⟩ (hmem (hAe _) u hu) hyC⟩

end ShortProofs.TuraevViro.IsPrismGlued
