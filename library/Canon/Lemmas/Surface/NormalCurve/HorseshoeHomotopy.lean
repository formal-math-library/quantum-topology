/-
An arc of a cut curve which runs around a vertex and comes back: the homotopy in the closed
surface.
-/
import Canon.Lemmas.Surface.NormalCurve.ArcStripHomotopy

/-!
# The horseshoe around a vertex

Let `T` be a triangulation of a closed surface by closed triangles whose corners go to the
punctures, and let a closed curve of the punctured surface be cut by the edges into pieces.
Suppose that the pieces `0, …, d` form a *horseshoe* around a vertex: the piece `0` enters a
triangle through a side and leaves it through the next side, the pieces `1, …, d - 1` cut off
the corners at a vertex of the triangles they cross, and the piece `d` comes back into the first
triangle and leaves it through the side through which the piece `0` came in.  The pieces before
and after the horseshoe then lie in the triangle `g` on the other side of that edge.

In the closed surface the horseshoe can be pulled across the vertex: the arc of the curve from
a time of the piece before the horseshoe to a time of the piece after it is homotopic, with
fixed ends, to the image of any path of the triangle `g` with the same ends.  The homotopy is
made of straight homotopies in the closed triangles: the pieces of the horseshoe are first
pulled into the vertex, then the two remaining pieces, which lie in the first triangle, are
flattened onto its side; the gluing of the two sides of an edge being affine, the flattened
arc is the image of a path of the triangle `g`, which is moved to the given path.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.exists_arc_homotopy_of_fan`: the pieces of the
  horseshoe are homotopic with fixed ends to the straight path along the side.
* `Surface.IdealTriangulation.IsCutStructure.exists_arc_homotopy_of_horseshoe`: the arc around
  the horseshoe is homotopic with fixed ends to any path of the triangle beyond the side.
-/

open Set

namespace Surface

/-- The straight path from the point `p` at the time `a` to the point `q` at the time `b`, in
the plane of barycentric coordinates of a triangle. -/
noncomputable def segmentPath (a b : ℝ) (p q : Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  (1 - (s - a) / (b - a)) • p + ((s - a) / (b - a)) • q

/-- The straight path starts at its first point. -/
theorem segmentPath_left (a b : ℝ) (p q : Fin 3 → ℝ) : segmentPath a b p q a = p := by
  simp [segmentPath]

/-- The straight path ends at its second point. -/
theorem segmentPath_right {a b : ℝ} (hab : a ≠ b) (p q : Fin 3 → ℝ) :
    segmentPath a b p q b = q := by
  rw [segmentPath, div_self (sub_ne_zero.2 hab.symm)]
  simp

/-- The straight path is continuous. -/
theorem continuous_segmentPath (a b : ℝ) (p q : Fin 3 → ℝ) :
    Continuous (segmentPath a b p q) := by
  unfold segmentPath
  fun_prop

/-- The straight path between two points of the closed triangle stays in the closed
triangle. -/
theorem segmentPath_mem {a b : ℝ} (hab : a < b) {p q : Fin 3 → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin 3)) (hq : q ∈ stdSimplex ℝ (Fin 3)) {s : ℝ}
    (hs : s ∈ Icc a b) : segmentPath a b p q s ∈ stdSimplex ℝ (Fin 3) :=
  convex_stdSimplex ℝ (Fin 3) hp hq
    (sub_nonneg.2 ((div_le_one (sub_pos.2 hab)).2 (by linarith [hs.2])))
    (div_nonneg (by linarith [hs.1]) (sub_pos.2 hab).le) (by ring)

/-- The straight paths between corresponding points of two sides correspond, point by point. -/
theorem IsSideFlip.segmentPath {k l : Fin 3} {p q z z' : Fin 3 → ℝ} (h : IsSideFlip k l p z)
    (h' : IsSideFlip k l q z') (a b s : ℝ) :
    IsSideFlip k l (Surface.segmentPath a b p q s) (Surface.segmentPath a b z z' s) :=
  h.combo h' _

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S V F E} {U : TopologicalSpace.Opens S}
  {lam : IdealTriangulation U F E} {δ : ℝ → U} {M : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
  {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

open IdealRealization in
/-- **The horseshoe is pulled onto its side.**  Let the pieces `0, …, d` of a cut closed curve
of the punctured surface form a horseshoe around a vertex: the piece `0` enters its triangle
through the side `a 0` and leaves it through the next side, the pieces `1, …, d - 1` leave
their triangles through the side before the one through which they came in, and the piece `d`
comes back into the triangle of the piece `0` through the side before `a 0`.  Then, in the
closed surface, the arc of the curve made of these pieces is homotopic with fixed ends to the
image of the straight path, in the closed triangle of the piece `0`, from the start of the
piece `0` to the end of the piece `d`. -/
theorem IsCutStructure.exists_arc_homotopy_of_fan (hside : lam.side = T.side)
    (hface : ∀ (g : F) (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hc : lam.IsCutStructure δ M t f a b y) {d : ℕ} (hd : 1 ≤ d) (h0 : b 0 = a 0 + 1)
    (hmid : ∀ i : ℕ, 1 ≤ i → i < d → b i = a i + 2) (hfd : f d = f 0)
    (had : a d + 1 = a 0) :
    ∃ G : ℝ × ℝ → S, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (t 0) (t (d + 1))) ∧
      (∀ s ∈ Icc (t 0) (t (d + 1)), G (0, s) = (δ s : S)) ∧
      (∀ s ∈ Icc (t 0) (t (d + 1)),
        ∃ h : segmentPath (t 0) (t (d + 1)) (y 0 (t 0)) (y d (t (d + 1))) s ∈
          stdSimplex ℝ (Fin 3), G (1, s) = T.faceMap (f 0) ⟨_, h⟩) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, t 0) = (δ (t 0) : S)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G (u, t (d + 1)) = (δ (t (d + 1)) : S) := by
  classical
  have F21 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have F12 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  have F122 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have hd1 : t ((d : ℤ) + 1) = t ((d + 1 : ℕ) : ℤ) := by rw [Nat.cast_succ]
  rw [hd1]
  -- the corner at the vertex, in the triangle of the pieces `0` and `d`
  have e0 : b 0 + 1 = a 0 + 2 := by rw [h0, F12]
  have ed : a d = a 0 + 2 := by rw [← had, F122]
  -- the cut structure, with natural indices
  have hlt : ∀ i : ℕ, t i < t ((i + 1 : ℕ) : ℤ) := fun i =>
    hc.strictMono (by exact_mod_cast Nat.lt_succ_self i)
  have hmono : ∀ i j : ℕ, i ≤ j → t i ≤ t j := fun i j hij =>
    hc.strictMono.monotone (by exact_mod_cast hij)
  have hne : ∀ i : ℕ, (f i, b i) ≠ (f ((i + 1 : ℕ) : ℤ), a ((i + 1 : ℕ) : ℤ)) := fun i => by
    have h1 := hc.side_ne i
    rwa [← Nat.cast_succ] at h1
  have hsd : ∀ i : ℕ,
      T.side (f i) (b i) = T.side (f ((i + 1 : ℕ) : ℤ)) (a ((i + 1 : ℕ) : ℤ)) := fun i => by
    have h1 := hc.side_eq i
    rwa [← Nat.cast_succ, hside] at h1
  have hfl : ∀ i : ℕ, IsSideFlip (b i) (a ((i + 1 : ℕ) : ℤ)) (y i (t ((i + 1 : ℕ) : ℤ)))
      (y ((i + 1 : ℕ) : ℤ) (t ((i + 1 : ℕ) : ℤ))) := fun i => by
    have h1 := hc.isSideFlip_succ i
    rwa [← Nat.cast_succ] at h1
  have hlift : ∀ i : ℕ, ∀ s ∈ Icc (t i) (t ((i + 1 : ℕ) : ℤ)),
      ∃ h : y i s ∈ stdSimplex ℝ (Fin 3), T.faceMap (f i) ⟨y i s, h⟩ = (δ s : S) :=
    fun i s hs => by
      rw [Nat.cast_succ] at hs
      obtain ⟨h1, h2⟩ := hc.lift i s hs
      exact ⟨h1.1, by rw [← h2, hface]; rfl⟩
  have hcont : ∀ i : ℕ, ContinuousOn (y i) (Icc (t i) (t ((i + 1 : ℕ) : ℤ))) := fun i => by
    have h1 := (hc.contDiffOn i).continuousOn
    rwa [← Nat.cast_succ] at h1
  have h01 : t 0 < t 1 := hc.strictMono (by norm_num)
  have h0d : t 0 < t ((d + 1 : ℕ) : ℤ) := hc.strictMono (by exact_mod_cast Nat.succ_pos d)
  have hPm : y 0 (t 0) ∈ stdSimplex ℝ (Fin 3) :=
    (hc.lift 0 (t 0) ⟨le_rfl, (hc.strictMono (by norm_num)).le⟩).1.1
  have hPm' : y d (t ((d + 1 : ℕ) : ℤ)) ∈ stdSimplex ℝ (Fin 3) :=
    (hlift d _ ⟨(hlt d).le, le_rfl⟩).1
  -- the pieces pulled into the vertex
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : ℕ → ℝ → Fin 3 → ℝ, ∀ i s, y₁ i s =
      if i = 0 then segmentPath (t 0) (t 1) (y 0 (t 0)) (Pi.single (a 0 + 2) 1) s
      else if i = d then
        segmentPath (t d) (t ((d + 1 : ℕ) : ℤ)) (Pi.single (a 0 + 2) 1)
          (y d (t ((d + 1 : ℕ) : ℤ))) s
      else Pi.single (a i) 1 := ⟨_, fun _ _ => rfl⟩
  have Y10 : ∀ s, y₁ 0 s =
      segmentPath (t 0) (t 1) (y 0 (t 0)) (Pi.single (a 0 + 2) 1) s := fun s => by
    rw [hy₁, if_pos rfl]
  have Y1d : ∀ s, y₁ d s = segmentPath (t d) (t ((d + 1 : ℕ) : ℤ)) (Pi.single (a 0 + 2) 1)
      (y d (t ((d + 1 : ℕ) : ℤ))) s := fun s => by
    rw [hy₁, if_neg (by omega), if_pos rfl]
  have Y1m : ∀ i : ℕ, 0 < i → i ≠ d → ∀ s, y₁ i s = Pi.single (a i) 1 := fun i h1 h2 s => by
    rw [hy₁, if_neg (by omega), if_neg h2]
  have hc₁ : ∀ i, Continuous (y₁ i) := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact (continuous_segmentPath _ _ _ _).congr fun s => (Y10 s).symm
    · rcases eq_or_ne i d with rfl | h2
      · exact (continuous_segmentPath _ _ _ _).congr fun s => (Y1d s).symm
      · exact continuous_const.congr fun s => (Y1m i h1 h2 s).symm
  have E₁ : ∀ i < d, y₁ i (t ((i + 1 : ℕ) : ℤ)) = Pi.single (b i + 1) 1 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [Y10]
      simp only [zero_add, Nat.cast_one, Nat.cast_zero]
      rw [segmentPath_right h01.ne, e0]
    · rw [Y1m i h1 hi.ne, hmid i h1 hi, F21]
  have B₁ : ∀ i < d, y₁ (i + 1) (t ((i + 1 : ℕ) : ℤ)) = Pi.single (a ((i + 1 : ℕ) : ℤ)) 1 :=
    fun i hi => by
      rcases Nat.lt_or_ge (i + 1) d with h1 | h1
      · rw [Y1m (i + 1) (Nat.succ_pos i) h1.ne]
      · obtain rfl : d = i + 1 := by omega
        rw [Y1d, segmentPath_left, ed]
  have hmem₁ : ∀ i ≤ d, ∀ s ∈ Icc (t i) (t ((i + 1 : ℕ) : ℤ)),
      y₁ i s ∈ stdSimplex ℝ (Fin 3) := fun i hi s hs => by
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [Y10]
      simp only [zero_add, Nat.cast_one, Nat.cast_zero] at hs
      exact segmentPath_mem h01 hPm (single_mem_stdSimplex ℝ _) hs
    · rcases eq_or_ne i d with rfl | h2
      · rw [Y1d]
        exact segmentPath_mem (hlt i) (single_mem_stdSimplex ℝ _) hPm' hs
      · rw [Y1m i h1 h2]
        exact single_mem_stdSimplex ℝ _
  obtain ⟨γ₁, hγ₁, G₁, hG₁c, hG₁0, hG₁1, hG₁a, hG₁b⟩ :=
    T.exists_arc_homotopy_of_lift (n := d) (w := fun i : ℕ => t i) (f := fun i : ℕ => f i)
      (y := fun i : ℕ => y i) (y' := y₁) (γ := fun s => (δ s : S))
      (fun i _ => (hlt i).le) (fun i _ => hcont i) (fun i _ => (hc₁ i).continuousOn)
      (fun i _ => hlift i) hmem₁
      (fun i hi c _ _ h1 h2 => T.faceMap_eq_of_isSideFlip (hne i) (hsd i)
        ((hfl i).combo (by rw [E₁ i hi, B₁ i hi]; exact isSideFlip_single_succ _ _) c) h1 h2)
      (by simp only [Nat.cast_zero]; rw [Y10, segmentPath_left])
      (by rw [Y1d, segmentPath_right (hlt d).ne])
  simp only [Nat.cast_zero] at hG₁c hG₁0 hG₁1 hG₁a hG₁b
  -- all the corners of the horseshoe are the vertex
  have hv : ∀ i : ℕ, 1 ≤ i → i < d →
      T.faceMap (f i) (triangleCorner (a i)) = T.faceMap (f 0) (triangleCorner (a 0 + 2)) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      have h1 := T.faceMap_triangleCorner_eq_of_side (hne 0) (hsd 0)
      simp only [Nat.cast_zero, zero_add, Nat.cast_one] at h1 ⊢
      rw [← h1, e0]
    | succ k hk ih =>
      intro hkd
      have h1 := T.faceMap_triangleCorner_eq_of_side (hne k) (hsd k)
      rw [← h1, hmid k hk (by omega), F21]
      exact ih (by omega)
  -- the pulled pieces, as paths of the triangle of the piece `0`
  obtain ⟨y₂, hy₂⟩ : ∃ y₂ : ℕ → ℝ → Fin 3 → ℝ, ∀ i s, y₂ i s =
      if 0 < i ∧ i < d then Pi.single (a 0 + 2) 1 else y₁ i s := ⟨_, fun _ _ => rfl⟩
  have hc₂ : ∀ i, Continuous (y₂ i) := fun i => by
    by_cases him : 0 < i ∧ i < d
    · exact continuous_const.congr fun s => by rw [hy₂, if_pos him]
    · exact (hc₁ i).congr fun s => by rw [hy₂, if_neg him]
  have hγ₂ : ∀ i ≤ d, ∀ s ∈ Icc (t i) (t ((i + 1 : ℕ) : ℤ)),
      ∃ h : y₂ i s ∈ stdSimplex ℝ (Fin 3), T.faceMap (f 0) ⟨y₂ i s, h⟩ = γ₁ s := by
    intro i hi s hs
    obtain ⟨h, e⟩ := hγ₁ i hi s hs
    by_cases him : 0 < i ∧ i < d
    · have e2 : y₂ i s = Pi.single (a 0 + 2) 1 := by rw [hy₂, if_pos him]
      have e1 : y₁ i s = Pi.single (a i) 1 := Y1m i him.1 him.2.ne s
      refine ⟨e2 ▸ single_mem_stdSimplex ℝ _, ?_⟩
      rw [← e]
      exact (T.faceMap_congr rfl e2 _ (single_mem_stdSimplex ℝ _)).trans
        ((hv i him.1 him.2).symm.trans
          (T.faceMap_congr rfl e1.symm (single_mem_stdSimplex ℝ _) h))
    · have e2 : y₂ i s = y₁ i s := by rw [hy₂, if_neg him]
      have ef : f 0 = f i := by
        rcases Nat.eq_zero_or_pos i with rfl | h0'
        · rw [Nat.cast_zero]
        · obtain rfl : i = d := by omega
          exact hfd.symm
      refine ⟨e2 ▸ h, ?_⟩
      rw [← e]
      exact T.faceMap_congr ef e2 _ h
  have E₂ : ∀ i < d, y₂ i (t ((i + 1 : ℕ) : ℤ)) = Pi.single (a 0 + 2) 1 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [hy₂, if_neg (by omega), E₁ 0 hi, Nat.cast_zero, e0]
    · rw [hy₂, if_pos ⟨h1, hi⟩]
  have B₂ : ∀ i < d, y₂ (i + 1) (t ((i + 1 : ℕ) : ℤ)) = Pi.single (a 0 + 2) 1 :=
    fun i hi => by
      rcases Nat.lt_or_ge (i + 1) d with h1 | h1
      · rw [hy₂, if_pos ⟨Nat.succ_pos i, h1⟩]
      · obtain rfl : d = i + 1 := by omega
        rw [hy₂, if_neg (by omega), B₁ i hi, ed]
  obtain ⟨γ₃, hγ₃, G₂, hG₂c, hG₂0, hG₂1, hG₂a, hG₂b⟩ :=
    T.exists_arc_homotopy_of_lift (n := d) (w := fun i : ℕ => t i) (f := fun _ : ℕ => f 0)
      (y := y₂) (γ := γ₁)
      (y' := fun _ : ℕ => segmentPath (t 0) (t ((d + 1 : ℕ) : ℤ)) (y 0 (t 0))
        (y d (t ((d + 1 : ℕ) : ℤ))))
      (fun i _ => (hlt i).le) (fun i _ => (hc₂ i).continuousOn)
      (fun i _ => (continuous_segmentPath _ _ _ _).continuousOn) hγ₂
      (fun i hi s hs => segmentPath_mem h0d hPm hPm'
        ⟨(hmono 0 i (Nat.zero_le i)).trans hs.1, hs.2.trans (hmono (i + 1) (d + 1) (by omega))⟩)
      (fun i hi c _ _ h1 h2 => T.faceMap_congr rfl (by rw [E₂ i hi, B₂ i hi]) h1 h2)
      (by
        simp only [Nat.cast_zero]
        rw [segmentPath_left, hy₂, if_neg (by omega), Y10, segmentPath_left])
      (by
        rw [segmentPath_right h0d.ne, hy₂, if_neg (by omega), Y1d,
          segmentPath_right (hlt d).ne])
  simp only [Nat.cast_zero] at hG₂c hG₂0 hG₂1 hG₂a hG₂b
  obtain ⟨G, hGc, hG0, hG1, hGa, hGb⟩ := exists_arc_homotopy_trans h0d.le
    ⟨G₁, hG₁c, hG₁0, hG₁1, hG₁a, hG₁b⟩ ⟨G₂, hG₂c, hG₂0, hG₂1, hG₂a, hG₂b⟩
  refine ⟨G, hGc, hG0, fun s hs => ?_, hGa, hGb⟩
  obtain ⟨i, hi, his⟩ := exists_mem_Icc_of_forall_le_succ (n := d) (w := fun i : ℕ => t i)
    (fun i _ => (hlt i).le) (by simpa only [Nat.cast_zero] using hs)
  obtain ⟨h, e⟩ := hγ₃ i hi s his
  exact ⟨h, (hG1 s hs).trans e.symm⟩

open IdealRealization in
/-- **The horseshoe is pulled across its vertex.**  Let the pieces `0, …, d` of a cut closed
curve of the punctured surface form a horseshoe around a vertex: the piece `0` enters its
triangle through the side `a 0` and leaves it through the next side, the pieces `1, …, d - 1`
leave their triangles through the side before the one through which they came in, and the
piece `d` comes back into the triangle of the piece `0` through the side before `a 0` and leaves
it through the side `a 0`.  Then, in the closed surface, the arc of the curve from a time `s₂`
of the piece before the horseshoe to a time `s₃` of the piece after it is homotopic with fixed
ends to the image of any path `N` of the triangle of these two pieces from the point of the
curve at `s₂` to its point at `s₃`. -/
theorem IsCutStructure.exists_arc_homotopy_of_horseshoe (hside : lam.side = T.side)
    (hface : ∀ (g : F) (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hc : lam.IsCutStructure δ M t f a b y) {d : ℕ} (hd : 1 ≤ d) (h0 : b 0 = a 0 + 1)
    (hmid : ∀ i : ℕ, 1 ≤ i → i < d → b i = a i + 2) (hfd : f d = f 0)
    (had : a d + 1 = a 0) (hbd : b d = a 0) {s₂ s₃ : ℝ} (h₂ : s₂ ∈ Ioo (t (-1)) (t 0))
    (h₃ : s₃ ∈ Ioo (t (d + 1)) (t (d + 2))) {N : ℝ → Fin 3 → ℝ}
    (hN : ContinuousOn N (Icc s₂ s₃)) (hN₂ : N s₂ = y (-1) s₂) (hN₃ : N s₃ = y (d + 1) s₃)
    {ν : ℝ → S}
    (hν : ∀ s ∈ Icc s₂ s₃,
      ∃ h : N s ∈ idealTriangle, ν s = (lam.faceMap (f (-1)) ⟨N s, h⟩ : S)) :
    ∃ G : ℝ × ℝ → S, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc s₂ s₃) ∧
      (∀ s ∈ Icc s₂ s₃, G (0, s) = (δ s : S)) ∧ (∀ s ∈ Icc s₂ s₃, G (1, s) = ν s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, s₂) = (δ s₂ : S)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G (u, s₃) = (δ s₃ : S) := by
  classical
  have hm1 : (-1 : ℤ) + 1 = 0 := by norm_num
  have h0d : t 0 < t (d + 1) := hc.strictMono (by positivity)
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the triangle beyond the side `a 0`
  have hne₁ : (f (-1), b (-1)) ≠ (f 0, a 0) := by
    have h := hc.side_ne (-1)
    rwa [hm1] at h
  have hsd₁ : lam.side (f (-1)) (b (-1)) = lam.side (f 0) (a 0) := by
    have h := hc.side_eq (-1)
    rwa [hm1] at h
  have hne₂ : (f 0, a 0) ≠ (f (d + 1), a (d + 1)) := by
    have h := hc.side_ne d
    rwa [hfd, hbd] at h
  have hsd₂ : lam.side (f 0) (a 0) = lam.side (f (d + 1)) (a (d + 1)) := by
    have h := hc.side_eq d
    rwa [hfd, hbd] at h
  have hpar : (f (d + 1), a (d + 1)) = (f (-1), b (-1)) := by
    rcases lam.sideLeTwo (f (-1), b (-1)) (f 0, a 0) (f (d + 1), a (d + 1)) hsd₁ hsd₂ with
      h | h | h
    · exact absurd h hne₁
    · exact absurd h hne₂
    · exact h.symm
  have hfg : f (d + 1) = f (-1) := congrArg Prod.fst hpar
  have hag : a (d + 1) = b (-1) := congrArg Prod.snd hpar
  have hflP : IsSideFlip (a 0) (b (-1)) (y 0 (t 0)) (y (-1) (t 0)) := by
    have h := hc.isSideFlip_succ (-1)
    rw [hm1] at h
    exact h.symm
  have hflP' : IsSideFlip (a 0) (b (-1)) (y d (t (d + 1))) (y (d + 1) (t (d + 1))) := by
    have h := hc.isSideFlip_succ d
    rwa [hbd, hag] at h
  have hsdT : T.side (f 0) (a 0) = T.side (f (-1)) (b (-1)) := by
    rw [← hside]
    exact hsd₁.symm
  -- the pieces before and after the horseshoe
  have liftA : ∀ s ∈ Icc s₂ (t 0), ∃ h : y (-1) s ∈ stdSimplex ℝ (Fin 3),
      T.faceMap (f (-1)) ⟨y (-1) s, h⟩ = (δ s : S) := fun s hs => by
    obtain ⟨h1, h2⟩ := hc.lift (-1) s ⟨h₂.1.le.trans hs.1, by rw [hm1]; exact hs.2⟩
    exact ⟨h1.1, by rw [← h2, hface]; rfl⟩
  have liftC : ∀ s ∈ Icc (t (d + 1)) s₃, ∃ h : y (d + 1) s ∈ stdSimplex ℝ (Fin 3),
      T.faceMap (f (-1)) ⟨y (d + 1) s, h⟩ = (δ s : S) := fun s hs => by
    obtain ⟨h1, h2⟩ := hc.lift (d + 1) s
      ⟨hs.1, hs.2.trans (by rw [show (d : ℤ) + 1 + 1 = d + 2 by ring]; exact h₃.2.le)⟩
    exact ⟨h1.1, by rw [← h2, hface, hfg]; rfl⟩
  have hyA : ContinuousOn (y (-1)) (Icc s₂ (t 0)) := by
    have h := (hc.contDiffOn (-1)).continuousOn
    rw [hm1] at h
    exact h.mono (Icc_subset_Icc h₂.1.le le_rfl)
  have hyC : ContinuousOn (y (d + 1)) (Icc (t (d + 1)) s₃) := by
    have h := (hc.contDiffOn (d + 1)).continuousOn
    rw [show (d : ℤ) + 1 + 1 = d + 2 by ring] at h
    exact h.mono (Icc_subset_Icc le_rfl h₃.2.le)
  have hδA : ContinuousOn (fun s => (δ s : S)) (Icc s₂ (t 0)) := by
    have h1 : ContinuousOn (fun s => T.faceMapD (δ s₂ : S) (f (-1)) (y (-1) s))
        (Icc s₂ (t 0)) :=
      T.continuousOn_faceMapD _ _ hyA fun s hs => (liftA s hs).1
    refine h1.congr fun s hs => ?_
    obtain ⟨h, e⟩ := liftA s hs
    exact ((T.faceMapD_eq _ _ h).trans e).symm
  have hδC : ContinuousOn (fun s => (δ s : S)) (Icc (t (d + 1)) s₃) := by
    have h1 : ContinuousOn (fun s => T.faceMapD (δ s₂ : S) (f (-1)) (y (d + 1) s))
        (Icc (t (d + 1)) s₃) :=
      T.continuousOn_faceMapD _ _ hyC fun s hs => (liftC s hs).1
    refine h1.congr fun s hs => ?_
    obtain ⟨h, e⟩ := liftC s hs
    exact ((T.faceMapD_eq _ _ h).trans e).symm
  -- the horseshoe is pulled onto the side `a 0`
  obtain ⟨G₀, hG₀, hG₀0, hG₀1, hG₀a, hG₀b⟩ :=
    hc.exists_arc_homotopy_of_fan hside hface hd h0 hmid hfd had
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → S, ∀ s, μ s =
      if s < t 0 then (δ s : S) else if s ≤ t (d + 1) then G₀ (1, s) else (δ s : S) :=
    ⟨_, fun _ => rfl⟩
  have μA : ∀ s ∈ Icc s₂ (t 0), μ s = (δ s : S) := fun s hs => by
    rcases hs.2.eq_or_lt with h | h
    · rw [hμ, h, if_neg (lt_irrefl _), if_pos h0d.le, hG₀a 1 h01]
    · rw [hμ, if_pos h]
  have μB : ∀ s ∈ Icc (t 0) (t (d + 1)), μ s = G₀ (1, s) := fun s hs => by
    rw [hμ, if_neg (not_lt.2 hs.1), if_pos hs.2]
  have μC : ∀ s ∈ Icc (t (d + 1)) s₃, μ s = (δ s : S) := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [hμ, ← h, if_neg (not_lt.2 h0d.le), if_pos le_rfl, hG₀b 1 h01]
    · rw [hμ, if_neg (not_lt.2 (h0d.le.trans h.le)), if_neg (not_le.2 h)]
  have H₁ : ∃ G : ℝ × ℝ → S, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc s₂ s₃) ∧
      (∀ s ∈ Icc s₂ s₃, G (0, s) = (δ s : S)) ∧ (∀ s ∈ Icc s₂ s₃, G (1, s) = μ s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, s₂) = (δ s₂ : S)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G (u, s₃) = (δ s₃ : S) := by
    refine exists_arc_homotopy_concat (γ := fun s => (δ s : S)) (ν := μ)
      (exists_arc_homotopy_concat (γ := fun s => (δ s : S)) (ν := μ) ?_ ?_ h₂.2.le h0d.le) ?_
      (h₂.2.le.trans h0d.le) h₃.1.le
    · exact ⟨fun p => (δ p.2 : S), hδA.comp continuous_snd.continuousOn fun p hp => hp.2,
        fun s _ => rfl, fun s hs => (μA s hs).symm, fun u _ => rfl, fun u _ => rfl⟩
    · exact ⟨G₀, hG₀, hG₀0, fun s hs => (μB s hs).symm, hG₀a, hG₀b⟩
    · exact ⟨fun p => (δ p.2 : S), hδC.comp continuous_snd.continuousOn fun p hp => hp.2,
        fun s _ => rfl, fun s hs => (μC s hs).symm, fun u _ => rfl, fun u _ => rfl⟩
  -- the flattened arc is an arc of the triangle beyond the side, in three pieces
  have hpm : y (-1) (t 0) ∈ stdSimplex ℝ (Fin 3) :=
    (liftA (t 0) ⟨h₂.2.le, le_rfl⟩).1
  have hpm' : y (d + 1) (t (d + 1)) ∈ stdSimplex ℝ (Fin 3) :=
    (liftC (t (d + 1)) ⟨le_rfl, h₃.1.le⟩).1
  have liftB : ∀ s ∈ Icc (t 0) (t (d + 1)),
      ∃ h : segmentPath (t 0) (t (d + 1)) (y (-1) (t 0)) (y (d + 1) (t (d + 1))) s ∈
        stdSimplex ℝ (Fin 3), T.faceMap (f (-1)) ⟨_, h⟩ = μ s := fun s hs => by
    obtain ⟨h, e⟩ := hG₀1 s hs
    have hz := segmentPath_mem h0d hpm hpm' hs
    exact ⟨hz, (T.faceMap_eq_of_isSideFlip hne₁.symm hsdT
      (hflP.segmentPath hflP' (t 0) (t (d + 1)) s) h hz).symm.trans
        (e.symm.trans (μB s hs).symm)⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ i, w i =
      if i = 0 then s₂ else if i = 1 then t 0 else if i = 2 then t (d + 1) else s₃ :=
    ⟨_, fun _ => rfl⟩
  have w0 : w 0 = s₂ := by rw [hw, if_pos rfl]
  have w1 : w 1 = t 0 := by rw [hw, if_neg (by omega), if_pos rfl]
  have w2 : w 2 = t (d + 1) := by rw [hw, if_neg (by omega), if_neg (by omega), if_pos rfl]
  have w3 : w 3 = s₃ := by rw [hw, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨y₄, hy₄⟩ : ∃ y₄ : ℕ → ℝ → Fin 3 → ℝ, ∀ i, y₄ i =
      if i = 0 then y (-1) else if i = 1 then
        segmentPath (t 0) (t (d + 1)) (y (-1) (t 0)) (y (d + 1) (t (d + 1)))
      else y (d + 1) := ⟨_, fun _ => rfl⟩
  have Y0 : y₄ 0 = y (-1) := by rw [hy₄, if_pos rfl]
  have Y1 : y₄ 1 = segmentPath (t 0) (t (d + 1)) (y (-1) (t 0)) (y (d + 1) (t (d + 1))) := by
    rw [hy₄, if_neg (by omega), if_pos rfl]
  have Y2 : y₄ 2 = y (d + 1) := by rw [hy₄, if_neg (by omega), if_neg (by omega)]
  have hcases : ∀ p : ℕ → Prop, p 0 → p 1 → p 2 → ∀ i ≤ 2, p i := fun p p0 p1 p2 i hi => by
    interval_cases i <;> assumption
  have hsub : ∀ i ≤ 2, Icc (w i) (w (i + 1)) ⊆ Icc s₂ s₃ := by
    refine hcases _ ?_ ?_ ?_
    · rw [w0, w1]
      exact Icc_subset_Icc le_rfl (h0d.le.trans h₃.1.le)
    · rw [w1, w2]
      exact Icc_subset_Icc h₂.2.le h₃.1.le
    · rw [w2, w3]
      exact Icc_subset_Icc (h₂.2.le.trans h0d.le) le_rfl
  have hwle : ∀ i ≤ 2, w i ≤ w (i + 1) := by
    refine hcases _ ?_ ?_ ?_
    · rw [w0, w1]
      exact h₂.2.le
    · rw [w1, w2]
      exact h0d.le
    · rw [w2, w3]
      exact h₃.1.le
  have hγ₄ : ∀ i ≤ 2, ∀ s ∈ Icc (w i) (w (i + 1)),
      ∃ h : y₄ i s ∈ stdSimplex ℝ (Fin 3), T.faceMap (f (-1)) ⟨y₄ i s, h⟩ = μ s := by
    refine hcases _ ?_ ?_ ?_
    · rw [w0, w1, Y0]
      intro s hs
      obtain ⟨h, e⟩ := liftA s hs
      exact ⟨h, e.trans (μA s hs).symm⟩
    · rw [w1, w2, Y1]
      exact liftB
    · rw [w2, w3, Y2]
      intro s hs
      obtain ⟨h, e⟩ := liftC s hs
      exact ⟨h, e.trans (μC s hs).symm⟩
  have hc₄ : ∀ i ≤ 2, ContinuousOn (y₄ i) (Icc (w i) (w (i + 1))) := by
    refine hcases _ ?_ ?_ ?_
    · rw [w0, w1, Y0]
      exact hyA
    · rw [Y1]
      exact (continuous_segmentPath _ _ _ _).continuousOn
    · rw [w2, w3, Y2]
      exact hyC
  have hJ : ∀ i < 2, y₄ i (w (i + 1)) = y₄ (i + 1) (w (i + 1)) := by
    intro i hi
    interval_cases i
    · rw [w1, Y0, Y1, segmentPath_left]
    · rw [w2, Y1, Y2, segmentPath_right h0d.ne]
  obtain ⟨γ₅, hγ₅, G₃, hG₃c, hG₃0, hG₃1, hG₃a, hG₃b⟩ :=
    T.exists_arc_homotopy_of_lift (n := 2) (w := w) (f := fun _ : ℕ => f (-1)) (y := y₄)
      (γ := μ) (y' := fun _ : ℕ => N) hwle hc₄ (fun i hi => hN.mono (hsub i hi)) hγ₄
      (fun i hi s hs => (hν s (hsub i hi hs)).1.1)
      (fun i hi c _ _ h1 h2 => T.faceMap_congr rfl (by rw [hJ i hi]) h1 h2)
      (by rw [w0, Y0]; exact hN₂) (by rw [w3, Y2]; exact hN₃)
  rw [w0, w3] at hG₃c hG₃0 hG₃1
  rw [w0] at hG₃a
  rw [w3] at hG₃b
  have hs23 : s₂ ≤ s₃ := h₂.2.le.trans (h0d.le.trans h₃.1.le)
  obtain ⟨G, hGc, hG0, hG1, hGa, hGb⟩ := exists_arc_homotopy_trans hs23 H₁
    ⟨G₃, hG₃c, hG₃0, hG₃1, hG₃a, hG₃b⟩
  refine ⟨G, hGc, hG0, fun s hs => ?_, hGa, hGb⟩
  obtain ⟨i, hi, his⟩ := exists_mem_Icc_of_forall_le_succ (n := 2) hwle
    (by rw [w0, w3]; exact hs)
  obtain ⟨h, e⟩ := hγ₅ i hi s his
  obtain ⟨h', e'⟩ := hν s hs
  rw [hG1 s hs, ← e, e', hface]
  rfl

end IdealTriangulation

end Surface
