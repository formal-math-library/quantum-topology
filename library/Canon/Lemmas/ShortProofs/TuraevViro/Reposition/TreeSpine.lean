/-
The trees of paths on the glued triangulations of the seamed trees.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumSurface
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.GluedTree

/-!
# Trees of paths on the seamed trees

A triangulated pair of pants has two paths from the mark of the outgoing circle to those of the
incoming ones, not above the axis, and a triangulated cylinder has a path over the mark.  Glued
along the prism over the middle circles they give three paths on a seamed tree, which are lower
arcs from the mark `1` to the marks of the three holes and branch as slides ask.

## Main definitions

* `IsPantsPaths`, `IsAxisPath`: the paths of the parts.

## Main results

* `exists_leftTree_paths`, `exists_rightTree_paths`: the paths of the trees.
-/

open Set Function Manifold CategoryTheory BordismB Oriented Oriented.CobBicat DefectTQFT
open AbstractSimplicialComplex BordismPresentation.Model PlanarDomain ShortProofs.TuraevViro
open TriangulationB
open scoped ComplexConjugate unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}

/-- The paths `v 0`, `v 1` of a triangulated pair of pants run from the mark of the outgoing circle
to those of the second and of the first incoming one, apart after the start, not above the axis
and off the ends in between. -/
structure IsPantsPaths (ι : BordismB.carrier m → ℂ) (R : TriangulationB m.carrier) {N : ℕ}
    (v : Fin 2 → Fin (N + 1) → Fin R.numVertices) : Prop where
  /-- There is a step. -/
  pos : 0 < N
  /-- The vertices along a path are different. -/
  injective : ∀ i, Function.Injective (v i)
  /-- The steps are edges. -/
  mem_faces : ∀ i (d : Fin N), ({v i d.castSucc, v i d.succ} : Finset _) ∈ R.faces
  /-- The paths start at one vertex. -/
  start_eq : v 1 0 = v 0 0
  /-- They have no other common vertex. -/
  apart : ∀ c d, v 0 c = v 1 d → c = 0 ∧ d = 0
  /-- Their points. -/
  lower : ∀ i (d : Fin N), ∀ u ∈ (closedFace {v i d.castSucc, v i d.succ} : Set (_ → ℝ)),
    ∀ hu : u ∈ R.complex.stdRealization, (ι (R.toHomeomorph ⟨u, hu⟩)).im ≤ 0 ∧
      (u ≠ Pi.single (v i 0) 1 → ∀ z, R.toHomeomorph ⟨u, hu⟩ ≠ m.outCollar (halfLineMk 0, z)) ∧
      (u ≠ Pi.single (v i (Fin.last N)) 1 →
        ∀ z, R.toHomeomorph ⟨u, hu⟩ ≠ m.inCollar (halfLineMk 0, z))
  /-- The point of the start. -/
  point_zero : ∀ hu : Pi.single (v 0 0) (1 : ℝ) ∈ R.complex.stdRealization,
    R.toHomeomorph ⟨_, hu⟩ = m.outCollar (halfLineMk 0, (1 : Circle))
  /-- The points of the ends. -/
  point_last : ∀ i, ∀ hu : Pi.single (v i (Fin.last N)) (1 : ℝ) ∈ R.complex.stdRealization,
    R.toHomeomorph ⟨_, hu⟩ =
      m.inCollar (halfLineMk 0, ![Sum.inr (1 : Circle), Sum.inl (1 : Circle)] i)

/-- The path `v` of a triangulated cylinder runs over the mark to its incoming end. -/
structure IsAxisPath (R : TriangulationB (cylinder circle).carrier) {N : ℕ}
    (v : Fin (N + 1) → Fin R.numVertices) : Prop where
  /-- The vertices are different. -/
  injective : Function.Injective v
  /-- The steps are edges. -/
  mem_faces : ∀ d : Fin N, ({v d.castSucc, v d.succ} : Finset _) ∈ R.faces
  /-- Their points. -/
  lower : ∀ d : Fin N, ∀ u ∈ (closedFace {v d.castSucc, v d.succ} : Set (_ → ℝ)),
    ∀ hu : u ∈ R.complex.stdRealization,
      (cylinderDiffeomorph circle (R.toHomeomorph ⟨u, hu⟩)).2 = (1 : Circle) ∧
      (u ≠ Pi.single (v (Fin.last N)) 1 →
        R.toHomeomorph ⟨u, hu⟩ ≠ (cylinder circle).inCollar (halfLineMk 0, (1 : Circle)))
  /-- The point of the end. -/
  point_last : ∀ hu : Pi.single (v (Fin.last N)) (1 : ℝ) ∈ R.complex.stdRealization,
    R.toHomeomorph ⟨_, hu⟩ = (cylinder circle).inCollar (halfLineMk 0, (1 : Circle))

/-- A point of a step carried by an embedding of the vertices comes from the step. -/
private theorem exists_step {X X₁ : Type*} [TopologicalSpace X] [TopologicalSpace X₁]
    {A : TriangulationB X} {T₁ : TriangulationB X₁} {g : Fin T₁.numVertices → Fin A.numVertices}
    {j : X₁ → X}
    (hp : ∀ (x : stdSimplex ℝ (Fin T₁.numVertices))
      (hx : (x : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization)
      (hy : (stdSimplex.map g x : Fin A.numVertices → ℝ) ∈ A.complex.stdRealization),
      A.toHomeomorph ⟨_, hy⟩ = j (T₁.toHomeomorph ⟨_, hx⟩))
    {p q : Fin T₁.numVertices} (hpq : ({p, q} : Finset _) ∈ T₁.faces)
    {u : Fin A.numVertices → ℝ} (hu : u ∈ closedFace {g p, g q})
    (hu' : u ∈ A.complex.stdRealization) :
    ∃ w, ∃ hw : w ∈ T₁.complex.stdRealization, w ∈ closedFace {p, q} ∧
      (∀ z, u ≠ Pi.single (g z) 1 → w ≠ Pi.single z 1) ∧
      A.toHomeomorph ⟨u, hu'⟩ = j (T₁.toHomeomorph ⟨w, hw⟩) := by
  classical
  obtain ⟨w, hw, e⟩ := exists_affineImage_eq g (s := {p, q})
    (by simpa [Finset.image_insert] using hu)
  subst e
  have hw' : w ∈ T₁.complex.stdRealization := mem_iUnion₂.2 ⟨_, hpq, hw⟩
  exact ⟨w, hw', hw, fun z hne e => hne (by rw [e, affineImage_single]), hp ⟨w, hw.1⟩ hw' hu'⟩

/-- The point of a vertex carried by an embedding of the vertices. -/
private theorem point_single {X X₁ : Type*} [TopologicalSpace X] [TopologicalSpace X₁]
    {A : TriangulationB X} {T₁ : TriangulationB X₁} {g : Fin T₁.numVertices → Fin A.numVertices}
    {j : X₁ → X}
    (hp : ∀ (x : stdSimplex ℝ (Fin T₁.numVertices))
      (hx : (x : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization)
      (hy : (stdSimplex.map g x : Fin A.numVertices → ℝ) ∈ A.complex.stdRealization),
      A.toHomeomorph ⟨_, hy⟩ = j (T₁.toHomeomorph ⟨_, hx⟩))
    {z : Fin T₁.numVertices} {p : Finset (Fin T₁.numVertices)} (hp' : p ∈ T₁.faces) (hz : z ∈ p)
    {z' : Fin A.numVertices} (hz' : g z = z')
    (hy : Pi.single z' (1 : ℝ) ∈ A.complex.stdRealization) :
    ∃ hu : Pi.single z (1 : ℝ) ∈ T₁.complex.stdRealization,
      A.toHomeomorph ⟨_, hy⟩ = j (T₁.toHomeomorph ⟨_, hu⟩) := by
  classical
  subst hz'
  have hu : Pi.single z (1 : ℝ) ∈ T₁.complex.stdRealization :=
    mem_iUnion₂.2 ⟨_, hp', DiscMoves.single_mem_closedFace hz⟩
  have hm : (stdSimplex.map g ⟨Pi.single z (1 : ℝ), single_mem_stdSimplex ℝ _⟩ :
      Fin A.numVertices → ℝ) = Pi.single (g z) 1 := affineImage_single g _ _
  exact ⟨hu, (congrArg A.toHomeomorph (Subtype.ext hm.symm)).trans (hp _ hu (hm.symm ▸ hy))⟩

variable (m) in
/-- The marks of the three holes of the seamed left tree. -/
def leftMark : Fin 3 → (seamedLeft m).carrier :=
  ![(seamedLeft m).inCollar (halfLineMk 0, Sum.inl (Sum.inl (1 : Circle))),
    (seamedLeft m).inCollar (halfLineMk 0, Sum.inl (Sum.inr (1 : Circle))),
    (seamedLeft m).inCollar (halfLineMk 0, Sum.inr (1 : Circle))]

variable (m) in
/-- The marks of the three holes of the seamed right tree. -/
def rightMark : Fin 3 → (seamedRight m).carrier :=
  ![(seamedRight m).inCollar (halfLineMk 0, Sum.inl (Sum.inl (1 : Circle))),
    (seamedRight m).inCollar (halfLineMk 0, Sum.inl (Sum.inr (1 : Circle))),
    (seamedRight m).inCollar (halfLineMk 0, Sum.inr (1 : Circle))]

/-- **The paths of the seamed left tree.**  The second runs with the first through the seam, the
third is apart from both after the start.  They are lower arcs from the mark `1` to the marks of
the holes. -/
theorem exists_leftTree_paths (hM : IsTreeModels m ι ιC ιL ιR) (hs : IsStandardPants m ι)
    {C : TriangulationB (seamedLeft m).carrier}
    {A : TriangulationB (homSum m (𝟙 (CobBicat.of circle))).carrier}
    {T₁ : TriangulationB m.carrier} {T₂ : TriangulationB (cylinder circle).carrier}
    {i₁ : Fin T₁.numVertices → Fin A.numVertices} {i₂ : Fin T₂.numVertices → Fin A.numVertices}
    (hA : IsSumTriangulation A T₁ T₂ (Homeomorph.refl _) i₁ i₂)
    {R : TriangulationB m.carrier} {T : TriangulationB (circle.sum circle).carrier}
    {a : Fin T.numVertices → Fin A.numVertices} {b : Fin T.numVertices → Fin R.numVertices}
    {gA : Fin A.numVertices → Fin C.numVertices} {gR : Fin R.numVertices → Fin C.numVertices}
    (h : IsPrismGlued (m := 1) C A R T a b
      (glueL _ m ∘ glueL (homSum m (𝟙 (CobBicat.of circle)))
        (cylinder (circle.sum circle))) (glueR _ m)
      (glueL _ m ∘ glueR (homSum m (𝟙 (CobBicat.of circle)))
        (cylinder (circle.sum circle))) gA gR)
    {N : ℕ} {vR : Fin 2 → Fin (N + 1) → Fin R.numVertices}
    {vP : Fin 2 → Fin (N + 1) → Fin T₁.numVertices} {vI : Fin (N + 1) → Fin T₂.numVertices}
    (hR : IsPantsPaths ι R vR) (hP : IsPantsPaths ι T₁ vP) (hI : IsAxisPath T₂ vI)
    {x₁ x₂ : Fin T.numVertices} (hb₁ : vR 1 (Fin.last N) = b x₁) (ha₁ : i₁ (vP 0 0) = a x₁)
    (hb₂ : vR 0 (Fin.last N) = b x₂) (ha₂ : i₂ (vI 0) = a x₂)
    (hx : ∀ x ∈ [x₁, x₂], {x} ∈ T.faces ∧ ∀ hu : Pi.single x (1 : ℝ) ∈ T.complex.stdRealization,
      Sum.elim id id (T.toHomeomorph ⟨_, hu⟩) = (1 : Circle)) :
    ∃ (v : Fin 3 → Fin (N + N + 1 + 1) → Fin C.numVertices)
      (α : Fin 3 → ℝ → (seamedLeft m).carrier),
      v = ![gluedPath gA gR (i₁ ∘ vP 1) (vR 1), gluedPath gA gR (i₁ ∘ vP 0) (vR 1),
        gluedPath gA gR (i₂ ∘ vI) (vR 0)] ∧
      (∀ l, Function.Injective (v l)) ∧
      (∀ l (c : Fin (N + N + 1)), ({v l c.castSucc, v l c.succ} : Finset _) ∈ C.faces) ∧
      (∀ l, IsPathCurve (L := C.complex) C.toHomeomorph (v l) (α l)) ∧
      (∀ l, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
        ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m l) (α l)) ∧
      (∀ l, (ιL ∘ seamedLeftMap m) (leftMark m l) = ((leftCentres l + 1 / 144 : ℝ) : ℂ) ∧
        leftMark m l ∈ rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144) ∧
      (∀ l, l ≠ 0 → leftCentres l + 1 / 144 ∈ Ioo (leftCentres 0 + 1 / 144) 1 ∧
        ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (α l) (Icc 0 t) (α 0 '' Icc 0 1) ∧
          ∀ s ∈ Ioo t 1, α l s ∉ α 0 '' Icc 0 1) ∧
      ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j →
        ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t := by
  let w : Fin 3 → Fin (N + 1) → Fin A.numVertices := ![i₁ ∘ vP 1, i₁ ∘ vP 0, i₂ ∘ vI]
  let p : Fin 3 → Fin (N + 1) → Fin R.numVertices := ![vR 1, vR 1, vR 0]
  let x : Fin 3 → Fin T.numVertices := ![x₁, x₁, x₂]
  let v : Fin 3 → Fin (N + N + 1 + 1) → Fin C.numVertices := fun l => gluedPath gA gR (w l) (p l)
  have hb : ∀ l, p l (Fin.last N) = b (x l) := fun l => by fin_cases l <;> assumption
  have ha : ∀ l, w l 0 = a (x l) := fun l => by
    fin_cases l
    exacts [(congrArg i₁ hP.start_eq).trans ha₁, ha₁, ha₂]
  have hx' : ∀ l, {x l} ∈ T.faces ∧ ∀ hu : Pi.single (x l) (1 : ℝ) ∈ T.complex.stdRealization,
      Sum.elim id id (T.toHomeomorph ⟨_, hu⟩) = (1 : Circle) := fun l => hx _ (by
    fin_cases l <;> simp [x])
  have hwe : ∀ l (d : Fin N), ({w l d.castSucc, w l d.succ} : Finset _) ∈ A.faces := fun l d => by
    fin_cases l
    exacts [(hA.faces_iff _).2 (Or.inl ⟨_, hP.mem_faces 1 d, by simp [w]⟩),
      (hA.faces_iff _).2 (Or.inl ⟨_, hP.mem_faces 0 d, by simp [w]⟩),
      (hA.faces_iff _).2 (Or.inr ⟨_, hI.mem_faces d, by simp [w]⟩)]
  have hpe : ∀ l (d : Fin N), ({p l d.castSucc, p l d.succ} : Finset _) ∈ R.faces := fun l d => by
    fin_cases l <;> exact hR.mem_faces _ d
  have hwi : ∀ l, Function.Injective (w l) := fun l => by
    fin_cases l
    exacts [hA.strictMono_left.injective.comp (hP.injective 1),
      hA.strictMono_left.injective.comp (hP.injective 0),
      hA.strictMono_right.injective.comp hI.injective]
  have hpi : ∀ l, Function.Injective (p l) := fun l => by fin_cases l <;> exact hR.injective _
  have hve : ∀ l (c : Fin (N + N + 1)), ({v l c.castSucc, v l c.succ} : Finset _) ∈ C.faces :=
    fun l => h.gluedPath_mem_faces (hb l) (ha l) (hx' l).1 (hwe l) (hpe l)
  have hvi : ∀ l, Function.Injective (v l) := fun l => h.gluedPath_injective (hwi l) (hpi l)
  choose α hαv hαc hαi using fun l =>
    exists_isPathCurve (L := C.complex) C.toHomeomorph (Nat.succ_pos _) (hvi l) (hve l)
  have hlow : ∀ l, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
      (α l 0) (α l 1) (α l) := fun l => by
    refine isLowerArc_gluedPath_left hM hs h (hwi l) (hpi l) (hb l) (ha l) (hx' l).1 (hx' l).2
      (hwe l) (hpe l) (fun d u hu hu' hne => ?_) (fun d u hu hu' hne => ?_) (hαv l)
    · fin_cases l
      all_goals
        obtain ⟨h1, h2, -⟩ := hR.lower _ d u hu hu'
        refine ⟨h2 ?_, h1⟩
      exacts [hne, hne, hne]
    · fin_cases l
      · obtain ⟨z, hz, hzm, hzne, e⟩ := exists_step hA.point_left (hP.mem_faces 1 d) hu hu'
        obtain ⟨h1, -, h3⟩ := hP.lower 1 d z hzm hz
        exact Or.inl ⟨_, e, h3 (hzne _ hne), h1⟩
      · obtain ⟨z, hz, hzm, hzne, e⟩ := exists_step hA.point_left (hP.mem_faces 0 d) hu hu'
        obtain ⟨h1, -, h3⟩ := hP.lower 0 d z hzm hz
        exact Or.inl ⟨_, e, h3 (hzne _ hne), h1⟩
      · obtain ⟨z, hz, hzm, hzne, e⟩ := exists_step hA.point_right (hI.mem_faces d) hu hu'
        obtain ⟨h1, h2⟩ := hI.lower d z hzm hz
        exact Or.inr ⟨_, e, h1, h2 (hzne _ hne)⟩
  have hz0 : ∀ l, p l 0 = vR 0 0 := fun l => by
    fin_cases l
    exacts [hR.start_eq, hR.start_eq, rfl]
  have hstart : ∀ l, α l 0 = (seamedLeft m).outCollar (halfLineMk 0, (1 : Circle)) := fun l => by
    obtain ⟨hy, e⟩ := (hαv l).apply_zero
    have e0 : gR (vR 0 0) = v l 0 :=
      ((gluedPath_of_le (d := 0) rfl).trans (congrArg gR (hz0 l))).symm
    obtain ⟨hu, e'⟩ := point_single h.point_right (hR.mem_faces 0 ⟨0, hR.pos⟩)
      (z := vR 0 0) (by simp) e0 hy
    rw [e, e', hR.point_zero hu]
    rfl
  have hend : ∀ l, α l 1 = leftMark m l := fun l => by
    obtain ⟨hy, e⟩ := (hαv l).apply_one
    have e1 : gA (w l (Fin.last N)) = v l (Fin.last _) :=
      (gluedPath_of_lt (d := Fin.last N) (by simp; omega)).symm
    have hlast : ∀ {n : ℕ} (u : Fin (N + 1) → Fin n),
        u (Fin.last N) ∈ ({u (⟨N - 1, Nat.sub_lt hR.pos one_pos⟩ : Fin N).castSucc,
          u (⟨N - 1, Nat.sub_lt hR.pos one_pos⟩ : Fin N).succ} : Finset (Fin n)) := fun u =>
      Finset.mem_insert_of_mem (Finset.mem_singleton.2 (congrArg u
        (Fin.ext (by simp; have := hR.pos; omega))))
    obtain ⟨hu, e'⟩ := point_single h.point_left (hwe l _) (hlast (w l)) e1 hy
    rw [e, e']
    fin_cases l
    · obtain ⟨hu', e''⟩ := point_single hA.point_left (hP.mem_faces 1 _) (hlast (vP 1)) rfl hu
      exact (congrArg _ (e''.trans (congrArg Sum.inl (hP.point_last 1 hu')))).trans rfl
    · obtain ⟨hu', e''⟩ := point_single hA.point_left (hP.mem_faces 0 _) (hlast (vP 0)) rfl hu
      exact (congrArg _ (e''.trans (congrArg Sum.inl (hP.point_last 0 hu')))).trans rfl
    · obtain ⟨hu', e''⟩ := point_single hA.point_right (hI.mem_faces _) (hlast vI) rfl hu
      exact (congrArg _ (e''.trans (congrArg Sum.inr (hI.point_last hu')))).trans rfl
  have hlow' : ∀ l, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
      ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m l) (α l) := fun l => by
    rw [← hstart l, ← hend l]
    exact hlow l
  have hne : ∀ z u, gR u ≠ gA z := fun z u => (h.lt z u).ne
  have hgA := h.strictMono_left.injective
  have hgR := h.strictMono_right.injective
  have h21 : ∀ k k', k = 0 ∨ k = 1 → k' = 2 → ∀ c : Fin (N + N + 1 + 1), 0 < (c : ℕ) →
      ∀ c', v k' c ≠ v k c' ∧ v k c ≠ v k' c' := by
    intro k k' hk hk' c hc c'
    subst hk'
    obtain ⟨i, rfl, hwk⟩ : ∃ i : Fin 2, k = ![1, 0] i ∧ w k = i₁ ∘ vP i := by
      rcases hk with rfl | rfl
      exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    refine ⟨gluedPath_ne hgA hgR hne (fun d d' hd _ e => ?_) fun d d' _ _ e => ?_,
      gluedPath_ne hgA hgR hne (fun d d' hd _ e => ?_) fun d d' _ _ e => ?_⟩
    · have hp : p (![1, 0] i) = vR 1 := by fin_cases i <;> rfl
      rw [hp] at e
      have := (hR.apart d d' e).1
      simp [this] at hd
      omega
    · rw [hwk] at e
      exact hA.ne _ _ e.symm
    · have hp : p (![1, 0] i) = vR 1 := by fin_cases i <;> rfl
      rw [hp] at e
      have := (hR.apart d' d e.symm).2
      simp [this] at hd
      omega
    · rw [hwk] at e
      exact hA.ne _ _ e
  have hpos : 0 < N + N + 1 := Nat.succ_pos _
  refine ⟨v, α, ?_, hvi, hve, hαv, hlow', fun l => ?_, fun l hl => ?_, fun i j hi hj hij => ?_⟩
  · funext l
    fin_cases l <;> rfl
  · refine ⟨?_, (mem_rimPoints_seamedLeft_iff hM _).2 (Or.inl ?_)⟩
    · have hκ : ∀ r : ℝ, ((r : ℂ) + ((1 / 144 : ℝ) : ℂ) * ((1 : Circle) : ℂ)) =
          ((r + 1 / 144 : ℝ) : ℂ) := fun r => by simp
      fin_cases l <;> exact ((isAxialModel_seamedLeft hM).inCollar_zero _).trans (hκ _)
    · fin_cases l <;> exact ⟨_, rfl⟩
  · refine ⟨by fin_cases l <;> first | exact absurd rfl hl | norm_num [leftCentres], ?_⟩
    fin_cases l
    · exact absurd rfl hl
    · refine IsPathCurve.exists_branch (j := N + 1) (by have := hR.pos; omega) (hvi 1) (hvi 0)
        (hαv 1) (hαv 0) (fun c hc => gluedPath_shared (congrArg i₁ hP.start_eq.symm) hc)
        fun c hc c' => gluedPath_ne hgA hgR hne (fun d _ hd _ => ?_) fun d d' hd _ e => ?_
      · have := d.isLt
        omega
      · have := (hP.apart d d' (hA.strictMono_left.injective e)).1
        simp [this] at hd
        omega
    · refine IsPathCurve.exists_branch (j := 0) hpos (hvi 2) (hvi 0) (hαv 2) (hαv 0)
        (fun c hc => ?_) fun c hc c' => (h21 0 2 (Or.inl rfl) rfl c hc c').1
      obtain rfl : c = 0 := Fin.ext (by simpa using hc)
      exact ((gluedPath_of_le (d := 0) rfl).trans (congrArg gR (hz0 2))).trans
        ((gluedPath_of_le (d := 0) rfl).trans (congrArg gR (hz0 0))).symm
  · intro s hs t ht e
    have hs' : s ∈ Ioo (((0 : ℕ) : ℝ) / ((N + N + 1 : ℕ) : ℝ)) 1 := by simpa using hs
    have key : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ c : Fin (N + N + 1 + 1), 0 < (c : ℕ) →
        ∀ c', v i c ≠ v j c' := by
      intro i j hi hj hij c hc c'
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hi
          | exact absurd rfl hj
          | exact absurd rfl hij
          | exact (h21 1 2 (Or.inr rfl) rfl c hc c').1
          | exact (h21 1 2 (Or.inr rfl) rfl c hc c').2
    exact IsPathCurve.notMem_image_of_shared hpos hpos (hvi j) (hvi i) (hαv i) (hαv j)
      (key i j hi hj hij) hs' ⟨t, ht, e.symm⟩

/-- **The paths of the seamed right tree.**  The third runs with the second through the seam, the
first is apart from both after the start.  They are lower arcs from the mark `1` to the marks of
the holes. -/
theorem exists_rightTree_paths (hM : IsTreeModels m ι ιC ιL ιR) (hs : IsStandardPants m ι)
    {C : TriangulationB (seamedRight m).carrier}
    {A : TriangulationB (homSum (𝟙 (CobBicat.of circle)) m).carrier}
    {T₁ : TriangulationB (cylinder circle).carrier} {T₂ : TriangulationB m.carrier}
    {i₁ : Fin T₁.numVertices → Fin A.numVertices} {i₂ : Fin T₂.numVertices → Fin A.numVertices}
    (hA : IsSumTriangulation A T₁ T₂ (Homeomorph.refl _) i₁ i₂)
    {R : TriangulationB m.carrier} {T : TriangulationB (circle.sum circle).carrier}
    {a : Fin T.numVertices → Fin A.numVertices} {b : Fin T.numVertices → Fin R.numVertices}
    {gA : Fin A.numVertices → Fin C.numVertices} {gR : Fin R.numVertices → Fin C.numVertices}
    (h : IsPrismGlued (m := 1) C A R T a b
      (glueL _ m ∘ glueL (homSum (𝟙 (CobBicat.of circle)) m)
        (cylinder (circle.sum circle))) (glueR _ m)
      (glueL _ m ∘ glueR (homSum (𝟙 (CobBicat.of circle)) m)
        (cylinder (circle.sum circle))) gA gR)
    {N : ℕ} {vR : Fin 2 → Fin (N + 1) → Fin R.numVertices}
    {vI : Fin (N + 1) → Fin T₁.numVertices} {vP : Fin 2 → Fin (N + 1) → Fin T₂.numVertices}
    (hR : IsPantsPaths ι R vR) (hI : IsAxisPath T₁ vI) (hP : IsPantsPaths ι T₂ vP)
    {x₁ x₂ : Fin T.numVertices} (hb₁ : vR 1 (Fin.last N) = b x₁) (ha₁ : i₁ (vI 0) = a x₁)
    (hb₂ : vR 0 (Fin.last N) = b x₂) (ha₂ : i₂ (vP 0 0) = a x₂)
    (hx : ∀ x ∈ [x₁, x₂], {x} ∈ T.faces ∧ ∀ hu : Pi.single x (1 : ℝ) ∈ T.complex.stdRealization,
      Sum.elim id id (T.toHomeomorph ⟨_, hu⟩) = (1 : Circle)) :
    ∃ (v : Fin 3 → Fin (N + N + 1 + 1) → Fin C.numVertices)
      (α : Fin 3 → ℝ → (seamedRight m).carrier),
      v = ![gluedPath gA gR (i₁ ∘ vI) (vR 1), gluedPath gA gR (i₂ ∘ vP 1) (vR 0),
        gluedPath gA gR (i₂ ∘ vP 0) (vR 0)] ∧
      (∀ l, Function.Injective (v l)) ∧
      (∀ l (c : Fin (N + N + 1)), ({v l c.castSucc, v l c.succ} : Finset _) ∈ C.faces) ∧
      (∀ l, IsPathCurve (L := C.complex) C.toHomeomorph (v l) (α l)) ∧
      (∀ l, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
        ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m l) (α l)) ∧
      (∀ l, (ιR ∘ seamedRightMap m) (rightMark m l) = ((rightCentres l + 1 / 144 : ℝ) : ℂ) ∧
        rightMark m l ∈ rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144) ∧
      (∀ l, l ≠ 1 → l ≠ 0 → rightCentres l + 1 / 144 ∈ Ioo (rightCentres 1 + 1 / 144) 1 ∧
        ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (α l) (Icc 0 t) (α 1 '' Icc 0 1) ∧
          ∀ s ∈ Ioo t 1, α l s ∉ α 1 '' Icc 0 1) ∧
      ∀ i j, i ≠ j → i = 0 ∨ j = 0 →
        ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t := by
  let w : Fin 3 → Fin (N + 1) → Fin A.numVertices := ![i₁ ∘ vI, i₂ ∘ vP 1, i₂ ∘ vP 0]
  let p : Fin 3 → Fin (N + 1) → Fin R.numVertices := ![vR 1, vR 0, vR 0]
  let x : Fin 3 → Fin T.numVertices := ![x₁, x₂, x₂]
  let v : Fin 3 → Fin (N + N + 1 + 1) → Fin C.numVertices := fun l => gluedPath gA gR (w l) (p l)
  have hb : ∀ l, p l (Fin.last N) = b (x l) := fun l => by fin_cases l <;> assumption
  have ha : ∀ l, w l 0 = a (x l) := fun l => by
    fin_cases l
    exacts [ha₁, (congrArg i₂ hP.start_eq).trans ha₂, ha₂]
  have hx' : ∀ l, {x l} ∈ T.faces ∧ ∀ hu : Pi.single (x l) (1 : ℝ) ∈ T.complex.stdRealization,
      Sum.elim id id (T.toHomeomorph ⟨_, hu⟩) = (1 : Circle) := fun l => hx _ (by
    fin_cases l <;> simp [x])
  have hwe : ∀ l (d : Fin N), ({w l d.castSucc, w l d.succ} : Finset _) ∈ A.faces := fun l d => by
    fin_cases l
    exacts [(hA.faces_iff _).2 (Or.inl ⟨_, hI.mem_faces d, by simp [w]⟩),
      (hA.faces_iff _).2 (Or.inr ⟨_, hP.mem_faces 1 d, by simp [w]⟩),
      (hA.faces_iff _).2 (Or.inr ⟨_, hP.mem_faces 0 d, by simp [w]⟩)]
  have hpe : ∀ l (d : Fin N), ({p l d.castSucc, p l d.succ} : Finset _) ∈ R.faces := fun l d => by
    fin_cases l <;> exact hR.mem_faces _ d
  have hwi : ∀ l, Function.Injective (w l) := fun l => by
    fin_cases l
    exacts [hA.strictMono_left.injective.comp hI.injective,
      hA.strictMono_right.injective.comp (hP.injective 1),
      hA.strictMono_right.injective.comp (hP.injective 0)]
  have hpi : ∀ l, Function.Injective (p l) := fun l => by fin_cases l <;> exact hR.injective _
  have hve : ∀ l (c : Fin (N + N + 1)), ({v l c.castSucc, v l c.succ} : Finset _) ∈ C.faces :=
    fun l => h.gluedPath_mem_faces (hb l) (ha l) (hx' l).1 (hwe l) (hpe l)
  have hvi : ∀ l, Function.Injective (v l) := fun l => h.gluedPath_injective (hwi l) (hpi l)
  choose α hαv hαc hαi using fun l =>
    exists_isPathCurve (L := C.complex) C.toHomeomorph (Nat.succ_pos _) (hvi l) (hve l)
  have hlow : ∀ l, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      (α l 0) (α l 1) (α l) := fun l => by
    refine isLowerArc_gluedPath_right hM hs h (hwi l) (hpi l) (hb l) (ha l) (hx' l).1 (hx' l).2
      (hwe l) (hpe l) (fun d u hu hu' hne => ?_) (fun d u hu hu' hne => ?_) (hαv l)
    · fin_cases l
      all_goals
        obtain ⟨h1, h2, -⟩ := hR.lower _ d u hu hu'
        refine ⟨h2 ?_, h1⟩
      exacts [hne, hne, hne]
    · fin_cases l
      · obtain ⟨z, hz, hzm, hzne, e⟩ := exists_step hA.point_left (hI.mem_faces d) hu hu'
        obtain ⟨h1, h2⟩ := hI.lower d z hzm hz
        exact Or.inr ⟨_, e, h1, h2 (hzne _ hne)⟩
      · obtain ⟨z, hz, hzm, hzne, e⟩ := exists_step hA.point_right (hP.mem_faces 1 d) hu hu'
        obtain ⟨h1, -, h3⟩ := hP.lower 1 d z hzm hz
        exact Or.inl ⟨_, e, h3 (hzne _ hne), h1⟩
      · obtain ⟨z, hz, hzm, hzne, e⟩ := exists_step hA.point_right (hP.mem_faces 0 d) hu hu'
        obtain ⟨h1, -, h3⟩ := hP.lower 0 d z hzm hz
        exact Or.inl ⟨_, e, h3 (hzne _ hne), h1⟩
  have hz0 : ∀ l, p l 0 = vR 0 0 := fun l => by
    fin_cases l
    exacts [hR.start_eq, rfl, rfl]
  have hstart : ∀ l, α l 0 = (seamedRight m).outCollar (halfLineMk 0, (1 : Circle)) := fun l => by
    obtain ⟨hy, e⟩ := (hαv l).apply_zero
    have e0 : gR (vR 0 0) = v l 0 :=
      ((gluedPath_of_le (d := 0) rfl).trans (congrArg gR (hz0 l))).symm
    obtain ⟨hu, e'⟩ := point_single h.point_right (hR.mem_faces 0 ⟨0, hR.pos⟩)
      (z := vR 0 0) (by simp) e0 hy
    rw [e, e', hR.point_zero hu]
    rfl
  have hend : ∀ l, α l 1 = rightMark m l := fun l => by
    obtain ⟨hy, e⟩ := (hαv l).apply_one
    have e1 : gA (w l (Fin.last N)) = v l (Fin.last _) :=
      (gluedPath_of_lt (d := Fin.last N) (by simp; omega)).symm
    have hlast : ∀ {n : ℕ} (u : Fin (N + 1) → Fin n),
        u (Fin.last N) ∈ ({u (⟨N - 1, Nat.sub_lt hR.pos one_pos⟩ : Fin N).castSucc,
          u (⟨N - 1, Nat.sub_lt hR.pos one_pos⟩ : Fin N).succ} : Finset (Fin n)) := fun u =>
      Finset.mem_insert_of_mem (Finset.mem_singleton.2 (congrArg u
        (Fin.ext (by simp; have := hR.pos; omega))))
    obtain ⟨hu, e'⟩ := point_single h.point_left (hwe l _) (hlast (w l)) e1 hy
    rw [e, e']
    fin_cases l
    · obtain ⟨hu', e''⟩ := point_single hA.point_left (hI.mem_faces _) (hlast vI) rfl hu
      exact (congrArg _ (e''.trans (congrArg Sum.inl (hI.point_last hu')))).trans rfl
    · obtain ⟨hu', e''⟩ := point_single hA.point_right (hP.mem_faces 1 _) (hlast (vP 1)) rfl hu
      exact (congrArg _ (e''.trans (congrArg Sum.inr (hP.point_last 1 hu')))).trans rfl
    · obtain ⟨hu', e''⟩ := point_single hA.point_right (hP.mem_faces 0 _) (hlast (vP 0)) rfl hu
      exact (congrArg _ (e''.trans (congrArg Sum.inr (hP.point_last 0 hu')))).trans rfl
  have hlow' : ∀ l, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m l) (α l) := fun l => by
    rw [← hstart l, ← hend l]
    exact hlow l
  have hne : ∀ z u, gR u ≠ gA z := fun z u => (h.lt z u).ne
  have hgA := h.strictMono_left.injective
  have hgR := h.strictMono_right.injective
  have h10 : ∀ k, k ≠ 0 → ∀ c : Fin (N + N + 1 + 1), 0 < (c : ℕ) →
      ∀ c', v 0 c ≠ v k c' ∧ v k c ≠ v 0 c' := by
    intro k hk c hc c'
    obtain ⟨hpk, i, hwk⟩ : p k = vR 0 ∧ ∃ i : Fin 2, w k = i₂ ∘ vP i := by
      fin_cases k
      exacts [absurd rfl hk, ⟨rfl, 1, rfl⟩, ⟨rfl, 0, rfl⟩]
    refine ⟨gluedPath_ne hgA hgR hne (fun d d' hd _ e => ?_) fun d d' _ _ e => ?_,
      gluedPath_ne hgA hgR hne (fun d d' hd _ e => ?_) fun d d' _ _ e => ?_⟩
    · rw [hpk] at e
      have := (hR.apart d' d e.symm).2
      simp [this] at hd
      omega
    · rw [hwk] at e
      exact hA.ne _ _ e
    · rw [hpk] at e
      have := (hR.apart d d' e).1
      simp [this] at hd
      omega
    · rw [hwk] at e
      exact hA.ne _ _ e.symm
  have hpos : 0 < N + N + 1 := Nat.succ_pos _
  refine ⟨v, α, ?_, hvi, hve, hαv, hlow', fun l => ?_, fun l hl hl' => ?_, fun i j hij h0 => ?_⟩
  · funext l
    fin_cases l <;> rfl
  · refine ⟨?_, (mem_rimPoints_seamedRight_iff hM _).2 (Or.inl ?_)⟩
    · have hκ : ∀ r : ℝ, ((r : ℂ) + ((1 / 144 : ℝ) : ℂ) * ((1 : Circle) : ℂ)) =
          ((r + 1 / 144 : ℝ) : ℂ) := fun r => by simp
      fin_cases l <;> exact ((isAxialModel_seamedRight hM).inCollar_zero _).trans (hκ _)
    · fin_cases l <;> exact ⟨_, rfl⟩
  · obtain rfl : l = 2 := by revert hl hl'; fin_cases l <;> simp
    refine ⟨by simp [rightCentres]; norm_num, IsPathCurve.exists_branch (j := N + 1)
      (by have := hR.pos; omega) (hvi 2) (hvi 1) (hαv 2) (hαv 1)
      (fun c hc => gluedPath_shared (congrArg i₂ hP.start_eq.symm) hc)
      fun c hc c' => gluedPath_ne hgA hgR hne (fun d _ hd _ => ?_) fun d d' hd _ e => ?_⟩
    · have := d.isLt
      omega
    · have := (hP.apart d d' (hA.strictMono_right.injective e)).1
      simp [this] at hd
      omega
  · intro s hs t ht e
    have hs' : s ∈ Ioo (((0 : ℕ) : ℝ) / ((N + N + 1 : ℕ) : ℝ)) 1 := by simpa using hs
    refine IsPathCurve.notMem_image_of_shared hpos hpos (hvi j) (hvi i) (hαv i) (hαv j)
      (fun c hc c' => ?_) hs' ⟨t, ht, e.symm⟩
    rcases h0 with rfl | rfl
    · exact (h10 j hij.symm c hc c').1
    · exact (h10 i hij c hc c').2

end ShortProofs.TuraevViroExtended
