/-
Framings of the height of the cup and the cap.
-/
import Canon.Lemmas.Published5.EmbeddedFraming
import Canon.Lemmas.Published5.PlaneArc

/-!
# The height of arcs of parabolas

The height of a piece of the parabola `t = a v² + c` that contains the vertex is a framed function,
with one critical point, of index `0` for `a > 0` and of index `1` for `a < 0`.  The cup and the cap
are such pieces.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

variable {a c : ℝ} {S U : Set Plane}

section Arc

variable (ha : a ≠ 0) (hU : IsOpen U)
  (hS : S = {v | v (Sum.inr 0) = a * v (Sum.inl 0) ^ 2 + c} ∩ U)

include ha hU hS

/-- The height of a piece of the parabola `t = a v² + c` is a framed function, with any sign `σ` at
a maximum. -/
theorem exists_framedFunctionOn_arc (σ : ℝ) (hσ : σ ^ 2 = 1) : ∃ F : FramedFunctionOn 1 S,
    (∀ b, F.toFun b = b.1 (Sum.inr 0)) ∧ F.IsOfClass {G | G.IsKTypical (if a < 0 then 1 else 0)} ∧
      (∀ h, a < 0 → F.frame ⟨FramedFunction.arcPoint a c 0, h⟩ 0 (Sum.inl 0) = σ / √(-a)) := by
  have hS' := mem_range_of_mem_arc hU hS
  obtain ⟨F, h1, h2⟩ := FramedFunctionOn.exists_of_framedFunction (isSmoothEmbedding_arcPoint a c)
    (FramedFunction.parabola σ a c hσ ha) hS'
  refine ⟨F, ?_, ?_, fun h h' => ?_⟩
  · rintro ⟨b, hb⟩
    obtain ⟨x, rfl⟩ := (hS' b hb).1
    exact (h1 x hb).trans FramedFunction.arcPoint_inr.symm
  · rintro ⟨b, hb⟩
    obtain ⟨⟨x, rfl⟩, h⟩ := hS' b hb
    exact ⟨_, _, ((FramedFunction.isKTypical_parabola_iff ha).2 le_rfl).translate x,
      FramedFunctionOn.isFramedCoordinateSystem_of_framedFunction (isSmoothEmbedding_arcPoint a c)
        h1 hb h
        (h2 x hb)⟩
  · rw [h2 0 h, FramedFunction.framingVector_parabola_zero ha h', FramedFunction.fderiv_arcPoint]
    simp

variable {F : FramedFunctionOn 1 S} (hF : ∀ b, F.toFun b = b.1 (Sum.inr 0))

include hF

/-- A framing of the height of a piece of the parabola has no vectors but the first one at the
vertex. -/
theorem frame_arc_eq_zero (b : S) {i : ℕ} (h : ¬ (b.1 = FramedFunction.arcPoint a c 0 ∧ i = 0)) :
    F.frame b i = 0 := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨⟨y, rfl⟩, h1⟩ := mem_range_of_mem_arc hU hS b hb
  obtain ⟨v, h2, h3, -⟩ := F.exists_framingVector (isSmoothEmbedding_arcPoint a c) hb
    (h1.mono fun _ hu => hu.1) (FramedFunction.parabolaFun a c).contMDiff.contDiff
    fun _ _ => (hF _).trans FramedFunction.arcPoint_inr
  rw [h2, h3 i, map_zero]
  rw [FramedFunction.isRegularPoint_parabolaFun_iff ha, not_not,
    FramedFunction.morseIndex_parabolaFun]
  intro hy
  by_contra hi
  have h5 : y = 0 := by
    ext k
    rwa [Subsingleton.elim k 0]
  refine h ⟨congrArg (FramedFunction.arcPoint a c) h5, ?_⟩
  split_ifs at hi <;> omega

omit ha in
/-- The vector at the vertex is horizontal, and its length is given by the second derivative. -/
theorem frame_arc_vertex (ha : a < 0) (h : FramedFunction.arcPoint a c 0 ∈ S) :
    ∃ σ : ℝ, a * σ ^ 2 = -1 ∧
      F.frame ⟨FramedFunction.arcPoint a c 0, h⟩ 0 = EuclideanSpace.single (Sum.inl 0) σ := by
  obtain ⟨v, h2, -, h3⟩ := F.exists_framingVector (isSmoothEmbedding_arcPoint a c) h
    ((mem_range_of_mem_arc hU hS _ h).2.mono fun _ hu => hu.1)
    (FramedFunction.parabolaFun a c).contMDiff.contDiff
    fun _ _ => (hF _).trans FramedFunction.arcPoint_inr
  rw [FramedFunction.isRegularPoint_parabolaFun_iff ha.ne, not_not,
    FramedFunction.morseIndex_parabolaFun, if_pos ha] at h3
  have h5 := h3 rfl 0 0 one_pos one_pos
  rw [FramedFunction.fderiv_fderiv_parabolaFun, if_pos rfl] at h5
  refine ⟨v 0 0, by linear_combination h5 / 2, (h2 0).trans
    ((FramedFunction.fderiv_arcPoint _).trans ?_)⟩
  rw [FramedFunction.fderiv_parabolaFun]
  ext k
  simp

end Arc

/-- The height of the cup is a framed function, which is `0`-typical. -/
theorem exists_framedFunctionOn_cup (s : ExtSimplex 0) :
    ∃ F : FramedFunctionOn 1 (fibre PBordSimplex.cup.M s),
      (∀ b, F.toFun b = b.1 (Sum.inr 0)) ∧ F.IsOfClass {G | G.IsKTypical 0} := by
  obtain ⟨F, h, h', -⟩ := exists_framedFunctionOn_arc two_ne_zero isOpen_lt_one (fibre_cup s) 1
    (one_pow 2)
  rw [if_neg (by norm_num)] at h'
  exact ⟨F, h, h'⟩

section Cap

variable (hS : S = planeCap)

include hS

/-- The height of the cap is a framed function, with any sign `σ` at the maximum. -/
theorem exists_framedFunctionOn_cap (σ : ℝ) (hσ : σ ^ 2 = 1) : ∃ F : FramedFunctionOn 1 S,
    (∀ b, F.toFun b = b.1 (Sum.inr 0)) ∧ F.IsOfClass {G | G.IsKTypical 1} ∧
      ∀ h, F.frame ⟨capPoint, h⟩ 0 (Sum.inl 0) = σ := by
  obtain ⟨F, h, h1, h2⟩ := exists_framedFunctionOn_arc (by norm_num) isOpen_zero_lt
    (hS.trans planeCap_eq) σ hσ
  rw [if_pos (by norm_num)] at h1
  exact ⟨F, h, h1, fun h => (h2 h (by norm_num)).trans (by norm_num)⟩

variable {F : FramedFunctionOn 1 S} (hF : ∀ b, F.toFun b = b.1 (Sum.inr 0))

include hF

/-- A framing of the height of the cap has no vectors but the first one at the vertex. -/
theorem frame_cap_eq_zero (b : S) {i : ℕ} (h : ¬ (b.1 = capPoint ∧ i = 0)) : F.frame b i = 0 :=
  frame_arc_eq_zero (by norm_num) isOpen_zero_lt (hS.trans planeCap_eq) hF b h

/-- The vector at the vertex of the cap is one of the two horizontal unit vectors. -/
theorem frame_cap_vertex (h : capPoint ∈ S) : ∃ σ : ℝ, σ ^ 2 = 1 ∧
    F.frame ⟨capPoint, h⟩ 0 = EuclideanSpace.single (Sum.inl 0) σ := by
  obtain ⟨σ, h1, h2⟩ := frame_arc_vertex isOpen_zero_lt (hS.trans planeCap_eq) hF (by norm_num) h
  exact ⟨σ, by linear_combination -h1, h2⟩

end Cap

end Published5
