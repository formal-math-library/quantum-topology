import Canon.Skein.Stated.Basic
import Mathlib.Geometry.Manifold.Instances.Real

noncomputable section

namespace SquareArcModel

open Set unitInterval
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

/-- The square `[-1,1]²`. -/
abbrev Square : Type := Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1

/-- The model of the square: the product of two copies of the model of `[-1,1]`. -/
abbrev sqModel := (𝓡∂ 1).prod (𝓡∂ 1)

/-- `-1` in `[-1,1]`. -/
def lo : Icc (-1 : ℝ) 1 := ⟨-1, le_rfl, by norm_num⟩

/-- `1` in `[-1,1]`. -/
def hi : Icc (-1 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩

/-- A point of `[-1,1]` is on its manifold boundary iff it is `-1` or `1`. -/
theorem mem_boundary_Icc_iff (p : Icc (-1 : ℝ) 1) :
    p ∈ (𝓡∂ 1).boundary (Icc (-1 : ℝ) 1) ↔ (p : ℝ) = -1 ∨ (p : ℝ) = 1 := by
  rw [boundary_Icc]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · rw [mem_singleton_iff] at h
      subst h
      exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- A point of `[-1,1]` is in its manifold interior iff it lies strictly between `-1` and `1`. -/
theorem mem_interior_Icc_iff (p : Icc (-1 : ℝ) 1) :
    p ∈ (𝓡∂ 1).interior (Icc (-1 : ℝ) 1) ↔ -1 < (p : ℝ) ∧ (p : ℝ) < 1 := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_Icc_iff]
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne p.2.1 fun h' => h (Or.inl h'.symm),
      lt_of_le_of_ne p.2.2 fun h' => h (Or.inr h')⟩
  · rintro ⟨h1, h2⟩ (h | h)
    · exact h1.ne' h
    · exact h2.ne h

/-- A point of the square is on its manifold boundary iff one coordinate is `±1`. -/
theorem mem_boundary_square {p : Square} : p ∈ sqModel.boundary Square ↔
    ((p.2 : ℝ) = -1 ∨ (p.2 : ℝ) = 1) ∨ ((p.1 : ℝ) = -1 ∨ (p.1 : ℝ) = 1) := by
  rw [ModelWithCorners.boundary_prod]
  change (_ ∧ p.2 ∈ (𝓡∂ 1).boundary _) ∨ (p.1 ∈ (𝓡∂ 1).boundary _ ∧ _) ↔ _
  rw [mem_boundary_Icc_iff, mem_boundary_Icc_iff]
  simp

/-- The bottom side, left to right. -/
def bottom : C(I, Square) :=
  ⟨fun t => (⟨2 * t - 1, by linarith [t.2.1], by linarith [t.2.2]⟩, lo),
    (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const⟩

/-- The top side, right to left. -/
def top : C(I, Square) :=
  ⟨fun t => (⟨1 - 2 * t, by linarith [t.2.2], by linarith [t.2.1]⟩, hi),
    (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const⟩

/-- The two edges: `false` the bottom side, `true` the top side. -/
def sqEdge : Bool → C(I, Square)
  | false => bottom
  | true => top

/-- Every point of the bottom edge has second coordinate `-1`, of the top edge `1`. -/
theorem sqEdge_snd (b : Bool) (t : I) : ((sqEdge b t).2 : ℝ) = cond b 1 (-1) := by
  cases b <;> rfl

/-- The square with its bottom and top sides as edges. -/
def squareSurface : ArcMarkedSurface sqModel Square where
  Edge := Bool
  edge := sqEdge
  injective := by
    rintro ⟨b, t⟩ ⟨b', t'⟩ h
    have h1 := congrArg (fun p : Square => (p.1 : ℝ)) h
    have h2 := congrArg (fun p : Square => (p.2 : ℝ)) h
    cases b <;> cases b' <;> simp [sqEdge, bottom, top, lo, hi] at h1 h2 <;>
      first | (exfalso; linarith) | exact Subtype.ext h1 | (congr 1; exact Subtype.ext h1)
  edge_mem b t := by
    cases b
    · exact mem_boundary_square.2 (Or.inl (Or.inl rfl))
    · exact mem_boundary_square.2 (Or.inl (Or.inr rfl))
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The abscissa `(u - ½)/2` of the point `(s, t, u)` of the thickened arc. -/
def arcX (p : I × I × I) : ℝ := ((p.2.2 : ℝ) - 1 / 2) / 2

/-- The ordinate `2t - 1` of the point `(s, t, u)` of the thickened arc. -/
def arcY (p : I × I × I) : ℝ := 2 * (p.2.1 : ℝ) - 1

/-- The height `(s - ½)/2` of the point `(s, t, u)` of the thickened arc. -/
def arcZ (p : I × I × I) : ℝ := ((p.1 : ℝ) - 1 / 2) / 2

/-- The abscissa lies in `[-1/4, 1/4]`. -/
theorem arcX_mem (p : I × I × I) : -1 < arcX p ∧ arcX p < 1 := by
  simp only [arcX]
  constructor <;> linarith [unitInterval.nonneg p.2.2, unitInterval.le_one p.2.2]

/-- The ordinate lies in `[-1, 1]`. -/
theorem arcY_mem (p : I × I × I) : -1 ≤ arcY p ∧ arcY p ≤ 1 := by
  simp only [arcY]
  constructor <;> linarith [unitInterval.nonneg p.2.1, unitInterval.le_one p.2.1]

/-- The height lies in `[-1/4, 1/4]`. -/
theorem arcZ_mem (p : I × I × I) : -1 < arcZ p ∧ arcZ p < 1 := by
  simp only [arcZ]
  constructor <;> linarith [unitInterval.nonneg p.1, unitInterval.le_one p.1]

/-- The abscissa is continuous. -/
theorem continuous_arcX : Continuous arcX := by
  unfold arcX; fun_prop

/-- The ordinate is continuous. -/
theorem continuous_arcY : Continuous arcY := by
  unfold arcY; fun_prop

/-- The height is continuous. -/
theorem continuous_arcZ : Continuous arcZ := by
  unfold arcZ; fun_prop

/-- The thickened vertical arc `(s, t, u) ↦ ((arcX, arcY), arcZ)`. -/
def vArc : C(I × I × I, Square × Icc (-1 : ℝ) 1) where
  toFun p := ((⟨arcX p, (arcX_mem p).1.le, (arcX_mem p).2.le⟩, ⟨arcY p, arcY_mem p⟩),
    ⟨arcZ p, (arcZ_mem p).1.le, (arcZ_mem p).2.le⟩)
  continuous_toFun :=
    ((continuous_arcX.subtype_mk _).prodMk (continuous_arcY.subtype_mk _)).prodMk
      (continuous_arcZ.subtype_mk _)

/-- The first coordinate of `vArc`. -/
theorem vArc_x (p : I × I × I) : ((vArc p).1.1 : ℝ) = arcX p := rfl

/-- The second coordinate of `vArc`. -/
theorem vArc_y (p : I × I × I) : ((vArc p).1.2 : ℝ) = arcY p := rfl

/-- The height of `vArc`. -/
theorem vArc_z (p : I × I × I) : ((vArc p).2 : ℝ) = arcZ p := rfl

/-- The thickened arc is injective. -/
theorem vArc_injective : Function.Injective fun p : Unit × (I × I × I) => vArc p.2 := by
  rintro ⟨⟨⟩, s, t, u⟩ ⟨⟨⟩, s', t', u'⟩ h
  have hx : arcX (s, t, u) = arcX (s', t', u') :=
    congrArg (fun q : Square × Icc (-1 : ℝ) 1 => (q.1.1 : ℝ)) h
  have hy : arcY (s, t, u) = arcY (s', t', u') :=
    congrArg (fun q : Square × Icc (-1 : ℝ) 1 => (q.1.2 : ℝ)) h
  have hz : arcZ (s, t, u) = arcZ (s', t', u') :=
    congrArg (fun q : Square × Icc (-1 : ℝ) 1 => (q.2 : ℝ)) h
  simp only [arcX, arcY, arcZ] at hx hy hz
  obtain rfl : t = t' := Subtype.ext (by linarith)
  obtain rfl : u = u' := Subtype.ext (by linarith)
  obtain rfl : s = s' := Subtype.ext (by linarith)
  rfl

/-- Away from its ends the arc lies in the interior of the thickened square. -/
theorem vArc_mem (y : I × I × I) (h0 : 0 < y.2.1) (h1 : y.2.1 < 1) :
    vArc y ∈ (sqModel.prod (𝓡∂ 1)).interior (Square × Icc (-1 : ℝ) 1) := by
  have h0' : (0 : ℝ) < y.2.1 := h0
  have h1' : (y.2.1 : ℝ) < 1 := h1
  rw [ModelWithCorners.interior_prod, mem_prod, ModelWithCorners.interior_prod, mem_prod,
    mem_interior_Icc_iff, mem_interior_Icc_iff, mem_interior_Icc_iff, vArc_x, vArc_y, vArc_z]
  refine ⟨⟨arcX_mem y, ?_, ?_⟩, arcZ_mem y⟩ <;> simp only [arcY] <;> linarith

/-- The end `t = 0` of the band lies over the point `bottom ½ = (0, -1)`. -/
theorem vArc_end_false (s : I) : (vArc (s, 0, ½)).1 = sqEdge false ½ :=
  Prod.ext (Subtype.ext (show ((1 : ℝ) / 2 - 1 / 2) / 2 = 2 * (1 / 2) - 1 by norm_num))
    (Subtype.ext (show 2 * (0 : ℝ) - 1 = -1 by norm_num))

/-- The end `t = 1` of the band lies over the point `top ½ = (0, 1)`. -/
theorem vArc_end_true (s : I) : (vArc (s, 1, ½)).1 = sqEdge true ½ :=
  Prod.ext (Subtype.ext (show ((1 : ℝ) / 2 - 1 / 2) / 2 = 1 - 2 * (1 / 2) by norm_num))
    (Subtype.ext (show 2 * (1 : ℝ) - 1 = 1 by norm_num))

/-- The ends of the arc lie over the edges, at heights in `(-1, 1)`. -/
theorem vArc_end_mem (e : Bool) (s : I) :
    (∃ b, (vArc (s, cond e 1 0, ½)).1 ∈ range (sqEdge b)) ∧
      |((vArc (s, cond e 1 0, ½)).2 : ℝ)| < 1 := by
  refine ⟨?_, ?_⟩
  · cases e
    · exact ⟨false, _, (vArc_end_false s).symm⟩
    · exact ⟨true, _, (vArc_end_true s).symm⟩
  · rw [vArc_z, abs_lt]
    exact arcZ_mem _

/-- The second coordinate of the end `e` of the arc is `-1` (`e = false`) or `1`. -/
theorem vArc_end_snd (e : Bool) (s : I) :
    ((vArc (s, cond e 1 0, ½)).1.2 : ℝ) = cond e 1 (-1) := by
  rw [vArc_y]
  cases e
  · simp [arcY]
  · simp [arcY]; norm_num

/-- The tangle made of the one vertical arc `vArc`, no closed component. -/
def vTangle : squareSurface.Tangle where
  link := FramedLink.empty _
  κ := Unit
  arc _ := vArc
  injective := vArc_injective
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem _ := vArc_mem
  end_mem _ := vArc_end_mem
  end_vertical _ _ _ := rfl
  end_up _ e := by
    intro s₁ s₂ h
    have h' : (s₁ : ℝ) < s₂ := h
    simp only [vArc_z, arcZ]
    linarith
  heights_ne a e a' e' b hne h h' := by
    change Bool at b
    obtain ⟨t, ht⟩ := h
    obtain ⟨t', ht'⟩ := h'
    have hs : ((sqEdge b t).2 : ℝ) = ((vArc (½, cond e 1 0, ½)).1.2 : ℝ) :=
      congrArg (fun q : Square => (q.2 : ℝ)) ht
    have hs' : ((sqEdge b t').2 : ℝ) = ((vArc (½, cond e' 1 0, ½)).1.2 : ℝ) :=
      congrArg (fun q : Square => (q.2 : ℝ)) ht'
    have he : e ≠ e' := fun hee => hne (Prod.ext (Subsingleton.elim _ _) hee)
    rw [sqEdge_snd, vArc_end_snd] at hs hs'
    exfalso
    cases b <;> cases e <;> cases e' <;>
      first | exact he rfl | (norm_num at hs; done) | norm_num at hs'

/-- The point of the bottom end of the arc of `vTangle` on the lowest line of its band. -/
def bottomEnd : Square × Icc (-1 : ℝ) 1 := vArc (FramedLink.band 0, 0, ½)

/-- The point of the top end of the arc of `vTangle` on the lowest line of its band. -/
def topEnd : Square × Icc (-1 : ℝ) 1 := vArc (FramedLink.band 0, 1, ½)

end SquareArcModel
