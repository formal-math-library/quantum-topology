/-
A relation in a cube stays one when a fixed diagram is stacked below or above it.
-/
import Canon.Lemmas.RibbonGraph.Surface.EndCollar
import Canon.Lemmas.RibbonGraph.Surface.Skein
import Canon.Lemmas.RibbonGraph.Surface.SpaceMap

/-!
# Stacks of relations in a cube

Let a linear combination of diagrams over a surface vanish in a cube, and let a fixed diagram be
stacked below all of them, or above all of them. The retraction to a half of the heights carries
the cube to a cube, and the fixed diagram can meet its image only in the common boundary, where
its ribbons have the jets of the other diagrams. So the stacks vanish in the retracted cube.

## Main statements

* `RibbonGraphB.SurfaceDiagram.mem_figure_iff_mem_cylinder_of_height`: the figure at the heights
  `0` and `1` is that of the vertical ribbons over the boundary.
* `RibbonGraphB.SurfaceDiagram.IsCubeRelation.stack_above`,
  `RibbonGraphB.SurfaceDiagram.IsCubeRelation.stack_below`: the stacks of a relation.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- The retraction to a half of the heights is injective. -/
theorem surfaceSqueeze_injective (b : Bool) :
    Function.Injective (surfaceSqueeze (M := M) b) := fun p q h => by
  have h2 : (level b + p.2) / 2 = (level b + q.2) / 2 := congrArg Prod.snd h
  exact Prod.ext (congrArg Prod.fst h :) (by linarith)

/-- The differential of a map into `M × ℝ` followed by the retraction to a half of the heights:
the vertical part is halved. -/
theorem spaceDeriv_surfaceSqueeze_comp (b : Bool) {ε : ℝ × ℝ × ℝ → M × ℝ} {x : ℝ × ℝ × ℝ}
    (h : DifferentiableAt ℝ (fun y => (ε y).2) x) (v : ℝ × ℝ × ℝ) :
    spaceDeriv (surfaceSqueeze b ∘ ε) x v =
      ((spaceDeriv ε x v).1, (spaceDeriv ε x v).2.1, (spaceDeriv ε x v).2.2 / 2) := by
  have e : HasFDerivAt (fun y => (level b + (ε y).2) * (2 : ℝ)⁻¹)
      ((2 : ℝ)⁻¹ • fderiv ℝ (fun y => (ε y).2) x) x :=
    (h.hasFDerivAt.const_add (level b)).mul_const ((2 : ℝ)⁻¹)
  unfold spaceDeriv
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show fderiv ℝ (fun y => (level b + (ε y).2) / 2) x v = fderiv ℝ (fun y => (ε y).2) x v / 2
  simp only [div_eq_mul_inv]
  rw [e.fderiv, _root_.smul_apply, smul_eq_mul, mul_comm]

/-- An embedded cube retracted to a half of the heights is an embedded cube. -/
theorem IsSurfaceCube.squeeze {U : Opens M} {ε : ℝ × ℝ × ℝ → M × ℝ} (hε : IsSurfaceCube U ε)
    (b : Bool) : IsSurfaceCube U (surfaceSqueeze b ∘ ε) := by
  obtain ⟨h1, h2, h3, h4⟩ := hε
  refine ⟨h1, (contDiff_const.add h2).div_const 2,
    (surfaceSqueeze_injective b).comp_injOn h3, fun x hx => ⟨(h4 x hx).1, ?_, ?_⟩⟩
  · have := (h4 x hx).2.1
    show (level b + (ε x).2) / 2 ∈ Icc (0 : ℝ) 1
    cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true, mem_Icc] <;>
      constructor <;> linarith [this.1, this.2]
  · have hd : DifferentiableAt ℝ (fun y => (ε y).2) x := h2.differentiable (by simp) x
    simp only [spaceDeriv_surfaceSqueeze_comp b hd]
    have h := (h4 x hx).2.2
    simp only [det3] at h ⊢
    nlinarith [h]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Pushing by a retracted cube is pushing and retracting. -/
theorem Figure.push_surfaceSqueeze_comp (b : Bool) {ε : ℝ × ℝ × ℝ → M × ℝ}
    (hε : Differentiable ℝ fun y => (ε y).2) (T : Figure C) :
    T.push (surfaceSqueeze b ∘ ε) = (T.push ε).mapSpace (surfaceSqueeze b) := by
  refine Prod.ext ?_ ?_
  · simp only [Figure.push, SurfaceFigure.mapSpace, image_image, spaceMapDeriv_surfaceSqueeze,
      spaceDeriv_surfaceSqueeze_comp b (hε _)]
    rfl
  · simp only [Figure.push, SurfaceFigure.mapSpace, image_image]
    rfl

namespace SurfaceDiagram

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {P X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- At the height of the bottom or of the top a diagram has the jets of the vertical ribbons over
that boundary. -/
theorem mem_figure_iff_mem_cylinder_of_height (S : SurfaceDiagram U X Y) (top : Bool)
    {z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1.2 = level top) :
    z ∈ S.figure.1 ↔ z ∈ (if top then Y else X).cylinder.1 := by
  obtain ⟨δ, hδ, -, h, -⟩ := S.exists_end_collar
  exact h top z (by rw [hz, sub_self, abs_zero]; exact hδ.le)

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [MonoidalCategory C]
  [RightRigidCategory C] in
/-- Vertical ribbons have the same jets at all heights. -/
theorem mem_cylinder_of_height {Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ Z.cylinder.1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ((z.1.1, t), z.2) ∈ Z.cylinder.1 := by
  obtain ⟨a, ha, t', -, x, hx, y, hy, w, rfl⟩ := hz
  exact ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩

/-- Let `S` be a diagram with the bottom, or the top, at the boundary `Z` on which it is stacked
onto `T`, which lies on the side `b`. In the image of a set of heights in `[0, 1]` retracted to
that side, the retracted `S` has points only at the common boundary, and there they are points
of the retracted `T`. -/
theorem mem_mapSpace_squeeze_of_mem {A A' B B' Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (b : Bool)
    (S : SurfaceDiagram U A A') (T : SurfaceDiagram U B B')
    (hS : (if b then A' else A) = Z) (hT : (if b then B else B') = Z) {K : Set (M × ℝ)}
    (hK : ∀ p ∈ K, p.2 ∈ Icc (0 : ℝ) 1) :
    (∀ z ∈ (S.figure.mapSpace (surfaceSqueeze (!b))).1, z.1 ∈ surfaceSqueeze b '' K →
      z ∈ (T.figure.mapSpace (surfaceSqueeze b)).1) ∧
    ∀ w ∈ (S.figure.mapSpace (surfaceSqueeze (!b))).2,
      Disjoint (range w.1) (surfaceSqueeze b '' K) := by
  have key : ∀ (q : M × ℝ) (p : M × ℝ), q.2 ∈ Icc (0 : ℝ) 1 → p ∈ K →
      surfaceSqueeze b p = surfaceSqueeze (!b) q → q.2 = level b ∧ p.2 = level (!b) := by
    intro q p hq hp h
    have h2 : (level b + p.2) / 2 = (level (!b) + q.2) / 2 := congrArg Prod.snd h
    have := hK p hp
    cases b <;> simp only [level, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false,
      if_true, mem_Icc] at hq this h2 ⊢ <;> constructor <;> linarith [hq.1, hq.2, this.1, this.2]
  constructor
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, h⟩
    have hzI : z.1.2 ∈ Icc (0 : ℝ) 1 := S.snd_mem_Icc_of_mem_support (by
      rw [support_eq_figure]
      exact Or.inl (mem_image_of_mem _ hz))
    obtain ⟨hz1, hp1⟩ := key z.1 p hzI hp h
    have hcyl : z ∈ Z.cylinder.1 := hS ▸ (S.mem_figure_iff_mem_cylinder_of_height b hz1).1 hz
    have hcyl' := mem_cylinder_of_height hcyl (hp1 ▸ hK p hp : level (!b) ∈ Icc (0 : ℝ) 1)
    have hT' : (if (!b) then B' else B) = Z := by
      rw [← hT]
      cases b <;> rfl
    refine ⟨((z.1.1, level (!b)), z.2),
      (T.mem_figure_iff_mem_cylinder_of_height (!b) rfl).2 (hT' ▸ hcyl'), ?_⟩
    simp only [spaceMapDeriv_surfaceSqueeze]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    show (level b + level (!b)) / 2 = (level (!b) + z.1.2) / 2
    rw [hz1, add_comm]
  · rintro _ ⟨w, hw, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨p, hp, h⟩
    obtain ⟨δ, hδ, hδ', -, hplaque⟩ := S.exists_end_collar
    have hq := hplaque w hw q
    have h1 := (key (w.1 q) p ⟨by linarith [hq.1], by linarith [hq.2]⟩ hp h).1
    rw [h1] at hq
    cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true, mem_Ioo] at hq <;>
      linarith [hq.1, hq.2]

section Relation

variable [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Diagrams whose figures are one figure `O` and the retractions to one half of diagrams that
vanish in a cube vanish in the retracted cube, if in the image of a set of heights in `[0, 1]`
the figure `O` has only points of the retracted diagrams. -/
theorem IsCubeRelation.squeeze_union {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ}
    {c : Fin n → k} {T : Fin n → SurfaceDiagram U A B} (h : IsCubeRelation k θ c T) (b : Bool)
    (H : Fin n → SurfaceDiagram U X Y) (O : SurfaceFigure M C)
    (hH : ∀ i, (H i).figure = O ⊔ (T i).figure.mapSpace (surfaceSqueeze b))
    (hO : ∀ i (K : Set (M × ℝ)), (∀ p ∈ K, p.2 ∈ Icc (0 : ℝ) 1) →
      (∀ z ∈ O.1, z.1 ∈ surfaceSqueeze b '' K →
        z ∈ ((T i).figure.mapSpace (surfaceSqueeze b)).1) ∧
      ∀ w ∈ O.2, Disjoint (range w.1) (surfaceSqueeze b '' K)) :
    IsCubeRelation k θ c H := by
  obtain ⟨hθ, ε, P', Q', D, hε, hin, hout, hsum⟩ := h
  have hKI : ∀ p ∈ ε '' Icc 0 1, p.2 ∈ Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hε.2.2.2 x hx).2.1
  have hinj := surfaceSqueeze_injective (M := M) b
  have hK : (surfaceSqueeze b ∘ ε) '' Icc (0 : ℝ × ℝ × ℝ) 1 =
      surfaceSqueeze b '' (ε '' Icc 0 1) := image_comp _ _ _
  have hins : ∀ i, (H i).figure.inside (surfaceSqueeze b '' (ε '' Icc 0 1)) =
      ((T i).figure.inside (ε '' Icc 0 1)).mapSpace (surfaceSqueeze b) := fun i => by
    obtain ⟨h1, h2⟩ := hO i _ hKI
    rw [hH]
    refine Prod.ext ?_ ?_
    · ext z
      simp only [SurfaceFigure.inside, SurfaceFigure.mapSpace, Prod.fst_sup, sup_eq_union,
        mem_union, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨hz, hzK⟩
        have hz' := hz.elim (fun hz => h1 z hz (hzK : z.1 ∈ surfaceSqueeze b '' _)) id
        obtain ⟨z₀, hz₀, rfl⟩ := hz'
        exact ⟨z₀, ⟨hz₀, hinj.mem_set_image.1 hzK⟩, rfl⟩
      · rintro ⟨z₀, ⟨hz₀, hz₀K⟩, rfl⟩
        exact ⟨Or.inr ⟨z₀, hz₀, rfl⟩, hinj.mem_set_image.2 hz₀K⟩
    · ext w
      simp only [SurfaceFigure.inside, SurfaceFigure.mapSpace, Prod.snd_sup, sup_eq_union,
        mem_union, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨hw, hwK⟩
        obtain ⟨w₀, hw₀, rfl⟩ :=
          hw.resolve_left fun hw => hwK.ne_empty (h2 w hw).inter_eq
        obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hwK
        exact ⟨w₀, ⟨hw₀, ⟨_, ⟨q, rfl⟩, hinj.mem_set_image.1 hq⟩⟩, rfl⟩
      · rintro ⟨w₀, ⟨hw₀, ⟨_, ⟨q, rfl⟩, hq⟩⟩, rfl⟩
        exact ⟨Or.inr ⟨w₀, hw₀, rfl⟩, ⟨_, ⟨q, rfl⟩, hinj.mem_set_image.2 hq⟩⟩
  have houts : ∀ i, (H i).figure.outside (surfaceSqueeze b '' (ε '' Icc 0 1)) =
      O.outside (surfaceSqueeze b '' (ε '' Icc 0 1)) ⊔
        ((T i).figure.outside (ε '' Icc 0 1)).mapSpace (surfaceSqueeze b) := fun i => by
    rw [hH]
    refine Prod.ext ?_ ?_
    · ext z
      simp only [SurfaceFigure.outside, SurfaceFigure.mapSpace, Prod.fst_sup, sup_eq_union,
        mem_union, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨hz | ⟨z₀, hz₀, rfl⟩, hzK⟩
        · exact Or.inl ⟨hz, hzK⟩
        · exact Or.inr ⟨z₀, ⟨hz₀, fun h => hzK (hinj.mem_set_image.2 h)⟩, rfl⟩
      · rintro (⟨hz, hzK⟩ | ⟨z₀, ⟨hz₀, hz₀K⟩, rfl⟩)
        · exact ⟨Or.inl hz, hzK⟩
        · exact ⟨Or.inr ⟨z₀, hz₀, rfl⟩, fun h => hz₀K (hinj.mem_set_image.1 h)⟩
    · ext w
      simp only [SurfaceFigure.outside, SurfaceFigure.mapSpace, Prod.snd_sup, sup_eq_union,
        mem_union, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨hw | ⟨w₀, hw₀, rfl⟩, hd⟩
        · exact Or.inl ⟨hw, hd⟩
        · refine Or.inr ⟨w₀, ⟨hw₀, disjoint_left.2 ?_⟩, rfl⟩
          rintro _ ⟨q, rfl⟩ hq
          exact disjoint_left.1 hd ⟨q, rfl⟩ (hinj.mem_set_image.2 hq)
      · rintro (⟨hw, hd⟩ | ⟨w₀, ⟨hw₀, hd⟩, rfl⟩)
        · exact ⟨Or.inl hw, hd⟩
        · refine ⟨Or.inr ⟨w₀, hw₀, rfl⟩, disjoint_left.2 ?_⟩
          rintro _ ⟨q, rfl⟩ hq
          exact disjoint_left.1 hd ⟨q, rfl⟩ (hinj.mem_set_image.1 hq)
  refine ⟨hθ, surfaceSqueeze b ∘ ε, P', Q', D, hε.squeeze b, fun i => ?_, fun i j => ?_, hsum⟩
  · obtain ⟨E, E', hdef, hE', hi⟩ := hin i
    refine ⟨E, E', hdef, hE', ?_⟩
    rw [hK, hins, hi, Figure.push_surfaceSqueeze_comp b (hε.2.1.differentiable (by simp))]
  · rw [hK, houts, houts, hout i j]

/-- A fixed diagram stacked below diagrams that vanish in a cube gives diagrams that vanish in a
cube. -/
theorem IsCubeRelation.stack_above {n : ℕ} {c : Fin n → k} {T : Fin n → SurfaceDiagram U X Y}
    (h : IsCubeRelation k θ c T) (F : SurfaceDiagram U P X) {H : Fin n → SurfaceDiagram U P Y}
    (hH : ∀ i, F.IsStack (T i) (H i)) : IsCubeRelation k θ c H :=
  h.squeeze_union true H (F.figure.mapSpace (surfaceSqueeze false))
    (fun i => Prod.ext (hH i).1 (hH i).2)
    fun i _ hK => mem_mapSpace_squeeze_of_mem true F (T i) rfl rfl hK

/-- A fixed diagram stacked above diagrams that vanish in a cube gives diagrams that vanish in a
cube. -/
theorem IsCubeRelation.stack_below {n : ℕ} {c : Fin n → k} {T : Fin n → SurfaceDiagram U P X}
    (h : IsCubeRelation k θ c T) (G : SurfaceDiagram U X Y) {H : Fin n → SurfaceDiagram U P Y}
    (hH : ∀ i, (T i).IsStack G (H i)) : IsCubeRelation k θ c H :=
  h.squeeze_union false H (G.figure.mapSpace (surfaceSqueeze true))
    (fun i => Prod.ext ((hH i).1.trans (union_comm _ _)) ((hH i).2.trans (union_comm _ _)))
    fun i _ hK => mem_mapSpace_squeeze_of_mem false G (T i) rfl rfl hK

end Relation

end SurfaceDiagram

end RibbonGraphB

end
