/-
The two thickenings of a fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.Triangulation
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# The two thickenings of a fat graph

The thickening `Surface.FatGraph.Thickening` is glued from strips of height `∞`, the surface
`CombinatorialMap.surface` from strips of height `1`.  This file identifies the two.

## Main definitions

* `Links5.EfficientGraphMap.combinatorialMap`: a fat graph as a combinatorial map.
* `Links5.EfficientGraphMap.surfaceHomeomorph`: the homeomorphism of the two surfaces.
-/

noncomputable section

open Set Surface Surface.FatGraph unitInterval

namespace Links5.EfficientGraphMap

/-- The fat graph `G` as a combinatorial map: the rotation is that against the rotation of `G`. -/
def combinatorialMap (G : FatGraph) : CombinatorialMap where
  H := G.Dart
  fintype := instFintypeDart G
  decEq := Classical.decEq _
  rot := G.σ⁻¹
  opp := Function.Involutive.toPerm G.τ G.τ_τ
  opp_opp := G.τ_τ
  opp_ne := G.τ_ne

variable (G : FatGraph)

/-- The boundary circles of the two are the same. -/
theorem facePerm_combinatorialMap (d : G.Dart) : (combinatorialMap G).facePerm d = G.next d :=
  rfl

/-- The half line as a half-open interval. -/
def heightHomeomorph : NNReal ≃ₜ Ico (0 : ℝ) 1 where
  toFun y := ⟨vertexFraction y, vertexFraction_mem y⟩
  invFun l := Real.toNNReal (l / (1 - l))
  left_inv y := NNReal.coe_injective <| by
    refine (congrArg (fun r : ℝ => (Real.toNNReal r : ℝ)) (FaceStrip.vertexFraction_div y)).trans ?_
    rw [Real.toNNReal_coe]
  right_inv l := Subtype.ext (FaceStrip.vertexFraction_toNNReal l.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold vertexFraction
    exact NNReal.continuous_coe.div (by fun_prop) fun y => by positivity
  continuous_invFun := continuous_real_toNNReal.comp <|
    continuous_subtype_val.div (by fun_prop) fun l => by linarith [l.2.2]

/-- The homeomorphism keeps the bottom. -/
theorem heightHomeomorph_zero : heightHomeomorph 0 = 0 :=
  Subtype.ext (by simp [heightHomeomorph, vertexFraction])

/-- The homeomorphism of the two thickenings of a fat graph. -/
def surfaceHomeomorph : G.Thickening ≃ₜ (combinatorialMap G).surface where
  toFun := Quot.lift
    (fun p => (combinatorialMap G).stripPoint p.1 p.2.1 (heightHomeomorph p.2.2)) <| by
      rintro _ _ (⟨d, t⟩ | ⟨d, y⟩)
      · simp only [heightHomeomorph_zero]
        exact Quot.sound (.edge (Γ := combinatorialMap G) d t)
      · exact Quot.sound (.face (Γ := combinatorialMap G) d _)
  invFun := Quot.lift (fun p => Thickening.mk p.1 p.2.1 (heightHomeomorph.symm p.2.2)) <| by
      have h : heightHomeomorph.symm 0 = 0 :=
        (heightHomeomorph.symm_apply_eq).2 heightHomeomorph_zero.symm
      rintro _ _ (⟨d, t⟩ | ⟨d, y⟩)
      · simp only [h]
        exact Quot.sound (.bottom d t)
      · exact Quot.sound (.side d _)
  left_inv := by
    rintro ⟨d, t, y⟩
    exact congrArg (Thickening.mk d t) (heightHomeomorph.symm_apply_apply y)
  right_inv := by
    rintro ⟨d, t, y⟩
    exact congrArg ((combinatorialMap G).stripPoint d t) (heightHomeomorph.apply_symm_apply y)
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
    refine continuous_prod_of_discrete_left.2 fun d => continuous_sigmaMk.comp ?_
    fun_prop
  continuous_invFun := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
    refine continuous_sigma fun d => ?_
    fun_prop

end Links5.EfficientGraphMap
