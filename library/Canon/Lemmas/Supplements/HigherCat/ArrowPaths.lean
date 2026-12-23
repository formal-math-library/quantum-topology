/-
Arrows of a simplicial space along paths.
-/
import Canon.HigherCat.LoopAction
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Arrows along paths

In the homotopy category of a multi-simplicial space a path of arrows from `f` to `g` is a
commutative square with `f` and `g` as two of its sides, the other two being the isomorphisms given
by the paths of the sources and of the targets.

## Main definitions and results

* `Supplements.arrowClass f p q`: the class of an arrow with paths at its two ends.
* `Supplements.isIso_homOfPath`: paths of objects give isomorphisms.
* `Supplements.homOfEdge_comp_homOfPath`: the square of a path of arrows.
* `Supplements.isIso_homOfEdge_of_path`: an arrow that a path joins to a degenerate one is an
  isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace Supplements

section Simplicial

variable (S : SimplicialObject SSet.{u}) {f g : (S _⦋1⦌) _⦋0⦌}

/-- The sources, for `j = 0`, or targets, for `j = 1`, of a path of arrows. -/
theorem intervalVertex_comp_map_const (T : Δ[1] ⟶ S _⦋1⦌) (i j : Fin 2)
    (h : intervalVertex i ≫ T = SSet.const f) :
    intervalVertex i ≫ T ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
      SSet.const ((S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) f) := by
  rw [← Category.assoc, h, SSet.const_comp]

/-- The start of a path of arrows, with the paths of the sources and the targets, is joined to the
end. -/
theorem nonempty_edge_pathPoint {x y : (S _⦋0⦌) _⦋0⦌} (T : Δ[1] ⟶ S _⦋1⦌)
    (h₀ : intervalVertex 0 ≫ T = SSet.const f) (h₁ : intervalVertex 1 ≫ T = SSet.const g)
    (hx : edgeSource S g = x) (hy : edgeTarget S g = y) :
    Nonempty (SSet.Edge (SSet.yonedaEquiv (mapSpace.pathPoint S f
        (T ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (T ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        (intervalVertex_comp_map_const S T 0 0 h₀)
        ((intervalVertex_comp_map_const S T 1 0 h₁).trans (congrArg SSet.const hx))
        (intervalVertex_comp_map_const S T 0 1 h₀)
        ((intervalVertex_comp_map_const S T 1 1 h₁).trans (congrArg SSet.const hy))))
      (mapSpace.point S g hx hy)) := by
  subst hx hy
  rw [← mapSpace.yonedaEquiv_pathPoint_const]
  refine ⟨edgeOfEndpoints (hoPullback.mk T (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
    (MonoidalClosed.curry (intervalMax ≫ lift
      (T ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (T ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))) ?_ ?_) ?_ ?_⟩
  · rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_zero_id_intervalMax, comp_lift]
  · rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_one_id_intervalMax,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (SSet.stdSimplex.obj₀Equiv.symm 1), Category.assoc, comp_lift]
    exact congrArg (_ ≫ ·) (congrArg₂ lift (intervalVertex_comp_map_const S T 1 0 h₁)
      (intervalVertex_comp_map_const S T 1 1 h₁)).symm
  · refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ h₀ ?_ ?_)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact pathSpace.vertex_zero_comp_curry_intervalMax _
  · refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ h₁ ?_ ?_)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · refine (pathSpace.vertex_one_comp_curry_intervalMax _).trans ?_
      have h : intervalVertex 1 ≫ lift (T ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (T ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
          (SSet.const (edgeSource S g, edgeTarget S g) : Δ[0] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌) := by
        rw [comp_lift, intervalVertex_comp_map_const S T 1 0 h₁,
          intervalVertex_comp_map_const S T 1 1 h₁]
        rfl
      exact (congrArg (· ≫ pathSpace.const _) h).trans (pathSpace.const_comp_const _)

/-- The faces and vertices of a degenerate triangle. -/
theorem map_σ_app {K : SimplexCategory} (i : Fin 2) (φ : K ⟶ ⦋2⦌) {ψ : K ⟶ ⦋1⦌}
    (h : φ ≫ SimplexCategory.σ i = ψ) (f : (S _⦋1⦌) _⦋0⦌) :
    (S.map φ.op).app (op ⦋0⦌) ((S.σ i).app (op ⦋0⦌) f) = (S.map ψ.op).app (op ⦋0⦌) f := by
  rw [← h, op_comp, S.map_comp]
  rfl

end Simplicial

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {a b c : X.Obj}
  {x y : (X.zeroSlice _⦋0⦌) _⦋0⦌}

/-- The class in the homotopy category of an arrow from `x` to `y` with a path from `x` to `a` and a
path from `y` to `b`. -/
def arrowClass (f : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hx : edgeSource X.zeroSlice f = x)
    (hy : edgeTarget X.zeroSlice f = y) (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const x)
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero a))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const y)
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero b)) : hoCat.mk a ⟶ hoCat.mk b :=
  hoCat.homMk (x := a) (y := b) (SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice f p q
    (hp₀.trans (congrArg SSet.const hx.symm)) hp₁ (hq₀.trans (congrArg SSet.const hy.symm)) hq₁))

/-- The sides of a triangle of arrows compose, also with paths at the vertices. -/
theorem arrowClass_comp (t : (X.zeroSlice _⦋2⦌) _⦋0⦌) {v : Fin 3 → (X.zeroSlice _⦋0⦌) _⦋0⦌}
    (hv : ∀ j, triangleVertex X.zeroSlice t j = v j) {f g h : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (hf : (X.zeroSlice.δ 2).app (op ⦋0⦌) t = f) (hg : (X.zeroSlice.δ 0).app (op ⦋0⦌) t = g)
    (hh : (X.zeroSlice.δ 1).app (op ⦋0⦌) t = h) (p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (v 0))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero a))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (v 1))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero b))
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (v 2))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero c)) :
    arrowClass f (hf ▸ (edgeSource_δ _ t 2).trans (hv 0)) (hf ▸ (edgeTarget_δ _ t 2).trans (hv 1))
        p q hp₀ hp₁ hq₀ hq₁ ≫
        arrowClass g (hg ▸ (edgeSource_δ _ t 0).trans (hv 1))
          (hg ▸ (edgeTarget_δ _ t 0).trans (hv 2)) q r hq₀ hq₁ hr₀ hr₁ =
      arrowClass h (hh ▸ (edgeSource_δ _ t 1).trans (hv 0))
        (hh ▸ (edgeTarget_δ _ t 1).trans (hv 2)) p r hp₀ hp₁ hr₀ hr₁ := by
  subst hf hg hh
  obtain rfl : v = fun j => triangleVertex X.zeroSlice t j := funext fun j => (hv j).symm
  let w := SSet.yonedaEquiv (compSpace.pathPoint X.zeroSlice t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁)
  have key := hoCat.homMk_comp (X := X) (x := a) (y := b) (z := c) w
  have e₁ : objMap (X.compFirst a b c) w = _ := (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_first X.zeroSlice t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁))
  have e₂ : objMap (X.compSecond a b c) w = _ := (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_second X.zeroSlice t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁))
  have e₃ : objMap (X.compComposite a b c) w = _ := (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_composite X.zeroSlice t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁))
  rw [e₁, e₂, e₃] at key
  exact key

/-- With constant paths the class of an arrow is its morphism. -/
theorem arrowClass_const (f : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hx : edgeSource X.zeroSlice f = X.objZero a) (hy : edgeTarget X.zeroSlice f = X.objZero b) :
    arrowClass f hx hy (SSet.const (X.objZero a)) (SSet.const (X.objZero b)) (SSet.comp_const _ _)
      (SSet.comp_const _ _) (SSet.comp_const _ _) (SSet.comp_const _ _) =
      hoCat.homOfEdge f hx hy :=
  congrArg (hoCat.homMk (x := a) (y := b))
    (mapSpace.yonedaEquiv_pathPoint_const X.zeroSlice f hx hy)

/-- Along a path of arrows the class of the start, with the paths of the sources and the targets, is
the morphism of the end. -/
theorem arrowClass_of_path {f g : (X.zeroSlice _⦋1⦌) _⦋0⦌} (T : Δ[1] ⟶ X.zeroSlice _⦋1⦌)
    (h₀ : intervalVertex 0 ≫ T = SSet.const f) (h₁ : intervalVertex 1 ≫ T = SSet.const g)
    (hx : edgeSource X.zeroSlice f = x) (hy : edgeTarget X.zeroSlice f = y)
    (ha : edgeSource X.zeroSlice g = X.objZero a) (hb : edgeTarget X.zeroSlice g = X.objZero b) :
    arrowClass f hx hy (T ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (T ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        ((intervalVertex_comp_map_const _ T 0 0 h₀).trans (congrArg SSet.const hx))
        ((intervalVertex_comp_map_const _ T 1 0 h₁).trans (congrArg SSet.const ha))
        ((intervalVertex_comp_map_const _ T 0 1 h₀).trans (congrArg SSet.const hy))
        ((intervalVertex_comp_map_const _ T 1 1 h₁).trans (congrArg SSet.const hb)) =
      hoCat.homOfEdge g ha hb :=
  hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_nonempty_edge _
    (nonempty_edge_pathPoint X.zeroSlice T h₀ h₁ ha hb))

/-- The morphism of a path of objects is an isomorphism. -/
theorem isIso_homOfPath (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero a))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero b)) : IsIso (hoCat.homOfPath q h₀ h₁) := by
  let S := X.zeroSlice
  let s := (S.σ 0).app (op ⦋0⦌) (X.objZero a)
  have hv : ∀ j : Fin 3, triangleVertex S ((S.σ (0 : Fin 2)).app (op ⦋0⦌) s) j = X.objZero a :=
    fun j => (map_σ_app S 0 _ rfl s).trans (congrArg (fun t => t.app (op ⦋0⦌) (X.objZero a))
      (σ_comp_map_const S ((0 : Fin 2).predAbove j)))
  let c : Δ[1] ⟶ S _⦋0⦌ := SSet.const (X.objZero a)
  have hc : ∀ i, intervalVertex i ≫ c = SSet.const (X.objZero a) := fun i => SSet.comp_const _ _
  refine ⟨arrowClass s (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _) q c h₀ h₁ (hc 0)
    (hc 1), ?_, ?_⟩
  · exact (arrowClass_comp _ hv (δ_σ_σ _ 2) (δ_σ_σ _ 0) (δ_σ_σ _ 1) c q c (hc 0) (hc 1) h₀ h₁
      (hc 0) (hc 1)).trans ((arrowClass_const s _ _).trans (hoCat.homOfEdge_σ X a _ _ _))
  · refine (arrowClass_comp _ hv (δ_σ_σ _ 2) (δ_σ_σ _ 0) (δ_σ_σ _ 1) q c q h₀ h₁ (hc 0) (hc 1)
      h₀ h₁).trans ?_
    have hT : ∀ j, (q ≫ S.σ 0) ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = q := fun j => by
      rw [Category.assoc, σ_comp_map_const, Category.comp_id]
    have key := arrowClass_of_path (a := b) (b := b) (q ≫ S.σ 0) (f := s)
      (g := (S.σ 0).app (op ⦋0⦌) (X.objZero b))
      (by rw [← Category.assoc, h₀, SSet.const_comp])
      (by rw [← Category.assoc, h₁, SSet.const_comp]) (mapSpace.edgeSource_σ _ _)
      (mapSpace.edgeTarget_σ _ _) (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _)
    simp only [S, hT] at key
    exact key.trans (hoCat.homOfEdge_σ X b _ _ _)

/-- **The square of a path of arrows**: the start of the path, followed by the isomorphism of the
path of the targets, is the isomorphism of the path of the sources, followed by the end. -/
theorem homOfEdge_comp_homOfPath {a' b' : X.Obj} {f g : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (T : Δ[1] ⟶ X.zeroSlice _⦋1⦌) (h₀ : intervalVertex 0 ≫ T = SSet.const f)
    (h₁ : intervalVertex 1 ≫ T = SSet.const g) (hfa : edgeSource X.zeroSlice f = X.objZero a)
    (hfb : edgeTarget X.zeroSlice f = X.objZero b) (hga : edgeSource X.zeroSlice g = X.objZero a')
    (hgb : edgeTarget X.zeroSlice g = X.objZero b') :
    hoCat.homOfEdge f hfa hfb ≫ hoCat.homOfPath
        (T ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        ((intervalVertex_comp_map_const _ T 0 1 h₀).trans (congrArg SSet.const hfb))
        ((intervalVertex_comp_map_const _ T 1 1 h₁).trans (congrArg SSet.const hgb)) =
      hoCat.homOfPath (T ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((intervalVertex_comp_map_const _ T 0 0 h₀).trans (congrArg SSet.const hfa))
        ((intervalVertex_comp_map_const _ T 1 0 h₁).trans (congrArg SSet.const hga)) ≫
        hoCat.homOfEdge g hga hgb := by
  let S := X.zeroSlice
  let q := T ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  let r := T ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  have hq₀ := (intervalVertex_comp_map_const _ T 0 0 h₀).trans (congrArg SSet.const hfa)
  have hq₁ := (intervalVertex_comp_map_const _ T 1 0 h₁).trans (congrArg SSet.const hga)
  have hr₀ := (intervalVertex_comp_map_const _ T 0 1 h₀).trans (congrArg SSet.const hfb)
  have hr₁ := (intervalVertex_comp_map_const _ T 1 1 h₁).trans (congrArg SSet.const hgb)
  -- the two degenerate triangles on the start of the path
  have hσ : ∀ (i : Fin 2) (j : Fin 3) (k : Fin 2), SimplexCategory.δ j ≫ SimplexCategory.σ i =
      SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ k →
      ∀ {x}, (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op).app (op ⦋0⦌) f = x →
      (S.δ j).app (op ⦋0⦌) ((S.σ i).app (op ⦋0⦌) f) = (S.σ 0).app (op ⦋0⦌) x := by
    rintro i j k h _ rfl
    refine (map_σ_app S i _ h f).trans ?_
    rw [op_comp, S.map_comp]
    rfl
  have hid : ∀ (i : Fin 2) (j : Fin 3), SimplexCategory.δ j ≫ SimplexCategory.σ i = 𝟙 ⦋1⦌ →
      (S.δ j).app (op ⦋0⦌) ((S.σ i).app (op ⦋0⦌) f) = f := fun i j h => by
    refine (map_σ_app S i _ h f).trans ?_
    rw [op_id, S.map_id]
    rfl
  have ht := arrowClass_comp ((S.σ (1 : Fin 2)).app (op ⦋0⦌) f)
    (v := ![X.objZero a, X.objZero b, X.objZero b])
    (fun j => (map_σ_app S 1 _ rfl f).trans (by fin_cases j <;> assumption))
    (hid 1 2 (by decide)) (hσ 1 0 1 (by decide) hfb) (hid 1 1 (by decide))
    (SSet.const (X.objZero a)) (SSet.const (X.objZero b)) r (SSet.comp_const _ _)
    (SSet.comp_const _ _) (SSet.comp_const _ _) (SSet.comp_const _ _) hr₀ hr₁
  have hs := arrowClass_comp ((S.σ (0 : Fin 2)).app (op ⦋0⦌) f)
    (v := ![X.objZero a, X.objZero a, X.objZero b])
    (fun j => (map_σ_app S 0 _ rfl f).trans (by fin_cases j <;> assumption))
    (hσ 0 2 0 (by decide) hfa) (hid 0 0 (by decide)) (hid 0 1 (by decide))
    (SSet.const (X.objZero a)) q r (SSet.comp_const _ _) (SSet.comp_const _ _) hq₀ hq₁ hr₀ hr₁
  exact (congrArg (· ≫ hoCat.homOfPath r hr₀ hr₁) (arrowClass_const f hfa hfb)).symm.trans
    (ht.trans (hs.symm.trans (congrArg (hoCat.homOfPath q hq₀ hq₁ ≫ ·)
      (arrowClass_of_path T h₀ h₁ hfa hfb hga hgb))))

/-- An arrow that a path of arrows joins to an isomorphism is an isomorphism. -/
theorem isIso_homOfEdge_of_path {a' b' : X.Obj} {f g : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (T : Δ[1] ⟶ X.zeroSlice _⦋1⦌) (h₀ : intervalVertex 0 ≫ T = SSet.const f)
    (h₁ : intervalVertex 1 ≫ T = SSet.const g) (hfa : edgeSource X.zeroSlice f = X.objZero a)
    (hfb : edgeTarget X.zeroSlice f = X.objZero b) (hga : edgeSource X.zeroSlice g = X.objZero a')
    (hgb : edgeTarget X.zeroSlice g = X.objZero b') [IsIso (hoCat.homOfEdge g hga hgb)] :
    IsIso (hoCat.homOfEdge f hfa hfb) := by
  have h := homOfEdge_comp_homOfPath T h₀ h₁ hfa hfb hga hgb
  have := isIso_homOfPath _ ((intervalVertex_comp_map_const _ T 0 0 h₀).trans
    (congrArg SSet.const hfa)) ((intervalVertex_comp_map_const _ T 1 0 h₁).trans
      (congrArg SSet.const hga))
  have := isIso_homOfPath _ ((intervalVertex_comp_map_const _ T 0 1 h₀).trans
    (congrArg SSet.const hfb)) ((intervalVertex_comp_map_const _ T 1 1 h₁).trans
      (congrArg SSet.const hgb))
  exact IsIso.of_isIso_fac_right h

end Supplements
