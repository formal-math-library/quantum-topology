import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.ModuleSections
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.SectionKan.LastVertexStage

/-!
# The marked entries of transports

For a transport into a section over a monad the squares over the inclusions of intervals that
keep the last vertex compare its marked entries at two intervals with those of the section.  So
a transport into a family of modules has invertible marked entries as soon as it has them at the
interval with one vertex, and a section that receives a transport with invertible marked entries
is a family of modules (compare Lurie, *Higher algebra*, Proposition 4.2.4.2).

## Main results

* `InfinityCat.Monadicity.transportValue`: the components of a transport.
* `InfinityCat.Monadicity.isInvertibleEdge_transportValue_iff`.
* `InfinityCat.Monadicity.exists_factor_of_isTransport`,
  `InfinityCat.Monadicity.isInvertibleEdge_transportValue_point`: at the interval with one vertex
  the marked entry of the transport attached to a map to a module is the action of the monad.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.LocalizationExistence (sqEdge sqTriangle)

namespace SatakeTheory.RankOne.InfinityCat.Monadicity

open _root_.InfinityCat _root_.InfinityCat.Monadicity

noncomputable section

variable {C Z : SSet.{u}} {T : (monads C) _⦋0⦌}

/-- The component of a family of edges at a parameter. -/
def transportValue {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) (k : X _⦋0⦌) : Y _⦋1⦌ :=
  SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h)

/-- A component is the value at the degenerate edge at the parameter. -/
theorem transportValue_eq {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) (k : X _⦋0⦌) :
    transportValue h k = h.app (op ⦋1⦌) (X.σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1])) := by
  have e : (const k : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) = X.σ 0 k :=
    congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => X.map g.op k) (Subsingleton.elim _ _)
  rw [transportValue, SSet.yonedaEquiv_comp]
  exact congrArg (fun w => h.app (op ⦋1⦌) (w, SSet.yonedaEquiv (𝟙 Δ[1]))) e

/-- The sides of the square of a family of edges over an edge of parameters. -/
theorem square_sides {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (∀ i : Fin 2, (f ▷ Δ[1] ≫ h).app _
      (SSet.stdSimplex.edge 1 i i le_rfl, SSet.stdSimplex.edge 1 0 1 zero_le_one) =
        transportValue h (f.app _ (SSet.stdSimplex.obj₀Equiv.symm i))) ∧
    (f ▷ Δ[1] ≫ h).app _ (SSet.stdSimplex.edge 1 0 1 zero_le_one, SSet.stdSimplex.edge 1 1 1 le_rfl)
    =
      (ι₁ ≫ h).app _ (SSet.yonedaEquiv f) ∧
    (f ▷ Δ[1] ≫ h).app _ (SSet.stdSimplex.edge 1 0 1 zero_le_one, SSet.stdSimplex.edge 1 0 0 le_rfl)
    =
      (ι₀ ≫ h).app _ (SSet.yonedaEquiv f) := by
  have ht : (SSet.yonedaEquiv (𝟙 Δ[1]) : (Δ[1] : SSet.{u}) _⦋1⦌) =
      SSet.stdSimplex.edge 1 0 1 zero_le_one :=
    SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  have hf : SSet.yonedaEquiv f = f.app _ (SSet.stdSimplex.edge 1 0 1 zero_le_one) := by
    rw [← ht, ← SSet.yonedaEquiv_comp, Category.id_comp]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [transportValue_eq, ht]
    refine congrArg (h.app (op ⦋1⦌)) (Prod.ext (Eq.trans ?_
      (σ_naturality_apply f 0 (SSet.stdSimplex.obj₀Equiv.symm i))) rfl)
    refine congrArg (f.app (op ⦋1⦌)) ?_
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · rw [hf]
    refine congrArg (h.app (op ⦋1⦌)) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · rw [hf]
    refine congrArg (h.app (op ⦋1⦌)) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- An inclusion of intervals that keeps the last vertex stays one when a last vertex is
adjoined. -/
theorem isInertEdge_nerveMap_markedOp {e : (NDelta.{u} 1) _⦋1⦌} (he : NDelta.IsLastVertexEdge e) :
    NDelta.IsInertEdge ((nerveMap markedOp).app _ e) :=
  SectionKan.LastVertexStage.isInert_addMarked _ he.1 he.2

section Square

variable [Quasicategory C] {x : Z ⟶ C} {M : NDelta.{u} 1 ⊗ Z ⟶ monadAction T}
  (ρ : FamilyArrow (chartVertex (monadChart T) topOp (snd _ _ ≫ x)) M)
  (hρ : ρ.map ≫ pullback.snd _ _ = homotopyAt skipTop)

include hρ

/-- At the two ends of an inclusion keeping the last vertex the component of a transport has an
invertible marked entry together with the value of the section, when the other end's has. -/
theorem isInvertibleEdge_transportValue_iff (z : Z _⦋0⦌) {e : (NDelta.{u} 1) _⦋1⦌}
    (he : NDelta.IsLastVertexEdge e)
    (h₁ : C.IsInvertibleEdge (markedOf (transportValue ρ.map ((NDelta.{u} 1).δ 0 e, z)))) :
    C.IsInvertibleEdge (markedOf ((lift (𝟙 (NDelta.{u} 1)) (const z) ≫ M).app _ e)) ↔
      C.IsInvertibleEdge (markedOf (transportValue ρ.map ((NDelta.{u} 1).δ 1 e, z))) := by
  let q := pullback.snd (evaluationAction C) (monadSection T)
  let ψ₀ : Δ[1] ⊗ Δ[1] ⟶ (NDelta.{u} 1 ⊗ Z) ⊗ Δ[1] :=
    lift (SSet.yonedaEquiv.symm e) (const z) ▷ Δ[1]
  let ψ : Δ[1] ⊗ Δ[1] ⟶ monadAction T := ψ₀ ≫ ρ.map
  let up := ((sqTriangle.{u} (le_refl (0 : Fin 2)) zero_le_one zero_le_one (le_refl 1)).map ψ)
  let low := ((sqTriangle.{u} (zero_le_one (α := Fin 2)) (le_refl 1) (le_refl 0)
    zero_le_one).map ψ)
  -- the sides of the square
  let w : (NDelta.{u} 1 ⊗ Z : SSet.{u}) _⦋1⦌ := (e, (const z : NDelta.{u} 1 ⟶ Z).app _ e)
  obtain ⟨hside, htop', hbot'⟩ := square_sides ρ.map (lift (SSet.yonedaEquiv.symm e) (const z))
  have hw : SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm e) (const z : (Δ[1] : SSet.{u}) ⟶ Z)) =
    w :=
    Prod.ext (SSet.yonedaEquiv.apply_symm_apply e) rfl
  rw [hw] at htop' hbot'
  rw [ρ.tgt] at htop'
  rw [ρ.src] at hbot'
  have htop : ψ.app _ (SSet.stdSimplex.edge 1 0 1 zero_le_one, SSet.stdSimplex.edge 1 1 1 le_rfl) =
      (lift (𝟙 (NDelta.{u} 1)) (const z) ≫ M).app _ e := htop'
  have hbot : ψ.app _ (SSet.stdSimplex.edge 1 0 1 zero_le_one, SSet.stdSimplex.edge 1 0 0 le_rfl) =
      (chartVertex (monadChart T) topOp (snd _ _ ≫ x)).app _
        (e, (const z : NDelta.{u} 1 ⟶ Z).app _ e) := hbot'
  let f : (Δ[1] : SSet.{u}) ⟶ NDelta.{u} 1 ⊗ Z := lift (SSet.yonedaEquiv.symm e) (const z)
  have hv₀ : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = ((NDelta.{u} 1).δ 1 e, z) :=
    Prod.ext (yonedaEquiv_symm_app_zero e)
      (InfinityCat.const_app_vertex (X := (Δ[1] : SSet.{u})) z (SSet.stdSimplex.obj₀Equiv.symm 0))
  have hv₁ : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = ((NDelta.{u} 1).δ 0 e, z) :=
    Prod.ext (yonedaEquiv_symm_app_one e)
      (InfinityCat.const_app_vertex (X := (Δ[1] : SSet.{u})) z (SSet.stdSimplex.obj₀Equiv.symm 1))
  have hs₀ := (hside 0).trans (congrArg (transportValue ρ.map) hv₀)
  have hs₁ := (hside 1).trans (congrArg (transportValue ρ.map) hv₁)
  have hM : M ≫ q = fst _ _ := free_comp ρ hρ
  -- the upper triangle
  have hkeep : KeepsLast (q.app _ ((lift (𝟙 (NDelta.{u} 1)) (const z) ≫ M).app _ e)) := by
    have h : (lift (𝟙 (NDelta.{u} 1)) (const z) ≫ M) ≫ q = 𝟙 _ := by
      rw [Category.assoc, hM, lift_fst]
    exact (congrArg (fun φ : NDelta.{u} 1 ⟶ NDelta.{u} 1 => KeepsLast (φ.app _ e)) h).mpr he.2
  have hu₀ : (monadAction T).δ 0 up.simplex = (lift (𝟙 (NDelta.{u} 1)) (const z) ≫ M).app _ e :=
    up.d₀.trans htop
  have hu₂ : C.δ 2 (markedOf up.simplex) =
      markedOf (transportValue ρ.map ((NDelta.{u} 1).δ 1 e, z)) := by
    rw [δ_two_markedOf _ (by rw [hu₀]; exact hkeep), show (monadAction T).δ 2 up.simplex = _ from
      up.d₂.trans hs₀]
  -- the lower triangle
  have hl₂ : (monadAction T).δ 2 low.simplex =
    (chartVertex (monadChart T) topOp (snd _ _ ≫ x)).app _
      (e, (const z : NDelta.{u} 1 ⟶ Z).app _ e) :=
    low.d₂.trans hbot
  have hl : C.IsInvertibleEdge (C.δ 2 (markedOf low.simplex)) := by
    refine isInvertibleEdge_δ_two_markedOf _ ?_ ?_
    · rw [hl₂]
      exact (congrArg (fun φ : NDelta.{u} 1 ⊗ Z ⟶ NDelta.{u} 1 => NDelta.IsInertEdge (φ.app _
        (e, (const z : NDelta.{u} 1 ⟶ Z).app _ e)))
        (chartVertex_comp (isPullback_monadChart T) topOp (snd _ _ ≫ x))).mpr
          (isInertEdge_nerveMap_markedOp he)
    · rw [hl₂]
      refine (congrArg C.IsInvertibleEdge (markedOf_monadChart _ _)).mpr ?_
      refine (congrArg C.IsInvertibleEdge ?_).mpr
        (show C.IsInvertibleEdge (C.σ 0 (x.app _ z)) from
          ⟨(Edge.InvStruct.invStructId (x.app _ z)).ofEq rfl⟩)
      refine Eq.trans ?_ (σ_naturality_apply x 0 z)
      exact congrArg (x.app (op ⦋1⦌)) (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => Z.map g.op z)
        (Subsingleton.elim _ _))
  have hl₀ : C.δ 0 (markedOf low.simplex) =
      markedOf (transportValue ρ.map ((NDelta.{u} 1).δ 0 e, z)) := by
    rw [δ_markedOf _ 0 rfl, show (monadAction T).δ 0 low.simplex = _ from low.d₀.trans hs₁]
  -- the diagonal
  have hdiag : C.IsInvertibleEdge (C.δ 1 (markedOf up.simplex)) := by
    have h := isInvertibleEdge_δ_one (markedOf low.simplex) hl (by rw [hl₀]; exact h₁)
    rw [δ_markedOf _ 1 rfl, show (monadAction T).δ 1 low.simplex = _ from low.d₁] at h
    rw [δ_markedOf _ 1 rfl, show (monadAction T).δ 1 up.simplex = _ from up.d₁]
    exact h
  have hu₀' : C.δ 0 (markedOf up.simplex) =
      markedOf ((lift (𝟙 (NDelta.{u} 1)) (const z) ≫ M).app _ e) := by
    rw [δ_markedOf _ 0 rfl, hu₀]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← hu₂]
    exact (isInvertibleEdge_δ_two_iff _ (by rw [hu₀']; exact h)).2 hdiag
  · rw [← hu₀']
    exact (isInvertibleEdge_δ_zero_iff _ (by rw [hu₂]; exact h)).2 hdiag

end Square

section Point

/-- Two parts of a triangle of families at a parameter. -/
theorem δ_family_at {X Y : SSet.{u}} (S : X ⊗ Δ[2] ⟶ Y) (k : X _⦋0⦌) (i : Fin 3)
    {m : X ⊗ Δ[1] ⟶ Y} (h : X ◁ SSet.stdSimplex.δ i ≫ S = m) :
    Y.δ i (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[2]) ≫ S)) = transportValue m k := by
  subst h
  apply SSet.yonedaEquiv.symm.injective
  rw [transportValue, ← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ S) ?_
  rw [comp_lift, comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]

/-- A family of edges in the chart has its part in `C` as marked entries. -/
theorem markedOf_transportValue_chartMap {Z : SSet.{u}}
    {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ} (h : F ⟶ F')
    (b : (NDelta.{u} 1 ⊗ Z) ⊗ Δ[1] ⟶ C) (k : (NDelta.{u} 1 ⊗ Z : SSet.{u}) _⦋0⦌) :
    markedOf (transportValue (chartMap (monadChart T) h b) k) = transportValue b k :=
  markedOf_monadChart _ _

/-- The interval with one vertex. -/
abbrev pointVertex : (NDelta.{u} 1) _⦋0⦌ :=
  NDelta.pt fun _ => ⦋0⦌

/-- The map of intervals from `[1]` onto `[0]`, as an edge out of the interval with one vertex. -/
def degeneracyEdge : (NDelta.{u} 1) _⦋1⦌ :=
  ComposableArrows.mk₁ (((Functor.whiskerRight (fromBaseTo topOp) TopDelta.forget.op :
    pointOp ⟶ markedOp.{u}).app (op DeltaN.point)))

/-- The edge of a section along a transformation, at a parameter. -/
theorem transportValue_sectionMap {N Z : SSet.{u}} (M : NDelta.{u} 1 ⊗ Z ⟶ N)
    {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ} (h : F ⟶ F') (j : (DeltaN.{u} 1)ᵒᵖ)
    (z : Z _⦋0⦌) :
    transportValue (sectionMap M h) (nerveEquiv.symm j, z) =
      (lift (𝟙 (NDelta.{u} 1)) (const z) ≫ M).app (op ⦋1⦌) (ComposableArrows.mk₁ (h.app j)) := by
  let k : (NDelta.{u} 1 ⊗ Z : SSet.{u}) _⦋0⦌ := (nerveEquiv.symm j, z)
  have e₁ : transportValue (homotopyAt (Z := Z) h) k = ComposableArrows.mk₁ (h.app j) := by
    refine Eq.trans ?_ (component_nerveHomotopy h j)
    refine congrArg SSet.yonedaEquiv ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ InfinityCat.nerveHomotopy h) ?_)
    ext d t <;> rfl
  refine congrArg (M.app (op ⦋1⦌)) (Prod.ext e₁ ?_)
  exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => Z.map g.op z) (Subsingleton.elim _ _)

/-- The marked entry of a module along `[1] → [0]` followed by the edge at the last vertex is
the identity. -/
theorem degeneracyEdge_comp_moduleLast [Quasicategory C] (m : (monadModules C T) _⦋0⦌) :
    ∃ μ : Edge ((monadModulesForget C T).app _ m) (moduleInnerObject T m),
      μ.edge = markedOf ((lift (𝟙 (NDelta.{u} 1)) (SSet.const m) ≫ modulesSection T).app _
        degeneracyEdge) ∧
      Truncated.HomotopyCategory.homMk μ.toTruncated ≫
          Truncated.HomotopyCategory.homMk (moduleLast T m).toTruncated = 𝟙 _ := by
  let f : NDelta.{u} 1 ⟶ monadAction T :=
    lift (𝟙 (NDelta.{u} 1)) (SSet.const m) ≫ modulesSection T
  have hf : f ≫ pullback.snd _ _ = 𝟙 _ := by
    rw [Category.assoc, modulesSection_snd, lift_fst]
  have hfq : ∀ {n : ℕ} (a : (NDelta.{u} 1) _⦋n⦌),
      (pullback.snd (evaluationAction C) (monadSection T)).app _ (f.app _ a) = a := fun a =>
    congrArg (fun φ : NDelta.{u} 1 ⟶ NDelta.{u} 1 => φ.app _ a) hf
  have hmark : ∀ {n : ℕ} (a : (NDelta.{u} 1) _⦋n⦌), markedOf (f.app _ a) =
      markedEntry (k := op ⦋n⦌)
        (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1).app _ a) := fun a =>
    congrArg (fun φ : NDelta.{u} 1 ⟶ evaluationTotal C => markedEntry (φ.app _ a))
      (modulesSection_app m)
  let l : (NDelta.{u} 1) _⦋1⦌ := (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge
  let d : (NDelta.{u} 1) _⦋2⦌ := ComposableArrows.mk₂
    ((Functor.whiskerRight (fromBaseTo topOp) TopDelta.forget.op :
      pointOp ⟶ markedOp.{u}).app (op DeltaN.point))
    (Quiver.Hom.op (show DeltaN.point.{u} ⟶ DeltaN.addMarked.obj DeltaN.point from
      fun _ => SimplexCategory.δ (0 : Fin 2)))
  have hd₂ : (NDelta.{u} 1).δ 2 d = degeneracyEdge := nerve.δ₂_mk₂_eq _ _
  have hd₀ : (NDelta.{u} 1).δ 0 d = l := nerve.δ₀_mk₂_eq _ _
  have hd₁ : (NDelta.{u} 1).δ 1 d = (NDelta.{u} 1).σ 0 pointVertex := by
    refine (nerve.δ₁_mk₂_eq _ _).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact Quiver.Hom.unop_inj (Subsingleton.elim (α := _ ⟶ DeltaN.point.{u}) _ _)
  have h₂ : C.δ 2 (markedOf (f.app _ d)) = markedOf (f.app _ degeneracyEdge) := by
    rw [δ_two_markedOf, ← δ_naturality_apply, hd₂]
    rw [← δ_naturality_apply, hd₀, hfq]
    exact rfl
  have h₀ : C.δ 0 (markedOf (f.app _ d)) = moduleLastSimplex T m := by
    rw [δ_markedOf _ 0 rfl, ← δ_naturality_apply, hd₀]
    exact hmark l
  have hU : markedOf (f.app _ pointVertex) = (monadModulesForget C T).app _ m := by
    rw [hmark, monadModulesForget_app]
    exact congrArg markedEntry ((evalVertex_homVertexEquiv _ _).symm.trans
      (congrArg _ ((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).apply_symm_apply m.1.1)))
  have h₁ : C.δ 1 (markedOf (f.app _ d)) = C.σ 0 ((monadModulesForget C T).app _ m) := by
    rw [δ_markedOf _ 1 rfl, ← δ_naturality_apply, hd₁, ← hU, σ_naturality_apply]
    exact (map_markedOf (f.app _ pointVertex) (SimplexCategory.σ 0) rfl).symm
  let μ : Edge ((monadModulesForget C T).app _ m) (moduleInnerObject T m) :=
    Edge.mk (markedOf (f.app _ degeneracyEdge))
      (by
        rw [← h₂]
        refine (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl (markedOf (f.app _ d))).trans ?_
        exact (congrArg (C.δ 1) h₁).trans (δ_comp_σ_succ_apply (n := 0) (0 : Fin 1) _))
      (by
        rw [← h₂, ← (moduleLast T m).src_eq]
        refine Eq.trans ?_ (congrArg (C.δ 1) h₀)
        exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) (markedOf (f.app _ d)))
  refine ⟨μ, rfl, ?_⟩
  refine ((Truncated.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := μ)
    (e₁₂ := moduleLast T m) (e₀₂ := Edge.id _) (markedOf (f.app _ d)) h₂ h₀ h₁).toTruncated)).trans
    ?_
  exact Truncated.HomotopyCategory.homMk_id _

variable [Quasicategory C]

/-- The edge of a module at the last vertex is invertible. -/
theorem isIso_moduleLast (m : (monadModules C T) _⦋0⦌) :
    IsIso (Truncated.HomotopyCategory.homMk (moduleLast T m).toTruncated) := by
    rw [← isInvertibleEdge_iff_isIso_homMk]
    refine (congrArg C.IsInvertibleEdge ?_).mp (isInvertibleEdge_markedOf_modulesSection m
      (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge ⟨?_, rfl⟩)
    · exact congrArg (fun φ : NDelta.{u} 1 ⟶ evaluationTotal C => markedEntry (φ.app (op ⦋1⦌)
        (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge)) (modulesSection_app m)
    · intro j i
      fin_cases i
      rfl

/-- A transport attached to a map to a module factors the map through the edge at the last
vertex, and has the image of the factor under the monad followed by the action as marked entry at
the interval with one vertex. -/
theorem exists_factor_of_isTransport {Z : SSet.{u}} {x : Z ⟶ C}
    (g : Z ⟶ monadModules C T) (η : FamilyArrow x (g ≫ monadModulesForget C T))
    (ρ : FamilyArrow (chartVertex (monadChart T) topOp (snd _ _ ≫ x))
      (NDelta.{u} 1 ◁ g ≫ modulesSection T))
    (hT : IsTransport (monadChart T) (NDelta.{u} 1 ◁ g ≫ modulesSection T) η ρ) (z : Z _⦋0⦌)
    {η₀ : Edge (x.app _ z) ((monadModulesForget C T).app _ (g.app _ z))}
    (hη₀ : η₀.edge = transportValue η.map z) :
    ∃ (η₁ : Edge (x.app _ z) (moduleInnerObject T (g.app _ z)))
      (c : Edge ((monadEndofunctor C T).app _ (x.app _ z))
        ((monadModulesForget C T).app _ (g.app _ z))),
      Nonempty (Edge.CompStruct η₁ (moduleLast T (g.app _ z)) η₀) ∧
      c.edge = markedOf (transportValue ρ.map (pointVertex, z)) ∧
      Truncated.HomotopyCategory.homMk (η₁.map (monadEndofunctor C T)).toTruncated ≫
          Truncated.HomotopyCategory.homMk (moduleAction T (g.app _ z)).toTruncated =
        Truncated.HomotopyCategory.homMk c.toTruncated := by
  obtain ⟨y, β, μ, t, ht, hμ, hβ, hρ⟩ := hT
  let m := g.app _ z
  let f : NDelta.{u} 1 ⟶ monadAction T :=
    lift (𝟙 (NDelta.{u} 1)) (const m) ≫ modulesSection T
  let M : NDelta.{u} 1 ⊗ Z ⟶ monadAction T := NDelta.{u} 1 ◁ g ≫ modulesSection T
  have hM : lift (𝟙 (NDelta.{u} 1)) (const z) ≫ M = f := by
    rw [← Category.assoc, lift_whiskerLeft, const_comp]
  have hfq : ∀ {n : ℕ} (a : (NDelta.{u} 1) _⦋n⦌),
      (pullback.snd (evaluationAction C) (monadSection T)).app _ (f.app _ a) = a := fun a =>
    congrArg (fun φ : NDelta.{u} 1 ⟶ NDelta.{u} 1 => φ.app _ a)
      (show f ≫ pullback.snd _ _ = 𝟙 _ by rw [Category.assoc, modulesSection_snd, lift_fst])
  let k : (NDelta.{u} 1 ⊗ Z : SSet.{u}) _⦋0⦌ := (pointVertex, z)
  have hk : k = (nerveEquiv.symm (op DeltaN.point), z) := rfl
  -- the part of the transport in `C`
  obtain ⟨μ₀, hμ₀, hlast⟩ := degeneracyEdge_comp_moduleLast m
  obtain ⟨B, hB₂, hB₀, hB₁⟩ := FamilyArrow.exists_triangle (η.pre (snd _ _)) μ β hβ
  have eμ : transportValue μ.map k = μ₀.edge := by
    rw [hμ₀, ← markedOf_transportValue_chartMap (T := T) (fromBaseTo topOp) μ.map k, hμ, hk]
    refine congrArg markedOf ((transportValue_sectionMap M _ (op DeltaN.point) z).trans ?_)
    rw [hM]
    rfl
  have eη : transportValue (η.pre (snd (NDelta.{u} 1) Z)).map k = η₀.edge := by
    rw [hη₀]
    refine congrArg SSet.yonedaEquiv ?_
    change lift (const k) (𝟙 Δ[1]) ≫ snd _ _ ▷ Δ[1] ≫ η.map = _
    rw [← Category.assoc, lift_whiskerRight, const_comp]
    rfl
  let V : C _⦋2⦌ := SSet.yonedaEquiv (lift (const k) (𝟙 Δ[2]) ≫ B)
  have hV₂ : C.δ 2 V = η₀.edge := (δ_family_at B k 2 hB₂).trans eη
  have hV₀ : C.δ 0 V = μ₀.edge := (δ_family_at B k 0 hB₀).trans eμ
  have hV₁ : C.δ 1 V = transportValue β.map k := δ_family_at B k 1 hB₁
  let b : Edge (x.app _ z) (moduleInnerObject T m) := Edge.mk (transportValue β.map k)
    (by
      rw [← hV₁, ← η₀.src_eq, ← hV₂]
      exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl V).symm)
    (by
      rw [← hV₁, ← μ₀.tgt_eq, ← hV₀]
      exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl V)
  have hb : Truncated.HomotopyCategory.homMk η₀.toTruncated ≫
      Truncated.HomotopyCategory.homMk μ₀.toTruncated =
        Truncated.HomotopyCategory.homMk b.toTruncated :=
    Truncated.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := η₀) (e₁₂ := μ₀) (e₀₂ := b) V hV₂ hV₀ hV₁).toTruncated
  -- the transport is the image of that part followed by the action
  obtain ⟨S, hS₂, hS₀, hS₁⟩ :=
    FamilyArrow.exists_triangle (chartArrow (monadChart T) (𝟙 topOp) β) t ρ hρ
  let s : (monadAction T) _⦋2⦌ := SSet.yonedaEquiv (lift (const k) (𝟙 Δ[2]) ≫ S)
  let a₁ : (NDelta.{u} 1) _⦋1⦌ := (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge
  have hs₀ : (monadAction T).δ 0 s = f.app _ a₁ := by
    refine (δ_family_at S k 0 hS₀).trans ?_
    rw [ht, hk]
    refine (transportValue_sectionMap M skipTop (op DeltaN.point) z).trans ?_
    rw [hM]
    rfl
  have hs₂ : (monadAction T).δ 2 s =
      transportValue (chartMap (monadChart T) (𝟙 topOp) β.map) k := δ_family_at S k 2 hS₂
  have hfirst : (pullback.snd (evaluationAction C) (monadSection T)).app (op ⦋1⦌)
      ((monadAction T).δ 2 s) = (NDelta.{u} 1).σ 0 (NDelta.corolla 1) := by
    rw [hs₂, transportValue, ← component_comp, chartMap_comp (isPullback_monadChart T)]
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ InfinityCat.nerveHomotopy _) (show lift (const k) (𝟙 Δ[1]) ≫ fst _ _ ▷ Δ[1] =
        lift (const (nerveEquiv.symm (op DeltaN.point))) (𝟙 Δ[1]) by ext d t <;> rfl)))).trans ?_
    refine (component_nerveHomotopy _ _).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₂ : C.δ 2 (markedOf s) = (b.map (monadEndofunctor C T)).edge := by
    rw [δ_two_markedOf_of_first s hfirst (by rw [hs₀, hfq]; rfl), hs₂,
      markedOf_transportValue_chartMap]
    rfl
  have h₀ : C.δ 0 (markedOf s) = (moduleAction T m).edge := by
    rw [δ_markedOf _ 0 rfl, hs₀]
    exact congrArg (fun φ : NDelta.{u} 1 ⟶ evaluationTotal C => markedEntry (φ.app (op ⦋1⦌) a₁))
      (modulesSection_app m)
  have h₁ : C.δ 1 (markedOf s) = markedOf (transportValue ρ.map k) := by
    rw [δ_markedOf _ 1 rfl, show (monadAction T).δ 1 s = _ from δ_family_at S k 1 hS₁]
  let c : Edge ((monadEndofunctor C T).app _ (x.app _ z))
      ((monadModulesForget C T).app _ m) := Edge.mk (C.δ 1 (markedOf s))
    (by
      rw [← (b.map (monadEndofunctor C T)).src_eq, ← h₂]
      exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl _).symm)
    (by
      rw [← (moduleAction T m).tgt_eq, ← h₀]
      exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl _)
  refine ⟨b, c, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_, h₁,
    Truncated.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := b.map (monadEndofunctor C T)) (e₁₂ := moduleAction T m)
        (e₀₂ := c) (markedOf s) h₂ h₀ rfl).toTruncated⟩
  rw [← hb, Category.assoc, hlast, Category.comp_id]

/-- At the interval with one vertex the marked entry of the transport attached to a map `η` to a
module is invertible as soon as `η` is an edge to the value at `[1]` followed by the last vertex
edge and the image of the former under the monad followed by the action is invertible. -/
theorem isInvertibleEdge_transportValue_point {Z : SSet.{u}} {x : Z ⟶ C}
    (g : Z ⟶ monadModules C T) (η : FamilyArrow x (g ≫ monadModulesForget C T))
    (ρ : FamilyArrow (chartVertex (monadChart T) topOp (snd _ _ ≫ x))
      (NDelta.{u} 1 ◁ g ≫ modulesSection T))
    (hT : IsTransport (monadChart T) (NDelta.{u} 1 ◁ g ≫ modulesSection T) η ρ) (z : Z _⦋0⦌)
    {η₁ : Edge (x.app _ z) (moduleInnerObject T (g.app _ z))}
    {η₀ : Edge (x.app _ z) ((monadModulesForget C T).app _ (g.app _ z))}
    (hη₀ : η₀.edge = transportValue η.map z)
    (hc : Edge.CompStruct η₁ (moduleLast T (g.app _ z)) η₀)
    (hinv : IsIso (Truncated.HomotopyCategory.homMk (η₁.map (monadEndofunctor C T)).toTruncated ≫
      Truncated.HomotopyCategory.homMk (moduleAction T (g.app _ z)).toTruncated)) :
    C.IsInvertibleEdge (markedOf (transportValue ρ.map (pointVertex, z))) := by
  have := isIso_moduleLast (g.app _ z)
  obtain ⟨b, c, ⟨hb⟩, hc', e⟩ := exists_factor_of_isTransport g η ρ hT z hη₀
  have hbη : Truncated.HomotopyCategory.homMk b.toTruncated =
      Truncated.HomotopyCategory.homMk η₁.toTruncated := by
    rw [← cancel_mono (Truncated.HomotopyCategory.homMk (moduleLast T (g.app _ z)).toTruncated),
      Truncated.HomotopyCategory.homMk_comp_homMk hb.toTruncated,
      Truncated.HomotopyCategory.homMk_comp_homMk hc.toTruncated]
  have hmap : Truncated.HomotopyCategory.homMk (b.map (monadEndofunctor C T)).toTruncated =
      Truncated.HomotopyCategory.homMk (η₁.map (monadEndofunctor C T)).toTruncated :=
    congrArg (Truncated.mapHomotopyCategory
      ((truncation 2).map (monadEndofunctor C T))).map hbη
  rw [← hc']
  refine (isInvertibleEdge_iff_isIso_homMk c).2 ?_
  rw [← e, hmap]
  exact hinv

end Point

end

end SatakeTheory.RankOne.InfinityCat.Monadicity
