import Canon.Other.Proofs.Lemmas.HigherCategory.CoherentEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.Homotopy

/-!
# Edges of mapping spaces as triangles of coherent nerves

An edge `H` in the mapping space from `A` to `B` of a simplicial category gives a triangle on
`A`, `A`, `B` of the coherent nerve, with the ends of `H` as its second and long edges.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon.manifoldDiagram (side side_mono middle middle_mono middle_congr side_split
  eq_of_side_eq_zero eq_of_side_eq_one)

universe u

namespace Canon.coherentTriangle

variable {C : Type u} [EnrichedCategory SSet.{0} C] {A B : C}

/-- The source and the target, by position. -/
def ends (A B : C) : Fin 2 → C :=
  Fin.cons A (Fin.cons B finZeroElim)

/-- The maps between the ends given by one simplex of maps. -/
def endsHom {L : SimplexCategoryᵒᵖ} (ψ : (A ⟶[SSet.{0}] B).obj L) :
    ∀ a b : Fin 2, a ≤ b → (ends A B a ⟶[SSet.{0}] ends A B b).obj L :=
  Fin.cons (Fin.cons (fun _ ↦ (eId SSet.{0} A).app L PUnit.unit)
      (Fin.cons (fun _ ↦ ψ) finZeroElim))
    (Fin.cons (Fin.cons (fun h ↦ absurd h (show ¬ (1 : Fin 2) ≤ 0 by decide))
      (Fin.cons (fun _ ↦ (eId SSet.{0} B).app L PUnit.unit) finZeroElim)) finZeroElim)

theorem endsHom_self {L : SimplexCategoryᵒᵖ} (ψ : (A ⟶[SSet.{0}] B).obj L) (a : Fin 2)
    (h : a ≤ a) : endsHom ψ a a h = (eId SSet.{0} (ends A B a)).app L PUnit.unit := by
  fin_cases a <;> rfl

theorem eId_comp_apply {X Y : C} {L : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{0}] Y).obj L) :
    (eComp SSet.{0} X X Y).app L ((eId SSet.{0} X).app L PUnit.unit, f) = f :=
  congr_arg (fun g ↦ g.app L f) (e_id_comp SSet.{0} X Y)

theorem comp_eId_apply {X Y : C} {L : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{0}] Y).obj L) :
    (eComp SSet.{0} X Y Y).app L (f, (eId SSet.{0} Y).app L PUnit.unit) = f :=
  congr_arg (fun g ↦ g.app L f) (e_comp_id SSet.{0} X Y)

theorem endsHom_map {L L' : SimplexCategoryᵒᵖ} (g : L ⟶ L') (ψ : (A ⟶[SSet.{0}] B).obj L)
    (a b : Fin 2) (h : a ≤ b) :
    (ends A B a ⟶[SSet.{0}] ends A B b).map g (endsHom ψ a b h) =
      endsHom ((A ⟶[SSet.{0}] B).map g ψ) a b h := by
  fin_cases a <;> fin_cases b
  · exact (NatTrans.naturality_apply (eId SSet.{0} A) g PUnit.unit).symm
  · rfl
  · exact absurd h (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · exact (NatTrans.naturality_apply (eId SSet.{0} B) g PUnit.unit).symm

/-- The map of simplices given by a chain of paths. -/
noncomputable def middleOp {x y : SimplicialThickening (ULift.{0} (Fin 3))}
    {L : SimplexCategoryᵒᵖ} (p : (nerve (x ⟶ y)).obj L) : op ⦋1⦌ ⟶ L :=
  Quiver.Hom.op (SimplexCategory.Hom.mk
    ⟨fun k ↦ middle (p.obj k), fun _ _ h ↦ middle_mono (p.map (homOfLE h))⟩ : L.unop ⟶ ⦋1⦌)

/-- The triangle of an edge of the mapping space. -/
noncomputable def triangle (H : (A ⟶[SSet.{0}] B).obj (op ⦋1⦌)) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋2⦌) where
  obj x := ForgetEnrichment.of SSet.{0} (ends A B (side x.as.down))
  map x y :=
    { app := fun L ↦ ↾fun p ↦ endsHom ((A ⟶[SSet.{0}] B).map (middleOp p) H)
        (side x.as.down) (side y.as.down) (side_mono (ULift.down_le.2
          (SimplicialThickening.Path.le (i := x.as) (j := y.as) (p.obj 0))))
      naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        refine Eq.trans ?_ (endsHom_map u _ _ _ _).symm
        refine congrArg (fun φ ↦ endsHom φ _ _ _) ?_
        exact (congrArg (fun g ↦ (A ⟶[SSet.{0}] B).map g H) (rfl :
          middleOp ((nerve (x ⟶ y)).map u p) = middleOp p ≫ u)).trans
            ((A ⟶[SSet.{0}] B).map_comp_apply (middleOp p) u H) }
  map_id x := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    endsHom_self _ (side x.as.down) _)
  map_comp x y z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    obtain ⟨⟨i⟩⟩ := x
    obtain ⟨⟨j⟩⟩ := y
    obtain ⟨⟨k⟩⟩ := z
    have hij : i ≤ j := ULift.down_le.2 (SimplicialThickening.Path.le (p.1.obj 0))
    have hjk : j ≤ k := ULift.down_le.2 (SimplicialThickening.Path.le (p.2.obj 0))
    show endsHom ((A ⟶[SSet.{0}] B).map (middleOp (p.1.prod' p.2 ⋙
      SimplicialThickening.compFunctor _ _ _)) H) (side i) (side k) _ =
        (eComp SSet.{0} _ _ _).app L
          (endsHom ((A ⟶[SSet.{0}] B).map (middleOp p.1) H) (side i) (side j) (side_mono hij),
           endsHom ((A ⟶[SSet.{0}] B).map (middleOp p.2) H) (side j) (side k) (side_mono hjk))
    rcases side_split i j k hij hjk with h | h
    · have key : ∀ (a b c : Fin 2) (_ : a = b) (φ φ' ψ : (A ⟶[SSet.{0}] B).obj L)
          (hab : a ≤ b) (hbc : b ≤ c), (a = 0 → c = 1 → ψ = φ') →
          endsHom ψ a c (hab.trans hbc) =
            (eComp SSet.{0} _ _ _).app L (endsHom φ a b hab, endsHom φ' b c hbc) := by
        rintro a b c rfl φ φ' ψ hab hbc hψ
        rw [endsHom_self φ, eId_comp_apply]
        fin_cases a <;> fin_cases c
        · rfl
        · exact hψ rfl rfl
        · exact absurd hbc (show ¬ (1 : Fin 2) ≤ 0 by decide)
        · rfl
      refine key _ _ _ h _ _ _ (side_mono hij) (side_mono hjk) fun h₀ h₁ ↦
        congrArg (fun g ↦ (A ⟶[SSet.{0}] B).map g H) ?_
      refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun t ↦ ?_)))
      show middle (p.1.obj t ≫ p.2.obj t) = middle (p.2.obj t)
      have hj : j = 0 ∨ j = 1 := eq_of_side_eq_zero j (h.symm.trans h₀)
      refine middle_congr ⟨fun hm ↦ ?_, fun hm ↦ Or.inr hm⟩
      rcases hm with hm | hm
      · rcases hj with rfl | rfl
        · exact absurd ((p.1.obj t).le_right _ hm) (by decide)
        · exact (p.2.obj t).left
      · exact hm
    · have key : ∀ (a b c : Fin 2) (_ : b = c) (φ φ' ψ : (A ⟶[SSet.{0}] B).obj L)
          (hab : a ≤ b) (hbc : b ≤ c), (a = 0 → c = 1 → ψ = φ) →
          endsHom ψ a c (hab.trans hbc) =
            (eComp SSet.{0} _ _ _).app L (endsHom φ a b hab, endsHom φ' b c hbc) := by
        rintro a b c rfl φ φ' ψ hab hbc hψ
        rw [endsHom_self φ', comp_eId_apply]
        fin_cases a <;> fin_cases b
        · rfl
        · exact hψ rfl rfl
        · exact absurd hab (show ¬ (1 : Fin 2) ≤ 0 by decide)
        · rfl
      refine key _ _ _ h _ _ _ (side_mono hij) (side_mono hjk) fun h₀ h₁ ↦
        congrArg (fun g ↦ (A ⟶[SSet.{0}] B).map g H) ?_
      refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun t ↦ ?_)))
      show middle (p.1.obj t ≫ p.2.obj t) = middle (p.1.obj t)
      have hj : j = 2 := eq_of_side_eq_one j (h.trans h₁)
      refine middle_congr ⟨fun hm ↦ ?_, fun hm ↦ Or.inl hm⟩
      rcases hm with hm | hm
      · exact hm
      · subst hj
        exact absurd ((p.2.obj t).left_le _ hm) (by decide))

/-- The maps of the triangle at a pair of vertices are the ends of the edge: the start for the
path missing the middle vertex, the end for the one through it. -/
theorem triangle_map (H : (A ⟶[SSet.{0}] B).obj (op ⦋1⦌))
    (x y : SimplicialThickening (ULift.{0} (Fin 3))) {L : SimplexCategoryᵒᵖ}
    (p : (nerve (x ⟶ y)).obj L) :
    ((triangle H).map x y).app L p =
      endsHom ((A ⟶[SSet.{0}] B).map (middleOp p) H) (side x.as.down) (side y.as.down)
        (side_mono (ULift.down_le.2
          (SimplicialThickening.Path.le (i := x.as) (j := y.as) (p.obj 0)))) :=
  rfl

/-- The triangle has on its long path the start and through its middle vertex the end. -/
theorem triangle_ends (H : (A ⟶[SSet.{0}] B).obj (op ⦋1⦌))
    (q₀ q₁ : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟶ ⟨⟨2⟩⟩)
    (h₀ : (⟨1⟩ : ULift.{0} (Fin 3)) ∉ q₀.I) (h₁ : (⟨1⟩ : ULift.{0} (Fin 3)) ∈ q₁.I) :
    ((triangle H).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌) (ComposableArrows.mk₀ q₀) =
        (A ⟶[SSet.{0}] B).map (SimplexCategory.δ (1 : Fin 2)).op H ∧
      ((triangle H).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌) (ComposableArrows.mk₀ q₁) =
        (A ⟶[SSet.{0}] B).map (SimplexCategory.δ (0 : Fin 2)).op H := by
  constructor <;> refine congrArg (fun g ↦ (A ⟶[SSet.{0}] B).map g H)
    (congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ ?_))))
  · fin_cases t
    exact if_neg h₀
  · fin_cases t
    exact if_pos h₁

end Canon.coherentTriangle
