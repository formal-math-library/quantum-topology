import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.Edge

/-!
# Paths of embeddings as triangles of manifolds

A path of embeddings of `A` into `B` gives a triangle on `A`, `A`, `B` in the `∞`-category of
manifolds: its first edge is the identity, the second is the end of the path and the long one is
its start.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.manifoldDiagram

variable {n : ℕ} {X : SegalGamma} {A B : LabelledManifold n X}

/-- The end of each vertex of the triangle. -/
def side : Fin 3 → Fin 2 := ![0, 0, 1]

theorem side_mono : Monotone side := by decide

open Classical in
/-- Whether a path between two vertices passes through the middle one. -/
noncomputable def middle {x y : SimplicialThickening (ULift.{0} (Fin 3))} (q : x ⟶ y) : Fin 2 :=
  if (⟨1⟩ : ULift.{0} (Fin 3)) ∈ q.I then 1 else 0

theorem middle_mono {x y : SimplicialThickening (ULift.{0} (Fin 3))} {q q' : x ⟶ y}
    (f : q ⟶ q') : middle q ≤ middle q' := by
  have hsub : q.I ⊆ q'.I := f.1.1.1
  unfold middle
  split_ifs with h h'
  · exact le_rfl
  · exact absurd (hsub h) h'
  · exact Fin.zero_le _
  · exact le_rfl

theorem middle_congr {x y x' y' : SimplicialThickening (ULift.{0} (Fin 3))} {q : x ⟶ y}
    {q' : x' ⟶ y'} (h : (⟨1⟩ : ULift.{0} (Fin 3)) ∈ q.I ↔ (⟨1⟩ : ULift.{0} (Fin 3)) ∈ q'.I) :
    middle q = middle q' := by
  classical
  exact if_congr h rfl rfl

theorem side_split : ∀ i j k : Fin 3, i ≤ j → j ≤ k → side i = side j ∨ side j = side k := by
  decide

theorem eq_of_side_eq_zero : ∀ j : Fin 3, side j = 0 → j = 0 ∨ j = 1 := by decide

theorem eq_of_side_eq_one : ∀ j : Fin 3, side j = 1 → j = 2 := by decide

theorem succAbove_of_side : ∀ (i : Fin 3) (a b : Fin 2), i ≠ 1 → side (i.succAbove a) = 0 →
    side (i.succAbove b) = 1 → i.succAbove a = 1 := by decide

/-- The map of topological simplices given by a chain of paths. -/
noncomputable def middleMap {x y : SimplicialThickening (ULift.{0} (Fin 3))}
    {L : SimplexCategoryᵒᵖ} (p : (nerve (x ⟶ y)).obj L) :
    C(TopologicalSimplex L.unop.len, TopologicalSimplex 1) :=
  TopologicalSimplex.map (SimplexCategory.Hom.mk
    ⟨fun k ↦ middle (p.obj k), fun _ _ h ↦ middle_mono (p.map (homOfLE h))⟩ : L.unop ⟶ ⦋1⦌)

/-- The triangle given by a path of embeddings. -/
noncomputable def pathTriangle (H : EmbeddingFamily A B 1) :
    ((manifoldDiagram n).obj X) _⦋2⦌ where
  obj x := ForgetEnrichment.of SSet.{0} (ends A B (side x.as.down))
  map x y :=
    { app := fun L ↦ ↾fun p ↦ endsFamily (H.comap (middleMap p)) (side x.as.down) (side y.as.down)
        (side_mono (ULift.down_le.2
          (SimplicialThickening.Path.le (i := x.as) (j := y.as) (p.obj 0))))
      naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        refine Eq.trans ?_ (endsFamily_comap (H.comap (middleMap p)) _ _ _
          (TopologicalSimplex.map u.unop)).symm
        refine congrArg (fun φ ↦ endsFamily φ _ _ _) ?_
        show H.comap _ = H.comap ((middleMap p).comp _)
        rw [middleMap, middleMap, ← TopologicalSimplex.map_comp]
        rfl }
  map_id x := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    endsFamily_self _ (side x.as.down) _)
  map_comp x y z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    obtain ⟨⟨i⟩⟩ := x
    obtain ⟨⟨j⟩⟩ := y
    obtain ⟨⟨k⟩⟩ := z
    have hij : i ≤ j := ULift.down_le.2 (SimplicialThickening.Path.le (p.1.obj 0))
    have hjk : j ≤ k := ULift.down_le.2 (SimplicialThickening.Path.le (p.2.obj 0))
    show endsFamily (H.comap (middleMap (p.1.prod' p.2 ⋙
      SimplicialThickening.compFunctor _ _ _))) (side i) (side k) _ =
        (endsFamily (H.comap (middleMap p.1)) (side i) (side j) _).comp
          (endsFamily (H.comap (middleMap p.2)) (side j) (side k) _)
    rcases side_split i j k hij hjk with h | h
    · have key : ∀ (a b c : Fin 2) (_ : a = b) (φ φ' ψ : EmbeddingFamily A B L.unop.len)
          (hab : a ≤ b) (hbc : b ≤ c), (a = 0 → c = 1 → ψ = φ') →
          endsFamily ψ a c (hab.trans hbc) =
            (endsFamily φ a b hab).comp (endsFamily φ' b c hbc) := by
        rintro a b c rfl φ φ' ψ hab hbc hψ
        rw [endsFamily_self, EmbeddingFamily.id_comp]
        fin_cases a <;> fin_cases c
        · rfl
        · exact hψ rfl rfl
        · exact absurd hbc (by decide)
        · rfl
      refine key _ _ _ h _ _ _ (side_mono hij) (side_mono hjk) fun h₀ h₁ ↦ congrArg H.comap ?_
      refine congrArg TopologicalSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun t ↦ ?_)))
      show middle (p.1.obj t ≫ p.2.obj t) = middle (p.2.obj t)
      have hj : j = 0 ∨ j = 1 := eq_of_side_eq_zero j (h.symm.trans h₀)
      refine middle_congr ⟨fun hm ↦ ?_, fun hm ↦ Or.inr hm⟩
      rcases hm with hm | hm
      · rcases hj with rfl | rfl
        · exact absurd ((p.1.obj t).le_right _ hm) (by decide)
        · exact (p.2.obj t).left
      · exact hm
    · have key : ∀ (a b c : Fin 2) (_ : b = c) (φ φ' ψ : EmbeddingFamily A B L.unop.len)
          (hab : a ≤ b) (hbc : b ≤ c), (a = 0 → c = 1 → ψ = φ) →
          endsFamily ψ a c (hab.trans hbc) =
            (endsFamily φ a b hab).comp (endsFamily φ' b c hbc) := by
        rintro a b c rfl φ φ' ψ hab hbc hψ
        rw [endsFamily_self, EmbeddingFamily.comp_id]
        fin_cases a <;> fin_cases b
        · rfl
        · exact hψ rfl rfl
        · exact absurd hab (by decide)
        · rfl
      refine key _ _ _ h _ _ _ (side_mono hij) (side_mono hjk) fun h₀ h₁ ↦ congrArg H.comap ?_
      refine congrArg TopologicalSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun t ↦ ?_)))
      show middle (p.1.obj t ≫ p.2.obj t) = middle (p.1.obj t)
      have hj : j = 2 := eq_of_side_eq_one j (h.trans h₁)
      refine middle_congr ⟨fun hm ↦ ?_, fun hm ↦ Or.inl hm⟩
      rcases hm with hm | hm
      · exact hm
      · subst hj
        exact absurd ((p.2.obj t).left_le _ hm) (by decide))

/-- The family at a path of the triangle. -/
theorem pathTriangle_map (H : EmbeddingFamily A B 1)
    (x y : SimplicialThickening (ULift.{0} (Fin 3))) {L : SimplexCategoryᵒᵖ}
    (p : (nerve (x ⟶ y)).obj L) :
    ((pathTriangle H).map x y).app L p =
      endsFamily (H.comap (middleMap p)) (side x.as.down) (side y.as.down)
        (side_mono (ULift.down_le.2
          (SimplicialThickening.Path.le (i := x.as) (j := y.as) (p.obj 0)))) :=
  rfl

/-- A face opposite an end of the short edge depends on the end of the path alone. -/
theorem δ_pathTriangle_eq {H H' : EmbeddingFamily A B 1} (i : Fin 3) (hi : i ≠ 1)
    (h : H.comap (TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) =
      H'.comap (TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))) :
    ((manifoldDiagram n).obj X).δ i (pathTriangle H) =
      ((manifoldDiagram n).obj X).δ i (pathTriangle H') := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans ?_
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  let f := (SimplexCategory.δ i).toOrderHom.uliftMap
  let q : (nerve (((SimplicialThickening.functor f).obj x) ⟶
      ((SimplicialThickening.functor f).obj y))).obj L :=
    ((SimplicialThickening.functor f).map x y).app L p
  show ((pathTriangle H).map _ _).app L q = ((pathTriangle H').map _ _).app L q
  rw [pathTriangle_map, pathTriangle_map]
  have key : ∀ (a b : Fin 2) (hab : a ≤ b) (φ φ' : EmbeddingFamily A B L.unop.len),
      (a = 0 → b = 1 → φ = φ') → endsFamily φ a b hab = endsFamily φ' a b hab := by
    intro a b hab φ φ' hφ
    fin_cases a <;> fin_cases b
    · rfl
    · exact hφ rfl rfl
    · exact absurd hab (by decide)
    · rfl
  refine key _ _ _ _ _ fun ha hb ↦ ?_
  have hone : ∀ t, middle (q.obj t) = 1 := fun t ↦ if_pos (by
    obtain ⟨⟨a⟩⟩ := x
    obtain ⟨⟨b⟩⟩ := y
    have ha' : side (i.succAbove a) = 0 := ha
    have hb' : side (i.succAbove b) = 1 := hb
    have hab : i.succAbove a = 1 := succAbove_of_side i a b hi ha' hb'
    refine ⟨⟨a⟩, (p.obj t).left, ?_⟩
    exact congrArg ULift.up hab)
  have hq : middleMap q = (TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).comp
      (TopologicalSimplex.map (SimplexCategory.const L.unop ⦋0⦌ 0)) := by
    rw [← TopologicalSimplex.map_comp]
    exact congrArg TopologicalSimplex.map (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext hone)))
  rw [hq]
  exact congrArg (fun φ : EmbeddingFamily A B 0 ↦
    φ.comap (TopologicalSimplex.map (SimplexCategory.const L.unop ⦋0⦌ 0))) h

/-- The triangle determines the start of the path. -/
theorem comap_zero_eq_of_pathTriangle_eq {H H' : EmbeddingFamily A B 1}
    (h : pathTriangle H = pathTriangle H') :
    H.comap (TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) =
      H'.comap (TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) := by
  let x : SimplicialThickening (ULift.{0} (Fin 3)) := ⟨⟨0⟩⟩
  let y : SimplicialThickening (ULift.{0} (Fin 3)) := ⟨⟨2⟩⟩
  let p : (nerve (x ⟶ y)).obj (op ⦋0⦌) := ComposableArrows.mk₀
    { I := {x.as, y.as}
      left_le := fun k hk ↦ by rcases hk with rfl | rfl; exacts [le_rfl, Fin.zero_le _]
      le_right := fun k hk ↦ by rcases hk with rfl | rfl; exacts [Fin.zero_le _, le_rfl] }
  have hp : middleMap p = TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    congrArg TopologicalSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun t ↦ if_neg (by
        rintro (hm | hm) <;> exact absurd (congrArg ULift.down hm) (by decide)))))
  have h' := congr_arg_heq (fun σ : ((manifoldDiagram n).obj X) _⦋2⦌ ↦
    ((σ.map x y).app (op ⦋0⦌) p)) h
  have h'' := eq_of_heq h'
  rw [pathTriangle_map, pathTriangle_map] at h''
  rw [← hp]
  exact h''

end Canon.manifoldDiagram
