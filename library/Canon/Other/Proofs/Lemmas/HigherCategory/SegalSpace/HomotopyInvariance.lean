import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClassifyingMap

/-!
# Homotopy invariance of the homotopy category of a Segal space

A levelwise weak equivalence of Segal spaces induces an equivalence of homotopy categories and
homotopic maps induce isomorphic functors.

## Main results

* `SimplicialSpace.isEquivalence_map_of_levelwise`.
* `SimplicialSpace.nonempty_iso_map_of_homotopy`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

section

variable {J : Type} [SmallCategory J] (X : J ⥤ SSet.{0})

/-- The initial end of the cylinder on a diagram. -/
noncomputable def cylinderZero : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) where
  app _ := SSet.ι₀
  naturality _ _ f := (SSet.ι₀_comp (X.map f)).symm

/-- The final end of the cylinder on a diagram. -/
noncomputable def cylinderOne : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) where
  app _ := SSet.ι₁
  naturality _ _ f := (SSet.ι₁_comp (X.map f)).symm

end

section

variable {C D : Type} [Category.{0} C] [Category.{0} D]

/-- A functor is an equivalence exactly when the functor to one copy of its target is one. -/
theorem isEquivalence_pi'_unit_iff (G : C ⥤ D) :
    (Functor.pi' fun _ : Unit ↦ G).IsEquivalence ↔ G.IsEquivalence where
  mp h :=
    { faithful := ⟨fun e ↦ h.faithful.map_injective (funext fun _ ↦ e)⟩
      full := ⟨fun {a b} f ↦ (h.full.map_surjective (X := a) (Y := b) fun _ ↦ f).imp
        fun _ e ↦ congrFun e ()⟩
      essSurj := ⟨fun d ↦ by
        obtain ⟨c, ⟨φ⟩⟩ := h.essSurj.mem_essImage fun _ ↦ d
        exact ⟨c, ⟨(Pi.eval (fun _ : Unit ↦ D) ()).mapIso φ⟩⟩⟩ }
  mpr h :=
    { faithful := ⟨fun e ↦ h.faithful.map_injective (congrFun e ())⟩
      full := ⟨fun f ↦ (h.full.map_surjective (f ())).imp fun _ e ↦ funext fun _ ↦ e⟩
      essSurj := ⟨fun d ↦ by
        obtain ⟨c, ⟨φ⟩⟩ := h.essSurj.mem_essImage (d ())
        exact ⟨c, ⟨Pi.isoMk fun _ ↦ φ⟩⟩⟩ }

/-- A square whose sides are conjugate to those of a commutative one commutes. -/
theorem square_of_eqToHom_conj {a b c d a' b' c' d' : C} {f : a ⟶ b} {g : c ⟶ d} {h : a ⟶ c}
    {k : b ⟶ d} {f' : a' ⟶ b'} {g' : c' ⟶ d'} {h' : a' ⟶ c'} {k' : b' ⟶ d'} {pa qa : a' = a}
    {pb : b = b'} {qb : b' = b} {pc : c' = c} {qc : c = c'} {pd qd : d = d'}
    (hf : f' = eqToHom pa ≫ f ≫ eqToHom pb) (hg : g' = eqToHom pc ≫ g ≫ eqToHom pd)
    (hh : h' = eqToHom qa ≫ h ≫ eqToHom qc) (hk : k' = eqToHom qb ≫ k ≫ eqToHom qd)
    (w : f' ≫ k' = h' ≫ g') : f ≫ k = h ≫ g := by
  subst pa pb pc pd
  simp at hf hg hh hk
  rw [← hf, ← hg, ← hh, ← hk]
  exact w

end

namespace SimplicialSpace

open PathGroupoid VertexFibreSimplex HomotopyCategory

variable {X Y : SimplicialSpace} (hX : X.IsSegalSpace) (hY : Y.IsSegalSpace)

/-- A levelwise weak equivalence of Segal spaces induces an equivalence of homotopy categories. -/
theorem isEquivalence_map_of_levelwise (F : X ⟶ Y) (hF : IsLevelwiseWeakEquivalence F) :
    (HomotopyCategory.map (hX := hX) (hY := hY) F).IsEquivalence := by
  have := hX.isKan
  have := hY.isKan
  exact (isEquivalence_pi'_unit_iff _).1 (HomotopyCategory.isEquivalence_pi' hX (fun _ ↦ hY)
    (fun _ : Unit ↦ F)
    ((isEquivalence_pi'_unit_iff _).2 (PathGroupoid.isEquivalence_map (hF _)))
    ((isEquivalence_pi'_unit_iff _).2 (PathGroupoid.isEquivalence_map (hF _))))

/-- A morphism is the chain of its simplex conjugated by the classes of its paths. -/
theorem comp_pathHom_eq_pathHom_comp_chain {u v : (X _⦋0⦌) _⦋0⦌}
    (s : (X.vertexFibre (a := ⦋1⦌) ![u, v]) _⦋0⦌) :
    (show (⟨u⟩ : HomotopyCategory X hX) ⟶ ⟨v⟩ from SSet.π₀.mk s) ≫
        pathHom ((s.edge 1).ofEq (y₀ := v) (y₁ := (X.vertexMap ⦋1⦌ 1).app _ s.simplex) rfl rfl) =
      pathHom ((s.edge 0).ofEq (y₀ := u) (y₁ := (X.vertexMap ⦋1⦌ 0).app _ s.simplex) rfl rfl) ≫
        (simplexChain hX s.simplex).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) := by
  have := hX.isKan
  let T : ∀ i, SSet.Edge (![(X.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) s.simplex,
      (X.vertexMap ⦋1⦌ 1).app _ s.simplex] i) ((X.vertexMap ⦋1⦌ i).app _ s.simplex) := fun i ↦
    (SSet.Edge.id _).ofEq rfl (by fin_cases i <;> rfl)
  have hs := (pathPoint_edge_eq_self s).symm
  refine (congrArg (fun w : (X.vertexFibre (a := ⦋1⦌) ![u, v]) _⦋0⦌ ↦
    (show (⟨u⟩ : HomotopyCategory X hX) ⟶ ⟨v⟩ from SSet.π₀.mk w) ≫ _) hs).trans ?_
  refine (pathPoint_comp rfl rfl _ _ (fun i ↦ s.edge i) rfl rfl T rfl rfl).trans
    (congrArg (_ ≫ ·) ?_)
  refine Eq.symm ((simplexChain_map hX _ _).trans ?_)
  refine Eq.trans (pathPoint_congr hX rfl rfl (p' := T) ?_ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    ((Category.id_comp _).trans (Category.comp_id _))
  rw [show SimplexCategory.mkOfLe (n := 1) 0 1 (by decide) = 𝟙 _ by decide, op_id, X.map_id]
  rfl

/-- Homotopic maps of Segal spaces induce isomorphic functors of homotopy categories. -/
theorem nonempty_iso_map_of_homotopy (H : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y) :
    Nonempty (HomotopyCategory.map (hX := hX) (hY := hY) (cylinderZero X ≫ H) ≅
      HomotopyCategory.map (hX := hX) (hY := hY) (cylinderOne X ≫ H)) := by
  have := hX.isKan
  have := hY.isKan
  let U := HomotopyCategory.map (hX := hX) (hY := hY) (cylinderZero X ≫ H)
  let V := HomotopyCategory.map (hX := hX) (hY := hY) (cylinderOne X ≫ H)
  let η : ∀ x : HomotopyCategory X hX, U.obj x ⟶ V.obj x := fun x ↦
    pathHom (homotopyEdge (H.app (op ⦋0⦌)) x.pt)
  have hη : ∀ x, IsIso (η x) := fun x ↦
    isIso_pathHom (hX := hY) (homotopyEdge (H.app (op ⦋0⦌)) x.pt)
  have hP : ∀ {x y : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y),
      U.map (pathHom e) ≫ η ⟨y⟩ = η ⟨x⟩ ≫ V.map (pathHom e) := fun {x y} e ↦ by
    rw [map_pathHom, map_pathHom]
    exact (((ofPaths hY).map_comp _ _).symm.trans ((congrArg (ofPaths hY).map
      (homotopyEdge_natural (H.app (op ⦋0⦌)) e)).trans ((ofPaths hY).map_comp _ _)))
  have hσ : ∀ (σ : (X _⦋1⦌) _⦋0⦌) {i j : Fin 2} (f : i ⟶ j),
      U.map ((simplexChain hX σ).map f) ≫ η ((simplexChain hX σ).obj j) =
        η ((simplexChain hX σ).obj i) ≫ V.map ((simplexChain hX σ).map f) := by
    intro σ i j f
    let E := homotopyEdge (H.app (op ⦋1⦌)) σ
    have hE : ∀ k : Fin 2, (E.map (Y.vertexMap ⦋1⦌ k)).edge =
        (homotopyEdge (H.app (op ⦋0⦌)) ((X.vertexMap ⦋1⦌ k).app _ σ)).edge := fun k ↦ by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (H.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op) (op ⦋1⦌)) _).symm.trans ?_
      exact congrArg (fun w ↦ (H.app (op ⦋0⦌)).app (op ⦋1⦌) (w, SSet.stdSimplex.objMk₁ 1))
        (NatTrans.naturality_apply (X.vertexMap ⦋1⦌ k) _ σ)
    exact square_of_eqToHom_conj
      (Functor.congr_hom (Functor.congr_obj
        (map_comp_chainFunctor_app hX hY (cylinderZero X ≫ H) ⦋1⦌) (PathGroupoid.vertex σ)) f)
      (Functor.congr_hom (Functor.congr_obj
        (map_comp_chainFunctor_app hX hY (cylinderOne X ≫ H) ⦋1⦌) (PathGroupoid.vertex σ)) f)
      (pathHom_congr_edge _ _ (vertexMap_app _ i σ).symm (vertexMap_app _ i σ).symm (hE i))
      (pathHom_congr_edge _ _ (vertexMap_app _ j σ).symm (vertexMap_app _ j σ).symm (hE j))
      (simplexChain_square hY E f)
  refine ⟨NatIso.ofComponents (fun x ↦ @asIso _ _ _ _ (η x) (hη x)) fun {x y} g ↦ ?_⟩
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective g
  let m := (simplexChain hX s.simplex).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  let P₀ := pathHom (hX := hX)
    ((s.edge 0).ofEq (y₀ := x.pt) (y₁ := (X.vertexMap ⦋1⦌ 0).app _ s.simplex) rfl rfl)
  let P₁ := pathHom (hX := hX)
    ((s.edge 1).ofEq (y₀ := y.pt) (y₁ := (X.vertexMap ⦋1⦌ 1).app _ s.simplex) rfl rfl)
  have key := comp_pathHom_eq_pathHom_comp_chain hX s
  change U.map (SSet.π₀.mk s) ≫ η y = η x ≫ V.map (SSet.π₀.mk s)
  have hm : Mono (V.map P₁) := by
    have : IsIso P₁ := isIso_pathHom _
    infer_instance
  refine hm.right_cancellation _ _ ?_
  let w₁ : HomotopyCategory X hX := ⟨(X.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) s.simplex⟩
  have e₁ : (U.map (SSet.π₀.mk s) ≫ η y) ≫ V.map P₁ = U.map (P₀ ≫ m) ≫ η w₁ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hP _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η w₁)
        ((U.map_comp _ _).symm.trans (congrArg U.map key)))))
  have e₂ : U.map (P₀ ≫ m) ≫ η w₁ = η x ≫ V.map (P₀ ≫ m) :=
    (congrArg (· ≫ η w₁) (U.map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hσ s.simplex _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hP _)).trans ((Category.assoc _ _ _).trans
          (congrArg (η x ≫ ·) (V.map_comp _ _).symm))))))
  exact e₁.trans (e₂.trans ((congrArg (η x ≫ ·)
    ((congrArg V.map key.symm).trans (V.map_comp _ _))).trans (Category.assoc _ _ _).symm))

end SimplicialSpace

end Canon
