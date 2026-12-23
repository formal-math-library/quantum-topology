import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClassifyingMap
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.GroupoidSquare

/-!
# The map to the classifying diagram is an equivalence of homotopy categories

A morphism between two objects of the classifying diagram of a category is determined by the
arrow which it gives in the category. So the map of a Segal space to the classifying diagram of
its homotopy category induces an equivalence of homotopy categories.

## Main results

* `SimplicialSpace.isEquivalence_map_toClassifyingSpace`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

section Nerve

variable {C D : Type} [Category.{0} C] [Category.{0} D]

/-- The arrow of an edge of a nerve under a map of nerves. -/
theorem homEquiv_map_nerveMap {x y : ComposableArrows C 0} (e : (nerve C).Edge x y) (G : C ⥤ D) :
    nerve.homEquiv (e.map (nerveMap G)) = G.map (nerve.homEquiv e) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk_map_nerveMap, nerve.homEquiv_edgeMk]
  rfl

/-- Edges of the nerve of a groupoid multiply in the path groupoid as their arrows do. -/
theorem cls_nerve_comp [SSet.KanComplex (nerve C)] {x y z : ComposableArrows C 0}
    {a : (nerve C).Edge x y} {b : (nerve C).Edge y z} {c : (nerve C).Edge x z}
    (h : nerve.homEquiv a ≫ nerve.homEquiv b = nerve.homEquiv c) :
    PathGroupoid.cls a ≫ PathGroupoid.cls b = PathGroupoid.cls c := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective a
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective b
  obtain ⟨k, rfl⟩ := nerve.edgeMk_surjective c
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at h
  exact PathGroupoid.cls_comp ((nerve.nonempty_compStruct_iff f g k).2 h).some

/-- The arrow of the image of an edge in the nerve of a functor on the path groupoid. -/
theorem homEquiv_map_toNerve {K : SSet.{0}} [SSet.KanComplex K] (G : PathGroupoid K ⥤ C)
    {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    ∃ (p : _ = G.obj (PathGroupoid.vertex x)) (q : G.obj (PathGroupoid.vertex y) = _),
      nerve.homEquiv (e.map (PathGroupoid.toNerve K ≫ nerveMap G)) =
        eqToHom p ≫ G.map (PathGroupoid.cls e) ≫ eqToHom q := by
  have hx : ∀ w : K _⦋0⦌, K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op w = w := fun w ↦ by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
    exact Functor.map_id_apply _ _ _
  refine ⟨congrArg (fun w ↦ G.obj (PathGroupoid.vertex w)) (hx x),
    congrArg (fun w ↦ G.obj (PathGroupoid.vertex w)) (hx y).symm, ?_⟩
  change eqToHom _ ≫ G.map (PathGroupoid.cls (PathGroupoid.side e.edge 0 1 (by decide))) ≫
    eqToHom _ = _
  have h₀ : x = K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge :=
    e.src_eq.symm.trans (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ K.map θ.op e.edge)
      (show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide))
  have h₁ : y = K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge :=
    e.tgt_eq.symm.trans (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ K.map θ.op e.edge)
      (show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide))
  rw [PathGroupoid.cls_ofEq e (PathGroupoid.side e.edge 0 1 (by decide)) h₀ h₁
    ((Functor.map_id_apply K _ e.edge).symm.trans
      (congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ K.map θ.op e.edge)
        (show 𝟙 _ = SimplexCategory.mkOfLe (n := 1) 0 1 (by decide) by decide)))]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_trans]

theorem eqToHom_comp_conj_comp_eqToHom {a b c c' d d' : C} (p : a = b) (q : b = c) (f : c ⟶ c')
    (r : c' = d) (s : d = d') : eqToHom p ≫ (eqToHom q ≫ f ≫ eqToHom r) ≫ eqToHom s =
      eqToHom (p.trans q) ≫ f ≫ eqToHom (r.trans s) := by
  subst p q r s
  simp

theorem eq_of_eqToHom_conj_eq {a b a' b' : C} {f g : a ⟶ b} {p p' : a' = a} {q q' : b = b'}
    (h : eqToHom p ≫ f ≫ eqToHom q = eqToHom p' ≫ g ≫ eqToHom q') : f = g := by
  subst p q
  simpa using h

theorem eqToHom_conj_self {a b : C} (f : a ⟶ b) (p : a = a) (q : b = b) :
    eqToHom p ≫ f ≫ eqToHom q = f := by
  simp

/-- A conjugate of a conjugate, given the square relating the inner arrows. -/
theorem conj_comp_inv_eq {u v w₀ w₁ u' v' s₀ s₁ : C} {P₀ : u ⟶ w₀} {P₁ : v ⟶ w₁}
    {m : w₀ ⟶ w₁} {S : u ⟶ v} {A₀ : u' ⟶ s₀} {A₁ : v' ⟶ s₁} {F : s₀ ⟶ s₁} {_ : IsIso A₁}
    {p₀ : u' = u} {q₀ : w₀ = s₀} {p₁ : v' = v} {q₁ : w₁ = s₁} {a₀ : s₀ = w₀} {a₁ : w₁ = s₁}
    (h₀ : A₀ = eqToHom p₀ ≫ P₀ ≫ eqToHom q₀) (h₁ : A₁ = eqToHom p₁ ≫ P₁ ≫ eqToHom q₁)
    (hc : F = eqToHom a₀ ≫ m ≫ eqToHom a₁) (hs : S ≫ P₁ = P₀ ≫ m) :
    A₀ ≫ F ≫ inv A₁ = eqToHom p₀ ≫ S ≫ eqToHom p₁.symm := by
  subst p₀ q₀ p₁ q₁
  rw [← Category.assoc, IsIso.comp_inv_eq]
  subst h₀ h₁ hc
  simp [hs]

/-- Two conjugates agree when the arrows are conjugate by a square. -/
theorem comp_inv_eq_comp_inv_of_square {x y s₀ s₁ t₀ t₁ : C} {a₀ : x ⟶ s₀} {a₁ : y ⟶ s₁}
    {b₀ : x ⟶ t₀} {b₁ : y ⟶ t₁} {_ : IsIso a₁} {_ : IsIso b₁} {f : s₀ ⟶ s₁} {g : t₀ ⟶ t₁}
    {p₀ : s₀ ⟶ t₀} {p₁ : s₁ ⟶ t₁} (h₀ : a₀ ≫ p₀ = b₀) (h₁ : a₁ ≫ p₁ = b₁)
    (sq : f ≫ p₁ = p₀ ≫ g) : a₀ ≫ f ≫ inv a₁ = b₀ ≫ g ≫ inv b₁ := by
  subst h₀ h₁
  rw [Category.assoc, ← reassoc_of% sq]
  refine congrArg (fun w ↦ a₀ ≫ f ≫ w) ?_
  rw [← cancel_mono (a₁ ≫ p₁)]
  simp

/-- Equal conjugates give a square. -/
theorem square_of_comp_inv_eq_comp_inv {x y s₀ s₁ t₀ t₁ : C} {a₀ : x ⟶ s₀} {a₁ : y ⟶ s₁}
    {b₀ : x ⟶ t₀} {b₁ : y ⟶ t₁} (_ : IsIso a₀) {_ : IsIso a₁} {_ : IsIso b₁} {f : s₀ ⟶ s₁}
    {g : t₀ ⟶ t₁} (h : a₀ ≫ f ≫ inv a₁ = b₀ ≫ g ≫ inv b₁) :
    (inv a₀ ≫ b₀) ≫ g = f ≫ inv a₁ ≫ b₁ := by
  rw [← cancel_epi a₀]
  have := congrArg (· ≫ b₁) h
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at this
  simp [this]

end Nerve

namespace SimplicialSpace

open PathGroupoid VertexFibreSimplex HomotopyCategory

variable {A : Cat.{0, 0}}

/-- The object of a vertex of the objects of a classifying diagram. -/
abbrev classifyingObj (z : ((classifyingSpace A) _⦋0⦌) _⦋0⦌) : A :=
  ((z : ComposableArrows (Core (ComposableArrows A 0)) 0).obj (0 : Fin 1)).of.obj (0 : Fin 1)

/-- The arrow of a vertex of the morphisms of a classifying diagram. -/
abbrev classifyingChain (σ : ((classifyingSpace A) _⦋1⦌) _⦋0⦌) : ComposableArrows A 1 :=
  ((σ : ComposableArrows (Core (ComposableArrows A 1)) 0).obj (0 : Fin 1)).of

/-- Evaluation of isomorphisms of chains at a vertex. -/
abbrev chainEval (A : Cat.{0, 0}) {c : ℕ} (i : Fin (c + 1)) :
    Core (ComposableArrows A c) ⥤ A :=
  Core.inclusion _ ⋙ (evaluation (Fin (c + 1)) A).obj i

/-- The arrow of a path of objects of a classifying diagram. -/
noncomputable def edgeArrow {z w : ((classifyingSpace A) _⦋0⦌) _⦋0⦌} (e : SSet.Edge z w) :
    classifyingObj z ⟶ classifyingObj w :=
  (chainEval A (0 : Fin 1)).map (nerve.homEquiv (C := Core (ComposableArrows A 0)) e)

instance {z w : ((classifyingSpace A) _⦋0⦌) _⦋0⦌} (e : SSet.Edge z w) : IsIso (edgeArrow e) :=
  @Functor.map_isIso _ _ _ _ _ _ (chainEval A (0 : Fin 1)) _
    (IsGroupoid.all_isIso (C := Core (ComposableArrows A 0)) _)

/-- Paths of objects multiply as their arrows do. -/
theorem cls_comp_iff_edgeArrow [SSet.KanComplex ((classifyingSpace A) _⦋0⦌)]
    {x y z : ((classifyingSpace A) _⦋0⦌) _⦋0⦌} {e : SSet.Edge x y} {f : SSet.Edge y z}
    {g : SSet.Edge x z} :
    cls e ≫ cls f = cls g ↔ edgeArrow e ≫ edgeArrow f = edgeArrow g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ((chainEval A (0 : Fin 1)).map_comp _ _).symm.trans (congrArg _
      (nerve.homEquiv_comp (nonempty_compStruct h).some))
  · have : SSet.KanComplex (nerve (Core (ComposableArrows A 0))) := kanComplex_nerve _
    refine cls_nerve_comp (C := Core (ComposableArrows A 0))
      (Core.hom_ext (NatTrans.ext (funext fun i ↦ ?_)))
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h

theorem edgeArrow_congr {z z' w w' : ((classifyingSpace A) _⦋0⦌) _⦋0⦌} (hz : z = z')
    (hw : w = w') {e : SSet.Edge z w} {e' : SSet.Edge z' w'} (h : e.edge = e'.edge) :
    edgeArrow e = eqToHom (congrArg classifyingObj hz) ≫ edgeArrow e' ≫
      eqToHom (congrArg classifyingObj hw.symm) := by
  subst hz hw
  obtain rfl : e = e' := SSet.Edge.ext h
  simp

/-- The arrows of the ends of a path of morphisms. -/
theorem edgeArrow_map_vertexMap {σ τ : ((classifyingSpace A) _⦋1⦌) _⦋0⦌} (r : SSet.Edge σ τ)
    (i : Fin 2) : edgeArrow (r.map ((classifyingSpace A).vertexMap ⦋1⦌ i)) =
      (chainEval A i).map (nerve.homEquiv (C := Core (ComposableArrows A 1)) r) := by
  have h := homEquiv_map_nerveMap (C := Core (ComposableArrows A 1)) r
    (restrictChains A (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).core
  exact congrArg (chainEval A (0 : Fin 1)).map h

/-- Objects of a classifying diagram with isomorphic values are joined by a path. -/
theorem nonempty_edge_of_iso {z w : ((classifyingSpace A) _⦋0⦌) _⦋0⦌}
    (φ : classifyingObj z ≅ classifyingObj w) : Nonempty (SSet.Edge z w) :=
  ⟨(nerve.homEquiv (C := Core (ComposableArrows A 0))).symm
    (Core.isoMk (ComposableArrows.isoMk₀ φ)).hom⟩

variable {a b : ((classifyingSpace A) _⦋0⦌) _⦋0⦌}

/-- The arrow of the path of a point of a space of morphisms to a vertex of its simplex. -/
noncomputable def endArrow (s : ((classifyingSpace A).vertexFibre (a := ⦋1⦌) ![a, b]) _⦋0⦌)
    (i : Fin 2) : classifyingObj (![a, b] i) ⟶
      classifyingObj (((classifyingSpace A).vertexMap ⦋1⦌ i).app _ s.simplex) :=
  edgeArrow (s.edge i)

instance isIso_endArrow (s : ((classifyingSpace A).vertexFibre (a := ⦋1⦌) ![a, b]) _⦋0⦌)
    (i : Fin 2) :
    IsIso (endArrow s i) := by
  unfold endArrow
  infer_instance

/-- The arrow in the category of a point of a space of morphisms of its classifying diagram. -/
noncomputable def pointArrow
    (s : ((classifyingSpace A).vertexFibre (a := ⦋1⦌) ![a, b]) _⦋0⦌) :
    classifyingObj a ⟶ classifyingObj b :=
  endArrow s 0 ≫
    (classifyingChain s.simplex).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫
      (inv (endArrow s 1) :)

theorem pointArrow_eq_iff {s t : ((classifyingSpace A).vertexFibre (a := ⦋1⦌) ![a, b]) _⦋0⦌} :
    pointArrow s = pointArrow t ↔ SSet.π₀.mk s = SSet.π₀.mk t := by
  have := (isSegalSpace_classifyingSpace A).isKan
  constructor
  · intro h
    let φ : classifyingChain s.simplex ≅ classifyingChain t.simplex := ComposableArrows.isoMk₁
      ((asIso (endArrow s 0)).symm ≪≫ (asIso (endArrow t 0) :))
      ((asIso (endArrow s 1)).symm ≪≫ (asIso (endArrow t 1) :))
      (square_of_comp_inv_eq_comp_inv (isIso_endArrow s 0) h).symm
    let r : SSet.Edge s.simplex t.simplex := (nerve.homEquiv
      (C := Core (ComposableArrows A 1))).symm (Core.isoMk φ).hom
    refine π₀_mk_eq_of_related ⟨r, fun i ↦ cls_comp_iff_edgeArrow.2 ?_⟩
    rw [edgeArrow_map_vertexMap]
    refine Eq.trans (congrArg (endArrow s i ≫ ·)
      (congrArg (chainEval A i).map (Equiv.apply_symm_apply _ _))) ?_
    fin_cases i
    · exact IsIso.hom_inv_id_assoc (endArrow s 0) (endArrow t 0)
    · exact IsIso.hom_inv_id_assoc (endArrow s 1) (endArrow t 1)
  · intro h
    obtain ⟨r, hr⟩ := π₀_mk_eq_iff_related.1 h
    let φ : classifyingChain s.simplex ⟶ classifyingChain t.simplex :=
      (Core.inclusion _).map (nerve.homEquiv (C := Core (ComposableArrows A 1)) r)
    have hφ : ∀ i : Fin 2, endArrow s i ≫ φ.app i = endArrow t i := fun i ↦ by
      refine Eq.trans ?_ (cls_comp_iff_edgeArrow.1 (hr i))
      exact congrArg (endArrow s i ≫ ·) (edgeArrow_map_vertexMap r i).symm
    exact comp_inv_eq_comp_inv_of_square (p₀ := φ.app (0 : Fin 2)) (p₁ := φ.app (1 : Fin 2))
      (hφ 0) (hφ 1) (φ.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))

variable {X : SimplicialSpace} (hX : X.IsSegalSpace)

/-- The arrow of the image of a path of objects is the class of the path. -/
theorem edgeArrow_map_toClassifyingSpace {x y : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y) :
    ∃ (p : classifyingObj (((toClassifyingSpace hX).app (op ⦋0⦌)).app _ x) =
        (⟨x⟩ : HomotopyCategory X hX))
      (q : (⟨y⟩ : HomotopyCategory X hX) =
        classifyingObj (((toClassifyingSpace hX).app (op ⦋0⦌)).app _ y)),
      edgeArrow (e.map ((toClassifyingSpace hX).app (op ⦋0⦌))) =
        eqToHom p ≫ pathHom e ≫ eqToHom q := by
  have := hX.isKan
  obtain ⟨p, q, h⟩ := homEquiv_map_toNerve
    (chainCoreFunctor hX ⦋0⦌ ⋙ chainEval (Cat.of (HomotopyCategory X hX)) (0 : Fin 1)) e
  have hm : edgeArrow (e.map ((toClassifyingSpace hX).app (op ⦋0⦌))) =
      nerve.homEquiv (e.map (PathGroupoid.toNerve (X _⦋0⦌) ≫
        nerveMap (chainCoreFunctor hX ⦋0⦌ ⋙
          chainEval (Cat.of (HomotopyCategory X hX)) (0 : Fin 1)))) :=
    (homEquiv_map_nerveMap _ _).symm
  have hv : ∀ w : (X _⦋0⦌) _⦋0⦌, (X.vertexMap ⦋0⦌ (0 : Fin 1)).app _ w = w := fun w ↦ by
    change (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app _ w = w
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, X.map_id]
    rfl
  have hG : (chainCoreFunctor hX ⦋0⦌ ⋙
      chainEval (Cat.of (HomotopyCategory X hX)) (0 : Fin 1)).map (cls e) =
      eqToHom (congrArg HomotopyCategory.mk (hv x)) ≫ pathHom e ≫
        eqToHom (congrArg HomotopyCategory.mk (hv y)).symm :=
    pathHom_congr_edge (e.map (X.vertexMap ⦋0⦌ (0 : Fin 1))) e (hv x) (hv y) (by
      rw [SSet.Edge.map_edge]
      change (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app _ e.edge = e.edge
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        X.map_id]
      rfl)
  refine ⟨p.trans (congrArg HomotopyCategory.mk (hv x)),
    (congrArg HomotopyCategory.mk (hv y)).symm.trans q, ?_⟩
  rw [hm, h, hG]
  exact eqToHom_comp_conj_comp_eqToHom _ _ _ _ _

/-- The map to the classifying diagram gives a point the class that it has. -/
theorem pointArrow_toClassifyingSpace {u v : (X _⦋0⦌) _⦋0⦌}
    (s : (X.vertexFibre (a := ⦋1⦌) ![u, v]) _⦋0⦌)
    (h : ∀ i, ![((toClassifyingSpace hX).app (op ⦋0⦌)).app _ u,
        ((toClassifyingSpace hX).app (op ⦋0⦌)).app _ v] i =
      ((toClassifyingSpace hX).app (op ⦋0⦌)).app _ (![u, v] i)) :
    ∃ (p : classifyingObj (((toClassifyingSpace hX).app (op ⦋0⦌)).app _ u) =
        (⟨u⟩ : HomotopyCategory X hX))
      (q : (⟨v⟩ : HomotopyCategory X hX) =
        classifyingObj (((toClassifyingSpace hX).app (op ⦋0⦌)).app _ v)),
      pointArrow ((vertexFibre.map (toClassifyingSpace hX) h).app (op ⦋0⦌) s) =
        eqToHom p ≫ (show (⟨u⟩ : HomotopyCategory X hX) ⟶ ⟨v⟩ from SSet.π₀.mk s) ≫
          eqToHom q := by
  have := hX.isKan
  let t := (vertexFibre.map (toClassifyingSpace hX) h).app (op ⦋0⦌) s
  let w₀ := (X.vertexMap ⦋1⦌ (0 : Fin 2)).app (op ⦋0⦌) s.simplex
  let w₁ := (X.vertexMap ⦋1⦌ (1 : Fin 2)).app (op ⦋0⦌) s.simplex
  let P₀ : SSet.Edge u w₀ := (s.edge 0).ofEq rfl rfl
  let P₁ : SSet.Edge v w₁ := (s.edge 1).ofEq rfl rfl
  obtain ⟨p₀, q₀, e₀⟩ := edgeArrow_map_toClassifyingSpace hX P₀
  obtain ⟨p₁, q₁, e₁⟩ := edgeArrow_map_toClassifyingSpace hX P₁
  let T : ∀ i, SSet.Edge (![w₀, w₁] i) ((X.vertexMap ⦋1⦌ i).app _ s.simplex) := fun i ↦
    (SSet.Edge.id _).ofEq rfl (by fin_cases i <;> rfl)
  let m : (⟨w₀⟩ : HomotopyCategory X hX) ⟶ ⟨w₁⟩ := SSet.π₀.mk (pathPoint s.simplex T)
  have hs := (pathPoint_edge_eq_self s).symm
  have hsq : (show (⟨u⟩ : HomotopyCategory X hX) ⟶ ⟨v⟩ from SSet.π₀.mk s) ≫ pathHom P₁ =
      pathHom P₀ ≫ m := by
    rw [hs]
    exact pathPoint_comp rfl rfl P₀ P₁ (fun i ↦ s.edge i) rfl rfl T rfl rfl
  have h₀ : endArrow t 0 = eqToHom p₀ ≫ (pathHom P₀ :) ≫ eqToHom
      (q₀.trans (congrArg classifyingObj (vertexMap_app (toClassifyingSpace hX) 0 s.simplex))) :=
    (edgeArrow_congr rfl (vertexMap_app (toClassifyingSpace hX) 0 s.simplex).symm
      (e := t.edge 0) (e' := P₀.map ((toClassifyingSpace hX).app (op ⦋0⦌))) rfl).trans
      ((congrArg (fun w ↦ eqToHom _ ≫ w ≫ eqToHom _) e₀).trans
        (eqToHom_comp_conj_comp_eqToHom _ _ _ _ _))
  have h₁ : endArrow t 1 = eqToHom p₁ ≫ (pathHom P₁ :) ≫ eqToHom
      (q₁.trans (congrArg classifyingObj (vertexMap_app (toClassifyingSpace hX) 1 s.simplex))) :=
    (edgeArrow_congr rfl (vertexMap_app (toClassifyingSpace hX) 1 s.simplex).symm
      (e := t.edge 1) (e' := P₁.map ((toClassifyingSpace hX).app (op ⦋0⦌))) rfl).trans
      ((congrArg (fun w ↦ eqToHom _ ≫ w ≫ eqToHom _) e₁).trans
        (eqToHom_comp_conj_comp_eqToHom _ _ _ _ _))
  have hid : (X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s.simplex = s.simplex := by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
    exact Functor.map_id_apply _ _ _
  have hchain : ∃ (a₀ : _ = (⟨w₀⟩ : HomotopyCategory X hX))
      (a₁ : (⟨w₁⟩ : HomotopyCategory X hX) = _),
      (classifyingChain t.simplex).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) =
        eqToHom a₀ ≫ m ≫ eqToHom a₁ := by
    refine ⟨_, _, (simplexChain_map hX _ _).trans (pathPoint_congr hX
      (congrArg ((X.vertexMap ⦋1⦌ 0).app _) hid) (congrArg ((X.vertexMap ⦋1⦌ 1).app _) hid)
      ?_ (Fin.forall_fin_two.2 ⟨?_, ?_⟩))⟩
    · rw [show SimplexCategory.mkOfLe (n := 1) 0 1 (by decide) = 𝟙 _ by decide, op_id, X.map_id]
      exact hid
    · exact congrArg (fun w ↦ (SSet.Edge.id ((X.vertexMap ⦋1⦌ 0).app _ w)).edge) hid
    · exact congrArg (fun w ↦ (SSet.Edge.id ((X.vertexMap ⦋1⦌ 1).app _ w)).edge) hid
  obtain ⟨a₀, a₁, hc⟩ := hchain
  refine ⟨p₀, p₁.symm, ?_⟩
  exact conj_comp_inv_eq h₀ h₁ hc hsq

/-- A Segal space and the classifying diagram of its homotopy category have equivalent homotopy
categories. -/
theorem isEquivalence_map_toClassifyingSpace :
    (HomotopyCategory.map (hX := hX) (hY := isSegalSpace_classifyingSpace _)
      (toClassifyingSpace hX)).IsEquivalence := by
  have := hX.isKan
  have hcs := isSegalSpace_classifyingSpace (Cat.of (HomotopyCategory X hX))
  have := hcs.isKan
  let F := toClassifyingSpace hX
  have hF : ∀ x y : (X _⦋0⦌) _⦋0⦌, ∀ i, ![(F.app (op ⦋0⦌)).app _ x, (F.app (op ⦋0⦌)).app _ y] i =
      (F.app (op ⦋0⦌)).app _ (![x, y] i) := fun x y ↦ Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have hobj : ∀ x : (X _⦋0⦌) _⦋0⦌,
      classifyingObj ((F.app (op ⦋0⦌)).app _ x) = (⟨x⟩ : HomotopyCategory X hX) := fun x ↦
    (edgeArrow_map_toClassifyingSpace hX (SSet.Edge.id x)).choose
  have faithful : (HomotopyCategory.map (hX := hX) (hY := hcs) F).Faithful :=
    ⟨fun {x y f g} h ↦ by
      obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective f
      obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective g
      have h' : pointArrow ((vertexFibre.map F (hF x.pt y.pt)).app _ s) =
          pointArrow ((vertexFibre.map F (hF x.pt y.pt)).app _ t) := pointArrow_eq_iff.2 h
      obtain ⟨p, q, e⟩ := pointArrow_toClassifyingSpace hX s (hF x.pt y.pt)
      obtain ⟨p', q', e'⟩ := pointArrow_toClassifyingSpace hX t (hF x.pt y.pt)
      exact eq_of_eqToHom_conj_eq (e.symm.trans (h'.trans e'))⟩
  have full : (HomotopyCategory.map (hX := hX) (hY := hcs) F).Full :=
    ⟨fun {x y} c ↦ by
      obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨s, hs⟩ := SSet.π₀.mk_surjective
        (eqToHom (hobj x.pt).symm ≫ pointArrow w ≫ eqToHom (hobj y.pt))
      refine ⟨SSet.π₀.mk s, pointArrow_eq_iff.1 ?_⟩
      obtain ⟨p, q, e⟩ := pointArrow_toClassifyingSpace hX s (hF x.pt y.pt)
      refine e.trans ((congrArg (fun f ↦ eqToHom p ≫ f ≫ eqToHom q) hs).trans ?_)
      exact (eqToHom_comp_conj_comp_eqToHom _ _ _ _ _).trans (eqToHom_conj_self _ _ _)⟩
  have essSurj : (HomotopyCategory.map (hX := hX) (hY := hcs) F).EssSurj :=
    ⟨fun z ↦ by
      obtain ⟨z⟩ := z
      refine ⟨⟨(classifyingObj z).pt⟩, HomotopyCategory.mk_congr ?_⟩
      exact nonempty_edge_of_iso (eqToIso (hobj (classifyingObj z).pt).symm)⟩
  exact { faithful := faithful, full := full, essSurj := essSurj }

end SimplicialSpace

end Canon
