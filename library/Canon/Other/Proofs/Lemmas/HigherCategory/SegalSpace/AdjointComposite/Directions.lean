import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.CompositionMap
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CellAdjointsBasic
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Adjoints
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgeFamilies

/-!
# Composition of cells with adjoints in every direction

A triangle of cells in any direction can be moved along paths to one with exact ends. So a
property of 1-morphisms which passes to images and pairs and is closed under composition gives, in
an injectively fibrant `n`-fold Segal space, a property of cells which is closed under composition
along triangles in every direction.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

namespace Canon

/-- A vertex over a vertex in the component of a given one, for a Kan fibration. -/
theorem exists_vertex_over {E B : SSet.{0}} [SSet.KanComplex B] (p : E ⟶ B) [Fibration p]
    (x : E _⦋0⦌) {b : B _⦋0⦌} (h : SSet.π₀.mk (p.app _ x) = SSet.π₀.mk b) :
    ∃ y, p.app _ y = b ∧ SSet.π₀.mk y = SSet.π₀.mk x := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq h
  obtain ⟨z, hz, hzb⟩ := exists_lift_edge p x 1 e.edge e.src_eq
  exact ⟨E.δ 0 z, (SSet.δ_naturality_apply p 0 z).trans (hzb ▸ e.tgt_eq),
    (SSet.π₀.sound (SSet.Edge.mk z hz rfl)).symm⟩

namespace MultiSimplicialSpace

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 1)} {c : MultiSimplex n}

/-- A vertex whose ends are two objects is a cell of their space of morphisms. -/
private theorem mem_homSubcomplex_of_ends {x y : X.Object}
    {e : ((X.slice.obj (op ⦋1⦌)).obj (op c)) _⦋0⦌}
    (hx : (X.sourceMap.app (op c)).app _ e = objectSimplex x c)
    (hy : (X.targetMap.app (op c)).app _ e = objectSimplex y c) :
    e ∈ (homSubcomplex x y c).obj (op ⦋0⦌) :=
  ⟨(SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨𝟙 _, (Functor.map_id_apply _ _ _).trans hx.symm⟩,
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨𝟙 _, (Functor.map_id_apply _ _ _).trans hy.symm⟩⟩

/-- A vertex is moved along a path to a cell between two objects, where degeneracy out of the
objects is a weak equivalence. -/
theorem exists_homι_π₀_eq (hX : IsInjectivelyFibrant X)
    (hs : IsWeakEquivalence (X.map (MultiSimplex.toZero ((MultiSimplex.cons n).obj (⦋0⦌, c))).op))
    (d : ((X.slice.obj (op ⦋1⦌)).obj (op c)) _⦋0⦌) :
    ∃ (x y : X.Object) (d' : ((Hom x y).obj (op c)) _⦋0⦌),
      SSet.π₀.mk (((homι x y).app _).app _ d') = SSet.π₀.mk d := by
  obtain ⟨x, -, hx⟩ := exists_π₀_mk_degenerate hs (S := Set.univ) (fun z ↦ ⟨z, trivial, rfl⟩)
    ((X.sourceMap.app (op c)).app _ d)
  obtain ⟨y, -, hy⟩ := exists_π₀_mk_degenerate hs (S := Set.univ) (fun z ↦ ⟨z, trivial, rfl⟩)
    ((X.targetMap.app (op c)).app _ d)
  have := fibration_source_target hX c
  have := kanComplex_ends hX c
  obtain ⟨e, he, he'⟩ := exists_vertex_over
    (lift (X.sourceMap.app (op c)) (X.targetMap.app (op c))) d
    (b := (objectSimplex x c, objectSimplex y c)) (π₀_mk_pair hx.symm hy.symm)
  exact ⟨x, y, ⟨e, mem_homSubcomplex_of_ends (congrArg Prod.fst he) (congrArg Prod.snd he)⟩, he'⟩

/-- A face of a face. -/
private theorem slice_map_comp_apply {a₀ a₁ a₂ : SimplexCategory} (q : a₀ ⟶ a₁) (r : a₁ ⟶ a₂)
    (d : ((X.slice.obj (op a₂)).obj (op c)) _⦋0⦌) :
    ((X.slice.map q.op).app (op c)).app _ (((X.slice.map r.op).app (op c)).app _ d) =
      ((X.slice.map (q ≫ r).op).app (op c)).app _ d := by
  rw [op_comp, X.slice.map_comp]
  rfl

/-- A triangle is moved along a path to one whose vertices are objects, where degeneracy out of
the objects is a weak equivalence. -/
theorem exists_triangle_π₀_eq (hX : IsInjectivelyFibrant X)
    (hs : IsWeakEquivalence (X.map (MultiSimplex.toZero ((MultiSimplex.cons n).obj (⦋0⦌, c))).op))
    (d : ((X.slice.obj (op ⦋2⦌)).obj (op c)) _⦋0⦌) :
    ∃ (x y z : X.Object) (d' : ((X.slice.obj (op ⦋2⦌)).obj (op c)) _⦋0⦌)
      (f : ((Hom x y).obj (op c)) _⦋0⦌) (g : ((Hom y z).obj (op c)) _⦋0⦌)
      (h : ((Hom x z).obj (op c)) _⦋0⦌), SSet.π₀.mk d' = SSet.π₀.mk d ∧
        ((X.slice.map (SimplexCategory.δ (2 : Fin 3)).op).app (op c)).app _ d' = f.1 ∧
        ((X.slice.map (SimplexCategory.δ (1 : Fin 3)).op).app (op c)).app _ d' = h.1 ∧
        ((X.slice.map (SimplexCategory.δ (0 : Fin 3)).op).app (op c)).app _ d' = g.1 := by
  let L : SimplicialSpace := X.slice.flip.obj (op c)
  let v : Fin 3 → L _⦋0⦌ _⦋0⦌ := fun a ↦
    (L.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ a).op).app _ d
  choose o _ ho using fun a ↦
    exists_π₀_mk_degenerate hs (S := Set.univ) (fun z ↦ ⟨z, trivial, rfl⟩) (v a)
  have : SSet.KanComplex (L _⦋0⦌) :=
    IsInjectivelyFibrant.kanComplex_obj hX (op ((MultiSimplex.cons n).obj (⦋0⦌, c)))
  let γ := fun a ↦ (nonempty_edge_of_π₀_mk_eq (X := L _⦋0⦌)
    (a := v a) (b := objectSimplex (o a) c) (ho a).symm).some
  let γ' : Fin 3 → ((Δ[1] : SSet.{0}) ⟶ L _⦋0⦌) := fun a ↦ SSet.yonedaEquiv.symm (γ a).edge
  have hγ : ∀ a, SSet.stdSimplex.δ (1 : Fin 2) ≫ γ' a = SSet.yonedaEquiv.symm (v a) := fun a ↦ by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, (γ a).src_eq]
  have := fibration_source_target hX c
  let p := lift (X.sourceMap.app (op c)) (X.targetMap.app (op c))
  -- the two short edges are moved along the paths of their ends
  have short : ∀ (e a b : Fin 3),
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ e = SimplexCategory.const ⦋0⦌ ⦋2⦌ a →
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ e = SimplexCategory.const ⦋0⦌ ⦋2⦌ b →
      ∃ ε : (Δ[1] : SSet.{0}) ⟶ L _⦋1⦌,
        SSet.stdSimplex.δ (1 : Fin 2) ≫ ε =
          SSet.yonedaEquiv.symm ((L.map (SimplexCategory.δ e).op).app _ d) ∧
        ε ≫ L.map (SimplexCategory.δ (1 : Fin 2)).op = γ' a ∧
        ε ≫ L.map (SimplexCategory.δ (0 : Fin 2)).op = γ' b := by
    intro e a b ha hb
    obtain ⟨ε, hε, hε'⟩ := exists_lift_edgeHom p
      (SSet.yonedaEquiv.symm ((L.map (SimplexCategory.δ e).op).app _ d)) 1 (lift (γ' a) (γ' b)) (by
        rw [CartesianMonoidalCategory.comp_lift, hγ, hγ, CartesianMonoidalCategory.comp_lift]
        refine congr_arg₂ lift ?_ ?_ <;> refine SSet.yonedaEquiv.injective ?_ <;>
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        · exact (congrArg (fun q ↦ (L.map (Quiver.Hom.op q)).app _ d) ha.symm).trans
            (slice_map_comp_apply _ _ d).symm
        · exact (congrArg (fun q ↦ (L.map (Quiver.Hom.op q)).app _ d) hb.symm).trans
            (slice_map_comp_apply _ _ d).symm)
    refine ⟨ε, hε, ?_, ?_⟩
    · have := congrArg (· ≫ fst _ _) hε'
      simp only [p, Category.assoc, CartesianMonoidalCategory.lift_fst] at this
      exact this
    · have := congrArg (· ≫ snd _ _) hε'
      simp only [p, Category.assoc, CartesianMonoidalCategory.lift_snd] at this
      exact this
  obtain ⟨ε₂, hε₂, hl₂, hm₂⟩ := short 2 0 1 (by decide) (by decide)
  obtain ⟨ε₀, hε₀, hm₀, hr₀⟩ := short 0 1 2 (by decide) (by decide)
  have w : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by decide
  have := (isDiscretelyFibrant_slice hX (op c)).fibration_pairMap w (by decide)
  -- so is the triangle
  obtain ⟨ξ, hξ, hξ'⟩ := exists_lift_edgeHom (SimplicialSpace.pairMap L w) (SSet.yonedaEquiv.symm d)
    1 (pullback.lift ε₂ ε₀ (hm₂.trans hm₀.symm)) (by
      refine pullback.hom_ext ?_ ?_ <;>
        simp only [SimplicialSpace.pairMap, Category.assoc, pullback.lift_fst, pullback.lift_snd]
      · rw [hε₂]
        exact SSet.yonedaEquiv.injective (by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
      · rw [hε₀]
        exact SSet.yonedaEquiv.injective (by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))
  let d' := SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ ξ)
  have hd' : SSet.π₀.mk d' = SSet.π₀.mk d := by
    refine (SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv ξ) ?_ ?_)).symm
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hξ, Equiv.apply_symm_apply]
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
  -- and its short edges have objects as ends
  have ends : ∀ {ε : (Δ[1] : SSet.{0}) ⟶ L _⦋1⦌} {e : Fin 3} {i : Fin 2} {a : Fin 3},
      ξ ≫ L.map (SimplexCategory.δ e).op = ε →
      ε ≫ L.map (SimplexCategory.δ i).op = γ' a →
      ((X.slice.map (SimplexCategory.δ i).op).app (op c)).app _
          (((X.slice.map (SimplexCategory.δ e).op).app (op c)).app _ d') =
        objectSimplex (o a) c := by
    intro ε e i a he hi
    have := congrArg (fun q ↦ SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ q))
      ((congrArg (· ≫ L.map (SimplexCategory.δ i).op) he).trans hi)
    simp only [γ', SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
      (γ a).tgt_eq] at this
    rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at this
    exact this
  have e₂ : ξ ≫ L.map (SimplexCategory.δ (2 : Fin 3)).op = ε₂ := by
    refine Eq.trans ?_ ((congrArg (· ≫ pullback.fst _ _) hξ').trans (pullback.lift_fst _ _ _))
    exact (congrArg (ξ ≫ ·) (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _).symm
  have e₀ : ξ ≫ L.map (SimplexCategory.δ (0 : Fin 3)).op = ε₀ := by
    refine Eq.trans ?_ ((congrArg (· ≫ pullback.snd _ _) hξ').trans (pullback.lift_snd _ _ _))
    exact (congrArg (ξ ≫ ·) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm
  refine ⟨o 0, o 1, o 2, d', ⟨_, mem_homSubcomplex_of_ends (ends e₂ hl₂) (ends e₂ hm₂)⟩,
    ⟨_, mem_homSubcomplex_of_ends (ends e₀ hm₀) (ends e₀ hr₀)⟩,
    ⟨_, mem_homSubcomplex_of_ends ?_ ?_⟩, hd', rfl, rfl, rfl⟩
  · refine ((slice_map_comp_apply (SimplexCategory.δ (1 : Fin 2))
      (SimplexCategory.δ (1 : Fin 3)) d').trans ?_).trans (ends e₂ hl₂)
    rw [show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) from by decide]
    exact (slice_map_comp_apply _ _ d').symm
  · refine ((slice_map_comp_apply (SimplexCategory.δ (0 : Fin 2))
      (SimplexCategory.δ (1 : Fin 3)) d').trans ?_).trans (ends e₀ hr₀)
    rw [show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) from by decide]
    exact (slice_map_comp_apply _ _ d').symm

private theorem cons_map_zero {p q : SimplexCategory × MultiSimplex n} (f : p ⟶ q) :
    (MultiSimplex.cons n).map f 0 = f.1 :=
  rfl

private theorem cons_map_succ {p q : SimplexCategory × MultiSimplex n} (f : p ⟶ q) (j : Fin n) :
    (MultiSimplex.cons n).map f j.succ = f.2 j :=
  rfl

private theorem conj_eqToHom {a a₁ a₂ b c e e' : SimplexCategory} (f : b ⟶ c) (p : a = a₁)
    (q : a₁ = b) (r : c = e) (p' : a = a₂) (q' : a₂ = b) (r' : c = e') (s : e' = e) :
    eqToHom p ≫ eqToHom q ≫ f ≫ eqToHom r =
      (eqToHom p' ≫ eqToHom q' ≫ f ≫ eqToHom r') ≫ eqToHom s := by
  subst_vars
  simp

/-- The index of a triangle in the first direction. -/
private theorem cons_two_eq (k : ℕ) :
    (MultiSimplex.cons n).obj (⦋2⦌, MultiSimplex.cell k n) =
      (directionFunctor 0 (MultiSimplex.cell (k + 1) (n + 1))).obj ⦋2⦌ :=
  funext fun j ↦ by
    cases j using Fin.cases with
    | zero => exact (directionFunctor_obj_self _).symm
    | succ j => exact (directionFunctor_obj_of_ne (Fin.succ_ne_zero j) _).symm

/-- The index of a triangle in a later direction. -/
private theorem cons_one_eq (k : ℕ) (i : Fin n) :
    (MultiSimplex.cons n).obj (⦋1⦌, (directionFunctor i (MultiSimplex.cell k n)).obj ⦋2⦌) =
      (directionFunctor i.succ (MultiSimplex.cell (k + 1) (n + 1))).obj ⦋2⦌ :=
  funext fun j ↦ by
    cases j using Fin.cases with
    | zero => exact (directionFunctor_obj_of_ne (Fin.succ_ne_zero i).symm _).symm
    | succ j =>
      rcases eq_or_ne j i with rfl | hj
      · exact (directionFunctor_obj_self _).trans (directionFunctor_obj_self _).symm
      · exact (directionFunctor_obj_of_ne hj _).trans
          (directionFunctor_obj_of_ne (k := MultiSimplex.cell (k + 1) (n + 1))
            ((Fin.succ_injective n).ne hj) _).symm

/-- The edges of a triangle in the first direction. -/
private theorem triangleEdge_zero (k : ℕ)
    (h : MultiSimplex.cell (k + 1) (n + 1) 0 = ⦋1⦌) (e : Fin 3) :
    ClosedComponents.triangleEdge h e =
      (MultiSimplex.cons n).map
          (Prod.mkHom (SimplexCategory.δ e) (𝟙 (MultiSimplex.cell k n))) ≫
        eqToHom (cons_two_eq k) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    simp only [ClosedComponents.triangleEdge, Pi.comp_apply, cons_map_zero, Functor.eqToHom_proj,
      directionFunctor_map_self]
    exact Category.id_comp _
  | succ j =>
    simp only [ClosedComponents.triangleEdge, Pi.comp_apply, cons_map_succ, Functor.eqToHom_proj,
      directionFunctor_map_of_ne (Fin.succ_ne_zero j)]
    exact (Category.id_comp _).symm

/-- The edges of a triangle in a later direction. -/
private theorem triangleEdge_succ (k : ℕ) (i : Fin n)
    (h : MultiSimplex.cell (k + 1) (n + 1) i.succ = ⦋1⦌) (h' : MultiSimplex.cell k n i = ⦋1⦌)
    (e : Fin 3) :
    ClosedComponents.triangleEdge h e =
      (MultiSimplex.cons n).map
          (Prod.mkHom (𝟙 ⦋1⦌) (ClosedComponents.triangleEdge h' e)) ≫
        eqToHom (cons_one_eq k i) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    simp only [ClosedComponents.triangleEdge, Pi.comp_apply, cons_map_zero, Functor.eqToHom_proj,
      directionFunctor_map_of_ne (Fin.succ_ne_zero i).symm]
    exact (Category.id_comp _).symm
  | succ j =>
    rcases eq_or_ne j i with rfl | hj
    · simp only [ClosedComponents.triangleEdge, Pi.comp_apply, cons_map_succ, Functor.eqToHom_proj,
        directionFunctor_map_self]
      exact conj_eqToHom _ _ _ _ _ _ _ _
    · simp only [ClosedComponents.triangleEdge, Pi.comp_apply, cons_map_succ, Functor.eqToHom_proj,
        directionFunctor_map_of_ne ((Fin.succ_injective n).ne hj), directionFunctor_map_of_ne hj]
      simp only [eqToHom_trans]
      exact (eqToHom_trans _ _).symm

/-- Every `k`-morphism of an injectively fibrant `n`-fold Segal space has, for `n ≤ k`, every
property asked of 1-morphisms, as there is no condition on the highest morphisms. -/
theorem holdsAt_of_le {P : ∀ {m : ℕ} {X : MultiSimplicialSpace.{0} (m + 2)} {x y : X.Object},
      (Hom x y).Object → Prop} {k n : ℕ} {X : MultiSimplicialSpace.{0} n}
    (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace) (hk : n ≤ k)
    (c : (X.obj (op (MultiSimplex.cell k n))) _⦋0⦌) : HoldsAt P k X c := by
  induction k generalizing n with
  | zero => exact trivial
  | succ k ih =>
    match k, n with
    | 0, 0 => exact trivial
    | 0, 1 => exact trivial
    | _ + 1, 0 => exact trivial
    | _ + 1, _ + 1 =>
      obtain ⟨x, y, d, hd⟩ := exists_homι_π₀_eq hX (isWeakEquivalence_map_toZero hN rfl) c
      exact holdsAt_succ_iff.2
        ⟨x, y, d, hd, ih (isInjectivelyFibrant_hom x y hX) (hN.hom hX x y) (by omega) d⟩

section Directions

variable {P : ∀ {m : ℕ} {X : MultiSimplicialSpace.{0} (m + 2)} {x y : X.Object},
  (Hom x y).Object → Prop}
  (hP : IsPairStable P)
  (hC : ∀ {m : ℕ} {X : MultiSimplicialSpace.{0} (m + 2)}, IsInjectivelyFibrant X →
    X.IsNFoldSegalSpace → ∀ {x y z : X.Object} {f : (Hom x y).Object} {g : (Hom y z).Object}
      {h : (Hom x z).Object} {σ}, IsComposite f g h σ → P f → P g → P h)

include hP hC

/-- A property which is closed under composition of 1-morphisms holds at the long edge of a
triangle in the first direction when it holds at the short ones. -/
theorem HoldsAt.of_faces (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace) (k : ℕ)
    (d : ((X.slice.obj (op ⦋2⦌)).obj (op (MultiSimplex.cell k n))) _⦋0⦌)
    (h₂ : HoldsAt P (k + 1) X
      (((X.slice.map (SimplexCategory.δ (2 : Fin 3)).op).app (op _)).app _ d))
    (h₀ : HoldsAt P (k + 1) X
      (((X.slice.map (SimplexCategory.δ (0 : Fin 3)).op).app (op _)).app _ d)) :
    HoldsAt P (k + 1) X
      (((X.slice.map (SimplexCategory.δ (1 : Fin 3)).op).app (op _)).app _ d) := by
  obtain ⟨x, y, z, d', f, g, h, hd, hf, hh, hg⟩ :=
    exists_triangle_π₀_eq hX (isWeakEquivalence_map_toZero hN rfl) d
  have face_eq : ∀ e : Fin 3,
      SSet.π₀.mk (((X.slice.map (SimplexCategory.δ e).op).app (op _)).app _ d') =
        SSet.π₀.mk (((X.slice.map (SimplexCategory.δ e).op).app (op _)).app _ d) := fun e ↦
    (SSet.mapπ₀_mk _ d').symm.trans ((congrArg _ hd).trans (SSet.mapπ₀_mk _ d))
  have h₂' : HoldsAt P (k + 1) X f.1 :=
    HoldsAt.congr ((face_eq 2).symm.trans (congrArg _ hf)) h₂
  have h₀' : HoldsAt P (k + 1) X g.1 :=
    HoldsAt.congr ((face_eq 0).symm.trans (congrArg _ hg)) h₀
  refine HoldsAt.congr ((congrArg _ hh.symm).trans (face_eq 1)) ?_
  match k, n with
  | 0, 0 => exact trivial
  | 0, _ + 1 =>
    exact holdsAt_one_iff.2 ⟨x, z, h, rfl, hC hX hN (σ := d') ⟨hf, hg, hh⟩
      (of_holdsAt_one hP hX h₂') (of_holdsAt_one hP hX h₀')⟩
  | k + 1, n =>
    obtain ⟨μ, hμ⟩ := exists_compositionMap x y z hX hN
    have hs := isWeakEquivalence_map_toZero hN
      (k := (MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.cell (k + 1) n)) rfl
    exact holdsAt_succ_iff.2 ⟨x, z, h, rfl, HoldsAt.congr (hμ _ f g h d' hf hh hg)
      (HoldsAt.map hP μ (HoldsAt.pair hP (HoldsAt.homLift hP hX hs h₂')
        (HoldsAt.homLift hP hX hs h₀')))⟩

omit hC in
/-- Along a triangle in a later direction the property is closed under composition when it is in
the spaces of morphisms. -/
theorem HoldsAt.of_hom_edges (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace) {k : ℕ}
    {b : MultiSimplex n} (θ : Fin 3 → (MultiSimplex.cell (k + 1) n ⟶ b))
    (hb : ∀ (x y : X.Object) (d : ((Hom x y).obj (op b)) _⦋0⦌),
      HoldsAt P (k + 1) (Hom x y) (((Hom x y).map (θ 2).op).app _ d) →
      HoldsAt P (k + 1) (Hom x y) (((Hom x y).map (θ 0).op).app _ d) →
      HoldsAt P (k + 1) (Hom x y) (((Hom x y).map (θ 1).op).app _ d))
    (d : ((X.slice.obj (op ⦋1⦌)).obj (op b)) _⦋0⦌)
    (h₂ : HoldsAt P (k + 2) X (((X.slice.obj (op ⦋1⦌)).map (θ 2).op).app _ d))
    (h₀ : HoldsAt P (k + 2) X (((X.slice.obj (op ⦋1⦌)).map (θ 0).op).app _ d)) :
    HoldsAt P (k + 2) X (((X.slice.obj (op ⦋1⦌)).map (θ 1).op).app _ d) := by
  obtain ⟨x, y, d', hd⟩ := exists_homι_π₀_eq hX (isWeakEquivalence_map_toZero hN rfl) d
  have edge_eq : ∀ e, SSet.π₀.mk (((homι x y).app _).app _ (((Hom x y).map (θ e).op).app _ d')) =
      SSet.π₀.mk (((X.slice.obj (op ⦋1⦌)).map (θ e).op).app _ d) := fun e ↦
    (congrArg _ (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((homι x y).naturality (θ e).op) _) d')).trans
      ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg _ hd).trans (SSet.mapπ₀_mk _ d)))
  have hs := isWeakEquivalence_map_toZero hN
    (k := (MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.cell (k + 1) n)) rfl
  exact holdsAt_succ_iff.2 ⟨x, y, _, edge_eq 1,
    hb x y d' (HoldsAt.homLift hP hX hs (HoldsAt.congr (edge_eq 2).symm h₂))
      (HoldsAt.homLift hP hX hs (HoldsAt.congr (edge_eq 0).symm h₀))⟩

/-- A property which is closed under composition of 1-morphisms gives a property of cells which
is closed under composition along triangles in every direction. -/
theorem HoldsAt.of_triangle (k : ℕ) {n : ℕ} {X : MultiSimplicialSpace.{0} n}
    (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace) (i : Fin n)
    (h : MultiSimplex.cell k n i = ⦋1⦌)
    (d : (X.obj (op ((directionFunctor i (MultiSimplex.cell k n)).obj ⦋2⦌))) _⦋0⦌)
    (h₂ : HoldsAt P k X ((X.map (ClosedComponents.triangleEdge h 2).op).app _ d))
    (h₀ : HoldsAt P k X ((X.map (ClosedComponents.triangleEdge h 0).op).app _ d)) :
    HoldsAt P k X ((X.map (ClosedComponents.triangleEdge h 1).op).app _ d) := by
  induction k generalizing n with
  | zero => exact trivial
  | succ k ih =>
    match n with
    | 0 => exact i.elim0
    | n + 1 =>
      have key : ∀ {a b : MultiSimplex (n + 1)} (φ : a ⟶ b) (E : b = _),
          (X.map (φ ≫ eqToHom E).op).app _ d =
            (X.map φ.op).app _ ((X.map (eqToHom E).op).app _ d) := fun φ E ↦ by
        rw [op_comp, X.map_comp]
        rfl
      cases i using Fin.cases with
      | zero =>
        have edge := fun e ↦ congrArg SSet.π₀.mk
          ((congrArg (fun θ ↦ (X.map θ.op).app _ d) (triangleEdge_zero k h e)).trans (key _ _))
        exact HoldsAt.congr (edge 1).symm (HoldsAt.of_faces hP hC hX hN k _
          (HoldsAt.congr (edge 2) h₂) (HoldsAt.congr (edge 0) h₀))
      | succ i =>
        match k with
        | 0 => exact absurd (congrArg SimplexCategory.len h) Nat.zero_ne_one
        | k + 1 =>
          have h' : MultiSimplex.cell (k + 1) n i = ⦋1⦌ := h
          have edge := fun e ↦ congrArg SSet.π₀.mk
            ((congrArg (fun θ ↦ (X.map θ.op).app _ d)
              (triangleEdge_succ (k + 1) i h h' e)).trans (key _ _))
          exact HoldsAt.congr (edge 1).symm
            (HoldsAt.of_hom_edges hP hX hN (ClosedComponents.triangleEdge h')
              (fun x y ↦ ih (isInjectivelyFibrant_hom x y hX) (hN.hom hX x y) i h') _
              (HoldsAt.congr (edge 2) h₂) (HoldsAt.congr (edge 0) h₀))

/-- Along a completion into an injectively fibrant space, a property of 1-morphisms closed under
composition holds for all cells as soon as it holds for the images of cells. -/
theorem IsCompletion.holdsAt {n : ℕ} {Y Z : MultiSimplicialSpace.{0} n} {η : Y ⟶ Z}
    (hη : IsCompletion η) (hZ : IsInjectivelyFibrant Z)
    (h : ∀ k x, HoldsAt P k Z ((η.app (op (MultiSimplex.cell k n))).app _ x)) (k : ℕ)
    (c : (Z.obj (op (MultiSimplex.cell k n))) _⦋0⦌) : HoldsAt P k Z c :=
  hη.forall_cell hZ (fun k c ↦ HoldsAt P k Z c) HoldsAt.congr
    (fun k i hi d ↦
      HoldsAt.of_triangle hP hC k hZ hη.isComplete.toIsNFoldSegalSpace i hi d) h k c

end Directions

end MultiSimplicialSpace

end Canon
