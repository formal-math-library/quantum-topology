import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPair
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ChainExtension

/-!
# Gluing simplices and lifting cells with given vertices

In an injectively fibrant multi-simplicial space which is a Segal space in the first direction two
simplices which agree on an overlapping interval are parts of one simplex; in particular
morphisms have composites. A map with the lifting property against monomorphisms lifts simplices
with any given vertices.

## Main results

* `Canon.MultiSimplicialSpace.exists_glue`, `exists_isComposite_of_isSegalSpace`,
  `exists_lift_vertices`.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {X Y : MultiSimplicialSpace.{0} (n + 1)}

/-- The part of a simplex along a map of ordinals. -/
abbrev subsimplex {a b : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌) (σ : X.Simplices a) :
    X.Simplices b :=
  Object.map (X.slice.map θ.op) σ

/-- Parts of parts are parts. -/
theorem subsimplex_subsimplex {a b c : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (θ' : (⦋c⦌ : SimplexCategory) ⟶ ⦋b⦌) (σ : X.Simplices a) :
    subsimplex θ' (subsimplex θ σ) = subsimplex (θ' ≫ θ) σ :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (X.slice.map_comp θ.op θ'.op) _) _) σ).symm

/-- Maps commute with parts. -/
theorem subsimplex_map (F : X ⟶ Y) {a b : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (σ : X.Simplices a) :
    subsimplex θ (Object.map (sliceMap F _) σ) = Object.map (sliceMap F _) (subsimplex θ σ) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality _) _) σ).symm

/-- A vertex of a simplex. -/
abbrev simplexVertex {a : ℕ} (i : Fin (a + 1)) (σ : X.Simplices a) : X.Simplices 0 :=
  subsimplex (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) σ

/-- The vertices of a part are vertices of the simplex. -/
theorem simplexVertex_subsimplex {a b : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌) (i : Fin (b + 1))
    (σ : X.Simplices a) :
    simplexVertex i (subsimplex θ σ) = simplexVertex (θ.toOrderHom i) σ :=
  (subsimplex_subsimplex θ _ σ).trans (congrArg (subsimplex · σ) (SimplexCategory.const_comp _ _ _))

/-- An edge with given vertices is a morphism between them. -/
theorem exists_hom_of_vertices {x y : X.Object} (σ : X.Simplices 1)
    (h₀ : simplexVertex 0 σ = objectSimplex x (MultiSimplex.zero n))
    (h₁ : simplexVertex 1 σ = objectSimplex y (MultiSimplex.zero n)) :
    ∃ f : (Hom x y).Object, f.1 = σ := by
  have mem : ∀ (z : X.Object) (v : X.Simplices 0), v = objectSimplex z (MultiSimplex.zero n) →
      v ∈ (SSet.Subcomplex.ofSimplex (objectSimplex z (MultiSimplex.zero n))).obj _ :=
    fun z v h ↦ h ▸ SSet.Subcomplex.mem_ofSimplex_obj _
  refine ⟨⟨σ, mem x _ (Eq.trans ?_ h₀), mem y _ (Eq.trans ?_ h₁)⟩, rfl⟩
  · exact congrArg (subsimplex · σ) (show SimplexCategory.δ (1 : Fin 2) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)
  · exact congrArg (subsimplex · σ) (show SimplexCategory.δ (0 : Fin 2) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)

/-- The ends of a morphism. -/
theorem simplexVertex_hom {x y : X.Object} (f : (Hom x y).Object) (i : Fin 2) :
    simplexVertex (X := X) i f.1 = objectSimplex (![x, y] i) (MultiSimplex.zero n) := by
  have key : ∀ (z : X.Object) (w : X.Simplices 0),
      w ∈ (SSet.Subcomplex.ofSimplex (objectSimplex z (MultiSimplex.zero n))).obj _ →
        w = objectSimplex z (MultiSimplex.zero n) := fun z w hw ↦ by
    obtain ⟨θ, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hw
    rw [Subsingleton.elim θ (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
  fin_cases i
  · exact (congrArg (subsimplex · f.1) e₀).trans (key x _ f.2.1)
  · exact (congrArg (subsimplex · f.1) e₁).trans (key y _ f.2.2)

/-- The constant diagram on a point, mapped to an object. -/
def pointHom {m : ℕ} {S : MultiSimplicialSpace.{0} m} (z : S.Object) :
    (Functor.const (MultiSimplex m)ᵒᵖ).obj (discreteSSet PUnit.{1}) ⟶ S where
  app k :=
    { app := fun l ↦ ↾fun _ ↦ (S.obj k).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
        (degenerate z k.unop)
      naturality := fun l l' g ↦ by
        ext
        exact (congrArg (fun q ↦ (S.obj k).map q (degenerate z k.unop))
          (Subsingleton.elim _ _)).trans ((S.obj k).map_comp_apply _ g _) }
  naturality k k' g := by
    ext l
    refine Eq.trans ?_ (NatTrans.naturality_apply (S.map g) _ _).symm
    exact congrArg ((S.obj k').map _) (map_degenerate_self z g.unop).symm

/-- The map given by an image is the composite. -/
theorem pointHom_comp {m : ℕ} {S T : MultiSimplicialSpace.{0} m} (z : S.Object) (F : S ⟶ T) :
    pointHom z ≫ F = pointHom (z.map F) := by
  ext k l
  refine (NatTrans.naturality_apply (F.app k) _ _).trans ?_
  exact congrArg ((T.obj k).map _) (map_degenerate F z _)

/-- In an injectively fibrant space which is a Segal space in the first direction two simplices
which agree on an overlapping interval are parts of one simplex. -/
theorem exists_glue (hX : IsInjectivelyFibrant X) (hS : ∀ l, (X.direction 0 l).IsSegalSpace)
    (p r l : ℕ) (σ₁ : X.Simplices (p + r)) (σ₂ : X.Simplices (r + l))
    (h : subsimplex (frontOverlap p r) σ₁ = subsimplex (backOverlap r l) σ₂) :
    ∃ Q : X.Simplices (p + r + l),
      subsimplex (frontPart p r l) Q = σ₁ ∧ subsimplex (backPart p r l) Q = σ₂ := by
  classical
  let vert : Fin (p + r + l + 1) → X.Simplices 0 := fun q ↦
    if hq : q.val ≤ p + r then simplexVertex ⟨q.val, Nat.lt_succ_of_le hq⟩ σ₁
    else simplexVertex ⟨q.val - p, by omega⟩ σ₂
  choose x hx using fun q ↦ objectSimplex_surjective (vert q)
  have mem₁ : σ₁ ∈ (chainSubcomplex (a := ⦋p + r⦌) (x ∘ (frontPart p r l).toOrderHom)
      (MultiSimplex.zero n)).obj _ := by
    refine (mem_chainSubcomplex_iff _ _ _).2 fun i ↦ ?_
    refine Eq.trans ?_ (Functor.map_id_apply _ _ _).symm |>.trans
      (congrArg (fun θ ↦ ((X.slice.obj (op ⦋0⦌)).obj _).map θ _) (Subsingleton.elim _ _))
    have hi : ((frontPart p r l).toOrderHom i : ℕ) ≤ p + r := by
      change 0 + (i : ℕ) ≤ p + r
      have := i.isLt; simp only [SimplexCategory.len_mk] at this; omega
    refine Eq.trans ?_ (hx _).symm
    refine Eq.trans ?_ (dif_pos hi).symm
    exact congrArg (simplexVertex · σ₁) (Fin.ext (Nat.zero_add _).symm)
  have mem₂ : σ₂ ∈ (chainSubcomplex (a := ⦋r + l⦌) (x ∘ (backPart p r l).toOrderHom)
      (MultiSimplex.zero n)).obj _ := by
    refine (mem_chainSubcomplex_iff _ _ _).2 fun i ↦ ?_
    refine Eq.trans ?_ (Functor.map_id_apply _ _ _).symm |>.trans
      (congrArg (fun θ ↦ ((X.slice.obj (op ⦋0⦌)).obj _).map θ _) (Subsingleton.elim _ _))
    refine Eq.trans ?_ (hx _).symm
    by_cases hi : ((backPart p r l).toOrderHom i : ℕ) ≤ p + r
    · refine Eq.trans ?_ (dif_pos hi).symm
      have hr : i.val ≤ r := by
        change p + (i : ℕ) ≤ p + r at hi; omega
      have e := congrArg (simplexVertex ⟨i.val, Nat.lt_succ_of_le hr⟩) h
      rw [simplexVertex_subsimplex, simplexVertex_subsimplex] at e
      refine Eq.trans ?_ (e.symm.trans (congrArg (simplexVertex · σ₁) (Fin.ext rfl)))
      exact congrArg (simplexVertex · σ₂) (Fin.ext (Nat.zero_add _).symm)
    · refine Eq.trans ?_ (dif_neg hi).symm
      exact congrArg (simplexVertex · σ₂) (Fin.ext (Nat.add_sub_cancel_left p i.val).symm)
  let z₁ : (chainSpace (a := ⦋p + r⦌) (x ∘ (frontPart p r l).toOrderHom)).Object := ⟨σ₁, mem₁⟩
  let z₂ : (chainSpace (a := ⦋r + l⦌) (x ∘ (backPart p r l).toOrderHom)).Object := ⟨σ₂, mem₂⟩
  let A : MultiSimplicialSpace.{0} n := (Functor.const _).obj (discreteSSet PEmpty.{1})
  let i : A ⟶ (Functor.const _).obj (discreteSSet PUnit.{1}) :=
    (Functor.const _).map ((Functor.const SimplexCategoryᵒᵖ).map (↾PEmpty.elim))
  have : Mono i := by
    have : ∀ k, Mono (i.app k) := fun k ↦ by
      have : ∀ m, Mono ((i.app k).app m) := fun m ↦ (mono_iff_injective _).2 fun a ↦ a.elim
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  let u : A ⟶ chainSpace (a := ⦋p + r + l⦌) x :=
    { app := fun k ↦ { app := fun m ↦ ↾fun a ↦ a.elim
                       naturality := fun _ _ _ ↦ by ext a; exact a.elim }
      naturality := fun _ _ _ ↦ by ext m a; exact a.elim }
  obtain ⟨w, -, h₁, h₂⟩ := exists_chain_extension hX hS p r l x i u (pointHom z₁) (pointHom z₂)
    (by
      rw [← Category.assoc, pointHom_comp, pointHom_comp, ← Category.assoc, pointHom_comp,
        pointHom_comp]
      exact congrArg pointHom h)
    (by ext k m a; exact a.elim) (by ext k m a; exact a.elim)
  have key : ∀ {S : MultiSimplicialSpace.{0} n} (z : S.Object),
      ((pointHom z).app (op (MultiSimplex.zero n))).app (op ⦋0⦌) PUnit.unit = z := fun {S} z ↦ by
    change (S.obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (degenerate z _) = z
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id, degenerate_zero]
    rfl
  refine ⟨((w.app (op (MultiSimplex.zero n))).app (op ⦋0⦌) PUnit.unit).1, ?_, ?_⟩
  · refine Eq.trans ?_ (congrArg Subtype.val (key z₁))
    exact congrArg (fun q ↦ ((q.app (op (MultiSimplex.zero n))).app (op ⦋0⦌) PUnit.unit).1) h₁
  · refine Eq.trans ?_ (congrArg Subtype.val (key z₂))
    exact congrArg (fun q ↦ ((q.app (op (MultiSimplex.zero n))).app (op ⦋0⦌) PUnit.unit).1) h₂

/-- In such a space morphisms have composites. -/
theorem exists_isComposite_of_isSegalSpace (hX : IsInjectivelyFibrant X)
    (hS : ∀ l, (X.direction 0 l).IsSegalSpace) {x y z : X.Object} (f : (Hom x y).Object)
    (g : (Hom y z).Object) : ∃ h σ, IsComposite f g h σ := by
  obtain ⟨Q, h₁, h₂⟩ := exists_glue hX hS 1 0 1 f.1 g.1 (by
    have e₁ : frontOverlap 1 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
    have e₀ : backOverlap 0 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by decide
    exact (congrArg (subsimplex · f.1) e₁).trans ((simplexVertex_hom f 1).trans
      ((simplexVertex_hom g 0).symm.trans (congrArg (subsimplex · g.1) e₀).symm)))
  have e₂ : face 2 Q = f.1 := (congrArg (subsimplex · Q) (show SimplexCategory.δ (2 : Fin 3) =
    frontPart 1 0 1 by decide)).trans h₁
  have e₀ : face 0 Q = g.1 := (congrArg (subsimplex · Q) (show SimplexCategory.δ (0 : Fin 3) =
    backPart 1 0 1 by decide)).trans h₂
  obtain ⟨h, hh⟩ := exists_hom_of_vertices (x := x) (y := z) (face 1 Q) (by
      refine (simplexVertex_subsimplex (SimplexCategory.δ (1 : Fin 3)) 0 Q).trans ?_
      refine Eq.trans ?_ (simplexVertex_hom f 0)
      rw [← h₁, simplexVertex_subsimplex]
      rfl) (by
      refine (simplexVertex_subsimplex (SimplexCategory.δ (1 : Fin 3)) 1 Q).trans ?_
      refine Eq.trans ?_ (simplexVertex_hom g 1)
      rw [← h₂, simplexVertex_subsimplex]
      rfl)
  exact ⟨h, Q, e₂, e₀, hh.symm⟩

/-- A map with the lifting property against monomorphisms lifts simplices with any given
vertices. -/
theorem exists_lift_vertices {p : X ⟶ Y}
    (hp : ∀ ⦃A B : MultiSimplicialSpace.{0} (n + 1)⦄ (i : A ⟶ B) [Mono i],
      HasLiftingProperty i p)
    {a : ℕ} (s : Fin (a + 1) → X.Object) (τ : Y.Simplices a)
    (hτ : ∀ e, simplexVertex e τ = objectSimplex ((s e).map p) (MultiSimplex.zero n)) :
    ∃ P : X.Simplices a, (∀ e, simplexVertex e P = objectSimplex (s e) (MultiSimplex.zero n)) ∧
      Object.map (sliceMap p _) P = τ := by
  let k : MultiSimplex (n + 1) := (MultiSimplex.cons n).obj (⦋a⦌, MultiSimplex.zero n)
  let k₀ : MultiSimplex (n + 1) := (MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.zero n)
  let vtx : Fin (a + 1) → (k₀ ⟶ k) := fun e ↦
    (MultiSimplex.cons n).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ e) (𝟙 _))
  let proj : ∀ j : MultiSimplex (n + 1), j ⟶ k₀ := fun j i ↦
    SimplexCategory.const (j i) (k₀ i) (show Fin ((k₀ i).len + 1) from 0)
  have hproj : ∀ {j : MultiSimplex (n + 1)} (f g : j ⟶ k₀), f = g := fun f g ↦ funext fun i ↦ by
    cases i using Fin.cases <;> exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _
  let A : MultiSimplicialSpace.{0} (n + 1) :=
    (Functor.const _).obj (discreteSSet (Fin (a + 1)))
  let B : MultiSimplicialSpace.{0} (n + 1) := yoneda.obj k ⋙ Functor.const SimplexCategoryᵒᵖ
  let i : A ⟶ B :=
    { app := fun j ↦ (Functor.const SimplexCategoryᵒᵖ).map (↾fun e ↦ proj j.unop ≫ vtx e)
      naturality := fun j j' g ↦ by
        ext m e
        exact (congrArg (· ≫ vtx e) (hproj _ _)).trans (Category.assoc g.unop _ _) }
  have : Mono i := by
    have : ∀ j, Mono (i.app j) := fun j ↦ by
      have : ∀ m, Mono ((i.app j).app m) := fun m ↦ (mono_iff_injective _).2 fun e e' h ↦
        congrArg (fun f : j.unop ⟶ k ↦ (f 0).toOrderHom 0) h
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  let u : A ⟶ X :=
    { app := fun j ↦
        { app := fun m ↦ ↾fun e ↦
            (X.obj j).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (degenerate (s e) j.unop)
          naturality := fun m m' g ↦ by
            ext e
            exact (congrArg (fun q ↦ (X.obj j).map q (degenerate (s e) j.unop))
              (Subsingleton.elim _ _)).trans ((X.obj j).map_comp_apply _ g _) }
      naturality := fun j j' g ↦ by
        ext m e
        refine Eq.trans ?_ (NatTrans.naturality_apply (X.map g) _ _).symm
        exact congrArg ((X.obj j').map _) (map_degenerate_self (s e) g.unop).symm }
  let v : B ⟶ Y :=
    { app := fun j ↦
        { app := fun m ↦ ↾fun φ ↦
            (Y.map (Quiver.Hom.op φ)).app m ((Y.obj (op k)).map
              (SimplexCategory.const m.unop ⦋0⦌ 0).op τ)
          naturality := fun m m' g ↦ by
            ext φ
            refine Eq.trans ?_ (NatTrans.naturality_apply (Y.map (Quiver.Hom.op φ)) g _)
            refine congrArg ((Y.map (Quiver.Hom.op φ)).app m') ?_
            exact (congrArg (fun q ↦ (Y.obj (op k)).map q τ) (Subsingleton.elim _ _)).trans
              ((Y.obj (op k)).map_comp_apply _ g _) }
      naturality := fun j j' g ↦ by
        ext m φ
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (Y.map_comp (Quiver.Hom.op φ) g) m) _ }
  have sq : CommSq u i p v := ⟨by
    ext j m e
    refine (NatTrans.naturality_apply (p.app j) _ _).trans ?_
    rw [map_degenerate]
    refine Eq.trans ?_ (NatTrans.naturality_apply (Y.map (proj j.unop ≫ vtx e).op) _ τ).symm
    refine congrArg ((Y.obj j).map _) ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Y.map_comp (vtx e).op (proj j.unop).op) _) τ).symm
    exact (map_degenerate_self ((s e).map p) (proj j.unop)).symm.trans
      (congrArg ((Y.map (proj j.unop).op).app _) (hτ e).symm)⟩
  have := hp i
  refine ⟨(sq.lift.app (op k)).app (op ⦋0⦌) (𝟙 k), fun e ↦ ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift.naturality (vtx e).op) _)
      (𝟙 k)).symm.trans ?_
    have hh : vtx e ≫ 𝟙 k = proj k₀ ≫ vtx e :=
      (Category.comp_id _).trans ((congrArg (· ≫ vtx e) (hproj (𝟙 k₀) (proj k₀))) ▸
        (Category.id_comp _).symm)
    refine (congrArg ((sq.lift.app (op k₀)).app (op ⦋0⦌)) hh).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq.fac_left
      (op k₀)) _) e).trans ?_
    exact (congrArg (fun q ↦ (X.obj (op k₀)).map q _) (Subsingleton.elim _ _)).trans
      (Functor.map_id_apply _ _ _)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq.fac_right
      (op k)) _) (𝟙 k)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id (op k)) _) _).trans ?_
    exact (congrArg (fun q ↦ (Y.obj (op k)).map q τ) (Subsingleton.elim _ _)).trans
      (Functor.map_id_apply _ _ _)

end Canon.MultiSimplicialSpace
