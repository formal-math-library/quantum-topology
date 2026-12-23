import Canon.Other.Proofs.HigherCategory.SegalSpace.InsertOne
import Canon.Other.Proofs.HigherCategory.SegalSpace.KTuplyMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.WeakEquivalence

/-!
# Forgetting one of the monoidal directions

An `E_{m+1}`-monoidal object has an underlying `E_m`-monoidal one: fix the last of the monoidal
indices at `[1]`. For iterated deloopings of one diagram over finite pointed sets this recovers
the `m`-fold delooping, so a symmetric monoidal object gives a tower.
-/

open CategoryTheory Opposite Simplicial

namespace Canon

variable {m n : ℕ}

namespace MultiSimplex

/-- The tuples of edges after inserting `[1]` are those before, with the only edge inserted. -/
def insertOneEdges (v : MultiSimplex (m + n)) :
    (∀ i : Fin (m + 1), Fin ((outerProj (m + 1) n).obj ((insertOne m n).obj v) i).len) ≃
      ∀ i : Fin m, Fin ((outerProj m n).obj v i).len where
  toFun γ i := Fin.cast (len_insertOne_castSucc v i) (γ i.castSucc)
  invFun γ := Fin.lastCases (Fin.cast (len_insertOne_last v).symm 0)
    fun i ↦ Fin.cast (len_insertOne_castSucc v i).symm (γ i)
  left_inv γ := funext fun i ↦ by
    dsimp only
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rw [Fin.lastCases_last]
      refine Fin.ext ?_
      have := (γ (Fin.last m)).isLt.trans_eq (len_insertOne_last v)
      simp only [Fin.val_cast, Fin.val_zero]
      omega
    · rw [Fin.lastCases_castSucc]
      exact Fin.ext rfl
  right_inv γ := funext fun i ↦ by
    simp only [Fin.lastCases_castSucc]
    exact Fin.ext rfl

/-- Covering of edges only depends on the functor up to equality and on the values of the edges. -/
lemma covers_map_congr {C : Type*} [Category C] {F G : C ⥤ SimplexCategory} (h : F = G)
    {x y : C} (θ : x ⟶ y) {a : Fin (F.obj x).len} {a' : Fin (G.obj x).len}
    {b : Fin (F.obj y).len} {b' : Fin (G.obj y).len} (ha : (a : ℕ) = a') (hb : (b : ℕ) = b') :
    SegalGamma.Covers (F.map θ) a b ↔ SegalGamma.Covers (G.map θ) a' b' := by
  subst h
  obtain rfl := Fin.ext ha
  obtain rfl := Fin.ext hb
  rfl

end MultiSimplex

namespace SegalGamma

/-- An isomorphism of finite pointed sets from a bijection of the points besides the base
points. -/
def isoOfEquiv {a b : ℕ} (e : Fin a ≃ Fin b) : mk a ≅ mk b where
  hom := ⟨fun i ↦ some (e i)⟩
  inv := ⟨fun i ↦ some (e.symm i)⟩
  hom_inv_id := Hom.ext (funext fun i ↦ congrArg some (e.symm_apply_apply i))
  inv_hom_id := Hom.ext (funext fun i ↦ congrArg some (e.apply_symm_apply i))

end SegalGamma

namespace MultiSimplex

/-- The smash product is unchanged by inserting a factor `⟨1⟩`. -/
noncomputable def insertOneSmashIso (m n : ℕ) :
    (insertOne m n).op ⋙ (outerProj (m + 1) n).op ⋙ SegalGamma.ofSimplices (m + 1) ≅
      (outerProj m n).op ⋙ SegalGamma.ofSimplices m :=
  NatIso.ofComponents
    (fun v ↦ SegalGamma.isoOfEquiv
      ((finPiFinEquiv.symm.trans (insertOneEdges v.unop)).trans finPiFinEquiv))
    fun {v w} θ ↦ SegalGamma.Hom.ext (funext fun β ↦ Option.ext fun γ ↦ by
      let θ' := ((outerProj (m + 1) n).op.map ((insertOne m n).op.map θ)).unop
      let E := (finPiFinEquiv.symm.trans (insertOneEdges w.unop)).trans finPiFinEquiv
      let E' := (finPiFinEquiv.symm.trans (insertOneEdges v.unop)).trans finPiFinEquiv
      show ((SegalGamma.ofSimplicesHom θ').toFun β).bind (fun i ↦ some (E i)) = some γ ↔
        (SegalGamma.ofSimplicesHom ((outerProj m n).op.map θ).unop).toFun (E' β) = some γ
      have hE' : ∀ i : Fin m,
          (finPiFinEquiv.symm β i.castSucc : ℕ) = (finPiFinEquiv.symm (E' β) i : ℕ) := fun i ↦
        (congrArg (fun f : ∀ j, Fin ((outerProj m n).obj v.unop j).len ↦ (f i : ℕ))
          (finPiFinEquiv.symm_apply_apply (insertOneEdges v.unop (finPiFinEquiv.symm β)))).symm
      refine Option.bind_eq_some_iff.trans (Iff.trans ?_
        (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).symm)
      constructor
      · rintro ⟨δ, hδ, e⟩ i
        obtain rfl := Option.some.inj e
        have hδ' := (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 hδ i.castSucc
        refine (covers_map_congr (insertOne_eval_castSucc i) θ.unop ?_ (hE' i)).1 hδ'
        exact (congrArg (fun f : ∀ j, Fin ((outerProj m n).obj w.unop j).len ↦ (f i : ℕ))
          (finPiFinEquiv.symm_apply_apply (insertOneEdges w.unop (finPiFinEquiv.symm δ)))).symm
      · intro h
        refine ⟨finPiFinEquiv ((insertOneEdges w.unop).symm (finPiFinEquiv.symm γ)),
          (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ ?_,
          congrArg some (((congrArg (fun f ↦ finPiFinEquiv (insertOneEdges w.unop f))
            (finPiFinEquiv.symm_apply_apply _)).trans
              (congrArg finPiFinEquiv ((insertOneEdges w.unop).apply_symm_apply _))).trans
              (finPiFinEquiv.apply_symm_apply _))⟩
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · refine (covers_map_congr insertOne_eval_last θ.unop
            (a' := (0 : Fin 1)) (b' := (0 : Fin 1)) ?_ ?_).2 ⟨le_rfl, Nat.one_pos⟩
          · exact Nat.lt_one_iff.1 ((Fin.isLt _).trans_eq (len_insertOne_last w.unop))
          · exact Nat.lt_one_iff.1 ((Fin.isLt _).trans_eq (len_insertOne_last v.unop))
        · refine (covers_map_congr (insertOne_eval_castSucc i) θ.unop ?_ (hE' i)).2 (h i)
          rw [Equiv.symm_apply_apply]
          exact congrArg Fin.val (congrFun ((insertOneEdges w.unop).apply_symm_apply _) i))

end MultiSimplex

namespace GammaSpace

/-- Inserting an index `[1]` does not change the index of the iterated delooping. -/
noncomputable def deloopIndexIso (m n : ℕ) :
    (MultiSimplex.insertOne m n).op ⋙ deloopIndex (m + 1) n ≅ deloopIndex m n :=
  NatIso.ofComponents
    (fun v ↦ Iso.prod ((MultiSimplex.insertOneSmashIso m n).app v)
      (((MultiSimplex.insertOneInnerProjIso m n).app v.unop).op.symm))
    fun θ ↦ Prod.ext ((MultiSimplex.insertOneSmashIso m n).hom.naturality θ)
      (congrArg Quiver.Hom.op ((MultiSimplex.insertOneInnerProjIso m n).inv.naturality θ.unop).symm)

/-- The underlying `E_m`-monoidal object of the `(m + 1)`-fold delooping is the `m`-fold delooping:
the `E_m`-structures which a symmetric monoidal object has for all `m` form a compatible family. -/
noncomputable def iteratedDeloopInsertOne (m : ℕ) (A : GammaSpace n) :
    (MultiSimplex.insertOne m n).op ⋙ iteratedDeloop (m + 1) A ≅ iteratedDeloop m A :=
  Functor.isoWhiskerRight (deloopIndexIso m n) A

/-- A stabilisation tower of `C` on the maps `e`: the iterated connected deloopings of the symmetric
monoidal `(∞, n)`-category `C`, by which it has compatible `E_(m+1)`-monoidal structures for all
`m`. Its stage `m` is a model `Y m` of `B^(m+1) C`, an `(m + 1)`-tuply monoidal `(∞, n)`-category
equivalent by `e m` to the composite of `C` with the smash products `(Δ^op)^(m+1) → Γ`, and the
transitions, from the loops of each stage in its last monoidal direction to the previous one,
restrict to the canonical identifications of deloopings.


-/
structure StabilisationTower (C : GammaSpace n) {Y : ∀ m, MultiSimplicialSpace (m + 1 + n)}
    (e : ∀ m, iteratedDeloop (m + 1) C ⟶ Y m) where
  /-- The transition from the stage `m + 1`, with a monoidal direction forgotten, to the stage
  `m`. -/
  transition : ∀ m, (MultiSimplex.insertOne (m + 1) n).op ⋙ Y (m + 1) ⟶ Y m
  /-- The diagram is a symmetric monoidal complete `n`-fold Segal space. -/
  isSymmetricMonoidal : C.IsSymmetricMonoidalCompleteNFoldSegalSpace
  /-- Each map out of a delooping is a levelwise weak equivalence. -/
  isLevelwiseWeakEquivalence : ∀ m, IsLevelwiseWeakEquivalence (e m)
  /-- Each stage is an `(m + 1)`-tuply monoidal `(∞, n)`-category. -/
  isKTuplyMonoidal : ∀ m, MultiSimplicialSpace.IsKTuplyMonoidal (Y m)
  /-- The transitions restrict to the canonical identifications of deloopings. -/
  comp_eq : ∀ m, Functor.whiskerLeft _ (e (m + 1)) ≫ transition m =
    (iteratedDeloopInsertOne (m + 1) C).hom ≫ e m

end GammaSpace

end Canon
