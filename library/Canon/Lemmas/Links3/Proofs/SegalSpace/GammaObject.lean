/-
Indices and Segal maps of diagrams over finite pointed sets.
-/
import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.Lemmas.Links3.Proofs.HigherCat.Gamma
import Canon.Lemmas.Links3.Proofs.HigherCat.UnderlyingEm
import Canon.Published3.SegalSpace.GammaObject

/-!
# Diagrams over finite pointed sets

The functor `([a₁], …, [aₘ]) ↦ ⟨a₁⟩ ∧ ⋯ ∧ ⟨aₘ⟩` and the Segal maps of the proofs are the official
ones. The two functors number the tuples of edges differently, and are isomorphic by the change of
numbering.

## Main results

* `Published3.Links.GammaObject.exists_ofSimplices_iso`: the two functors to finite pointed sets.
* `Published3.Links.GammaObject.segalMap_app_comp`: the two Segal maps.
-/

universe u

open CategoryTheory Limits Opposite HigherCat HigherCat.Bridge InfinityCat

namespace Published3.Links.GammaObject

/-- The tuples of edges of a multi-simplex, as the points of its official value other than the base
point. -/
def cells : (k : ℕ) → (a : Fin k → SimplexCategory) →
    (∀ i, Fin (a i).len) ≃ Fin (toCanonGamma.obj ((GammaObject.ofSimplices k).obj (op a))).card
  | 0, _ => Equiv.ofUnique _ (Fin 1)
  | k + 1, a => (Fin.consEquiv fun i => Fin (a i).len).symm.trans
      (((Equiv.refl _).prodCongr (cells k fun i => a i.succ)).trans finProdFinEquiv)

/-- A pointed map in its two forms. -/
theorem ofGamma_map_apply {m k : ℕ} (f : @Quiver.Hom HigherCat.SegalGamma _ m k) (i : Fin m) :
    FinPtd.ofGamma.{0}.map f i = (toCanonGamma.map f).toFun i := by
  change (if h : f.hom.toFun i.succ = 0 then none else some ((f.hom.toFun i.succ).pred h)) =
    finSuccEquiv k (f.hom.toFun i.succ)
  induction f.hom.toFun i.succ using Fin.cases with
  | zero => simp
  | succ j => simp

/-- A pair of values is a given pair when both values are. -/
theorem bind_map_eq_some_iff {α β γ : Type*} (e : α × β ≃ γ) {p : Option α} {q : Option β}
    (y : α × β) : (p.bind fun u => q.map fun v => e (u, v)) = some (e y) ↔
      p = some y.1 ∧ q = some y.2 := by
  cases p <;> cases q <;> simp [Prod.ext_iff]

/-- The smash product of two pointed maps sends a pair to a pair when the maps do. -/
theorem map_smash_eq_some_iff {a b a' b' : ℕ} (f : @Quiver.Hom HigherCat.SegalGamma _ a b)
    (g : @Quiver.Hom HigherCat.SegalGamma _ a' b') (x : Fin a × Fin a') (y : Fin b × Fin b') :
    (toCanonGamma.map (SegalGamma.smash.map ((f, g) : ((a, a') : SegalGamma × SegalGamma) ⟶
      (b, b')))).toFun (finProdFinEquiv x) = some (finProdFinEquiv y) ↔
        (toCanonGamma.map f).toFun x.1 = some y.1 ∧ (toCanonGamma.map g).toFun x.2 = some y.2 := by
  refine (Eq.congr_left (UnderlyingEm.toCanonGamma_map_gammaHom _ _)).trans ?_
  change (FinPtd.ofGamma.{0}.map f (finProdFinEquiv.symm (finProdFinEquiv x)).1).bind (fun u =>
    (FinPtd.ofGamma.{0}.map g (finProdFinEquiv.symm (finProdFinEquiv x)).2).map fun v =>
      finProdFinEquiv (u, v)) = some (finProdFinEquiv y) ↔ _
  rw [Equiv.symm_apply_apply, ofGamma_map_apply, ofGamma_map_apply]
  exact bind_map_eq_some_iff finProdFinEquiv y

/-- The pointed map of a morphism `θ` of multi-simplices sends the tuple `c` to the tuple `d`
exactly when each edge of `d` covers that of `c`. -/
theorem map_ofSimplices_eq_some_iff : ∀ {k : ℕ} {a b : Fin k → SimplexCategory} (θ : a ⟶ b)
    (c : ∀ i, Fin (b i).len) (d : ∀ i, Fin (a i).len),
    (toCanonGamma.map ((GammaObject.ofSimplices k).map θ.op)).toFun (cells k b c) =
      some (cells k a d) ↔ ∀ i, Canon.SegalGamma.Covers (θ i) (d i) (c i)
  | 0, a, b, θ, c, d => iff_of_true (congrArg some (Subsingleton.elim (α := Fin 1) _ _)) (·.elim0)
  | k + 1, a, b, θ, c, d => by
    refine ((map_smash_eq_some_iff (SegalGamma.ofSimplex.map (θ 0).op)
      ((GammaObject.ofSimplices k).map (Quiver.Hom.op (X := fun i => a i.succ)
        (Y := fun i => b i.succ) fun i => θ i.succ)) (c 0, cells k _ fun i => c i.succ)
          (d 0, cells k _ fun i => d i.succ)).trans (and_congr ?_ ?_)).trans
            Fin.forall_fin_succ.symm
    · exact (Eq.congr_left (congrFun (congrArg Canon.SegalGamma.Hom.toFun
        (toCanonGamma_map_ofSimplex (θ 0).op)) (c 0))).trans
          (Canon.SegalGamma.ofSimplexHom_eq_some_iff _ _ _)
    · exact map_ofSimplices_eq_some_iff (fun i => θ i.succ) _ _

/-- The isomorphism of the two functors to finite pointed sets: both send `([a₁], …, [aₘ])` to the
set of tuples of edges with a base point added. -/
noncomputable def ofSimplicesIso (m : ℕ) :
    GammaObject.ofSimplices m ⋙ toCanonGamma ≅ Canon.SegalGamma.ofSimplices m :=
  NatIso.ofComponents
    (fun a => UnderlyingEm.isoOfEquiv ((cells m a.unop).symm.trans finPiFinEquiv)) fun {a b} θ => by
      refine Canon.SegalGamma.Hom.ext (funext fun β => Option.ext fun γ => ?_)
      obtain ⟨c, rfl⟩ := (cells m a.unop).surjective β
      obtain ⟨d, rfl⟩ := (finPiFinEquiv (n := fun i => (b.unop i).len)).surjective γ
      refine Iff.trans ?_ ((map_ofSimplices_eq_some_iff θ.unop c d).trans ?_)
      · refine (Eq.congr_right (congrArg (fun x => some (finPiFinEquiv x))
          ((cells m b.unop).symm_apply_apply d).symm)).trans ?_
        exact UnderlyingEm.bind_some_eq_some_iff ((cells m b.unop).symm.trans finPiFinEquiv)
      · refine Iff.trans ?_ (Canon.SegalGamma.ofSimplicesHom_eq_some_iff θ.unop _ _).symm
        refine forall_congr' fun i => ?_
        have h₁ := congrFun ((finPiFinEquiv (n := fun i => (b.unop i).len)).symm_apply_apply d) i
        have h₂ := congrFun ((finPiFinEquiv (n := fun i => (a.unop i).len)).symm_apply_apply
          ((cells m a.unop).symm (cells m a.unop c))) i
        have h₃ := congrFun ((cells m a.unop).symm_apply_apply c) i
        exact iff_of_eq (congrArg₂ _ h₁ (h₂.trans h₃)).symm

/-- **The functor** `([a₁], …, [aₘ]) ↦ ⟨a₁⟩ ∧ ⋯ ∧ ⟨aₘ⟩` is isomorphic to the official one, by an
isomorphism that keeps the tuples of edges. -/
theorem exists_ofSimplices_iso (m : ℕ) :
    ∃ e : GammaObject.ofSimplices m ⋙ toCanonGamma ≅ Canon.SegalGamma.ofSimplices m,
      ∀ (a : Fin m → SimplexCategory) (c : ∀ i, Fin (a i).len),
        (e.hom.app (op a)).toFun (cells m a c) = some (finPiFinEquiv c) :=
  ⟨ofSimplicesIso m, fun a c =>
    congrArg (fun x => some (finPiFinEquiv x)) ((cells m a).symm_apply_apply c)⟩

variable {n : ℕ}

/-- **Segal maps.** At every multi-index the Segal map of a diagram is the official one, followed by
the isomorphism from the value of the product to the product of the values. -/
theorem segalMap_app_comp (A : Canon.GammaSpace.{u} n) (m : ℕ) (k : (Canon.MultiSimplex n)ᵒᵖ) :
    IsIso (piComparison ((evaluation _ _).obj k) fun _ : Fin m => (ofGammaSpace A).obj (1 : ℕ)) ∧
      (GammaObject.segalMap (ofGammaSpace A) m).app k ≫
        piComparison ((evaluation _ _).obj k) (fun _ : Fin m => (ofGammaSpace A).obj (1 : ℕ)) =
          A.segalMap m k := by
  refine ⟨inferInstance, Pi.hom_ext _ _ fun b => ?_⟩
  rw [Category.assoc, piComparison_comp_π]
  refine (congrArg (fun t => t.app k) (Pi.lift_π (GammaObject.entry (ofGammaSpace A) m) b)).trans ?_
  exact (congrArg (fun t => (A.levels.map t).app k) (toCanonGamma_map_segalMorphism m b)).trans
    (Pi.lift_π (fun β => (A.levelMap (Canon.SegalGamma.proj m β)).app k) b).symm

end Published3.Links.GammaObject
