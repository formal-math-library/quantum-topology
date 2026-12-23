import Canon.Lemmas.PointedMorita.LineCollapses
import Canon.Lemmas.PointedMorita.MovingPositions

/-!
# The lifts of a map of multi-indices to stratifications

Let `X` be a stratification of `ℝⁿ` over the multi-index `K`.  The collapse maps from `X` to the
stratifications with the multi-index `K` itself form an ordered set with a weakly contractible
nerve: in every direction they are the collapses of a line into given intervals.  So the
stratifications with the multi-index `K` are homotopy final among those over `K`.

## Main results

* `PointedMorita.isWeakEquivalence_nerve_lifts`
-/

open CategoryTheory HigherCat Opposite Set FactorizationHomology Stratification

namespace PointedMorita

variable {n m : ℕ}

/-- The collapse maps over a multi-index `K` from a given stratification to those with the
multi-index `K` form a category with a weakly contractible nerve. -/
theorem isWeakEquivalence_nerve_lifts (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ)
    (X : CostructuredArrow (toIndex n m) K) : IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow X (Positions.over K)))) := by
  let β : K.unop ⟶ X.left.index := X.hom.unop
  choose V hV hV' using fun d : Fin n =>
    exists_isDisjointSystem (X.left.strictMono_cut d) (f := OrderHom.id) Function.surjective_id
  let R (d : Fin n) (j : Fin ((K.unop (Fin.castAdd m d.castSucc)).len + 1)) : ERealᵒᵈ × EReal :=
    V d ((β _).toOrderHom j)
  have hR : HasContractibleNerve (∀ d, LineCollapse (R d)) :=
    .pi fun d => LineCollapse.hasContractibleNerve
      (fun j j' h => (hV d).monotone_left ((β _).toOrderHom.monotone h))
      (fun j j' h => (hV d).monotone_right ((β _).toOrderHom.monotone h)) fun j => (hV d).1 _
  have hβ (a : StructuredArrow X (Positions.over K)) : a.hom.left.index = β :=
    Quiver.Hom.op_inj ((Category.comp_id _).symm.trans (CostructuredArrow.w a.hom))
  let _ : SmallCategory (∀ d, LineCollapse (R d)) := Preorder.smallCategory _
  let G : StructuredArrow X (Positions.over K) ⥤ ∀ d, LineCollapse (R d) :=
    { obj := fun a d =>
        { cut := a.right.cut d
          strictMono_cut := a.right.strictMono_cut d
          map := a.hom.left.collapse d
          surjective_map := a.hom.left.surjective d
          mem_Ioo := fun x y j h hy => by
            obtain ⟨x, rfl⟩ := exists_real (a.hom.left.surjective d) h
            have := a.hom.left.mem_region d x y j h hy
            rw [hβ a] at this
            exact (hV' d x _).2 ⟨x, this, rfl⟩ }
      map := fun {a b} f => homOfLE fun d => ⟨f.right.1.collapse d,
        congrArg (fun f : X ⟶ (Positions.over K).obj b.right => f.left.collapse d)
          (StructuredArrow.w f), fun x y j h hy => by
            have := f.right.1.mem_region d x y j h hy
            rwa [f.right.2] at this⟩ }
  have : G.Faithful := ⟨fun {a b f g} _ => StructuredArrow.hom_ext _ _ (Subtype.ext
    (Cover.stratification_hom_ext (f.right.2.trans g.right.2.symm) (funext fun d =>
      OrderHom.ext _ _ (funext fun x => by
        obtain ⟨x, rfl⟩ := a.hom.left.surjective d x
        exact congrArg (fun f : X ⟶ (Positions.over K).obj b.right => f.left.collapse d x)
          ((StructuredArrow.w f).trans (StructuredArrow.w g).symm)))))⟩
  have : G.Full := ⟨fun {a b} f => ⟨StructuredArrow.homMk ⟨⟨𝟙 _, fun d => (leOfHom f d).choose,
      fun d y => by
        obtain ⟨x, hx⟩ := b.hom.left.surjective d y
        exact ⟨_, (congrArg (fun f : EReal →o EReal => f x) (leOfHom f d).choose_spec.1).trans hx⟩,
      fun d x y j h hy => (leOfHom f d).choose_spec.2 x y j h hy⟩, rfl⟩
        (CostructuredArrow.hom_ext _ _ (Cover.stratification_hom_ext
          ((Category.id_comp _).trans ((hβ a).trans (hβ b).symm))
            (funext fun d => (leOfHom f d).choose_spec.1))), Subsingleton.elim _ _⟩⟩
  have : G.EssSurj := ⟨fun f => ⟨StructuredArrow.mk
    (Y := ⟨fun d => (f d).cut, fun d => (f d).strictMono_cut⟩) (CostructuredArrow.homMk
      ⟨β, fun d => (f d).map, fun d => (f d).surjective_map, fun d x y j h hy => by
        obtain ⟨x', h, e⟩ := (hV' d x _).1 ((f d).mem_Ioo x y j h hy)
        obtain rfl := EReal.coe_injective e
        exact h⟩ (Category.comp_id _)), ⟨Iso.refl _⟩⟩⟩
  have : G.IsEquivalence := { }
  exact FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_of_equivalence G.asEquivalence hR

end PointedMorita
