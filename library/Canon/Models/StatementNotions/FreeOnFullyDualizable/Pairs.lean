/-
Symmetric monoidal functors out of the pairs of objects with trivial product.
-/
import Canon.HigherCat.HomotopyPullback.Sanity
import Canon.HigherCat.PicardCompletion.Witnesses.GrouplikeGamma
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.CoherentPushout
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.PointedPair
import Canon.Lemmas.StatementNotions.FreeOnFullyDualizable.GammaSets

/-!
# Pairs of objects with trivial product

The free symmetric monoidal category on two objects with trivial product is the pushout of the free
ones on one object, on two objects and on none.  If all objects of the target are invertible, the
functors out of it are the objects of the target.

## Main results

* `HigherCat.isWeakEquivalence_evalAt_of_isPushout`: evaluation at the first object is an
  equivalence.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

open SegalGamma TensorCat

section Types

universe u

variable {S T Q P : Type u} {α : S ⟶ T} {π : S ⟶ Q} {β : T ⟶ P} {γ : Q ⟶ P}
  (h : IsPushout α π β γ)

include h

/-- Two elements are glued by a pushout along an injection only if their preimages are. -/
theorem eq_or_exists_of_isPushout (hα : Function.Injective α) {x y : T} (e : β x = β y) :
    x = y ∨ ∃ s t, α s = x ∧ α t = y ∧ π s = π t := by
  have := (mono_iff_injective α).2 hα
  let d : P ⟶ Types.Pushout α π :=
    h.desc (Types.Pushout.inl α π) (Types.Pushout.inr α π) (Types.Pushout.condition α π)
  have k : Types.Pushout.inl α π x = Types.Pushout.inl α π y := by
    rw [← (h.inl_desc _ _ _ : β ≫ d = Types.Pushout.inl α π)]
    exact congrArg d e
  obtain k | ⟨s, t, k, hx, hy⟩ := (Types.Pushout.inl_rel'_inl_iff α π x y).1
    ((Types.Pushout.quot_mk_eq_iff α π _ _).1 k)
  · exact Or.inl k
  · exact Or.inr ⟨s, t, hx.symm, hy.symm, k⟩

/-- A pushout of a surjection is surjective. -/
theorem surjective_of_isPushout (hπ : Function.Surjective π) : Function.Surjective β := fun x => by
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := Types.eq_or_eq_of_isPushout h x
  · exact ⟨y, rfl⟩
  · obtain ⟨s, rfl⟩ := hπ y
    exact ⟨α s, ConcreteCategory.congr_hom h.w s⟩

end Types

/-- A map of `Γ`-sets at every level. -/
abbrev gammaSetMap (n : ℕ) {P Q : SegalGamma ⥤ Type} (α : P ⟶ Q) :
    gammaSetSource n P ⟶ gammaSetSource n Q :=
  Functor.whiskerRight (Functor.whiskerLeft _ α) discrete

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- At level zero only the map of `Γ` matters. -/
theorem uncurry_map_of_zeroIndex {m m' : SegalGamma} (f : m ⟶ m')
    (g : op (zeroIndex n) ⟶ op (zeroIndex n)) :
    (Functor.uncurry.obj C).map ((f, g) : (m, op (zeroIndex n)) ⟶ (m', op (zeroIndex n))) =
      (C.map f).app _ := by
  obtain rfl : g = 𝟙 _ :=
    Quiver.Hom.unop_inj (funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _)
  exact (congrArg (_ ≫ ·) ((C.obj m').map_id _)).trans (Category.comp_id _)

/-- If the shear map is an equivalence, a functor out of the free category on two objects is given
by its value at the first object and its value at their product. -/
theorem isWeakEquivalence_lift_evalAt (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K))
    (hs : IsWeakEquivalence (gammaShear (C ⋙ (evaluation _ _).obj (op (zeroIndex n))))) :
    IsWeakEquivalence (lift
      (coherentNat.evalAt (F := gammaSetSource n (coyoneda.obj (op (2 : ℕ))))
        (G := Functor.uncurry.obj C) ((1 : ℕ), op (zeroIndex n)) (segalMorphism 2 0))
      (coherentNat.precomp (gammaSetMap n (coyoneda.map foldMorphism.op))
        (Functor.uncurry.obj C))) := by
  let G := Functor.uncurry.obj C
  have kG : ∀ d, SSet.KanComplex (G.obj d) := fun d => kC d.1 d.2
  let w₂ := gammaUniversal n (2 : ℕ)
  let w₁ := gammaUniversal n (1 : ℕ)
  have := kG ((1 : ℕ), op (zeroIndex n))
  have : SSet.KanComplex (coherentNat (gammaSetSource n (coyoneda.obj (op (1 : ℕ)))) G) :=
    coherentNat.kanComplex_of_kanComplex kG
  have he := isWeakEquivalence_tensorHom_of_kanComplex
    (isWeakEquivalence_id (G.obj ((1 : ℕ), op (zeroIndex n)))) (w₁.isWeakEquivalence_evalAt G)
  refine IsWeakEquivalence.of_comp_left (w₂.isWeakEquivalence_section G)
    (IsWeakEquivalence.of_comp_right he ?_)
  refine (congrArg IsWeakEquivalence ?_).mpr hs
  rw [Category.assoc, lift_map, Category.comp_id, coherentNat.precomp_evalAt, comp_lift]
  exact congrArg₂ lift
    ((w₂.coherentNatSection_evalAt_elem G _).trans (uncurry_map_of_zeroIndex _ _))
    ((w₂.coherentNatSection_evalAt_elem G _).trans
      ((congrArg _ (Prod.ext (Category.comp_id (obj := SegalGamma) foldMorphism) rfl)).trans
        (uncurry_map_of_zeroIndex foldMorphism (toZero (zeroIndex n)).op)))

/-- If the shear map of the target is an equivalence, evaluation of the functors out of the pairs of
objects with trivial product at the first object is an equivalence. -/
theorem isWeakEquivalence_evalAt_of_isPushout {P : SegalGamma ⥤ Type}
    {β : (coyoneda (C := SegalGamma)).obj (op (2 : ℕ)) ⟶ P}
    {γ : (coyoneda (C := SegalGamma)).obj (op (0 : ℕ)) ⟶ P}
    (h : IsPushout (coyoneda.map foldMorphism.op) (coyoneda.map unitMorphism.op) β γ)
    (hC : IsSymmetricMonoidal C) (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K))
    (hs : IsWeakEquivalence (gammaShear (C ⋙ (evaluation _ _).obj (op (zeroIndex n))))) :
    IsWeakEquivalence (coherentNat.evalAt (F := gammaSetSource n P) (G := Functor.uncurry.obj C)
      ((1 : ℕ), op (zeroIndex n)) (β.app (1 : ℕ) (segalMorphism 2 0))) := by
  let G := Functor.uncurry.obj C
  have kG : ∀ d, SSet.KanComplex (G.obj d) := fun d => kC d.1 d.2
  have : ∀ F, SSet.KanComplex (coherentNat (F ⋙ discrete) G) := fun F =>
    coherentNat.kanComplex_of_kanComplex kG
  have := kG ((1 : ℕ), op (zeroIndex n))
  have : SSet.KanComplex (𝟙_ SSet.{0}) := kanComplex_of_isTerminal isTerminalTensorUnit
  let α := coyoneda.map foldMorphism.op
  let π := coyoneda.map unitMorphism.op
  have hα (m : SegalGamma) : Function.Injective (α.app m) := by
    have k : ofFun (m := 1) (m' := 2) ![1] ≫ foldMorphism = 𝟙 _ := SegalGamma.hom_ext (by decide)
    intro f g (e : foldMorphism ≫ f = foldMorphism ≫ g)
    have e' := congrArg (ofFun (m := 1) (m' := 2) ![1] ≫ ·) e
    simpa only [← Category.assoc, k, Category.id_comp] using e'
  have hπ (m : SegalGamma) : Function.Surjective (π.app m) := fun f =>
    ⟨ofFun (m := 1) (m' := m) fun _ => 0, SegalGamma.hom_zero_ext _ _⟩
  have hP := fun m => h.map ((evaluation _ _).obj m)
  let p := CategoryTheory.Prod.fst SegalGamma (Fin n → SimplexCategory)ᵒᵖ
  have sq := coherentNat.isPullback_precomp_of_glued (G := G) (Functor.whiskerLeft p α)
    (Functor.whiskerLeft p π) (Functor.whiskerLeft p β) (Functor.whiskerLeft p γ)
    (congrArg (Functor.whiskerLeft p) h.w)
    (fun d => surjective_of_isPushout (hP d.1) (hπ d.1)) (fun d => hπ d.1)
    fun d x y e => eq_or_exists_of_isPushout (hP d.1) (hα d.1) e
  have := coherentNat.mono_whiskerRight_discrete (Functor.whiskerLeft p α) fun d => hα d.1
  have := coherentNat.fibration_precomp_of_mono (gammaSetMap n α) kG
  have h₁ := isHomotopyPullback_of_isPullback_of_fibration_left sq
  have h₂ := IsHomotopyPullback.of_isWeakEquivalence_lift_tensor (Z := 𝟙_ SSet) (f := toUnit _)
    (g := toUnit _) (toUnit_unique (𝟙 (𝟙_ SSet.{0})) (toUnit _) ▸ isWeakEquivalence_id _)
    (toUnit_unique _ _) (isWeakEquivalence_lift_evalAt kC hs)
  have h₀ : IsWeakEquivalence (coherentNat.precomp (gammaSetMap n π) G ≫ toUnit _) := by
    rw [toUnit_unique (_ ≫ _)
      (coherentNat.evalAt (G := G) _ (gammaUniversal n (0 : ℕ)).elt ≫ toUnit _)]
    exact ((gammaUniversal n (0 : ℕ)).isWeakEquivalence_evalAt G).comp
      (hC.isWeakEquivalence_toUnit_obj_zero _)
  have h₃ := ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ h₀).1 (h₁.paste h₂)).2
  rwa [coherentNat.precomp_evalAt] at h₃

end HigherCat
