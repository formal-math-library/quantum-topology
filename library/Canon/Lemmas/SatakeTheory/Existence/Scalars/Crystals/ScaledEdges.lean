import Canon.Lemmas.InfinityCat.TensorExchange
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ScaledFamily

/-!
# Multiples of maps to the family of modules from functors

Let a functor of two variables to semifree tuples of modules take an endomorphism in the second
variable to the multiples of the identities by one scalar.  Then this endomorphism gives the
multiple of the map to the family of modules that the functor gives for its object.

## Main results

* `SatakeTheory.scaledMap_nerve`: the multiple.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory InfinityCat DerivedGeometry CoherentNerve SSet

noncomputable section

namespace SatakeTheory

/-- An endomorphism as an arrow with one object. -/
def endomorphismArrow {D : Type*} [Category* D] {K : D} (φ : K ⟶ K) : ComposableArrows D 1 where
  obj _ := K
  map {i j} _ := if i = j then 𝟙 K else φ
  map_id _ := if_pos rfl
  map_comp {i j l} f g := by
    have h₁ := leOfHom f
    have h₂ := leOfHom g
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at h₁ h₂ ⊢

theorem endomorphismArrow_map {D : Type*} [Category* D] {K : D} (φ : K ⟶ K) :
    (endomorphismArrow φ).map (homOfLE (zero_le_one : (0 : Fin 2) ≤ 1)) = φ :=
  if_neg (t := 𝟙 K) (c := (0 : Fin 2) = 1) zero_ne_one

theorem endomorphismArrow_eq {D : Type*} [Category* D] {K : D} (φ : K ⟶ K) :
    endomorphismArrow φ = ComposableArrows.mk₁ φ :=
  ComposableArrows.ext₁ rfl rfl ((endomorphismArrow_map φ).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable {k : Type u} [CommRing k] {A D : Type (u + 1)} [Category.{u} A] [Category.{u} D]
  (Γ : A × D ⥤ (moduleTuples k).Obj)

/-- The family of modules of a functor of two variables. -/
@[reducible] def familyOfFunctor : nerve A ⊗ nerve D ⟶ moduleFamily k :=
  nerveProdMap A D ≫ nerveMap Γ ≫ ofNerve (moduleTuples k).Obj

variable {Γ} {K : D} {φ : K ⟶ K} {c : k} {G : ComposableArrows (ScaledSet.{u + 1} k) 1}

/-- **Multiples from functors of two variables.** -/
theorem scaledMap_nerve
    (hφ : ∀ z, Γ.map ((𝟙 z, φ) : (z, K) ⟶ (z, K)) = scaleHom (Γ.obj (z, K)) fun _ => c)
    (hG : ∀ b, (G.map (homOfLE (zero_le_one : (0 : Fin 2) ≤ 1))).scalar b = c)
    (h : (snd (nerve A) Δ[1] ≫ SSet.yonedaEquiv.symm
        (show (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}) _⦋1⦌ from G)) ≫ ScaledSet.toNFin k =
      (nerve A ◁ SSet.yonedaEquiv.symm ((nerve D).σ 0 (nerveEquiv.symm K)) ≫
        familyOfFunctor Γ) ≫ moduleFamilyToNFin k) :
    scaledMap _ _ h = nerve A ◁ SSet.yonedaEquiv.symm
      (show (nerve D : SSet.{u + 1}) _⦋1⦌ from ComposableArrows.mk₁ φ) ≫ familyOfFunctor Γ := by
  rw [← endomorphismArrow_eq]
  ext d ⟨z, τ⟩
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d' σ
  let σ' : ComposableArrows (i ⟶ j) d'.unop.len := σ
  have hij := SimplicialThickening.Path.le (σ'.obj 0)
  let x : Γ.obj (z.obj i.as.down, K) ⟶ Γ.obj (z.obj j.as.down, K) :=
    Γ.map (z.map (homOfLE hij), 𝟙 K)
  refine (sHomComp_constSimplex (C := (moduleTuples k).Obj) x _ d').trans
    (congrArg (constSimplex (C := (moduleTuples k).Obj) · d') ?_)
  let t := (SSet.stdSimplex.objEquiv τ).toOrderHom
  have key : ∀ {i' j' : Fin 2} (f : i' ⟶ j'), (G.obj j').index.card =
      (SemifreeTuple.index (Γ.obj (z.obj j.as.down, K))).card →
        x ≫ scaleHom _ (fun a => extendScalars (G.map f).scalar a) =
          Γ.map (z.map (homOfLE hij), (endomorphismArrow φ).map f) := by
    intro i' j' f hp
    by_cases h : i' = j'
    · subst h
      obtain rfl : f = 𝟙 _ := rfl
      rw [G.map_id, (endomorphismArrow φ).map_id]
      refine (congrArg (x ≫ scaleHom _ ·) (funext fun a => extendScalars_one _)).trans ?_
      exact (congrArg (x ≫ ·) (scaleHom_one _)).trans (Category.comp_id x)
    · have hf := leOfHom f
      obtain ⟨rfl, rfl⟩ : i' = 0 ∧ j' = 1 := by
        fin_cases i' <;> fin_cases j' <;> simp at hf h ⊢
      obtain rfl : f = homOfLE zero_le_one := rfl
      refine (congrArg (x ≫ scaleHom _ ·) (a₂ := fun _ => c) (funext fun a => ?_)).trans ?_
      · exact (extendScalars_val _ (Fin.cast hp.symm a)).trans (hG _)
      · rw [← hφ]
        refine (Γ.map_comp _ _).symm.trans (congrArg Γ.map (Prod.ext (Category.comp_id _) ?_))
        exact (Category.id_comp φ).trans (endomorphismArrow_map φ).symm
  let y : (nerve A ⊗ Δ[1] : SSet.{u + 1}).obj d := (z, τ)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h d) y
  exact key (homOfLE (t.monotone hij)) (congrArg
    (fun x : ComposableArrows FinPtd.{u + 1} d.unop.len => (x.obj j.as.down).card) e)

end SatakeTheory
