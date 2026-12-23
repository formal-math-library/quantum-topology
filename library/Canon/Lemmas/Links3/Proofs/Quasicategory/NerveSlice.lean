/-
The nerve of a comma category is a base change of a slice of a nerve.
-/
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Iso
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended

/-!
# Comma categories and slices of nerves

For a functor `j : K ⥤ L` of small categories and an object `l` of `L` the nerve of the comma
category of `j` over `l` is the pullback of the nerve of `K` and the slice of the nerve of `L` over
`l`.  The tautological cone on the slice becomes the prism of the comma category.

## Main definitions

* `Published3.Links.NerveSlice.toOverVertex`: the map to the slice.

## Main results

* `Published3.Links.NerveSlice.isPullback_toOverVertex`: the nerve of the comma category is a
  pullback.
* `Published3.Links.NerveSlice.toOverVertex_toConst`: the tautological cone.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open Canon Canon.RelativeExtension

universe u

noncomputable section

namespace Published3.Links.NerveSlice

variable {K L : Type} [SmallCategory K] [SmallCategory L] (j : K ⥤ L) (l : L)

/-- An object as a vertex of the nerve, in the universe of the values. -/
abbrev vertex : (SSet.uliftFunctor.{u, 0}.obj (nerve L)) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ l⟩

/-- A chain of the comma category, continued by the object, in the slice over the object. -/
def toOverVertex : SSet.uliftFunctor.{u, 0}.obj (nerve (CostructuredArrow j l)) ⟶
    SSet.overVertex (vertex.{u} l) where
  app _ := ↾fun x => ⟨⟨commaChain j l x.down⟩,
    ULift.ext _ _ (ComposableArrows.ext₀ (commaChain_obj_last j l x.down))⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (ULift.ext _ _ (commaChain_whiskerLeft j l g.unop x.down))

/-- The continued chain without its end is the chain in the target. -/
theorem initialFace_commaChain {m : ℕ} (x : ComposableArrows (CostructuredArrow j l) m) :
    (SSet.overVertex.initialFace ⦋m⦌).toOrderHom.monotone.functor ⋙ commaChain j l x =
      (x ⋙ CostructuredArrow.proj j l) ⋙ j :=
  (congrArg (· ⋙ WithTerminal.map x ⋙ commaCone j l) (initialFace_topPositions ⦋m⦌)).trans
    (incl_map_commaCone j l x)

/-- The square of the projections of the comma category. -/
theorem toOverVertex_forget :
    SSet.uliftFunctor.{u, 0}.map (nerveMap (CostructuredArrow.proj j l)) ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap j) =
      toOverVertex j l ≫ SSet.overVertex.forget (vertex.{u} l) := by
  refine SSet.hom_ext fun m => ?_
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  exact ULift.ext _ _ (initialFace_commaChain j l x.down).symm

/-- Arrows over an object with equal ends and equal arrows between their sources are equal. -/
theorem hom_heq {x y x' y' : CostructuredArrow j l} (hx : x = x') (hy : y = y') {f : x ⟶ y}
    {g : x' ⟶ y'} (h : HEq f.left g.left) : HEq f g := by
  subst hx hy
  exact heq_of_eq (CostructuredArrow.hom_ext _ _ (eq_of_heq h))

/-- Equal functors have equal arrows. -/
theorem map_heq {A B : Type} [Category A] [Category B] {f g : A ⥤ B} (h : f = g) {a b : A}
    (e : a ⟶ b) : HEq (f.map e) (g.map e) := by
  subst h
  rfl

/-- A chain of the comma category is given by the chain of the sources and the continued chain. -/
theorem commaChain_injective {m : ℕ} {x x' : ComposableArrows (CostructuredArrow j l) m}
    (h : x ⋙ CostructuredArrow.proj j l = x' ⋙ CostructuredArrow.proj j l)
    (h' : commaChain j l x = commaChain j l x') : x = x' := by
  have hobj : ∀ i, x.obj i = x'.obj i := fun i =>
    costructuredArrow_ext j l (Functor.congr_obj h i) ((commaChain_map_last j l x i).symm.trans
      ((map_heq h' _).trans (commaChain_map_last j l x' i)))
  exact CategoryTheory.Functor.hext hobj fun i k f =>
    hom_heq j l (hobj i) (hobj k) (map_heq h f)

/-- A chain of the source and a chain of the target that continues its image and ends at the object
come from a chain of the comma category. -/
theorem exists_commaChain {m : ℕ} (a : ComposableArrows K m) (σ : ComposableArrows L (m + 1))
    (hd : σ.obj (Fin.last _) = l)
    (h : (SSet.overVertex.initialFace ⦋m⦌).toOrderHom.monotone.functor ⋙ σ = a ⋙ j) :
    ∃ x : ComposableArrows (CostructuredArrow j l) m,
      x ⋙ CostructuredArrow.proj j l = a ∧ commaChain j l x = σ := by
  have hk : ∀ i : Fin (m + 1), σ.obj i.castSucc = j.obj (a.obj i) := Functor.congr_obj h
  have hf : ∀ {i k : Fin (m + 1)} (f : i ⟶ k),
      σ.map (homOfLE (Fin.castSucc_le_castSucc_iff.2 (leOfHom f)) : i.castSucc ⟶ k.castSucc) =
        eqToHom (hk i) ≫ j.map (a.map f) ≫ eqToHom (hk k).symm := fun f => Functor.congr_hom h f
  let hom : ∀ i, j.obj (a.obj i) ⟶ l := fun i =>
    eqToHom (hk i).symm ≫ σ.map (homOfLE (Fin.le_last i.castSucc)) ≫ eqToHom hd
  have w : ∀ {i k : Fin (m + 1)} (f : i ⟶ k), j.map (a.map f) ≫ hom k = hom i := fun {i k} f => by
    have e : σ.map (homOfLE (Fin.le_last i.castSucc)) =
        σ.map (homOfLE (Fin.castSucc_le_castSucc_iff.2 (leOfHom f)) :
          i.castSucc ⟶ k.castSucc) ≫ σ.map (homOfLE (Fin.le_last k.castSucc)) :=
      σ.map_comp _ _
    simp only [hom, e, hf f, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let x : ComposableArrows (CostructuredArrow j l) m :=
    { obj := fun i => CostructuredArrow.mk (hom i)
      map := fun f => CostructuredArrow.homMk (a.map f) (w f)
      map_id := fun i => CostructuredArrow.hom_ext _ _ (a.map_id i)
      map_comp := fun f g => CostructuredArrow.hom_ext _ _ (a.map_comp f g) }
  refine ⟨x, rfl, ?_⟩
  have hobj : ∀ i, (commaChain j l x).obj i = σ.obj i := fun i => by
    induction i using Fin.lastCases with
    | last => exact (commaChain_obj_last j l x).trans hd.symm
    | cast i => exact (commaChain_obj_castSucc j l x i).trans (hk i).symm
  refine CategoryTheory.Functor.hext hobj fun i k f => ?_
  induction k using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last =>
      rw [show f = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, hobj]
    | cast i =>
      rw [show f = homOfLE (Fin.le_last i.castSucc) from Subsingleton.elim _ _]
      refine (commaChain_map_last j l x i).trans ?_
      change HEq (hom i) _
      simp [hom]
  | cast k =>
    induction i using Fin.lastCases with
    | last => exact absurd (leOfHom f) (not_le.2 (Fin.castSucc_lt_last k))
    | cast i =>
      rw [show f = (homOfLE (leOfHom f) : i.castSucc ⟶ k.castSucc) from rfl]
      refine (commaChain_map_castSucc j l x
        (homOfLE (Fin.castSucc_le_castSucc_iff.1 (leOfHom f)))).trans ?_
      rw [hf (homOfLE (Fin.castSucc_le_castSucc_iff.1 (leOfHom f)))]
      simp [x]

/-- **Slices.** The nerve of the comma category is the pullback of the nerve of its source and the
slice of the nerve of its target. -/
theorem isPullback_toOverVertex :
    IsPullback (SSet.uliftFunctor.{u, 0}.map (nerveMap (CostructuredArrow.proj j l)))
      (toOverVertex j l) (SSet.uliftFunctor.{u, 0}.map (nerveMap j))
      (SSet.overVertex.forget (vertex.{u} l)) := by
  refine IsPullback.of_forall_isPullback_app fun m => (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app (toOverVertex_forget j l) m, ?_, ?_⟩
  · rintro x x' ⟨h₁, h₂⟩
    exact ULift.ext _ _ (commaChain_injective j l (congrArg ULift.down h₁)
      (congrArg (fun z => z.1.down) h₂))
  · rintro a ⟨σ, hσ⟩ h
    obtain ⟨x, hx, hx'⟩ := exists_commaChain j l a.down σ.down
      (congrArg (fun v => v.down.obj 0) hσ) (congrArg ULift.down h).symm
    exact ⟨⟨x⟩, ULift.ext _ _ hx, Subtype.ext (ULift.ext _ _ hx')⟩

/-- The prism of the comma category, through its cone. -/
theorem commaCylinder_eq : commaCylinder j l = NerveSection.commaProj j l := by
  refine CategoryTheory.Functor.hext (fun ⟨i, x⟩ => match i with | 0 => rfl | 1 => rfl) ?_
  rintro ⟨i, x⟩ ⟨i', y⟩ ⟨h, f⟩
  match i, i' with
  | 0, 0 =>
    refine heq_of_eq ?_
    change j.map (𝟙 x ≫ f).left = 𝟙 _ ≫ j.map f.left
    rw [Category.id_comp, Category.id_comp]
  | 0, 1 => exact heq_of_eq (Category.comp_id _).symm
  | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
  | 1, 1 => exact heq_of_eq (Category.comp_id _).symm

/-- **Tautological cones.** The tautological cone on the slice, restricted to the nerve of the comma
category, is its prism. -/
theorem toOverVertex_toConst :
    toOverVertex j l ▷ Δ[1] ≫ (SSet.overVertex.toConst (vertex.{u} l)).h =
      nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (NerveSection.commaProj j l)) := by
  rw [← commaCylinder_eq]
  refine SSet.hom_ext fun m => ?_
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  exact ULift.ext _ _ (congrArg (· ⋙ commaCone j l)
    (collapse_topPositions_map (SSet.stdSimplex.objEquiv x.2) x.1.down))

end Published3.Links.NerveSlice

end
