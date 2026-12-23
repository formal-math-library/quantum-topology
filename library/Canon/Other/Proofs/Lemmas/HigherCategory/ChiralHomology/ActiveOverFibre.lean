import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsOverFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FibreUnion
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SliceTransports
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceFunctor

/-!
# The active discs over one parameter as the discs over a framed manifold

The fibres of a tuple over a parameter, side by side, form one framed manifold. Its cone category
maps to discs and families, faithfully, and the discs over it become the active discs of the slice
over the tuple which lie over the parameter, so they are right anodyne in all active discs.

## Main definitions

* `Canon.DiscsAndFamilies.fibreFunctor`
* `Canon.DiscsAndFamilies.fibreToActive`

## Main results

* `Canon.DiscsAndFamilies.range_fibreToSlice`
* `Canon.DiscsAndFamilies.rightAnodyne_fibreToActive`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.DiscsAndFamilies

open coherentNerve

variable {n : ℕ} (T : FamilyTuple n) (p : TopologicalSimplex T.simplex.len)

/-- The objects of the cone category of the fibres as discs and families. -/
def fibreObj (o : Option SegalGamma) : SegalGamma ⊕ FamilyTuple n :=
  match o with
  | some X => .inl X
  | none => .inr T

theorem fibreObj_injective : Function.Injective (fibreObj T) := by
  rintro (- | X) (- | Y) h
  · rfl
  · cases h
  · cases h
  · exact congrArg some (Sum.inl.inj h)

/-- The maps of the cone category of the fibres as maps of discs and families. -/
noncomputable def fibreHom {l : ℕ} {X Y : Option SegalGamma}
    (f : DiscConeHom (T.fibreUnion p) X Y l) :
    DiscsAndFamiliesHom n (fibreObj T X) (fibreObj T Y) l :=
  match X, Y, f with
  | _, _, .discs f _ => .discs f
  | _, _, .embedding j => .embedding (FamilyTuple.discsOfEmbedding j)
  | _, _, .apex => .families (𝟙 T)

theorem fibreHom_comap {X Y : Option SegalGamma} {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (f : DiscConeHom (T.fibreUnion p) X Y l) :
    fibreHom T p (f.comap u) = (fibreHom T p f).comap u := by
  cases f with
  | discs f hf => rfl
  | embedding j =>
      exact congrArg DiscsAndFamiliesHom.embedding (FamilyTuple.discsOfEmbedding_comap j u)
  | apex => rfl

theorem fibreHom_id (X : Option SegalGamma) (l : ℕ) :
    fibreHom T p (DiscConeHom.id (T.fibreUnion p) X l) =
      DiscsAndFamiliesHom.id n (fibreObj T X) l := by
  cases X <;> rfl

theorem fibreHom_comp {X Y Z : Option SegalGamma} {l : ℕ}
    (f : DiscConeHom (T.fibreUnion p) X Y l) (g : DiscConeHom (T.fibreUnion p) Y Z l) :
    fibreHom T p (f.comp g) = (fibreHom T p f).comp (fibreHom T p g) := by
  cases f <;> cases g
  · rfl
  · exact congrArg DiscsAndFamiliesHom.embedding (FamilyTuple.discsOfEmbedding_precomp _ _ _)
  · exact congrArg DiscsAndFamiliesHom.embedding (DiscsInMembers.postcomp_id _).symm
  · exact congrArg DiscsAndFamiliesHom.families (Category.id_comp (𝟙 T)).symm

theorem fibreHom_injective {X Y : Option SegalGamma} {l : ℕ} :
    Function.Injective (fibreHom T p (X := X) (Y := Y) (l := l)) := by
  intro f g h
  cases f with
  | discs f hf => cases g with | discs g hg => cases h; rfl
  | embedding j => cases g with
    | embedding j' =>
      exact congrArg _ (FamilyTuple.discsOfEmbedding_injective
          (DiscsAndFamiliesHom.embedding.inj h))
  | apex => cases g; rfl

/-- The cone category of the fibres in discs and families, as a simplicial functor. -/
noncomputable def fibreFunctor :
    EnrichedFunctor SSet.{0} (ForgetEnrichment SSet.{0} (DiscCone (T.fibreUnion p)))
      (ForgetEnrichment SSet.{0} (DiscsAndFamilies n)) where
  obj x := ForgetEnrichment.of SSet.{0}
    (DiscsAndFamilies.of (fibreObj T (ForgetEnrichment.to SSet.{0} x).obj))
  map _ _ :=
    { app := fun _ ↦ ↾fun f ↦ fibreHom T p f
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun f ↦
        fibreHom_comap T p (TopologicalSimplex.map u.unop) f }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    fibreHom_id T p _ _)
  map_comp _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun q ↦
    fibreHom_comp T p q.1 q.2)

theorem isFaithfulOn_fibreFunctor :
    IsFaithfulOn (fibreFunctor T p) (fun _ ↦ True) where
  inj _ _ h := fibreObj_injective T h
  injective _ _ _ := fibreHom_injective T p

/-- The discs over the fibres in the slice over the tuple. -/
noncomputable def fibreToSlice :
    discsOver (T.fibreUnion p) ⟶ SSet.overVertex (tupleVertex T) where
  app _ := ↾fun σ ↦ ⟨(ofFunctor (fibreFunctor T p)).app _ σ.1,
    coherentNerve.vertex_ext (congrArg (fun o ↦ ForgetEnrichment.of SSet.{0}
      (DiscsAndFamilies.of (fibreObj T o))) σ.2.1)⟩
  naturality _ _ _ := rfl

instance : Mono (fibreToSlice T p) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m ↦ (mono_iff_injective _).2 fun σ τ h ↦ ?_
  exact Subtype.ext ((isFaithfulOn_fibreFunctor T p).ofFunctor_injOn (fun _ ↦ trivial)
    (fun _ ↦ trivial) (congrArg Subtype.val h))

theorem ne_none_comp_eqToHom_iff {A B B' : SegalGamma} (φ : A ⟶ B) (e : B = B') (i : Fin A.card) :
    (φ ≫ eqToHom e).toFun i ≠ none ↔ φ.toFun i ≠ none := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

theorem mem_goodAt_iff {A B : DiscsAndFamilies n} (e : point (tupleVertex T) = B)
    {L : SimplexCategoryᵒᵖ} (g : (A ⟶[SSet.{0}] B).obj L) :
    g ∈ ((transportHomotopy T p).goodAt e).obj L ↔
      ∀ g' : DiscsAndFamiliesHom n A.obj (.inr T) L.unop.len, g ≍ g' → IsOver p g' := by
  subst e
  exact ⟨fun h g' hg ↦ eq_of_heq hg ▸ h, fun h ↦ h g HEq.rfl⟩

/-- The discs over the fibres are the active discs over the parameter. -/
theorem range_fibreToSlice :
    SSet.Subcomplex.range (fibreToSlice T p) = activeOver p := by
  refine le_antisymm ?_ ?_
  · rintro m _ ⟨σ, rfl⟩
    have hkey : ∀ {X Y : Option SegalGamma} {l : ℕ} (_ : X.isSome)
        (f : DiscConeHom (T.fibreUnion p) X Y l) (i : Fin (index (fibreObj T X)).card),
        (indexMap (fibreHom T p f)).toFun i ≠ none := by
      intro X Y l hX f
      cases f with
      | discs f hf => exact hf
      | embedding j => exact FamilyTuple.discsOfEmbedding_ne_none j
      | apex => exact absurd hX Bool.false_ne_true
    refine ⟨((activeRetraction _).mem_fixedSlice_iff _).2 fun i ↦ ⟨?_, fun a ↦ ?_⟩,
      fun z w hw hz L q ↦ ?_⟩
    · have h := σ.2.2 i
      show (fibreObj T (DiscCone.vertexObj σ.1 i.castSucc)).isLeft = true
      generalize DiscCone.vertexObj σ.1 i.castSucc = o at h
      cases o with
      | none => exact absurd h Bool.false_ne_true
      | some X => rfl
    · exact (ne_none_comp_eqToHom_iff _ _ a).2 (hkey (σ.2.2 i) _ a)
    · have hgood : ∀ {X Y : Option SegalGamma} (_ : X.isSome) (_ : Y = none)
          (f : DiscConeHom (T.fibreUnion p) X Y L.unop.len)
          (g : DiscsAndFamiliesHom n (fibreObj T X) (.inr T) L.unop.len),
          fibreHom T p f ≍ g → IsOver p g := by
        intro X Y hX hY f g hfg
        subst hY
        cases f with
        | embedding j => exact eq_of_heq hfg ▸ FamilyTuple.discsOfEmbedding_base j
        | apex => exact absurd hX Bool.false_ne_true
      obtain ⟨⟨z⟩⟩ := z
      obtain ⟨⟨w⟩⟩ := w
      obtain rfl : w = Fin.last _ := hw
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hz
      exact (mem_goodAt_iff T p _ _).2 fun g' hg ↦ hgood (σ.2.2 i) σ.2.1 _ g' hg
  · rintro m τ ⟨hτ, hgood⟩
    have hτ' := ((activeRetraction _).mem_fixedSlice_iff τ).1 hτ
    have hlast : objAt τ.1 (coneVertex m) = DiscsAndFamilies.of (.inr T) :=
      (point_eq τ (coneVertex m) rfl).symm
    have hend : ∀ x : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))),
        x.as.down = Fin.last _ → objAt τ.1 x = DiscsAndFamilies.of (.inr T) := by
      rintro ⟨⟨j⟩⟩ hj
      obtain rfl : j = Fin.last _ := hj
      exact hlast
    have hinr : ∀ x : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))),
        fibreObj T none = (objAt τ.1 x).obj → x.as.down = Fin.last _ := by
      intro x hx
      by_contra hne
      obtain ⟨⟨j⟩⟩ := x
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hne
      have := (hτ' i).1
      rw [IsDiscs, ← hx] at this
      exact Bool.false_ne_true this
    obtain ⟨ρ, -, hρ⟩ := (isFaithfulOn_fibreFunctor T p).exists_ofFunctor_eq (τ := τ.1)
      (fun x ↦ by
        obtain ⟨⟨j⟩⟩ := x
        induction j using Fin.lastCases with
        | last => exact ⟨DiscCone.of none, trivial, hlast.symm⟩
        | cast i =>
          obtain ⟨X, hX⟩ := Sum.isLeft_iff.1 (hτ' i).1
          exact ⟨DiscCone.of (some X), trivial, hX.symm⟩)
      fun {X Y x y} L q _ _ eX eY ↦ by
        have hmap := map_comp_arrowToPoint (toGamma n) τ q
        have hfix : x.as.down ≠ Fin.last _ → ∀ a, (arrowToPoint (toGamma n) τ x).toFun a ≠ none :=
          fun hx ↦ by
            obtain ⟨⟨j⟩⟩ := x
            obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hx
            exact (hτ' i).2
        have hgood' := fun (hy : y.as.down = Fin.last _) (hx : x.as.down ≠ Fin.last _) ↦
          hgood x y hy hx L q
        have hid : x = y → (τ.1.map x y).app L q ≍
            DiscsAndFamiliesHom.id n (objAt τ.1 x).obj L.unop.len := by
          rintro rfl
          exact heq_of_eq (map_self_eq_eId τ.1 x L q)
        have key : ∀ {A B : DiscsAndFamilies n} (_ : DiscsAndFamilies.of (fibreObj T X.obj) = A)
            (_ : DiscsAndFamilies.of (fibreObj T Y.obj) = B) (r : (A ⟶[SSet.{0}] B).obj L)
            (φ : index B.obj ⟶ T.index), (∀ a, (x.as.down ≠ Fin.last _ →
              (indexMap r ≫ φ).toFun a ≠ none)) →
            (∀ (hy : y.as.down = Fin.last _) (_ : x.as.down ≠ Fin.last _)
              (e : point (tupleVertex T) = B), r ∈ ((transportHomotopy T p).goodAt e).obj L) →
            (x = y → r ≍ DiscsAndFamiliesHom.id n A.obj L.unop.len) →
            (DiscsAndFamilies.of (.inr T) = A → x.as.down = Fin.last _) →
            (DiscsAndFamilies.of (.inr T) = B → y.as.down = Fin.last _) →
            (x.as.down = Fin.last _ → A = DiscsAndFamilies.of (.inr T)) →
            ∃ f : (X ⟶[SSet.{0}] Y).obj L, homMap (fibreFunctor T p) f ≍ r := by
          rintro A B rfl rfl r φ hr hr' hr'' hA hB hA'
          rcases X with - | X <;> rcases Y with - | Y
          · refine ⟨DiscConeHom.apex, (hr'' ?_).symm⟩
            exact congrArg SimplicialThickening.mk
              (ULift.ext _ _ ((hA rfl).trans (hB rfl).symm))
          · exact nomatch (r : DiscsAndFamiliesHom n (.inr T) (.inl Y) L.unop.len)
          · have hy := hB rfl
            have hx : x.as.down ≠ Fin.last _ := fun hx ↦
              Sum.inl_ne_inr (congrArg DiscsAndFamilies.obj (hA' hx))
            have hg := hr' hy hx rfl
            cases r with
            | embedding d =>
              have hd : ∀ i, d.map.toFun i ≠ none := fun i h ↦
                hr i hx (by show (d.map.toFun i).bind φ.toFun = none; rw [h]; rfl)
              obtain ⟨j, hj⟩ := FamilyTuple.exists_discsOfEmbedding hd hg
              exact ⟨DiscConeHom.embedding j,
                heq_of_eq (congrArg DiscsAndFamiliesHom.embedding hj)⟩
          · have hx : x.as.down ≠ Fin.last _ := fun hx ↦
              Sum.inl_ne_inr (congrArg DiscsAndFamilies.obj (hA' hx))
            cases r with
            | discs f =>
              exact ⟨DiscConeHom.discs f fun i h ↦
                hr i hx (by show (f.map.toFun i).bind φ.toFun = none; rw [h]; rfl), HEq.rfl⟩
        refine key eX eY _ (arrowToPoint (toGamma n) τ y) (fun a hx ↦ ?_)
          (fun hy hx e ↦ hgood' hy hx) hid
          (fun e ↦ hinr x (congrArg DiscsAndFamilies.obj e))
          (fun e ↦ hinr y (congrArg DiscsAndFamilies.obj e)) (hend x)
        exact hmap.symm ▸ hfix hx a
    refine ⟨⟨ρ, ?_, fun i ↦ ?_⟩, Subtype.ext hρ⟩
    · have h : fibreObj T (DiscCone.vertexObj ρ (Fin.last _)) = fibreObj T none :=
        (congrArg (fun s ↦ (objAt s (coneVertex m)).obj) hρ).trans
          (congrArg DiscsAndFamilies.obj hlast)
      exact fibreObj_injective T h
    · have h : fibreObj T (DiscCone.vertexObj ρ i.castSucc) =
          (objAt τ.1 ⟨⟨i.castSucc⟩⟩).obj :=
        congrArg (fun s ↦ (objAt s ⟨⟨i.castSucc⟩⟩).obj) hρ
      have h' := (hτ' i).1
      rw [IsDiscs, ← h] at h'
      revert h'
      generalize DiscCone.vertexObj ρ i.castSucc = o
      cases o with
      | none => exact fun h' ↦ absurd h' Bool.false_ne_true
      | some X => exact fun _ ↦ rfl

theorem fibreToSlice_mem {m : SimplexCategoryᵒᵖ} (σ : (discsOver (T.fibreUnion p)).obj m) :
    (fibreToSlice T p).app m σ ∈ (activeSlice T).obj m :=
  (((range_fibreToSlice T p).le _ ⟨σ, rfl⟩).1)

/-- The discs over the fibres among the active discs. -/
noncomputable def fibreToActive :
    discsOver (T.fibreUnion p) ⟶ (activeSlice T : SSet.{0}) :=
  Subfunctor.lift (fibreToSlice T p) (by
    rintro m - ⟨σ, rfl⟩
    exact fibreToSlice_mem T p σ)

/-- The discs over the fibres are right anodyne in the active discs. -/
theorem rightAnodyne_fibreToActive : SSet.rightAnodyne (fibreToActive T p) := by
  let e : discsOver (T.fibreUnion p) ⟶ (activeOver p : SSet.{0}) :=
    Subfunctor.lift (fibreToSlice T p) (range_fibreToSlice T p).le
  have : IsIso e := by
    have : ∀ m, IsIso (e.app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun σ σ' h ↦ (mono_iff_injective ((fibreToSlice T p).app m)).1 inferInstance
        (congrArg Subtype.val h),
      fun ⟨τ, hτ⟩ ↦ by
        obtain ⟨σ, hσ⟩ := (range_fibreToSlice T p).ge _ hτ
        exact ⟨σ, Subtype.ext hσ⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact (SSet.rightAnodyne.cancel_left_of_respectsIso e _).2 (rightAnodyne_activeOver p)

end Canon.DiscsAndFamilies
