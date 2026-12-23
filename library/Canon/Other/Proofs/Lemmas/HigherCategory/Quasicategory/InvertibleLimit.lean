import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Opposite
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHornDual
import Mathlib.CategoryTheory.Join.Basic

/-!
# Limits of diagrams of equivalences over contractible indices

Let `E` have a weakly contractible nerve. A map into a quasicategory on the chains of `[k] ⋆ E`
missing an object of `[k]` which sends the legs, the edges within `E` and from the last object of
`[k]` into `E`, to equivalences extends to the whole nerve, legs going to equivalences: for `k = 0`
the diagram on `E` has a cone with invertible legs, for `k > 0` such a cone is a limit. In the
opposite category the legs are vertical arrows, so this is an extension along vertical data.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.10.

## Main definitions

* `Canon.InertLimit.missingChains`, `Canon.InertLimit.IsLeg`

## Main results

* `Canon.InertLimit.exists_extension_map`
-/

open CategoryTheory Limits Opposite Simplicial
open scoped CategoryTheory.Join

universe u

namespace Canon.InertLimit

variable {k : ℕ} {E : Type} [SmallCategory E]

variable (k E) in
/-- The chains missing an object of the chain. -/
def missingChains : (nerve (Fin (k + 1) ⋆ E)).Subcomplex where
  obj m := {y | ∃ i : Fin (k + 1), ∀ j,
    (y : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len).obj j ≠ .left i}
  map _ _ := fun ⟨i, hi⟩ ↦ ⟨i, fun _ ↦ hi _⟩

/-- An edge into the second part, from it or from the last object of the chain. -/
def IsLeg (e : (nerve (Fin (k + 1) ⋆ E)) _⦋1⦌) : Prop :=
  ∃ U, (e : ComposableArrows (Fin (k + 1) ⋆ E) 1).obj 1 = .right U ∧
    ((e : ComposableArrows (Fin (k + 1) ⋆ E) 1).obj 0 = .left (Fin.last k) ∨
      ∃ V, (e : ComposableArrows (Fin (k + 1) ⋆ E) 1).obj 0 = .right V)

/-- The legs, in the opposite category. -/
def reversedLegs : MorphismProperty (Fin (k + 1) ⋆ E)ᵒᵖ := fun x y _ ↦
  ∃ U, x.unop = .right U ∧ (y.unop = .left (Fin.last k) ∨ ∃ V, y.unop = .right V)

instance (U : E) : Subsingleton ((Join.left (Fin.last k) : Fin (k + 1) ⋆ E) ⟶ Join.right U) :=
  ⟨fun f g ↦ by cases f; cases g; rfl⟩

/-- Of the objects other than the last of the chain, those which map to it in the opposite
category are those of the second part. -/
theorem exists_eq_right_of_hom {d : (Fin (k + 1) ⋆ E)ᵒᵖ} (hd : d.unop ≠ .left (Fin.last k))
    (f : d ⟶ op (.left (Fin.last k))) : ∃ U, d = op (.right U) := by
  obtain ⟨d⟩ := d
  rcases d with i | U
  · refine absurd (congrArg Join.left (le_antisymm (Fin.le_last i) ?_)) hd
    exact leOfHom ((Join.inclLeftFullyFaithful (Fin (k + 1)) E).preimage
      (X := Fin.last k) (Y := i) f.unop)
  · exact ⟨U, rfl⟩

/-- In a full subcategory of the opposite category holding the second part, the legs are vertical
data for the objects other than the last of the chain. -/
theorem isVerticalData_reversedLegs (hE : IsWeakEquivalence (terminal.from (nerve E)))
    {D₁ D₂ : Type} [SmallCategory D₁] [SmallCategory D₂] (j : D₁ ⥤ D₂) [j.Full] [j.Faithful]
    (ι : D₂ ⥤ (Fin (k + 1) ⋆ E)ᵒᵖ) [ι.Full] [ι.Faithful]
    (hj : ∀ d, d ∈ Set.range j.obj ↔ (ι.obj d).unop ≠ .left (Fin.last k))
    (hι : ∀ U, ∃ d, ι.obj d = op (.right U)) :
    NerveSection.IsVerticalData j ((reversedLegs (k := k) (E := E)).inverseImage ι) := by
  have hmem : ∀ d, d ∉ Set.range j.obj → ι.obj d = op (.left (Fin.last k)) := fun d hd ↦
    unop_injective (not_not.1 fun h ↦ hd ((hj d).2 h))
  have hright : ∀ d, d ∉ Set.range j.obj → ∀ x : CostructuredArrow j d,
      ∃ U, ι.obj (j.obj x.left) = op (.right U) := fun d hd x ↦
    exists_eq_right_of_hom ((hj _).1 ⟨x.left, rfl⟩) (ι.map x.hom ≫ eqToHom (hmem d hd))
  have hall : ∀ d, d ∉ Set.range j.obj → ∀ x : CostructuredArrow j d,
      NerveSection.vertical j ((reversedLegs (k := k) (E := E)).inverseImage ι) d x :=
    fun d hd x ↦ by
      obtain ⟨U, hU⟩ := hright d hd x
      exact ⟨U, congrArg unop hU, Or.inl (congrArg unop (hmem d hd))⟩
  refine ⟨fun {x y} f ⟨U, hU, _⟩ ↦ (hj x).2 (by rw [hU]; exact fun h ↦ by cases h),
    fun d hd ↦ ?_, fun d hd x ↦ ?_, fun d hd x y f ↦ ?_⟩
  · let P : ObjectProperty (Fin (k + 1) ⋆ E)ᵒᵖ := fun z ↦ ∃ U, z = op (.right U)
    let V := NerveSection.vertical j ((reversedLegs (k := k) (E := E)).inverseImage ι) d
    let Θ₀ : V.FullSubcategory ⥤ (Fin (k + 1) ⋆ E)ᵒᵖ :=
      V.ι ⋙ CostructuredArrow.proj j d ⋙ j ⋙ ι
    have hsub : ∀ x : CostructuredArrow j d,
        Subsingleton (j.obj x.left ⟶ d) := fun x ↦ ⟨fun a b ↦ ι.map_injective (by
      obtain ⟨U, hU⟩ := hright d hd x
      have : Subsingleton (ι.obj (j.obj x.left) ⟶ ι.obj d) := by
        rw [hU, hmem d hd]
        exact ⟨fun a b ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
      exact Subsingleton.elim _ _)⟩
    have hP : ∀ x, P (Θ₀.obj x) := fun x ↦ hright d hd x.obj
    let Θ : V.FullSubcategory ⥤ P.FullSubcategory := P.lift Θ₀ hP
    have : Θ.Faithful := ⟨fun {x y a b} h ↦ ObjectProperty.hom_ext _
      (CostructuredArrow.hom_ext _ _ (j.map_injective (ι.map_injective
        (show Θ₀.map a = Θ₀.map b from congrArg (fun q ↦ q.hom) h))))⟩
    have : Θ.Full := ⟨fun {x y} a ↦ ⟨ObjectProperty.homMk (CostructuredArrow.homMk
        (j.preimage (ι.preimage a.hom)) ((hsub x.obj).elim _ _)), ObjectProperty.hom_ext _ (by
      show ι.map (j.map (j.preimage (ι.preimage a.hom))) = a.hom
      rw [j.map_preimage, ι.map_preimage])⟩⟩
    have : Θ.EssSurj := ⟨fun ⟨z, U, hU⟩ ↦ by
      subst hU
      obtain ⟨d₂, hd₂⟩ := hι U
      obtain ⟨d₁, rfl⟩ := (hj d₂).2 (by rw [hd₂]; exact fun h ↦ by cases h)
      let x : CostructuredArrow j d := CostructuredArrow.mk (Y := d₁)
        (ι.preimage (eqToHom hd₂ ≫ (Join.edge (Fin.last k) U).op ≫ eqToHom (hmem d hd).symm))
      exact ⟨⟨x, hall d hd x⟩, ⟨P.isoMk (eqToIso hd₂)⟩⟩⟩
    have : Θ.IsEquivalence := { }
    let R : Eᵒᵖ ⥤ P.FullSubcategory :=
      P.lift (Join.inclRight (Fin (k + 1)) E).op fun U ↦ ⟨U.unop, rfl⟩
    have : (Join.inclRight (Fin (k + 1)) E).Full :=
      (Join.inclRightFullyFaithful _ _).full
    have : (Join.inclRight (Fin (k + 1)) E).Faithful :=
      (Join.inclRightFullyFaithful _ _).faithful
    have : R.Full := Functor.Full.of_comp_faithful_iso (P.liftCompιIso _ _)
    have : R.Faithful := Functor.Faithful.of_comp_iso (P.liftCompιIso _ _)
    have : R.EssSurj := ⟨fun ⟨z, U, hU⟩ ↦ ⟨op U, ⟨P.isoMk (eqToIso hU.symm)⟩⟩⟩
    have : R.IsEquivalence := { }
    exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence Θ
      (isWeakEquivalence_terminalFrom_nerve_of_isEquivalence R.asEquivalence.inverse
        (isWeakEquivalence_terminalFrom_nerve_op hE))
  · let V := NerveSection.vertical j ((reversedLegs (k := k) (E := E)).inverseImage ι) d
    have : V.ι.EssSurj := ⟨fun z ↦ ⟨⟨z, hall d hd z⟩, ⟨Iso.refl _⟩⟩⟩
    have : V.ι.IsEquivalence := { }
    exact isWeakEquivalence_nerve_structuredArrow_of_isEquivalence V.ι x
  · obtain ⟨U, hU⟩ := hright d hd x.obj
    obtain ⟨V, hV⟩ := hright d hd y.obj
    exact ⟨U, congrArg unop hU, Or.inr ⟨V, congrArg unop hV⟩⟩

/-- A map into a quasicategory on the chains missing an object of the chain which sends the legs to
equivalences extends to all chains, legs going to equivalences. -/
theorem exists_extension_map (hE : IsWeakEquivalence (terminal.from (nerve E))) {A : SSet.{u}}
    [SSet.Quasicategory A]
    (g : ∀ {m : SimplexCategoryᵒᵖ}, (missingChains k E : SSet.{0}).obj m → A.obj m)
    (hg : ∀ {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m') (x : (missingChains k E : SSet.{0}).obj m),
      g ((missingChains k E : SSet.{0}).map a x) = A.map a (g x))
    (hl : ∀ e : (missingChains k E : SSet.{0}) _⦋1⦌, IsLeg e.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (g e))) :
    ∃ g' : ∀ {m : SimplexCategoryᵒᵖ}, (nerve (Fin (k + 1) ⋆ E)).obj m → A.obj m,
      (∀ {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m') (x : (nerve (Fin (k + 1) ⋆ E)).obj m),
        g' ((nerve (Fin (k + 1) ⋆ E)).map a x) = A.map a (g' x)) ∧
      (∀ {m : SimplexCategoryᵒᵖ} (x : (missingChains k E : SSet.{0}).obj m), g' x.1 = g x) ∧
      ∀ e, IsLeg e → SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (g' e)) := by
  let J := Fin (k + 1) ⋆ E
  let R : Fin (k + 1) → ObjectProperty Jᵒᵖ := fun i d ↦ d.unop ≠ .left i
  let j := (R (Fin.last k)).ι
  let G : Jᵒᵖ ⥤ Discrete PUnit.{1} := (Functor.const _).obj ⟨⟨⟩⟩
  let F : Discrete PUnit.{1} ⥤ SSet.{u} := (Functor.const _).obj A.op
  let S : (nerve Jᵒᵖ).Subcomplex := SSet.Subcomplex.range (nerveMap j) ⊔
    ⨆ i, SSet.Subcomplex.range (nerveMap (R i).ι)
  have hmem : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve Jᵒᵖ).obj m), x ∈ S.obj m ↔
      (reverseChain x : (nerve J).obj m) ∈ (missingChains k E).obj m := fun {m} x ↦ by
    simp only [S, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union, Set.mem_iUnion,
      j, NerveSection.mem_range_nerveMap_ι]
    refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ Or.inr ⟨i, fun l ↦ ?_⟩⟩
    · obtain ⟨i, hi⟩ : ∃ i, ∀ l, R i ((x : ComposableArrows Jᵒᵖ m.unop.len).obj l) :=
        h.elim (fun h ↦ ⟨_, h⟩) id
      exact ⟨i, fun l ↦ hi l.rev⟩
    · have := hi l.rev
      rwa [show (reverseChain (x : ComposableArrows Jᵒᵖ m.unop.len)).obj l.rev =
        (x.obj l).unop from congrArg (fun a ↦ (x.obj a).unop) (Fin.rev_rev l)] at this
  let s : NerveSection (S.ι ≫ nerveMap G) F :=
    { app := fun {m} x ↦ SSet.opObjEquiv.symm
        (g ⟨(reverseChain x.1 : (nerve J).obj m), (hmem x.1).1 x.2⟩)
      compat := fun {m m'} a x ↦ by
        show SSet.opObjEquiv.symm (g _) = A.op.map a (SSet.opObjEquiv.symm (g _))
        refine Eq.trans ?_ (SSet.op_map A a _).symm
        exact congrArg SSet.opObjEquiv.symm
          ((congrArg g (Subtype.ext (reverseChain_map a x.1))).trans
            (hg (SimplexCategory.rev.map a.unop).op ⟨_, (hmem x.1).1 x.2⟩)) }
  have key : ∀ {a b : J} {U : E}, a = .right U → (b = .left (Fin.last k) ∨ ∃ V, b = .right V) →
      ∀ (e : (nerve J) _⦋1⦌), (e : ComposableArrows J 1).obj 1 = a →
        (e : ComposableArrows J 1).obj 0 = b → IsLeg e := fun {a b U} ha hb e h₁ h₀ ↦
    ⟨U, h₁.trans ha, hb.imp h₀.trans fun ⟨V, hV⟩ ↦ ⟨V, h₀.trans hV⟩⟩
  have hs : NerveSection.InvertsArrows reversedLegs S.ι s := fun e ⟨U, hU, hV⟩ ↦
    SSet.isEquivalenceEdge_op (hl ⟨_, (hmem e.1).1 e.2⟩
      (key hU hV _ rfl rfl))
  have hrange : ∀ d : Jᵒᵖ, d ∈ Set.range j.obj ↔ d.unop ≠ .left (Fin.last k) := fun d ↦
    ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun h ↦ ⟨⟨d, h⟩, rfl⟩⟩
  have hV : NerveSection.IsVerticalData j (reversedLegs (k := k) (E := E)) :=
    isVerticalData_reversedLegs hE j (𝟭 Jᵒᵖ) hrange fun U ↦ ⟨_, rfl⟩
  obtain ⟨t, ht, hts⟩ := NerveSection.exists_extension_of_isVerticalData
    (fun _ ↦ inferInstanceAs (SSet.Quasicategory A.op)) (j := j)
    (fun a b h ↦ ObjectProperty.FullSubcategory.ext h) hV R (fun a _ P hP ↦ by
      have : (P.lift ((P.inverseImage j).ι ⋙ j) fun x ↦ x.property).Full :=
        Functor.Full.of_comp_faithful_iso (P.liftCompιIso _ _)
      have : (P.lift ((P.inverseImage j).ι ⋙ j) fun x ↦ x.property).Faithful :=
        Functor.Faithful.of_comp_iso (P.liftCompιIso _ _)
      refine isVerticalData_reversedLegs hE _ P.ι (fun d ↦ ⟨?_, fun h ↦ ?_⟩) fun U ↦ ?_
      · rintro ⟨x, rfl⟩
        exact x.obj.property
      · exact ⟨⟨⟨d.obj, h⟩, d.property⟩, rfl⟩
      · exact ⟨⟨op (.right U), (hP _).2 fun _ _ h ↦ by cases h⟩, rfl⟩) s hs
  have hts' : ∀ {m} (x : (S : SSet).obj m), t.app x.1 = s.app x := fun x ↦
    congrArg (fun v : NerveSection (S.ι ≫ nerveMap G) F ↦ v.app x) hts
  refine ⟨fun {m} x ↦ SSet.opObjEquiv (t.app (m := m) (opChain x : (nerve Jᵒᵖ).obj m)),
    fun {m m'} a x ↦ ?_, fun {m} x ↦ ?_, fun e ⟨U, hU, hV⟩ ↦ ?_⟩
  · refine (congrArg (fun z ↦ SSet.opObjEquiv (t.app (m := m') z)) (opChain_map a x)).trans ?_
    refine (congrArg SSet.opObjEquiv
      (t.compat (SimplexCategory.rev.map a.unop).op (opChain x))).trans ?_
    refine (congrArg SSet.opObjEquiv (SSet.op_map A _ _)).trans ?_
    refine congrArg (fun q ↦ A.map (Quiver.Hom.op q) (SSet.opObjEquiv (t.app (opChain x)))) ?_
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
      (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev i))))
  · have hx : (opChain (x.1 : ComposableArrows J m.unop.len) : (nerve Jᵒᵖ).obj m) ∈ S.obj m :=
      (hmem _).2 ((reverseChain_opChain (x.1 : ComposableArrows J m.unop.len)).symm ▸ x.2)
    refine (congrArg SSet.opObjEquiv (hts' ⟨_, hx⟩)).trans ?_
    exact congrArg g (Subtype.ext (reverseChain_opChain (x.1 : ComposableArrows J m.unop.len)))
  · have h := ht (opChain (e : ComposableArrows J 1) : (nerve Jᵒᵖ) _⦋1⦌) ⟨U, hU, hV⟩
    have h' := (SSet.isEquivalenceEdge_op h).map fun I ↦
      I.map (SSet.opFunctorCompOpFunctorIso.hom.app A)
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.map _ _) ?_ h'
    rfl

end Canon.InertLimit
