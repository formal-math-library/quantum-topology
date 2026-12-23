import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ConeSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.OpenTupleUnion
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceTriangle

/-!
# Parts of an open subset

Among discs and open subsets the inclusion of an open subset into a larger one can be cancelled,
and a family of discs factors through it exactly when the discs lie in the smaller one. So the
smaller open subsets cut out subcomplexes of the discs over the larger one.

## Main definitions

* `Canon.DiscsAndOpens.openPart`
* `Canon.DiscsAndOpens.landedDiscs`

See more: Lurie, *Higher algebra*, Section 5.4.5.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial TopologicalSpace
open Canon.coherentNerve (Sub compAt constAt)

universe u

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {U V W : Opens M.carrier}

/-- The discs of a map in the cone over an open subset lie in a smaller one. -/
def DiscConeHom.LandsIn (W : Opens M.carrier) {X Y : Option SegalGamma} {l : ℕ}
    (f : DiscConeHom (M.restrictOpen U) X Y l) : Prop :=
  match f with
  | .discs _ _ => True
  | .embedding j => ∀ i x s, (j.toFun i x s).1 ∈ M.openPoints W
  | .apex => True

namespace DiscsAndOpens

/-- Equal families of discs in opens have equal discs. -/
theorem disc_congr {X : SegalGamma} {T : OpenTuple M.carrier} {l : ℕ}
    {d d' : DiscsInOpens M X T l} (e : d = d') (i : Fin X.card) (hd : d.map.toFun i ≠ none)
    (hd' : d'.map.toFun i ≠ none) : d.disc i hd = d'.disc i hd' := by
  subst e
  rfl

theorem comp_oneHom_ne_none (h : W ≤ U) {X : SegalGamma} (m : X ⟶ (OpenTuple.one W).index)
    {i : Fin X.card} (hi : m.toFun i ≠ none) :
    (m ≫ (OpenTuple.oneHom h).1).toFun i ≠ none := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hi
  show (m.toFun i).bind _ ≠ none
  rw [hj]
  exact Option.some_ne_none _

/-- Composition with the inclusion of an open subset into a larger one can be cancelled. -/
theorem comp_opens_oneHom_injective (h : W ≤ U) {X : SegalGamma ⊕ OpenTuple M.carrier} {l : ℕ} :
    Function.Injective fun f : DiscsAndOpensHom M X (.inr (OpenTuple.one W)) l ↦
      f.comp (.opens (OpenTuple.oneHom h)) := by
  intro f g e
  cases f with
  | embedding d =>
    cases g with
    | embedding d' =>
      have e' := DiscsAndOpensHom.embedding.inj e
      refine congrArg DiscsAndOpensHom.embedding (DiscsInOpens.ext
        ((Category.comp_id d.map).symm.trans
          ((congrArg DiscsInOpens.map e').trans (Category.comp_id d'.map))) fun i h₁ h₂ ↦ ?_)
      exact disc_congr e' i (comp_oneHom_ne_none h _ h₁) (comp_oneHom_ne_none h _ h₂)
  | opens φ =>
    cases g with
    | opens ψ =>
      refine congrArg DiscsAndOpensHom.opens (Subtype.ext ?_)
      exact (Category.comp_id φ.1).symm.trans
        ((congrArg Subtype.val (DiscsAndOpensHom.opens.inj e)).trans (Category.comp_id ψ.1))

/-- A smaller open subset as a part of an open subset. -/
noncomputable def openPart (h : W ≤ U) : Sub (coherentNerve.point (openVertex M U)) where
  obj := DiscsAndOpens.of (.inr (OpenTuple.one W))
  hom := DiscsAndOpensHom.opens (OpenTuple.oneHom h)
  injective _ _ := comp_opens_oneHom_injective h

/-- Inclusions of smaller open subsets factor through larger ones. -/
theorem exists_compAt_openPart (h : W ≤ V) (h' : V ≤ U) :
    ∃ φ : ((openPart (h.trans h')).obj ⟶[SSet.{0}] (openPart h').obj).obj (op ⦋0⦌),
      compAt φ (openPart h').hom = (openPart (h.trans h')).hom :=
  ⟨DiscsAndOpensHom.opens (OpenTuple.oneHom h),
    congrArg DiscsAndOpensHom.opens (OpenTuple.oneHom_comp h h')⟩

/-- The discs in an open subset which lie in a smaller one. -/
noncomputable def landedDiscs (h : W ≤ U) : (discsOver (M.restrictOpen U)).Subcomplex :=
  (coherentNerve.landing (openPart h)).preimage (discsToSlice M U)

theorem landedDiscs_mono (h : W ≤ V) (h' : V ≤ U) :
    landedDiscs (h.trans h') ≤ landedDiscs h' :=
  fun _ _ hx ↦ coherentNerve.landing_le (exists_compAt_openPart h h') _ hx

/-- A map in the cone factors through a smaller open subset exactly when its discs lie in it. -/
theorem exists_comp_opens_iff (h : W ≤ U) {o : Option SegalGamma} {l : ℕ}
    (f : DiscConeHom (M.restrictOpen U) o none l) (ho : o.isSome) :
    (∃ ψ : DiscsAndOpensHom M (ofConeObj U o) (.inr (OpenTuple.one W)) l,
        ψ.comp (.opens (OpenTuple.oneHom h)) = ofConeHom f) ↔
      f.LandsIn W := by
  cases f with
  | apex => simp at ho
  | embedding j =>
    rename_i X
    constructor
    · rintro ⟨ψ, hψ⟩
      show ∀ i x s, (j.toFun i x s).1 ∈ M.openPoints W
      intro i x s
      change DiscsAndOpensHom M (.inl X) _ _ at ψ
      cases ψ with
      | embedding d =>
        have e : d.postcomp (OpenTuple.oneHom h) = DiscsInOpens.ofEmbedding j :=
          DiscsAndOpensHom.embedding.inj hψ
        have hm : d.map = SegalGamma.sumMap X.card :=
          (Category.comp_id d.map).symm.trans (congrArg DiscsInOpens.map e)
        have hd : d.map.toFun i ≠ none := by rw [hm]; exact Option.some_ne_none _
        have hi := d.inside i hd (show Fin (SegalGamma.mk 1).card from 0) (by rw [hm]; rfl) x s
        rw [show d.disc i hd = j.includeOne i from
          disc_congr e i (comp_oneHom_ne_none h _ hd) (Option.some_ne_none _)] at hi
        exact ⟨_, hi, rfl⟩
    · intro (hj : ∀ i x s, (j.toFun i x s).1 ∈ M.openPoints W)
      refine ⟨DiscsAndOpensHom.embedding
        { DiscsInOpens.ofEmbedding j with
          map := SegalGamma.sumMap X.card
          inside := fun i _ _ _ x s ↦ by
            obtain ⟨p, hp, he⟩ := hj i x s
            show (j.includeOne i).toFun 0 x s ∈ W
            rw [show (j.includeOne i).toFun 0 x s = p from Subtype.ext he.symm]
            exact hp
          disjoint := (DiscsInOpens.ofEmbedding j).disjoint }, ?_⟩
      refine congrArg DiscsAndOpensHom.embedding ?_
      exact DiscsInOpens.ext (Category.comp_id _) fun i _ _ ↦ rfl

theorem exists_compAt_openPart_ofEq_iff (h : W ≤ U) {o o' : Option SegalGamma}
    {L : SimplexCategoryᵒᵖ} (ho' : o' = none)
    (e : coherentNerve.point (openVertex M U) =
      (DiscsAndOpens.of (ofConeObj U o') : DiscsAndOpens M))
    (f : DiscConeHom (M.restrictOpen U) o o' L.unop.len) (ho : o.isSome) :
    (∃ ψ : ((DiscsAndOpens.of (ofConeObj U o) : DiscsAndOpens M) ⟶[SSet.{0}]
        ((openPart h).ofEq e).obj).obj L,
        compAt ψ (constAt ((openPart h).ofEq e).hom L) = ofConeHom f) ↔ f.LandsIn W := by
  subst ho'
  exact exists_comp_opens_iff h f ho

/-- A simplex of discs in an open subset lies in a smaller one exactly when the discs of all its
maps to the open subset do. -/
theorem mem_landedDiscs_iff (h : W ≤ U) {m : SimplexCategoryᵒᵖ}
    (σ : (discsOver (M.restrictOpen U)).obj m) :
    σ ∈ (landedDiscs h).obj m ↔
      ∀ (z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))))
        (_ : w.as.down = Fin.last _) (_ : z.as.down ≠ Fin.last _) (L : SimplexCategoryᵒᵖ)
        (p : (CategoryTheory.nerve (z ⟶ w)).obj L),
        DiscConeHom.LandsIn W
          (show DiscConeHom (M.restrictOpen U) (DiscCone.vertexObj σ.1 z.as.down)
            (DiscCone.vertexObj σ.1 w.as.down) L.unop.len from (σ.1.map z w).app L p) := by
  have hz' : ∀ z : Fin (m.unop.len + 1 + 1), z ≠ Fin.last _ →
      (DiscCone.vertexObj σ.1 z).isSome := fun z hz ↦ by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hz
    exact σ.2.2 i
  have hw' : ∀ w : Fin (m.unop.len + 1 + 1), w = Fin.last _ →
      DiscCone.vertexObj σ.1 w = none := by
    rintro w rfl
    exact σ.2.1
  refine ⟨fun hσ z w hw hz L p ↦ ?_, fun hσ z w e hw hz L p ↦ ?_⟩
  · exact (exists_compAt_openPart_ofEq_iff h (hw' _ hw) _ _ (hz' _ hz)).1
      (hσ z w (coherentNerve.point_eq ((discsToSlice M U).app m σ) w hw) hw hz L p)
  · exact (exists_compAt_openPart_ofEq_iff h (hw' _ hw) e _ (hz' _ hz)).2 (hσ z w hw hz L p)

variable {J : Type} [SmallCategory J] (W : J ⥤ Opens M.carrier) (hW : ∀ j, W.obj j ≤ U)

/-- The discs lying in the members of a diagram of open subsets, at the vertices of its index. -/
noncomputable def landedFamily
    (t : (SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J)) _⦋0⦌) :
    (SSet.uliftFunctor.{u, 0}.obj (discsOver (M.restrictOpen U))).Subcomplex where
  obj m := {x | x.down ∈ (landedDiscs (hW (t.down.obj 0))).obj m}
  map g _ hx := (landedDiscs _).map g hx

theorem landedFamily_le (e : (SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J)) _⦋1⦌) :
    landedFamily W hW ((SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J)).δ 1 e) ≤
      landedFamily W hW ((SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J)).δ 0 e) :=
  fun m _ hx ↦ landedDiscs_mono (W.map e.down.hom).le (hW _) m hx

end DiscsAndOpens

end Canon
