import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveInsertion
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.CategoryTheory.Category.ULift

/-!
# Extending maps from subcomplexes of nerves into quasicategories

A map into a quasicategory extends over the chains which pair by insertion, and compatible maps on
several subcomplexes glue to their union.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.NerveExtension

variable {C : Type} [SmallCategory C]

/-- A chain in the small copy of a category, as a chain in the category. -/
abbrev down {k : ℕ} (x : ComposableArrows (AsSmall.{u} C) k) : ComposableArrows C k :=
  x ⋙ AsSmall.down

/-- The subcomplex of the nerve of the small copy. -/
def smallCopy (S : (nerve C).Subcomplex) : (nerve (AsSmall.{u} C) : SSet.{u}).Subcomplex where
  obj m := {x | (show ComposableArrows C m.unop.len from
    (show ComposableArrows (AsSmall.{u} C) m.unop.len from x) ⋙ AsSmall.down) ∈ S.obj m}
  map g _ hx := S.map g hx

variable {Bot : C → Prop} {T : C → C → Prop} {S : (nerve C).Subcomplex}

theorem isReflection_down {T : C → C → Prop} {w y L : AsSmall.{u} C} {η : y ⟶ L}
    (h : NerveInsertion.IsReflection (fun w z ↦ T (AsSmall.down.obj w) (AsSmall.down.obj z)) w η) :
    NerveInsertion.IsReflection T (AsSmall.down.obj w) (AsSmall.down.map η) := by
  refine ⟨h.1, fun z hz ↦ ?_⟩
  obtain ⟨hinj, hsurj⟩ := h.2 ⟨z⟩ (hz.imp id fun e ↦ ULift.ext _ _ e)
  exact ⟨fun g g' e ↦ congrArg ULift.down (@hinj ⟨g⟩ ⟨g'⟩ (ULift.ext _ _ e)),
    fun a ↦ (hsurj ⟨a⟩).elim fun g hg ↦ ⟨g.down, congrArg ULift.down hg⟩⟩

theorem data_smallCopy (hD : NerveInsertion.Data Bot T S) :
    NerveInsertion.Data (C := AsSmall.{u} C) (fun z ↦ Bot (AsSmall.down.obj z))
      (fun w z ↦ T (AsSmall.down.obj w) (AsSmall.down.obj z))
      (smallCopy S) where
  bot_of_hom f h := hD.bot_of_hom f.down h
  not_bot h := hD.not_bot h
  exists_reflection {y w} hw hy hT f := by
    obtain ⟨L, η, hL, hη⟩ := hD.exists_reflection hw hy hT f.down
    refine ⟨⟨L⟩, ⟨η⟩, hL, fun z hz ↦ ?_⟩
    obtain ⟨hinj, hsurj⟩ := hη (AsSmall.down.obj z) (hz.imp id (congrArg ULift.down))
    exact ⟨fun g g' h ↦ ULift.down_injective (hinj (congrArg ULift.down h)),
      fun a ↦ (hsurj a.down).elim fun g hg ↦ ⟨⟨g⟩, congrArg ULift.up hg⟩⟩
  exists_vertex k x hx := hD.exists_vertex k (down x) hx
  omit_notMem k x p b hx hp hT hr := hD.omit_notMem k (down x) p b hx
    ⟨hp.lt, hp.bot, hp.not_bot, hp.not_mem, hp.mem⟩ hT (isReflection_down hr)

/-- A map into a quasicategory extends over the chains which pair by insertion. -/
theorem exists_extension (hD : NerveInsertion.Data Bot T S) {X : SSet.{u}} [SSet.Quasicategory X]
    (f : SSet.uliftFunctor.{u, 0}.obj (S : SSet.{0}) ⟶ X) :
    ∃ g : SSet.uliftFunctor.{u, 0}.obj (nerve C) ⟶ X,
      SSet.uliftFunctor.{u, 0}.map S.ι ≫ g = f := by
  let f' : (smallCopy.{u} S : SSet.{u}) ⟶ X :=
    { app := fun m ↦ ↾fun x ↦ f.app m ⟨⟨_, x.2⟩⟩
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        NatTrans.naturality_apply f g ⟨⟨_, x.2⟩⟩ }
  have := NerveInsertion.innerAnodyneExtensions_ι (data_smallCopy.{u} hD) _
    (SSet.mem_innerFibrations (Limits.terminal.from X))
  have sq : CommSq f' (smallCopy.{u} S).ι (Limits.terminal.from X) (Limits.terminal.from _) :=
    ⟨Limits.terminal.hom_ext _ _⟩
  refine ⟨{ app := fun m ↦ ↾fun x ↦ sq.lift.app m
              (show ComposableArrows (AsSmall.{u} C) m.unop.len from
                (show ComposableArrows C m.unop.len from x.down) ⋙ AsSmall.up)
            naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦
              NatTrans.naturality_apply sq.lift g
                (show ComposableArrows (AsSmall.{u} C) m.unop.len from
                  (show ComposableArrows C m.unop.len from x.down) ⋙ AsSmall.up) }, ?_⟩
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact ConcreteCategory.congr_hom (congrArg (fun h ↦ NatTrans.app h m) sq.fac_left)
    (⟨(show ComposableArrows (AsSmall.{u} C) m.unop.len from
      (show ComposableArrows C m.unop.len from x.down.1) ⋙ AsSmall.up), x.down.2⟩ :
      (smallCopy.{u} S : SSet.{u}).obj m)

/-- Compatible values on subcomplexes glue to a map on their union. -/
theorem exists_glue {K : SSet.{0}} {X : SSet.{u}} {ι : Type} (S : ι → K.Subcomplex)
    (v : ∀ (i : ι) (m : SimplexCategoryᵒᵖ) (x : K.obj m), x ∈ (S i).obj m → X.obj m)
    (hv : ∀ i {m m'} (g : m ⟶ m') x hx,
      v i m' (K.map g x) ((S i).map g hx) = X.map g (v i m x hx))
    (h : ∀ i j m x hi hj, v i m x hi = v j m x hj) :
    ∃ f : SSet.uliftFunctor.{u, 0}.obj ((⨆ i, S i : K.Subcomplex) : SSet.{0}) ⟶ X,
      ∀ i m x (hx : x ∈ (S i).obj m),
        f.app m ⟨⟨x, le_iSup S i m hx⟩⟩ = v i m x hx := by
  have hmem : ∀ {m} (x : ((⨆ i, S i : K.Subcomplex) : SSet.{0}).obj m),
      ∃ i, x.1 ∈ (S i).obj m := fun x ↦ by simpa using x.2
  refine ⟨{ app := fun m ↦ ↾fun x ↦ v (hmem x.down).choose m x.down.1 (hmem x.down).choose_spec
            naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_ },
    fun i m x hx ↦ h _ _ _ _ _ _⟩
  exact (h _ (hmem x.down).choose _ _ _ ((S _).map g (hmem x.down).choose_spec)).trans
    (hv _ g _ _)

end Canon.NerveExtension
