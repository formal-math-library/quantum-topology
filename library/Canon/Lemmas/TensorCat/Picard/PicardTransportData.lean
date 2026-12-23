/-
The braided autoequivalence of a module category with a transport.
-/
import Canon.Lemmas.TensorCat.Picard.AlphaEquivalence
import Canon.Lemmas.TensorCat.Picard.HomTransport
import Canon.Lemmas.TensorCat.Picard.MonodromyTwist
import Canon.TensorCat.Picard.BraidedAutGroup

/-!
# The braided autoequivalence of a module category

A module category `M` whose alpha-induction by the reversed braiding is an equivalence, with a
transport of a linear monoidal autoequivalence `L`, names the braided autoequivalence `∂M`, the
monodromy twist followed by `L`. Over a non-degenerate category the module equivalences up to
isomorphism are the isomorphisms of these autoequivalences.

* `TensorCat.SemisimpleModuleCat.TransportData M`: the data, which an invertible `M` has.
* `TensorCat.SemisimpleModuleCat.TransportData.aut`: the autoequivalence `∂M`.
* `TensorCat.SemisimpleModuleCat.TransportData.Names`: a bimodule functor names a morphism of
  autoequivalences; existence, uniqueness, faithfulness and fullness follow.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]

variable (C) in
/-- The monodromy twist as a braided autoequivalence. -/
def twistAut : BraidedAutGroupoid k C.carrier :=
  ⟨⟨LaxMonoidalFunctor.of (monodromyTwist C.carrier), ⟨inferInstanceAs (IsIso (ε (monodromyTwist C.carrier))),
    fun X Y => inferInstanceAs (IsIso (μ (monodromyTwist C.carrier) X Y))⟩,
    ⟨inferInstanceAs (monodromyTwist C.carrier).Additive,
      inferInstanceAs ((monodromyTwist C.carrier).Linear k)⟩,
    inferInstanceAs (monodromyTwist C.carrier).IsEquivalence, monodromyTwist_braided C.carrier⟩⟩

namespace SemisimpleModuleCat

/-- A transport of a linear monoidal autoequivalence on a module category whose alpha-induction
by the reversed braiding is an equivalence. -/
structure TransportData (M : SemisimpleModuleCat k C) where
  /-- The autoequivalence. -/
  functor : C.carrier ⥤ C.carrier
  [monoidal : functor.Monoidal]
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [isEquivalence : functor.IsEquivalence]
  [isEquivalence_alphaMinus : M.alphaMinus.IsEquivalence]
  /-- The transport. -/
  transport : M.TransportIso functor

namespace TransportData

variable {M N P : SemisimpleModuleCat k C} (d : TransportData M) (d' : TransportData N)

instance : d.functor.Monoidal := d.monoidal

instance : d.functor.Additive := d.additive

instance : d.functor.Linear k := d.linear

instance : d.functor.IsEquivalence := d.isEquivalence

/-- The transported functor as a braided autoequivalence. -/
def functorAut : BraidedAutGroupoid k C.carrier :=
  haveI := d.isEquivalence_alphaMinus
  d.transport.toBraidedAut

/-- The braided autoequivalence of the module category: the twist, then the functor. -/
def aut : BraidedAutGroupoid k C.carrier :=
  d.functorAut ⊗ twistAut C

variable {d d'}

/-- A morphism of the twisted functors, without the twist. -/
def untwist (f : d.aut ⟶ d'.aut) : d.functor ⟶ d'.functor where
  app := (natTrans f).app
  naturality {_ _} g := (natTrans f).naturality g

instance (f : d.aut ⟶ d'.aut) : IsIso (untwist f) :=
  have (x : C.carrier) : IsIso ((untwist f).app x) :=
    inferInstanceAs (IsIso ((natTrans f).app x))
  NatIso.isIso_of_isIso_app _

/-- Without the twist it is still monoidal. -/
instance (f : d.aut ⟶ d'.aut) : NatTrans.IsMonoidal (untwist f) := by
  have : NatTrans.IsMonoidal (natTrans f) := f.iso.hom.hom.isMonoidal
  refine ⟨?_, fun x y => ?_⟩
  · have h := NatTrans.IsMonoidal.unit (τ := natTrans f)
    change (ε d.functor ≫ d.functor.map (𝟙 (𝟙_ C.carrier))) ≫ (untwist f).app (𝟙_ C.carrier) =
      ε d'.functor ≫ d'.functor.map (𝟙 (𝟙_ C.carrier)) at h
    simpa using h
  · have h := NatTrans.IsMonoidal.tensor (τ := natTrans f) x y
    let u : x ⊗ y ⟶ x ⊗ y := μ (monodromyTwist C.carrier) x y
    have : IsIso u := inferInstanceAs (IsIso (μ (monodromyTwist C.carrier) x y))
    change (μ d.functor x y ≫ d.functor.map u) ≫ (untwist f).app (x ⊗ y) =
      ((untwist f).app x ⊗ₘ (untwist f).app y) ≫ μ d'.functor x y ≫ d'.functor.map u at h
    rw [Category.assoc, (untwist f).naturality] at h
    rw [← cancel_mono (d'.functor.map u)]
    simpa using h

/-- The bimodule functor names the morphism of autoequivalences that it carries. -/
def Names (d : TransportData M) (d' : TransportData N) (F : M.toBimod ⟶ N.toBimod)
    (f : d.aut ⟶ d'.aut) : Prop :=
  TransportIso.Carries (underlying F) d.transport d'.transport (untwist f)

variable {d'' : TransportData P} {F G : M.toBimod ⟶ N.toBimod} {f g : d.aut ⟶ d'.aut}

/-- An equivalence names at most one morphism. -/
theorem Names.unique (hF : F.toFunctor.IsEquivalence) (h : Names d d' F f)
    (h' : Names d d' F g) : f = g := by
  have := d'.isEquivalence_alphaMinus
  have : (underlying F).IsEquivalence := hF
  have e := TransportIso.Carries.unique h h'
  exact BraidedEquivalenceGroupoid.hom_ext fun x => congrArg (fun τ => NatTrans.app τ x) e

/-- An equivalence names a morphism. -/
theorem exists_names (F : M.toBimod ⟶ N.toBimod) (hF : F.toFunctor.IsEquivalence) :
    ∃ f, Names d d' F f := by
  have := d'.isEquivalence_alphaMinus
  have : (underlying F).IsEquivalence := hF
  obtain ⟨τ, hτ, h⟩ := TransportIso.exists_carries (underlying F) d.transport d'.transport
  exact ⟨homMk (F := d.functorAut) (G := d'.functorAut) τ.hom hτ τ.isIso_hom ▷ twistAut C,
    fun x m => h x m⟩

/-- The identity names the identity. -/
theorem names_id (d : TransportData M) : Names d d (𝟙 M.toBimod) (𝟙 d.aut) :=
  TransportIso.Carries.id d.transport

/-- Composites name composites. -/
theorem Names.comp {G : N.toBimod ⟶ P.toBimod} {g : d'.aut ⟶ d''.aut} (hF : Names d d' F f)
    (hG : Names d' d'' G g) : Names d d'' (F ≫ G) (f ≫ g) :=
  fun x m => TransportIso.Carries.comp hF hG x m

/-- Isomorphic functors name the same. -/
theorem Names.of_iso (i : F ≅ G) (h : Names d d' F f) : Names d d' G f :=
  TransportIso.carries_of_bimoduleIso i h

variable [IsAlgClosed k] [IsFusion k C.carrier]

/-- Module equivalences that name the same morphism are isomorphic. -/
theorem nonempty_iso_of_names (hC : HasTrivialMugerCenter C.carrier) (hF : IsModuleFunctor F)
    (hG : IsModuleFunctor G) (hF' : F.toFunctor.IsEquivalence) (hG' : G.toFunctor.IsEquivalence)
    (h : Names d d' F f) (h' : Names d d' G f) : Nonempty (F ≅ G) :=
  have := d.isEquivalence_alphaMinus
  have := d'.isEquivalence_alphaMinus
  have : (underlying F).IsEquivalence := hF'
  have : (underlying G).IsEquivalence := hG'
  TransportIso.nonempty_iso_of_carries hC hF hG h h'

variable [CharZero k]

/-- Every morphism is named, once the module categories are equivalent. -/
theorem exists_equivalence_names (hC : HasTrivialMugerCenter C.carrier) (h : M.IsEquivalent N)
    (f : d.aut ⟶ d'.aut) : ∃ F : M.toBimod ⟶ N.toBimod,
      IsModuleFunctor F ∧ F.toFunctor.IsEquivalence ∧ Names d d' F f :=
  have := d.isEquivalence_alphaMinus
  have := d'.isEquivalence_alphaMinus
  have : NatTrans.IsMonoidal (asIso (untwist f)).hom := inferInstanceAs (NatTrans.IsMonoidal (untwist f))
  TransportIso.exists_equivalence_carries hC d.transport d'.transport h (asIso (untwist f))

end TransportData

/-- An invertible module category over a non-degenerate category has transport data. -/
theorem IsInvertible.exists_transportData [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) {M : SemisimpleModuleCat k C} (h : M.IsInvertible) :
    Nonempty (TransportData M) := by
  obtain ⟨hp, hm⟩ := h.isEquivalence_alpha hC
  obtain ⟨L, _, _, _, hL, ⟨e⟩⟩ := exists_transportIso M
  have := hL hp
  exact ⟨⟨L, e⟩⟩

end SemisimpleModuleCat

end TensorCat

end
