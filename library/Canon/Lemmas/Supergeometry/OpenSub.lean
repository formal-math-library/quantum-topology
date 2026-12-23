import Canon.Lemmas.FurtherNotions.Superfamily.OpenPart

/-!
# Open subsets of supermanifolds

An open subset of a supermanifold is a supermanifold; morphisms with values in it are morphisms to
it.

## Main definitions

* `Supermanifold.sub M U`: the open subset `U` of the supermanifold `M`, with its inclusion
  `Supermanifold.incl M U`.
* `Supermanifold.Hom.lift f h`: a morphism with values in an open subset, as a morphism to it.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

instance (M N : Supermanifold.{u}) : CoeFun (Hom M N) (fun _ => M.space → N.space) :=
  ⟨fun f => f.toContinuousMap⟩

variable {L M N T : Supermanifold.{u}}

/-- An open subset of an open subset. -/
abbrev subImage {X : Type*} [TopologicalSpace X] {U : Opens X} (V : Opens U) : Opens X :=
  FurtherNotions.Superfamily.spread V

theorem subImage_mono {X : Type*} [TopologicalSpace X] {U : Opens X} {V V' : Opens U} (h : V ≤ V') :
    subImage V ≤ subImage V' :=
  Set.image_mono h

/-- The open subset `U` of a supermanifold. -/
abbrev sub (M : Supermanifold.{u}) (U : Opens M.space) : Supermanifold.{u} where
  space := U
  evenDim := M.evenDim
  oddDim := M.oddDim
  functions V := M.functions (subImage V)
  constants := Algebra.ofId ℝ _
  restrict h := M.restrict (subImage_mono h)
  restrict_refl V := M.restrict_refl (subImage V)
  restrict_restrict h h' := M.restrict_restrict (subImage_mono h) (subImage_mono h')
  glue := (FurtherNotions.Superfamily.openPart M U).glue
  locallyTrivial := (FurtherNotions.Superfamily.openPart M U).locallyTrivial

/-- Two morphisms with the same map of spaces and the same pullbacks are equal. -/
theorem Hom.ext_of_pullback {f g : Hom T M} (h : f.toContinuousMap = g.toContinuousMap)
    (h' : ∀ V a, f.pullback V a = T.restrict (h ▸ le_rfl :
      Opens.comap f.toContinuousMap V ≤ Opens.comap g.toContinuousMap V) (g.pullback V a)) :
    f = g := by
  obtain ⟨c, F, hF⟩ := f
  obtain ⟨c', G, hG⟩ := g
  obtain rfl : c = c' := h
  congr 1
  exact funext fun V => SuperCommAlgebra.Hom.ext (funext fun a =>
    (h' V a).trans (T.restrict_refl _ _))

/-- The inclusion of an open subset. -/
def incl (M : Supermanifold.{u}) (U : Opens M.space) : Hom (M.sub U) M where
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
  pullback V := M.restrict (image_subset_iff.2 subset_rfl :
    subImage (Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ V) ≤ V)
  pullback_restrict _ _ := (M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _).symm

/-- A morphism with values in an open subset, as a morphism to this subset. -/
def Hom.lift (f : Hom T M) {U : Opens M.space} (h : ∀ t, f.toContinuousMap t ∈ U) :
    Hom T (M.sub U) where
  toContinuousMap := ⟨fun t => ⟨f.toContinuousMap t, h t⟩,
    f.toContinuousMap.continuous.subtype_mk h⟩
  pullback V := (T.restrict (show Opens.comap ⟨fun t => (⟨f.toContinuousMap t, h t⟩ : U),
      f.toContinuousMap.continuous.subtype_mk h⟩ V ≤ Opens.comap f.toContinuousMap (subImage V) from
    fun t ht => ⟨⟨f.toContinuousMap t, h t⟩, ht, rfl⟩)).comp (f.pullback (subImage V))
  pullback_restrict {V V'} hV a := by
    refine (congrArg (T.restrict _) (f.pullback_restrict (subImage_mono hV) a)).trans ?_
    exact (T.restrict_restrict _ _ _).trans (T.restrict_restrict _ _ _).symm

theorem incl_comp_lift (f : Hom T M) {U : Opens M.space} (h : ∀ t, f.toContinuousMap t ∈ U) :
    (M.incl U).comp (f.lift h) = f :=
  Hom.ext_of_pullback rfl fun V a => by
    refine (congrArg (T.restrict _) (f.pullback_restrict _ a)).trans ?_
    exact T.restrict_restrict _ _ _

theorem Hom.pullback_sub {U : Opens M.space} (f : Hom T (M.sub U)) {V : Opens U}
    (a : M.functions (subImage V)) {W : Opens T.space}
    (hW : W ≤ Opens.comap f.toContinuousMap V) : T.restrict hW (f.pullback V a) =
      T.restrict (fun t ht => ⟨f.toContinuousMap t, hW ht, rfl⟩ :
        W ≤ Opens.comap ((M.incl U).comp f).toContinuousMap (subImage V))
        (((M.incl U).comp f).pullback (subImage V) a) := by
  have h : Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ (subImage V) ≤ V := by
    rintro x ⟨y, hy, hyx⟩
    obtain rfl := Subtype.ext hyx
    exact hy
  exact ((congrArg (T.restrict _) (f.pullback_restrict h a)).trans (T.restrict_restrict _ _ _)).symm

theorem incl_comp_injective {U : Opens M.space} {f g : Hom T (M.sub U)}
    (h : (M.incl U).comp f = (M.incl U).comp g) : f = g := by
  have hc : f.toContinuousMap = g.toContinuousMap := ContinuousMap.ext fun t =>
    Subtype.ext (congrArg (fun k : Hom T M => k.toContinuousMap t) h)
  refine Hom.ext_of_pullback hc fun V a => ?_
  have key : ∀ k k' : Hom T M, k = k' → ∀ {W : Opens T.space}
      (hW : W ≤ Opens.comap k.toContinuousMap (subImage V))
      (hW' : W ≤ Opens.comap k'.toContinuousMap (subImage V)),
      T.restrict hW (k.pullback (subImage V) a) = T.restrict hW' (k'.pullback (subImage V) a) := by
    rintro k _ rfl W _ _
    rfl
  rw [← T.restrict_refl _ (f.pullback V a)]
  exact (f.pullback_sub a _).trans ((key _ _ h _ _).trans (g.pullback_sub a _).symm)

end Supermanifold

end
