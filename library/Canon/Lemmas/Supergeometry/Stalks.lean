import Canon.Lemmas.Supergeometry.FunctionsSheaf.Basic
import Canon.Lemmas.Supergeometry.LocalSections
import Canon.Lemmas.Supergeometry.OpenSub
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Germs of functions on supermanifolds

The functions on the neighbourhoods of a point of a supermanifold have a direct limit, the stalk at
the point.

## Main definitions

* `Supermanifold.stalk S s`: the stalk of the functions on `S` at the point `s`.
* `Supermanifold.germ hs`: the germ at `s` of a function.
* `Supermanifold.Hom.stalkMap f t`: the pullback of germs along a morphism.

## Main results

* `Supermanifold.ext_germ`: functions with the same germs are equal.
* `Supermanifold.existsUnique_of_germs`: germs that are locally those of a function come from a
  unique function.
-/

open TopologicalSpace OrderDual

noncomputable section

universe u

namespace Supermanifold

variable {S T : Supermanifold.{u}} {s : S.space} {U V : Opens S.space}

variable (S s) in
/-- The restriction of functions from one neighbourhood of `s` to another. -/
def restrictNhds (i j : (OpenNhdsOf s)ᵒᵈ) (h : i ≤ j) :
    S.functions (ofDual i).toOpens →ₐ[ℝ] S.functions (ofDual j).toOpens :=
  (S.restrict (show (ofDual j).toOpens ≤ (ofDual i).toOpens from h)).toAlgHom

instance : DirectedSystem (fun i : (OpenNhdsOf s)ᵒᵈ => (S.functions (ofDual i).toOpens).carrier)
    (fun i j h => restrictNhds S s i j h) where
  map_self i := S.restrict_refl (ofDual i).toOpens
  map_map i j k h h' := S.restrict_restrict (show (ofDual i).toOpens ≤ (ofDual j).toOpens from h')
    (show (ofDual j).toOpens ≤ (ofDual k).toOpens from h)

variable (S s) in
/-- The algebra of the germs of functions at a point. -/
abbrev Stalk : Type u :=
  DirectLimit (fun i : (OpenNhdsOf s)ᵒᵈ => (S.functions (ofDual i).toOpens).carrier)
    (restrictNhds S s)

/-- The germ of a function, as an algebra homomorphism. -/
def germHom (hs : s ∈ U) : S.functions U →ₐ[ℝ] Stalk S s :=
  DirectLimit.Algebra.of _ (restrictNhds S s) (toDual ⟨U, hs⟩)

theorem germHom_restrict (h : U ≤ V) (hs : s ∈ U) (a : S.functions V) :
    germHom hs (S.restrict h a) = germHom (h hs) a :=
  DirectLimit.Algebra.of_f (f := restrictNhds S s) (i := toDual ⟨V, h hs⟩) (j := toDual ⟨U, hs⟩) h a

theorem exists_germHom_eq (x : Stalk S s) :
    ∃ (U : Opens S.space) (hs : s ∈ U) (a : S.functions U), germHom hs a = x := by
  obtain ⟨i, a, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨_, (ofDual i).2, a, rfl⟩

/-- The homomorphism out of the stalk given by a compatible family. -/
def stalkLift {A : Type*} [Ring A] [Algebra ℝ A] (g : ∀ U : Opens S.space, s ∈ U →
    S.functions U →ₐ[ℝ] A) (hg : ∀ {U V} (h : U ≤ V) (hs : s ∈ U) a,
      g U hs (S.restrict h a) = g V (h hs) a) : Stalk S s →ₐ[ℝ] A :=
  DirectLimit.Algebra.lift _ _ A (fun i => g (ofDual i).toOpens (ofDual i).2)
    fun i j h a => hg (show (ofDual j).toOpens ≤ (ofDual i).toOpens from h) _ a

theorem exists_germHom_eq₂ (x y : Stalk S s) : ∃ (U : Opens S.space) (hs : s ∈ U)
    (a b : S.functions U), germHom hs a = x ∧ germHom hs b = y := by
  obtain ⟨U, hU, a, rfl⟩ := exists_germHom_eq x
  obtain ⟨V, hV, b, rfl⟩ := exists_germHom_eq y
  exact ⟨U ⊓ V, ⟨hU, hV⟩, S.restrict inf_le_left a, S.restrict inf_le_right b,
    germHom_restrict _ _ _, germHom_restrict _ _ _⟩

variable (S s) in
/-- The parity of germs. -/
def stalkParity : Stalk S s →ₐ[ℝ] Stalk S s :=
  stalkLift (fun U hs => (germHom hs).comp (S.functions U).parity.toAlgHom) fun h hs a =>
    (congrArg (germHom hs) ((S.restrict h).map_parity a)).symm.trans (germHom_restrict h hs _)

theorem stalkParity_germHom (hs : s ∈ U) (a : S.functions U) :
    stalkParity S s (germHom hs a) = germHom hs ((S.functions U).parity a) :=
  rfl

theorem stalkParity_stalkParity (x : Stalk S s) : stalkParity S s (stalkParity S s x) = x := by
  obtain ⟨U, hs, a, rfl⟩ := exists_germHom_eq x
  rw [stalkParity_germHom, stalkParity_germHom, SuperCommAlgebra.parity_parity]

variable (S s) in
/-- The stalk of the functions at a point. -/
def stalk : SuperCommAlgebra.{u} where
  carrier := Stalk S s
  parity := AlgEquiv.ofAlgHom (stalkParity S s) (stalkParity S s)
    (AlgHom.ext stalkParity_stalkParity) (AlgHom.ext stalkParity_stalkParity)
  parity_parity := stalkParity_stalkParity
  even_comm x y hx := by
    obtain ⟨U, hs, a, b, rfl, rfl⟩ := exists_germHom_eq₂ x y
    have h := congrArg (germHom hs) ((S.functions U).even_comm (a + (S.functions U).parity a) b
      (by rw [map_add, SuperCommAlgebra.parity_parity, add_comm]))
    rw [map_mul, map_mul, map_add, ← stalkParity_germHom,
      show stalkParity S s (germHom hs a) = germHom hs a from hx, ← two_smul ℝ,
      smul_mul_assoc, mul_smul_comm] at h
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) h
  odd_comm x y hx := by
    obtain ⟨U, hs, a, b, rfl, rfl⟩ := exists_germHom_eq₂ x y
    have h := congrArg (germHom hs) ((S.functions U).odd_comm (a - (S.functions U).parity a) b
      (by rw [map_sub, SuperCommAlgebra.parity_parity, neg_sub]))
    rw [map_mul, map_mul, map_sub, ← stalkParity_germHom, ← stalkParity_germHom,
      show stalkParity S s (germHom hs a) = -germHom hs a from hx, sub_neg_eq_add, ← two_smul ℝ,
      smul_mul_assoc, mul_smul_comm] at h
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) h

/-- The germ of a function at a point. -/
def germ (hs : s ∈ U) : SuperCommAlgebra.Hom (S.functions U) (stalk S s) where
  toAlgHom := germHom hs
  map_parity _ := rfl

theorem germ_restrict (h : U ≤ V) (hs : s ∈ U) (a : S.functions V) :
    germ hs (S.restrict h a) = germ (h hs) a :=
  germHom_restrict h hs a

theorem exists_germ_eq (x : stalk S s) :
    ∃ (U : Opens S.space) (hs : s ∈ U) (a : S.functions U), germ hs a = x :=
  exists_germHom_eq x

/-- Functions with the same germ at a point agree near it. -/
theorem exists_restrict_eq {hs : s ∈ U} {a b : S.functions U} (h : germ hs a = germ hs b) :
    ∃ (V : Opens S.space) (hV : V ≤ U), s ∈ V ∧ S.restrict hV a = S.restrict hV b := by
  obtain ⟨i, hi, hi', h⟩ := Quotient.eq.1 h
  exact ⟨_, hi, (ofDual i).2, h⟩

/-- Functions with the same germs are equal. -/
theorem ext_germ {a b : S.functions U} (h : ∀ s (hs : s ∈ U), germ hs a = germ hs b) : a = b :=
  (functionsSheaf S).ext_near fun s hs =>
    have ⟨V, hV, hs', e⟩ := exists_restrict_eq (h s hs)
    ⟨V, hV, hs', e⟩

/-- Germs that are locally those of a function are those of a unique function. -/
theorem existsUnique_of_germs {g : ∀ s ∈ U, stalk S s}
    (hg : ∀ s ∈ U, ∃ (W : Opens S.space) (hW : W ≤ U) (a : S.functions W), s ∈ W ∧
      ∀ t ht, germ ht a = g t (hW ht)) :
    ∃! a : S.functions U, ∀ s hs, germ hs a = g s hs := by
  refine (functionsSheaf S).existsUnique_of_near
    (P := fun W hW (a : S.functions W) => ∀ t ht, germ ht a = g t (hW ht))
    (fun h hW a ha t ht => (germ_restrict h ht a).trans (ha t _)) (fun a ha s hs => ?_)
    fun s hs => ?_
  · obtain ⟨W, hW, hs', h⟩ := ha s hs
    exact (germ_restrict hW hs' a).symm.trans (h s hs')
  · obtain ⟨W, hW, a, hs', h⟩ := hg s hs
    exact ⟨W, hW, hs', ⟨a, h⟩, fun W' h a b ha hb =>
      ext_germ fun t ht => (ha t ht).trans (hb t ht).symm⟩

/-- The pullback of germs along a morphism. -/
def Hom.stalkMap (f : Hom T S) (t : T.space) :
    SuperCommAlgebra.Hom (stalk S (f t)) (stalk T t) where
  toAlgHom := stalkLift (fun U hs => (germ (U := Opens.comap f.toContinuousMap U) hs).toAlgHom.comp
    (f.pullback U).toAlgHom) fun h hs a =>
      (congrArg (germ _) (f.pullback_restrict h a)).trans (germ_restrict _ _ _)
  map_parity x := by
    obtain ⟨U, hs, a, rfl⟩ := exists_germ_eq x
    exact (congrArg (germ _) ((f.pullback U).map_parity a)).trans ((germ _).map_parity _)

theorem Hom.stalkMap_germ (f : Hom T S) {t : T.space} (ht : f t ∈ U) (a : S.functions U) :
    f.stalkMap t (germ ht a) = germ (U := Opens.comap f.toContinuousMap U) ht (f.pullback U a) :=
  rfl

theorem Hom.stalkMap_id (s : S.space) : (Hom.id S).stalkMap s = .id (stalk S s) :=
  SuperCommAlgebra.Hom.ext (funext fun x => by
    obtain ⟨U, hs, a, rfl⟩ := exists_germ_eq x
    exact (Hom.id S).stalkMap_germ hs a)

theorem Hom.stalkMap_comp {R : Supermanifold.{u}} (f : Hom T S) (g : Hom R T) (r : R.space) :
    (f.comp g).stalkMap r = (g.stalkMap r).comp (f.stalkMap (g r)) :=
  SuperCommAlgebra.Hom.ext (funext fun x => by
    obtain ⟨U, hs, a, rfl⟩ := exists_germ_eq x
    rfl)

theorem stalkMap_parityHom (s : S.space) (x : stalk S s) :
    (parityHom S).stalkMap s x = (stalk S s).parity x := by
  obtain ⟨U, hs, a, rfl⟩ := exists_germ_eq x
  exact (parityHom S).stalkMap_germ hs a

end Supermanifold

end
