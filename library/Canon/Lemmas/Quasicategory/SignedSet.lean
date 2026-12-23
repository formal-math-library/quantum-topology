import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.PNat.Defs

/-!
# Sets of at most `k` elements and maps with signs

The subsets of a set of `k` elements form a category in which a map takes each element to an element
with a sign.  A set is the coproduct of its elements, so the coproducts of at most `k` points exist;
no object is a coproduct of more than `k` nonempty sets, since it would have too few maps to a
point.  The functor to the ordered set `Prop` that is true at the nonempty sets, and the functor of
several sets that is true when one of them is nonempty, are used in
`Canon.Lemmas.Quasicategory.ExcisiveDegree`.

## Main results

* `SSet.ExcisiveDegree.existsUnique_of_subsets`: the cube of the subsets of a set.
* `SSet.ExcisiveDegree.exists_not_nonempty`: there are no coproducts of more than `k` nonempty sets.
-/

open CategoryTheory Limits

namespace SSet.ExcisiveDegree

/-- The category of the subsets of `Fin k` and the maps with signs. -/
structure SignedSet (k : ℕ) : Type where
  /-- The subset. -/
  set : Finset (Fin k)

/-- A map `U ⟶ V` takes each element of `U` to an element of `V` with a sign. -/
instance (k : ℕ) : Category (SignedSet k) where
  Hom U V := U.set → V.set × ℤˣ
  id U x := (x, 1)
  comp f g x := ((g (f x).1).1, (f x).2 * (g (f x).1).2)
  id_comp f := by
    funext x
    simp
  comp_id f := by
    funext x
    simp
  assoc f g h := by
    funext x
    simp [mul_assoc]

variable {k : ℕ}

/-- The functor that is true at the nonempty sets. -/
def occupied (k : ℕ) : SignedSet k ⥤ Prop where
  obj U := U.set.Nonempty
  map f := homOfLE fun ⟨x, hx⟩ ↦ ⟨(f ⟨x, hx⟩).1, (f ⟨x, hx⟩).1.2⟩

/-- The inclusion of a subset. -/
def incl {U V : Finset (Fin k)} (h : U ⊆ V) : (⟨U⟩ : SignedSet k) ⟶ ⟨V⟩ :=
  fun x ↦ (⟨x, h x.2⟩, 1)

/-- The inclusion of a subset followed by a map is the restriction of the map. -/
theorem incl_comp_apply {U V : Finset (Fin k)} (h : U ⊆ V) {W : SignedSet k}
    (f : (⟨V⟩ : SignedSet k) ⟶ W) (x : U) : (incl h ≫ f) x = f ⟨x, h x.2⟩ :=
  Prod.ext rfl (one_mul _)

/-- The cube of the subsets of the first `m` elements. -/
def subsets {m : ℕ} (h : m ≤ k) : ULift.{0} (Finset (Fin m)) ⥤ SignedSet k where
  obj U := ⟨U.down.map (Fin.castLEEmb h)⟩
  map f := incl (Finset.map_subset_map.2 f.le)

/-- The subsets of `T` with at most one element. -/
abbrev smallSubsets {m : ℕ} (T : ULift.{0} (Finset (Fin m))) :
    Set (ULift.{0} (Finset (Fin m))) :=
  {U | U ≤ T ∧ U.down.card ≤ 1}

/-- A set is the coproduct of its elements. -/
theorem existsUnique_of_subsets {m : ℕ} (h : m ≤ k) (T : ULift.{0} (Finset (Fin m)))
    (b : SignedSet k) (β : ∀ a : smallSubsets T, (subsets h).obj a ⟶ b)
    (hβ : ∀ (a a' : smallSubsets T) (haa : a ≤ a'), (subsets h).map (homOfLE haa) ≫ β a' = β a) :
    ∃! f : (subsets h).obj T ⟶ b, ∀ a : smallSubsets T,
      (subsets h).map (homOfLE a.2.1) ≫ f = β a := by
  have hT : ∀ x : ((subsets h).obj T).set, ∃ i : Fin m, i ∈ T.down ∧ Fin.castLEEmb h i = x.1 :=
    fun x ↦ Finset.mem_map.1 x.2
  choose i hi hx using hT
  let a : ((subsets h).obj T).set → smallSubsets T := fun x ↦
    ⟨⟨{i x}⟩, Finset.singleton_subset_iff.2 (hi x), (Finset.card_singleton _).le⟩
  let x' : ∀ x, ((subsets h).obj (a x).1).set := fun x ↦
    ⟨x.1, Finset.mem_map.2 ⟨i x, Finset.mem_singleton_self _, hx x⟩⟩
  refine ⟨fun x ↦ β (a x) (x' x), fun a' ↦ ?_, fun g hg ↦ ?_⟩
  · funext y
    have hs : a'.1.down.map (Fin.castLEEmb h) ⊆ T.down.map (Fin.castLEEmb h) :=
      Finset.map_subset_map.2 a'.2.1
    let z : ((subsets h).obj T).set := ⟨y.1, hs y.2⟩
    have hle : a z ≤ a' := by
      obtain ⟨j, hj, hjy⟩ := Finset.mem_map.1 y.2
      have e : i z = j := (Fin.castLEEmb h).injective ((hx z).trans hjy.symm)
      exact Finset.singleton_subset_iff.2 (e ▸ hj)
    have e := congrFun (hβ _ _ hle) (x' z)
    exact (incl_comp_apply hs _ y).trans
      (e.symm.trans (incl_comp_apply (Finset.map_subset_map.2 hle) (β a') (x' z)))
  · funext x
    have e := congrFun (hg (a x)) (x' x)
    exact (incl_comp_apply (Finset.map_subset_map.2 (a x).2.1) g (x' x)).symm.trans e

/-- If the last vertex of a cube of dimension `n + 1` in the subsets of at most `n` elements has the
maps of a coproduct of the vertices next to the first one, and the first one is empty, then one of
those next to it is empty too: a coproduct of `n + 1` nonempty sets would have too few maps to a
point. -/
theorem exists_not_nonempty {n : ℕ} (hk : k ≤ n)
    {H : ULift.{0} (Finset (Fin (n + 1))) ⥤ SignedSet k}
    (h : ∀ (b : SignedSet k) (β : ∀ a : smallSubsets ⟨Finset.univ⟩, H.obj a ⟶ b),
      (∀ (a a' : smallSubsets ⟨Finset.univ⟩) (haa : a ≤ a'), H.map (homOfLE haa) ≫ β a' = β a) →
        ∃ f : H.obj ⟨Finset.univ⟩ ⟶ b, ∀ a : smallSubsets ⟨Finset.univ⟩,
          H.map (homOfLE a.2.1) ≫ f = β a)
    (h0 : ¬ (H.obj ⟨∅⟩).set.Nonempty) : ∃ i, ¬ (H.obj ⟨{i}⟩).set.Nonempty := by
  by_contra hne
  push Not at hne
  choose x hx using hne
  let b : SignedSet k := ⟨{x 0}⟩
  let pt : b.set := ⟨x 0, Finset.mem_singleton_self _⟩
  have hex : ∀ σ : Fin (n + 1) → ℤˣ, ∃ f : H.obj ⟨Finset.univ⟩ ⟶ b, ∀ i,
      H.map (homOfLE (show (⟨{i}⟩ : ULift.{0} (Finset (Fin (n + 1)))) ≤ ⟨Finset.univ⟩ from
        Finset.subset_univ _)) ≫ f = fun _ ↦ (pt, σ i) := fun σ ↦ by
    obtain ⟨f, hf⟩ := h b (fun a _ ↦ (pt, ∏ i ∈ a.1.down, σ i)) (by
      intro a a' haa
      have hc : a.1.down = ∅ ∨ a.1.down = a'.1.down := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 a.2.2 with hz | hz
        · exact Or.inl (Finset.card_eq_zero.1 hz)
        · exact Or.inr (Finset.eq_of_subset_of_card_le haa (a'.2.2.trans hz.ge))
      rcases hc with hc | hc
      · obtain ⟨⟨_⟩, _⟩ := a
        obtain rfl := hc
        exact funext fun y ↦ absurd ⟨y.1, y.2⟩ h0
      · obtain rfl : a = a' := Subtype.ext (ULift.ext _ _ hc)
        exact (congrArg (· ≫ _) (H.map_id a.1)).trans (Category.id_comp _))
    refine ⟨f, fun i ↦ (hf ⟨⟨{i}⟩, Finset.subset_univ _, by simp⟩).trans ?_⟩
    funext _
    exact Prod.ext rfl (Finset.prod_singleton _ _)
  choose f hf using hex
  have hinj : Function.Injective f := fun σ τ hστ ↦ by
    funext i
    have e := (hf σ i).symm.trans ((congrArg (H.map _ ≫ ·) hστ).trans (hf τ i))
    exact congrArg Prod.snd (congrFun e ⟨x i, hx i⟩)
  have hc := Fintype.card_le_of_injective (β := (H.obj ⟨Finset.univ⟩).set → b.set × ℤˣ) f hinj
  have hcard : (H.obj ⟨Finset.univ⟩).set.card ≤ k := by
    simpa using Finset.card_le_univ (H.obj ⟨Finset.univ⟩).set
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_units_int, Fintype.card_fin,
    Fintype.card_coe, b, Finset.card_singleton, one_mul] at hc
  have := (Nat.pow_le_pow_iff_right (by decide)).1 hc
  omega

section SeveralVariables

variable {ι : Type} (d : ι → ℕ+)

/-- The nerves of the categories of signed sets. -/
abbrev signedSets (i : ι) : SSet.{0} := nerve (SignedSet (d i))

/-- The functor of several variables that is true when one of the sets is nonempty. -/
noncomputable def someOccupied : ∏ᶜ signedSets d ⟶ nerve Prop where
  app m := ↾fun x ↦ Monotone.functor
    (f := fun a ↦ ∃ i, (((Pi.π (signedSets d) i).app m x).obj a).set.Nonempty)
    fun _ _ h ⟨i, hi⟩ ↦
      ⟨i, ((((Pi.π (signedSets d) i).app m x) ⋙ occupied (d i)).map (homOfLE h)).le hi⟩
  naturality m m' θ := by
    ext x a
    refine exists_congr fun i ↦ ?_
    exact iff_of_eq (congrArg
      (fun y : ComposableArrows (SignedSet (d i)) m'.unop.len ↦ (y.obj a).set.Nonempty)
      (NatTrans.naturality_apply (Pi.π (signedSets d) i) θ x))

end SeveralVariables

end SSet.ExcisiveDegree
