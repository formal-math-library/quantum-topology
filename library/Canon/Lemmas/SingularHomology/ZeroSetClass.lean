import Canon.Lemmas.SingularHomology.DetectionTransport
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Lemmas.SingularHomology.PairAdditivity
import Mathlib.Topology.UnitInterval

/-!
# The class that a closed zero set induces on homology

Let `U` be an open subset of a space `X` and `f : U → E` a continuous map into a pointed space
whose zero set `Z` is closed in `X`, for instance a submanifold with transverse coordinates `f` on
a neighbourhood `U`.  The composite
`H_k(X) → H_k(X, X ∖ Z) ≅ H_k(U, U ∖ Z) → H_k(E, E ∖ 0)` is the intersection number with `Z`,
written without fundamental classes and without duality.

## Main definitions

* `AlgebraicTopology.ZeroSetChart X E`: the data `(U, f)`.
* `AlgebraicTopology.ZeroSetChart.localClass`: the composite above.

## Main results

* `AlgebraicTopology.ZeroSetChart.localClass_comp_map`: naturality, including restriction to a
  smaller neighbourhood and pull back along a map.
* `AlgebraicTopology.ZeroSetChart.localClass_eq_of_chart_prod_interval`: invariance under
  homotopies of charts.
* `AlgebraicTopology.ZeroSetChart.localClass_eq_of_segment`: two maps on one neighbourhood whose
  segment avoids zero outside a closed subset give the same composite.
* `AlgebraicTopology.ZeroSetChart.localClass_eq_sum`: additivity over pieces of the neighbourhood
  that are disjoint and open.
* `AlgebraicTopology.ZeroSetChart.localClass_postcomp`: composition with a map of the target.
-/

open CategoryTheory Limits Set Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

/-- An open subset of `X` with a continuous map to `E` whose zero set is closed in `X`. -/
structure ZeroSetChart (X : Type u) [TopologicalSpace X] (E : Type u) [TopologicalSpace E]
    [Zero E] where
  /-- The neighbourhood of the zero set. -/
  nhd : Set X
  /-- The neighbourhood is open. -/
  isOpen_nhd : IsOpen nhd
  /-- The map on the neighbourhood. -/
  toMap : C(nhd, E)
  /-- The zero set is closed in the whole space. -/
  isClosed_zeroSet : IsClosed (Subtype.val '' (toMap ⁻¹' {0}))

section Maps

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z}

/-- A composite of induced maps on relative homology is the map induced by any map of pairs with
the same underlying continuous map. -/
theorem relativeHomology.map_comp_eq_map {f : C(X, Y)} {g : C(Y, Z)} {m : C(X, Z)}
    (hm : g.comp f = m) (h : B ⊆ A) (h' : B' ⊆ A') (h'' : B'' ⊆ A'') (hA : MapsTo f A A')
    (hB : MapsTo f B B') (hA' : MapsTo g A' A'') (hB' : MapsTo g B' B'') (hmA : MapsTo m A A'')
    (hmB : MapsTo m B B'') (n : ℕ) :
    relativeHomology.map R f h h' hA hB n ≫ relativeHomology.map R g h' h'' hA' hB' n =
      relativeHomology.map R m h h'' hmA hmB n :=
  (relativeHomology.map_comp R f g h h' h'' hA hB hA' hB' n).symm.trans
    (relativeHomology.map_congr R hm h h'' _ _ hmA hmB n)

/-- A map of pairs that carries the whole first member into the smaller subset induces zero. -/
theorem relativeHomology.map_eq_zero_of_mapsTo (f : C(X, Y)) (h : B ⊆ A) (h' : B' ⊆ A')
    (hA : MapsTo f A A') (hB : MapsTo f B B') (hAB : MapsTo f A B') (n : ℕ) :
    relativeHomology.map R f h h' hA hB n = 0 := by
  rw [← relativeHomology.map_comp_eq_map R (ContinuousMap.id_comp f) h (subset_refl B') h' hAB hB
      (fun _ hx => h' hx) (fun _ hx => hx) hA hB n,
    (relativeHomology.isZero_of_subset R (subset_refl B') (subset_refl B') n).eq_of_tgt
      (relativeHomology.map R f h (subset_refl B') hAB hB n) 0, zero_comp]

end Maps

namespace ZeroSetChart

variable {X X' Y E E' : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace E] [Zero E] [TopologicalSpace E'] [Zero E']
variable (c : ZeroSetChart X E)

/-- The zero set, as a subset of the whole space. -/
def zeroSet : Set X :=
  Subtype.val '' (c.toMap ⁻¹' {0})

/-- The zero set lies in the neighbourhood. -/
theorem zeroSet_subset : c.zeroSet ⊆ c.nhd := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

/-- A point of the neighbourhood is in the zero set exactly when the map vanishes there. -/
theorem mem_zeroSet_iff {x : X} (hx : x ∈ c.nhd) : x ∈ c.zeroSet ↔ c.toMap ⟨x, hx⟩ = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun h => ⟨⟨x, hx⟩, h, rfl⟩

/-- The inclusion of the neighbourhood. -/
def incl : C(c.nhd, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The complement of the zero set inside the neighbourhood. -/
def puncturedNhd : Set c.nhd :=
  (c.incl ⁻¹' c.zeroSet)ᶜ

/-- The inclusion maps the punctured neighbourhood into the complement of the zero set. -/
theorem mapsTo_incl : MapsTo c.incl c.puncturedNhd c.zeroSetᶜ := fun _ h => h

/-- The map takes non-zero values on the punctured neighbourhood. -/
theorem mapsTo_toMap : MapsTo c.toMap c.puncturedNhd ({0}ᶜ : Set E) :=
  fun y hy h => hy ⟨y, h, rfl⟩

/-- The homology of the neighbourhood relative to the punctured neighbourhood is the homology of
the space relative to the complement of the zero set. -/
theorem isIso_map_incl (k : ℕ) :
    IsIso (relativeHomology.map R c.incl (subset_univ c.puncturedNhd) (subset_univ c.zeroSetᶜ)
      (mapsTo_univ c.incl univ) c.mapsTo_incl k) :=
  relativeHomology.isIso_map_of_isOpenEmbedding R c.incl c.isOpen_nhd.isOpenEmbedding_subtypeVal
    c.isClosed_zeroSet (fun x hx => ⟨⟨x, c.zeroSet_subset hx⟩, rfl⟩) rfl c.mapsTo_incl k

/-- The identification of a space with its subspace of all points. -/
def toUniv (X : Type u) [TopologicalSpace X] : C(X, (univ : Set X)) :=
  ⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩

/-- The map from the homology of a space to its homology relative to a subset. -/
noncomputable def toRelative (B : Set X) (k : ℕ) :
    (singularChainComplexB R X).homology k ⟶
      relativeHomology R (univ : Set X) B (subset_univ B) k :=
  HomologicalComplex.homologyMap (singularChainMap R (toUniv X)) k ≫
    relativeHomology.fromAbsolute R univ B (subset_univ B) k

/-- The map to relative homology is natural. -/
theorem toRelative_naturality (h : C(X', X)) (B' : Set X') (B : Set X) (hB : MapsTo h B' B)
    (k : ℕ) :
    toRelative R B' k ≫
        relativeHomology.map R h (subset_univ B') (subset_univ B) (mapsTo_univ h univ) hB k =
      HomologicalComplex.homologyMap (singularChainMap R h) k ≫ toRelative R B k := by
  have e : (restrictPair h (mapsTo_univ h univ)).comp (toUniv X') = (toUniv X).comp h := rfl
  rw [toRelative, toRelative, Category.assoc, relativeHomology.fromAbsolute_naturality,
    ← Category.assoc, ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp, ← singularChainMap_comp, e]

/-- The composite `H_k(X) → H_k(X, X ∖ Z) ≅ H_k(U, U ∖ Z) → H_k(E, E ∖ 0)`, for the zero set
`Z`: the intersection number with `Z`, with values in the local homology of the target at zero. -/
noncomputable def localClass (k : ℕ) :
    (singularChainComplexB R X).homology k ⟶
      relativeHomology R (univ : Set E) ({0}ᶜ : Set E) (subset_univ _) k :=
  haveI := c.isIso_map_incl R k
  toRelative R c.zeroSetᶜ k ≫
    inv (relativeHomology.map R c.incl (subset_univ c.puncturedNhd) (subset_univ c.zeroSetᶜ)
      (mapsTo_univ c.incl univ) c.mapsTo_incl k) ≫
    relativeHomology.map R c.toMap (subset_univ c.puncturedNhd) (subset_univ _)
      (mapsTo_univ c.toMap univ) c.mapsTo_toMap k

/-- **Naturality.**  Let `h : X' → X` send the neighbourhood of a chart `c'` into that of `c` and
carry the map of `c` back to that of `c'`, and let the zero set of `c` have its preimage inside
the neighbourhood of `c'`.  Then the class of `c'` is the class of `c` after the map induced by
`h`. -/
theorem localClass_comp_map (c' : ZeroSetChart X' E) (h : C(X', X))
    (hU : MapsTo h c'.nhd c.nhd) (hf : ∀ y : c'.nhd, c'.toMap y = c.toMap ⟨h y, hU y.2⟩)
    (hZ : h ⁻¹' c.zeroSet ⊆ c'.nhd) (k : ℕ) :
    HomologicalComplex.homologyMap (singularChainMap R h) k ≫ c.localClass R k =
      c'.localClass R k := by
  have := c.isIso_map_incl R k
  have := c'.isIso_map_incl R k
  let hU' : C(c'.nhd, c.nhd) := restrictPair h hU
  have hB : MapsTo h c'.zeroSetᶜ c.zeroSetᶜ := by
    intro x hx hhx
    refine hx ⟨⟨x, hZ hhx⟩, ?_, rfl⟩
    show c'.toMap _ = 0
    rw [hf]
    exact (c.mem_zeroSet_iff _).1 hhx
  have hB' : MapsTo hU' c'.puncturedNhd c.puncturedNhd := fun y hy => hB hy
  have hsq : relativeHomology.map R c'.incl (subset_univ c'.puncturedNhd)
        (subset_univ c'.zeroSetᶜ) (mapsTo_univ c'.incl univ) c'.mapsTo_incl k ≫
      relativeHomology.map R h (subset_univ c'.zeroSetᶜ) (subset_univ c.zeroSetᶜ)
        (mapsTo_univ h univ) hB k =
      relativeHomology.map R hU' (subset_univ c'.puncturedNhd) (subset_univ c.puncturedNhd)
        (mapsTo_univ hU' univ) hB' k ≫
      relativeHomology.map R c.incl (subset_univ c.puncturedNhd) (subset_univ c.zeroSetᶜ)
        (mapsTo_univ c.incl univ) c.mapsTo_incl k := by
    rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
    exact relativeHomology.map_congr R rfl _ _ _ _ _ _ k
  have hf' : relativeHomology.map R hU' (subset_univ c'.puncturedNhd)
        (subset_univ c.puncturedNhd) (mapsTo_univ hU' univ) hB' k ≫
      relativeHomology.map R c.toMap (subset_univ c.puncturedNhd) (subset_univ _)
        (mapsTo_univ c.toMap univ) c.mapsTo_toMap k =
      relativeHomology.map R c'.toMap (subset_univ c'.puncturedNhd) (subset_univ _)
        (mapsTo_univ c'.toMap univ) c'.mapsTo_toMap k := by
    rw [← relativeHomology.map_comp]
    exact relativeHomology.map_congr R (ContinuousMap.ext fun y => (hf y).symm) _ _ _ _ _ _ k
  rw [localClass, localClass, ← Category.assoc, ← toRelative_naturality R h c'.zeroSetᶜ _ hB,
    Category.assoc]
  congr 1
  rw [← hf', ← cancel_epi (relativeHomology.map R c'.incl (subset_univ c'.puncturedNhd)
    (subset_univ c'.zeroSetᶜ) (mapsTo_univ c'.incl univ) c'.mapsTo_incl k), ← Category.assoc,
    hsq, Category.assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]

/-- A chart on a smaller neighbourhood with the same map gives the same class, provided that the
smaller neighbourhood still contains the zero set. -/
theorem localClass_eq_of_subset (c' : ZeroSetChart X E) (hU : c'.nhd ⊆ c.nhd)
    (hf : ∀ y : c'.nhd, c'.toMap y = c.toMap ⟨y, hU y.2⟩) (hZ : c.zeroSet ⊆ c'.nhd) (k : ℕ) :
    c'.localClass R k = c.localClass R k := by
  rw [← c.localClass_comp_map R c' (ContinuousMap.id X) hU hf hZ k, singularChainMap_id,
    HomologicalComplex.homologyMap_id, Category.id_comp]

/-- Composition of the map with a map of pointed targets that vanishes only at zero. -/
theorem localClass_postcomp (g : C(E, E')) (hg : MapsTo g ({0}ᶜ : Set E) ({0}ᶜ : Set E'))
    (c' : ZeroSetChart X E') (hU : c'.nhd = c.nhd)
    (hf : ∀ y : c'.nhd, c'.toMap y = g (c.toMap ⟨y, hU ▸ y.2⟩)) (hg0 : g 0 = 0) (k : ℕ) :
    c'.localClass R k = c.localClass R k ≫
      relativeHomology.map R g (subset_univ _) (subset_univ _) (mapsTo_univ g univ) hg k := by
  obtain ⟨U', hU', f', hZ'⟩ := c'
  dsimp only at hU hf
  subst hU
  have := c.isIso_map_incl R k
  have e : (⟨c.nhd, hU', f', hZ'⟩ : ZeroSetChart X E').zeroSet = c.zeroSet := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, ?_, rfl⟩
      by_contra h0
      exact hg h0 ((hf y).symm.trans hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, (hf y).trans ((congrArg g hy).trans hg0), rfl⟩
  have hB : MapsTo (ContinuousMap.id X)
      (⟨c.nhd, hU', f', hZ'⟩ : ZeroSetChart X E').zeroSetᶜ c.zeroSetᶜ := fun x hx hx' =>
    hx (e ▸ hx')
  let c'' : ZeroSetChart X E' := ⟨c.nhd, hU', f', hZ'⟩
  have := c''.isIso_map_incl R k
  have hBU : MapsTo (ContinuousMap.id c.nhd) c''.puncturedNhd c.puncturedNhd := fun y hy => hB hy
  show c''.localClass R k = _
  rw [localClass, localClass, Category.assoc, Category.assoc]
  have h1 : toRelative R c''.zeroSetᶜ k ≫
      relativeHomology.map R (ContinuousMap.id X) (subset_univ c''.zeroSetᶜ)
        (subset_univ c.zeroSetᶜ) (mapsTo_univ _ _) hB k = toRelative R c.zeroSetᶜ k := by
    rw [toRelative_naturality, singularChainMap_id, HomologicalComplex.homologyMap_id,
      Category.id_comp]
  have hsq : relativeHomology.map R c''.incl (subset_univ c''.puncturedNhd)
        (subset_univ c''.zeroSetᶜ) (mapsTo_univ c''.incl univ) c''.mapsTo_incl k ≫
      relativeHomology.map R (ContinuousMap.id X) (subset_univ c''.zeroSetᶜ)
        (subset_univ c.zeroSetᶜ) (mapsTo_univ _ _) hB k =
      relativeHomology.map R (ContinuousMap.id c.nhd) (subset_univ c''.puncturedNhd)
        (subset_univ c.puncturedNhd) (mapsTo_univ _ _) hBU k ≫
      relativeHomology.map R c.incl (subset_univ c.puncturedNhd) (subset_univ c.zeroSetᶜ)
        (mapsTo_univ c.incl univ) c.mapsTo_incl k := by
    rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
    exact relativeHomology.map_congr R rfl _ _ _ _ _ _ k
  have hf' : relativeHomology.map R (ContinuousMap.id c.nhd) (subset_univ c''.puncturedNhd)
        (subset_univ c.puncturedNhd) (mapsTo_univ _ _) hBU k ≫
      relativeHomology.map R c.toMap (subset_univ c.puncturedNhd) (subset_univ _)
        (mapsTo_univ c.toMap univ) c.mapsTo_toMap k ≫
      relativeHomology.map R g (subset_univ _) (subset_univ _) (mapsTo_univ g univ) hg k =
      relativeHomology.map R c''.toMap (subset_univ c''.puncturedNhd) (subset_univ _)
        (mapsTo_univ c''.toMap univ) c''.mapsTo_toMap k := by
    rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
    exact relativeHomology.map_congr R (ContinuousMap.ext fun y => (hf y).symm) _ _ _ _ _ _ k
  rw [← h1, Category.assoc]
  congr 1
  rw [← hf', ← cancel_epi (relativeHomology.map R c''.incl (subset_univ c''.puncturedNhd)
    (subset_univ c''.zeroSetᶜ) (mapsTo_univ c''.incl univ) c''.mapsTo_incl k), ← Category.assoc,
    ← Category.assoc (relativeHomology.map R c''.incl _ _ _ _ k), hsq]
  simp

/-- The inclusion of a space at the height `s` of its cylinder. -/
def slice (s : ULift.{u} unitInterval) : C(X, X × ULift.{u} unitInterval) :=
  ⟨fun x => (x, s), by fun_prop⟩

/-- The inclusions at the two ends of the cylinder are homotopic. -/
theorem homotopic_slice :
    ContinuousMap.Homotopic (slice (X := X) ⟨0⟩) (slice (X := X) ⟨1⟩) :=
  ⟨{ toFun := fun q => (q.2, ⟨q.1⟩)
     continuous_toFun := by fun_prop
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl }⟩

/-- **Homotopy invariance.**  The two ends of a chart of the cylinder have the same class. -/
theorem localClass_eq_of_chart_prod_interval (c₀ c₁ : ZeroSetChart X E)
    (C : ZeroSetChart (X × ULift.{u} unitInterval) E)
    (hU₀ : ∀ x ∈ c₀.nhd, (x, (⟨0⟩ : ULift.{u} unitInterval)) ∈ C.nhd)
    (hU₁ : ∀ x ∈ c₁.nhd, (x, (⟨1⟩ : ULift.{u} unitInterval)) ∈ C.nhd)
    (hf₀ : ∀ y : c₀.nhd, c₀.toMap y = C.toMap ⟨(y, ⟨0⟩), hU₀ y y.2⟩)
    (hf₁ : ∀ y : c₁.nhd, c₁.toMap y = C.toMap ⟨(y, ⟨1⟩), hU₁ y y.2⟩)
    (hZ₀ : ∀ x, (x, (⟨0⟩ : ULift.{u} unitInterval)) ∈ C.zeroSet → x ∈ c₀.nhd)
    (hZ₁ : ∀ x, (x, (⟨1⟩ : ULift.{u} unitInterval)) ∈ C.zeroSet → x ∈ c₁.nhd) (k : ℕ) :
    c₀.localClass R k = c₁.localClass R k := by
  rw [← C.localClass_comp_map R c₀ (slice ⟨0⟩) hU₀ hf₀ hZ₀,
    ← C.localClass_comp_map R c₁ (slice ⟨1⟩) hU₁ hf₁ hZ₁,
    homologyMap_singularChainMap_eq_of_homotopic R homotopic_slice]

section Segment

variable {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
  [ContinuousSMul ℝ F] [T1Space F]

/-- **Comparison on one neighbourhood.**  Two maps on the same neighbourhood have the same class
if outside a subset `K` of it that is closed in the whole space the segment between their values
avoids zero. -/
theorem localClass_eq_of_segment (c₀ c₁ : ZeroSetChart X F) (hU : c₀.nhd = c₁.nhd) {K : Set X}
    (hK : IsClosed K) (hKU : K ⊆ c₀.nhd)
    (hseg : ∀ (x : X) (hx : x ∈ c₀.nhd), x ∉ K → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • c₀.toMap ⟨x, hx⟩ + s • c₁.toMap ⟨x, hU ▸ hx⟩ ≠ 0) (k : ℕ) :
    c₀.localClass R k = c₁.localClass R k := by
  let N : Set (X × ULift.{u} unitInterval) := Prod.fst ⁻¹' c₀.nhd
  let G : C(N, F) :=
    ⟨fun q => (1 - (q.1.2.down : ℝ)) • c₀.toMap ⟨q.1.1, q.2⟩ +
        (q.1.2.down : ℝ) • c₁.toMap ⟨q.1.1, hU ▸ q.2⟩, by
      have h0 : Continuous fun q : N => (q.1.2.down : ℝ) := by fun_prop
      have h1 : Continuous fun q : N => (⟨q.1.1, q.2⟩ : c₀.nhd) := by fun_prop
      have h2 : Continuous fun q : N => (⟨q.1.1, hU ▸ q.2⟩ : c₁.nhd) := by fun_prop
      exact ((continuous_const.sub h0).smul (c₀.toMap.continuous.comp h1)).add
        (h0.smul (c₁.toMap.continuous.comp h2))⟩
  have hsub : Subtype.val '' (G ⁻¹' {0}) ⊆ Prod.fst ⁻¹' K := by
    rintro _ ⟨⟨⟨x, s⟩, hx⟩, h0, rfl⟩
    by_contra hxK
    exact hseg x hx hxK _ s.down.2 h0
  have hclosed : IsClosed (Subtype.val '' (G ⁻¹' {0})) := by
    have hG : IsClosed (G ⁻¹' {0}) := isClosed_singleton.preimage G.continuous
    obtain ⟨D, hD, hDe⟩ := isClosed_induced_iff.1 hG
    have he : Subtype.val '' (G ⁻¹' {0}) = D ∩ Prod.fst ⁻¹' K := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨(hDe.ge hq : q ∈ Subtype.val ⁻¹' D), hsub ⟨q, hq, rfl⟩⟩
      · rintro p ⟨hp, hpK⟩
        exact ⟨⟨p, hKU hpK⟩, hDe.le hp, rfl⟩
    rw [he]
    exact hD.inter (hK.preimage continuous_fst)
  refine localClass_eq_of_chart_prod_interval R c₀ c₁
    ⟨N, c₀.isOpen_nhd.preimage continuous_fst, G, hclosed⟩
    (fun x hx => hx) (fun x hx => (hU ▸ hx : x ∈ c₀.nhd)) (fun y => ?_) (fun y => ?_)
    (fun x hx => hKU (hsub hx)) (fun x hx => hU ▸ hKU (hsub hx)) k
  · show c₀.toMap y = G _
    simp [G]
  · show c₁.toMap y = G _
    simp [G]

end Segment

/-- The restriction of a chart to an open subset of its neighbourhood on whose boundary inside
the neighbourhood the map does not vanish. -/
@[simps]
def restrict (U : Set X) (hU : IsOpen U) (hUc : U ⊆ c.nhd)
    (hcl : IsClosed (c.zeroSet ∩ U)) : ZeroSetChart X E where
  nhd := U
  isOpen_nhd := hU
  toMap := ⟨fun y => c.toMap ⟨y, hUc y.2⟩, by fun_prop⟩
  isClosed_zeroSet := by
    convert hcl using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(c.mem_zeroSet_iff (hUc y.2)).2 hy, y.2⟩
    · rintro ⟨hx, hxU⟩
      exact ⟨⟨x, hxU⟩, (c.mem_zeroSet_iff (hUc hxU)).1 hx, rfl⟩

/-- **Additivity.**  If the neighbourhood is the disjoint union of finitely many open subsets,
the class is the sum of the classes of the restrictions. -/
theorem localClass_eq_sum {ι : Type u} [Fintype ι] [DecidableEq ι] (d : ι → ZeroSetChart X E)
    (hU : ∀ i, (d i).nhd ⊆ c.nhd)
    (hf : ∀ i (y : (d i).nhd), (d i).toMap y = c.toMap ⟨y, hU i y.2⟩)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => (d i).nhd))
    (hcov : c.nhd ⊆ ⋃ i, (d i).nhd) (k : ℕ) :
    c.localClass R k = ∑ i, (d i).localClass R k := by
  have := c.isIso_map_incl R k
  have hiso := fun i => (d i).isIso_map_incl R k
  -- the pieces inside the neighbourhood
  let W : ι → Set c.nhd := fun i => c.incl ⁻¹' (d i).nhd
  let V : ι → Set c.nhd := fun i => W i ∩ c.puncturedNhd
  have hW : (⋃ i, W i) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov y.2)
    exact mem_iUnion.2 ⟨i, hi⟩
  have hV : (⋃ i, V i) = c.puncturedNhd := by
    rw [← iUnion_inter, hW, univ_inter]
  have hWdisj : Pairwise (Function.onFun Disjoint W) := fun i j hij =>
    (hdisj hij).preimage c.incl
  have hzero : ∀ i, (d i).zeroSet = c.zeroSet ∩ (d i).nhd := by
    intro i
    ext x
    constructor
    · intro hx
      have hxi := (d i).zeroSet_subset hx
      refine ⟨(c.mem_zeroSet_iff (hU i hxi)).2 ?_, hxi⟩
      rw [← hf i ⟨x, hxi⟩]
      exact ((d i).mem_zeroSet_iff hxi).1 hx
    · rintro ⟨hx, hxi⟩
      refine ((d i).mem_zeroSet_iff hxi).2 ?_
      rw [hf i]
      exact (c.mem_zeroSet_iff _).1 hx
  have hres : ∀ i, MapsTo (ContinuousMap.id X) c.zeroSetᶜ (d i).zeroSetᶜ := fun i x hx hx' =>
    hx ((hzero i).le hx').1
  -- the piece `i` as a map of pairs
  let j : ∀ i, C((d i).nhd, c.nhd) := fun i => restrictPair (ContinuousMap.id X) (hU i)
  have hjW : ∀ i, MapsTo (j i) univ (W i) := fun i y _ => y.2
  have hjV : ∀ i, MapsTo (j i) (d i).puncturedNhd (V i) := fun i y hy =>
    ⟨y.2, fun h => hy ((hzero i).ge ⟨h, y.2⟩)⟩
  let inW : ∀ i, relativeHomology R (W i) (V i) inter_subset_left k ⟶
      relativeHomology R (univ : Set c.nhd) c.puncturedNhd (subset_univ _) k := fun i =>
    relativeHomology.map R (ContinuousMap.id c.nhd) inter_subset_left (subset_univ _)
      (mapsTo_univ _ _) (fun _ hy => hy.2) k
  -- two maps out of the homology of the neighbourhood agree if they agree on every piece
  have hext : ∀ {M : ModuleCat.{max u v} R}
      (a b : relativeHomology R (univ : Set c.nhd) c.puncturedNhd (subset_univ _) k ⟶ M),
      (∀ i, inW i ≫ a = inW i ≫ b) → a = b := by
    intro M a b hab
    have hbij := relativeHomology.bijective_toModule_iUnion R W V (fun i => inter_subset_left)
      hWdisj (fun i => ⟨W i, (d i).isOpen_nhd.preimage c.incl.continuous,
        inter_eq_left.2 (subset_iUnion W i)⟩) k
    let mU := relativeHomology.map R (ContinuousMap.id c.nhd)
      (iUnion_mono fun i => (inter_subset_left : V i ⊆ W i)) (subset_univ c.puncturedNhd)
      (mapsTo_univ _ _) (fun _ hx => hV ▸ hx) k
    have : IsIso mU :=
      ⟨relativeHomology.map R (ContinuousMap.id c.nhd) (subset_univ c.puncturedNhd)
        (iUnion_mono fun i => (inter_subset_left : V i ⊆ W i)) (fun _ _ => hW.symm ▸ mem_univ _)
        (fun _ hx => hV.symm ▸ hx) k,
        (relativeHomology.map_comp_eq_map R (ContinuousMap.id_comp _) _ _ _ _ _ _ _
          (fun _ hx => hx) (fun _ hx => hx) k).trans (relativeHomology.map_id R _ _ _ k),
        (relativeHomology.map_comp_eq_map R (ContinuousMap.id_comp _) _ _ _ _ _ _ _
          (fun _ hx => hx) (fun _ hx => hx) k).trans (relativeHomology.map_id R _ _ _ k)⟩
    apply (cancel_epi mU).1
    refine ModuleCat.hom_ext ?_
    refine LinearMap.ext fun z => ?_
    obtain ⟨w, rfl⟩ := hbij.2 z
    induction w using DirectSum.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | of i z =>
      rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      have e : relativeHomology.map R (ContinuousMap.id c.nhd) (inter_subset_left : V i ⊆ W i)
          (iUnion_mono fun i => (inter_subset_left : V i ⊆ W i))
          (fun _ hx => mem_iUnion.2 ⟨i, hx⟩) (fun _ hx => mem_iUnion.2 ⟨i, hx⟩) k ≫ mU = inW i :=
        relativeHomology.map_comp_eq_map R (ContinuousMap.id_comp _) _ _ _ _ _ _ _ _ _ k
      have h1 := hab i
      rw [← e, Category.assoc, Category.assoc] at h1
      exact congrArg (fun φ => φ.hom z) h1
  -- the pieces of a class
  have key : relativeHomology.map R c.toMap (subset_univ c.puncturedNhd) (subset_univ _)
      (mapsTo_univ c.toMap univ) c.mapsTo_toMap k =
    ∑ i, relativeHomology.map R c.incl (subset_univ c.puncturedNhd) (subset_univ c.zeroSetᶜ)
        (mapsTo_univ c.incl univ) c.mapsTo_incl k ≫
      relativeHomology.map R (ContinuousMap.id X) (subset_univ c.zeroSetᶜ)
        (subset_univ (d i).zeroSetᶜ) (mapsTo_univ _ _) (hres i) k ≫
      inv (relativeHomology.map R (d i).incl (subset_univ (d i).puncturedNhd)
        (subset_univ (d i).zeroSetᶜ) (mapsTo_univ (d i).incl univ) (d i).mapsTo_incl k) ≫
      relativeHomology.map R (d i).toMap (subset_univ (d i).puncturedNhd) (subset_univ _)
        (mapsTo_univ (d i).toMap univ) (d i).mapsTo_toMap k := by
    refine hext _ _ fun i => ?_
    -- the homology of the piece comes from the piece `d i`
    have hjiso : IsIso (relativeHomology.map R (j i) (subset_univ (d i).puncturedNhd)
        (inter_subset_left : V i ⊆ W i) (hjW i) (hjV i) k) := by
      refine relativeHomology.isIso_map_of_quasiIso R _ _ _ _ _
        (quasiIso_singularChainMap_of_homotopyEquiv R _
          (Homeomorph.toHomotopyEquiv
            { toFun := restrictPair (j i) (hjW i)
              invFun := fun y => ⟨⟨y.1.1, y.2⟩, mem_univ _⟩
              left_inv := fun y => rfl
              right_inv := fun y => rfl }) (fun _ => rfl))
        (quasiIso_singularChainMap_of_homotopyEquiv R _
          (Homeomorph.toHomotopyEquiv
            { toFun := restrictPair (j i) (hjV i)
              invFun := fun y => ⟨⟨y.1.1, y.2.1⟩, fun h => y.2.2 ((hzero i).le h).1⟩
              left_inv := fun y => rfl
              right_inv := fun y => rfl }) (fun _ => rfl)) k
    let ji := relativeHomology.map R (j i) (subset_univ (d i).puncturedNhd)
      (inter_subset_left : V i ⊆ W i) (hjW i) (hjV i) k
    have hin : MapsTo (j i) (d i).puncturedNhd c.puncturedNhd := fun y hy => (hjV i hy).2
    have e1 : ji ≫ inW i = relativeHomology.map R (j i) (subset_univ (d i).puncturedNhd)
        (subset_univ c.puncturedNhd) (mapsTo_univ _ _) hin k :=
      relativeHomology.map_comp_eq_map R (ContinuousMap.id_comp _) _ _ _ _ _ _ _ _ _ k
    have e2 : MapsTo (c.incl.comp (j i)) (d i).puncturedNhd c.zeroSetᶜ := fun y hy => hin hy
    rw [← cancel_epi ji, ← Category.assoc ji, ← Category.assoc ji, e1,
      relativeHomology.map_comp_eq_map R (rfl : c.toMap.comp (j i) = _) _ _ _ _ _ _ _
        (mapsTo_univ _ _) ((d i).mapsTo_toMap.congr fun y _ => hf i y) k,
      Preadditive.comp_sum, Finset.sum_eq_single i]
    · have e3 : relativeHomology.map R (j i) (subset_univ (d i).puncturedNhd)
          (subset_univ c.puncturedNhd) (mapsTo_univ _ _) hin k ≫
          relativeHomology.map R c.incl (subset_univ c.puncturedNhd) (subset_univ c.zeroSetᶜ)
            (mapsTo_univ c.incl univ) c.mapsTo_incl k ≫
          relativeHomology.map R (ContinuousMap.id X) (subset_univ c.zeroSetᶜ)
            (subset_univ (d i).zeroSetᶜ) (mapsTo_univ _ _) (hres i) k =
          relativeHomology.map R (d i).incl (subset_univ (d i).puncturedNhd)
            (subset_univ (d i).zeroSetᶜ) (mapsTo_univ (d i).incl univ) (d i).mapsTo_incl k := by
        rw [← Category.assoc, relativeHomology.map_comp_eq_map R (rfl : c.incl.comp (j i) = _) _ _ _
          _ _ _ _ (mapsTo_univ _ _) e2 k]
        exact relativeHomology.map_comp_eq_map R rfl _ _ _ _ _ _ _ _ _ k
      have e4 := congrArg (fun φ => φ ≫
        inv (relativeHomology.map R (d i).incl (subset_univ (d i).puncturedNhd)
          (subset_univ (d i).zeroSetᶜ) (mapsTo_univ (d i).incl univ) (d i).mapsTo_incl k) ≫
        relativeHomology.map R (d i).toMap (subset_univ (d i).puncturedNhd) (subset_univ _)
          (mapsTo_univ (d i).toMap univ) (d i).mapsTo_toMap k) e3
      simp only [Category.assoc, IsIso.hom_inv_id_assoc] at e4
      rw [e4]
      exact relativeHomology.map_congr R (ContinuousMap.ext fun y => (hf i y).symm) _ _ _ _ _ _ k
    · intro l _ hl
      have hsub : MapsTo ((ContinuousMap.id X).comp (c.incl.comp (j i))) univ (d l).zeroSetᶜ :=
        fun y _ h => Set.disjoint_left.1 (hdisj hl) ((d l).zeroSet_subset h) y.2
      rw [← Category.assoc, relativeHomology.map_comp_eq_map R (rfl : c.incl.comp (j i) = _) _ _ _
          _ _ _ _ (mapsTo_univ _ _) e2 k, ← Category.assoc,
        relativeHomology.map_comp_eq_map R rfl _ _ _ _ _ _ _ (mapsTo_univ _ _)
          (hsub.mono_left (subset_univ _)) k,
        relativeHomology.map_eq_zero_of_mapsTo R _ _ _ _ _ hsub k, zero_comp]
    · simp
  rw [localClass, key, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localClass, IsIso.inv_hom_id_assoc, ← Category.assoc, toRelative_naturality,
    singularChainMap_id, HomologicalComplex.homologyMap_id, Category.id_comp]

end ZeroSetChart

end AlgebraicTopology
