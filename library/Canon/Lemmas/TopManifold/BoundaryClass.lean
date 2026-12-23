/-
Boundary classes of the two pieces of a decomposition.
-/
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.TopManifold.BoundaryClass

/-!
# The boundary classes of two complementary pieces

The fundamental class `F` of `X`, taken relative to one piece, is a class of the other piece
relative to its frontier by excision; the connecting map gives the boundary classes.  Their sum
is the boundary of a class which dies relative to either piece, so it vanishes.

## Main results

* `TopManifold.exists_isBoundaryClass_pair`: opposite generators of the homology of the common
  frontier.
* `TopManifold.IsBoundaryClass.eq_of_pair`: the boundary class of a piece is unique.
* `TopManifold.IsBoundaryClass.eq_zero_of_zsmul_eq_zero`: it has infinite order.
-/

open AlgebraicTopology CategoryTheory Set

namespace AlgebraicTopology

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {A B : Set X}

/-- The connecting map `H_{n+1}(A, B) → H_n(B)` is surjective when `H_n(A)` vanishes. -/
theorem relativeHomology.surjective_boundary (h : B ⊆ A) (n : ℕ)
    (hA : Subsingleton ((singularChainComplexB R A).homology n)) :
    Function.Surjective (relativeHomology.boundary R A B h n).hom := fun y =>
  (relativeHomology.inclusionHomologyMap_eq_zero_iff R A B h n y).1 (hA.elim _ _)

end AlgebraicTopology

namespace TopManifold

variable {X : Type} [TopologicalSpace X]

/-- A surjective linear map carries a generator to a generator. -/
private theorem span_apply_eq_top {H H' : Type*} [AddCommGroup H] [Module ℤ H] [AddCommGroup H']
    [Module ℤ H'] (f : H →ₗ[ℤ] H') (hf : Function.Surjective f) {z : H}
    (hz : Submodule.span ℤ {z} = ⊤) : Submodule.span ℤ {f z} = ⊤ := by
  rw [← Set.image_singleton, ← Submodule.map_span, hz, Submodule.map_top,
    LinearMap.range_eq_top.2 hf]

/-- **Two pieces induce opposite orientations on their common boundary.**  Let `U₀` and `U₁` meet
only in their common boundary `S` as compact manifolds, with excision isomorphisms `H_{n+1}(U₀, S) ≅ H_{n+1}(X, U₁)`
and `H_{n+1}(U₁, S) ≅ H_{n+1}(X, U₀)`, let the homology of the pieces vanish in degree `n`, and
that of `U₁` also in degree `n + 1`, and let a generator `F` of `H_{n+1}(X)` restrict to the
orientation at every point.  Then some generator `s` of `H_n(S)` is the boundary class of `U₀`,
and `-s` that of `U₁`. -/
theorem exists_isBoundaryClass_pair {n : ℕ} (o : Orientation (n + 1) X) {U₀ U₁ S : Set X}
    (h₀ : S ⊆ U₀) (h₁ : S ⊆ U₁) (hc₀ : IsCompact U₀) (hc₁ : IsCompact U₁)
    (hm₀ : IsTopologicalManifold (n + 1) U₀) (hm₁ : IsTopologicalManifold (n + 1) U₁)
    (hb₀ : Subtype.val '' boundary (n + 1) U₀ = S) (hb₁ : Subtype.val '' boundary (n + 1) U₁ = S)
    (hi : U₀ ∩ U₁ ⊆ S)
    [e₀ : IsIso (relativeHomology.map ℤ (ContinuousMap.id X) h₀ (subset_univ U₁)
      (mapsTo_univ _ U₀) (fun _ hx => h₁ hx : MapsTo (ContinuousMap.id X) S U₁) (n + 1))]
    [e₁ : IsIso (relativeHomology.map ℤ (ContinuousMap.id X) h₁ (subset_univ U₀)
      (mapsTo_univ _ U₁) (fun _ hx => h₀ hx : MapsTo (ContinuousMap.id X) S U₀) (n + 1))]
    (hU₀ : Subsingleton ((singularChainComplexB ℤ U₀).homology n))
    (hU₁ : Subsingleton ((singularChainComplexB ℤ U₁).homology n))
    (hU₁' : Subsingleton ((singularChainComplexB ℤ U₁).homology (n + 1)))
    {F : (singularChainComplexB ℤ (univ : Set X)).homology (n + 1)}
    (hspan : Submodule.span ℤ {F} = ⊤)
    (hF : ∀ x : ↥(manifoldInterior (n + 1) X),
      (relativeHomology.fromAbsolute ℤ univ ({(x : X)}ᶜ : Set X) (subset_univ _) (n + 1)).hom F =
      (relativeHomology.map ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior (n + 1) X), X))
        (subset_univ ({x}ᶜ : Set ↥(manifoldInterior (n + 1) X)))
        (subset_univ ({(x : X)}ᶜ : Set X))
        (mapsTo_univ _ _) (fun _ hy hyx => hy (Subtype.ext hyx)) (n + 1)).hom (o.toFun x).val) :
    ∃ s : relativeHomology ℤ S ∅ (empty_subset S) n, Submodule.span ℤ {s} = ⊤ ∧
      IsBoundaryClass o U₀ S s ∧ IsBoundaryClass o U₁ S (-s) := by
  let ι₀ := relativeHomology.map ℤ (ContinuousMap.id X) h₀ (subset_univ U₁)
      (mapsTo_univ _ U₀) (fun _ hx => h₁ hx : MapsTo (ContinuousMap.id X) S U₁) (n + 1)
  let ι₁ := relativeHomology.map ℤ (ContinuousMap.id X) h₁ (subset_univ U₀)
      (mapsTo_univ _ U₁) (fun _ hx => h₀ hx : MapsTo (ContinuousMap.id X) S U₀) (n + 1)
  let a₁ := relativeHomology.fromAbsolute ℤ univ U₁ (subset_univ _) (n + 1)
  let a₀ := relativeHomology.fromAbsolute ℤ univ U₀ (subset_univ _) (n + 1)
  set z₀ := (inv ι₀).hom (a₁.hom F) with hz₀def
  set z₁ := (inv ι₁).hom (a₀.hom F) with hz₁def
  have hz₀ : ι₀.hom z₀ = a₁.hom F := congrArg (fun f => f.hom (a₁.hom F)) (IsIso.inv_hom_id ι₀)
  have hz₁ : ι₁.hom z₁ = a₀.hom F := congrArg (fun f => f.hom (a₀.hom F)) (IsIso.inv_hom_id ι₁)
  -- the restrictions at the points of the pieces
  have key : ∀ {U V : Set X} (h : S ⊆ U) (hV : MapsTo (ContinuousMap.id X) S V) (x : X)
      (hxV : x ∉ V) (hm : MapsTo (ContinuousMap.id X) S ({x}ᶜ : Set X))
      (z : relativeHomology ℤ U S h (n + 1)),
      (relativeHomology.map ℤ (ContinuousMap.id X) h (subset_univ V) (mapsTo_univ _ U) hV
        (n + 1)).hom z = (relativeHomology.fromAbsolute ℤ univ V (subset_univ _) (n + 1)).hom F →
      (relativeHomology.map ℤ (ContinuousMap.id X) h (subset_univ ({x}ᶜ : Set X))
        (mapsTo_univ _ U) hm (n + 1)).hom z =
      (relativeHomology.fromAbsolute ℤ univ ({x}ᶜ : Set X) (subset_univ _) (n + 1)).hom F := by
    intro U V h hV x hxV hm z hz
    have hVx : MapsTo (ContinuousMap.id X) V ({x}ᶜ : Set X) := fun y hy hyx =>
      hxV (mem_singleton_iff.1 hyx ▸ hy)
    have e := relativeHomology.map_id_comp_map_id ℤ h (subset_univ V) (subset_univ _)
      (mapsTo_univ _ U) hV (mapsTo_univ _ univ) hVx (mapsTo_univ _ U) hm (n + 1)
    rw [← e, ModuleCat.hom_comp, LinearMap.comp_apply, hz]
    have e' := relativeHomology.fromAbsolute_naturality ℤ (ContinuousMap.id X) (subset_univ V)
      (subset_univ ({x}ᶜ : Set X)) (mapsTo_univ _ univ) hVx (n + 1)
    have h1 : singularChainMap ℤ (restrictPair (ContinuousMap.id X)
        (mapsTo_univ (ContinuousMap.id X) (univ : Set X))) = 𝟙 _ := singularChainMap_id ℤ
    rw [h1, HomologicalComplex.homologyMap_id, Category.id_comp] at e'
    exact congrArg (fun f => f.hom F) e'
  -- the two boundaries add up to zero
  let j₀ := relativeHomology.map ℤ (ContinuousMap.id X) h₀ (subset_univ S) (mapsTo_univ _ U₀)
    (mapsTo_id S) (n + 1)
  let j₁ := relativeHomology.map ℤ (ContinuousMap.id X) h₁ (subset_univ S) (mapsTo_univ _ U₁)
    (mapsTo_id S) (n + 1)
  let aS := relativeHomology.fromAbsolute ℤ univ S (subset_univ _) (n + 1)
  let π₁ := relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ S) (subset_univ U₁)
    (mapsTo_univ _ univ) (fun _ hx => h₁ hx : MapsTo (ContinuousMap.id X) S U₁) (n + 1)
  let π₀ := relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ S) (subset_univ U₀)
    (mapsTo_univ _ univ) (fun _ hx => h₀ hx : MapsTo (ContinuousMap.id X) S U₀) (n + 1)
  have hsum : (relativeHomology.boundary ℤ U₀ S h₀ n).hom z₀ +
      (relativeHomology.boundary ℤ U₁ S h₁ n).hom z₁ = 0 := by
    set w := j₀.hom z₀ + j₁.hom z₁ - aS.hom F with hwdef
    have hS : ∀ {U : Set X} (h : S ⊆ U) (z : relativeHomology ℤ U S h (n + 1)),
        (relativeHomology.boundary ℤ univ S (subset_univ _) n).hom
          ((relativeHomology.map ℤ (ContinuousMap.id X) h (subset_univ S) (mapsTo_univ _ U)
            (mapsTo_id S) (n + 1)).hom z) = (relativeHomology.boundary ℤ U S h n).hom z := by
      intro U h z
      have e := relativeHomology.boundary_naturality ℤ (ContinuousMap.id X) h (subset_univ S)
        (mapsTo_univ _ U) (mapsTo_id S) n
      have h1 : singularChainMap ℤ (restrictPair (ContinuousMap.id X) (mapsTo_id S)) = 𝟙 _ :=
        singularChainMap_id ℤ
      rw [h1, HomologicalComplex.homologyMap_id, Category.comp_id] at e
      exact (congrArg (fun f => f.hom z) e).symm
    have hdF : (relativeHomology.boundary ℤ univ S (subset_univ _) n).hom (aS.hom F) = 0 :=
      congrArg (fun f => f.hom F) (relativeHomology.fromAbsolute_comp_boundary ℤ univ S _ n)
    have ha : ∀ {V : Set X} (hV : MapsTo (ContinuousMap.id X) S V),
        (relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ S) (subset_univ V)
          (mapsTo_univ _ univ) hV (n + 1)).hom (aS.hom F) =
        (relativeHomology.fromAbsolute ℤ univ V (subset_univ _) (n + 1)).hom F := by
      intro V hV
      have e := relativeHomology.fromAbsolute_naturality ℤ (ContinuousMap.id X) (subset_univ S)
        (subset_univ V) (mapsTo_univ _ univ) hV (n + 1)
      have h1 : singularChainMap ℤ (restrictPair (ContinuousMap.id X)
          (mapsTo_univ (ContinuousMap.id X) (univ : Set X))) = 𝟙 _ := singularChainMap_id ℤ
      rw [h1, HomologicalComplex.homologyMap_id, Category.id_comp] at e
      exact congrArg (fun f => f.hom F) e
    have hin : ∀ {U V : Set X} (h : S ⊆ U) (hV : MapsTo (ContinuousMap.id X) S V)
        (z : relativeHomology ℤ U S h (n + 1)),
        (relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ S) (subset_univ V)
          (mapsTo_univ _ univ) hV (n + 1)).hom
          ((relativeHomology.map ℤ (ContinuousMap.id X) h (subset_univ S) (mapsTo_univ _ U)
            (mapsTo_id S) (n + 1)).hom z) =
        (relativeHomology.map ℤ (ContinuousMap.id X) h (subset_univ V) (mapsTo_univ _ U) hV
          (n + 1)).hom z := fun {U V} h hV z =>
      congrArg (fun f => f.hom z) (relativeHomology.map_id_comp_map_id ℤ h (subset_univ S)
        (subset_univ V) (mapsTo_univ _ U) (mapsTo_id S) (mapsTo_univ _ univ) hV
        (mapsTo_univ _ U) hV (n + 1))
    have hzero : ∀ {U : Set X} (h : S ⊆ U) (hV : MapsTo (ContinuousMap.id X) S U)
        (z : relativeHomology ℤ U S h (n + 1)),
        (relativeHomology.map ℤ (ContinuousMap.id X) h (subset_univ U) (mapsTo_univ _ U) hV
          (n + 1)).hom z = 0 := by
      intro U h hV z
      rw [← relativeHomology.map_id_comp_map_id ℤ h subset_rfl (subset_univ U) (mapsTo_id U) hV
        (mapsTo_univ _ U) (mapsTo_id U) (mapsTo_univ _ U) hV (n + 1), ModuleCat.hom_comp,
        LinearMap.comp_apply]
      rw [(relativeHomology.subsingleton_of_subset ℤ (subset_rfl : U ⊆ U) subset_rfl (n + 1)).elim
        ((relativeHomology.map ℤ (ContinuousMap.id X) h subset_rfl (mapsTo_id U) hV (n + 1)).hom z)
        0, map_zero]
    have hw₁ : π₁.hom w = 0 := by
      rw [hwdef, map_sub, map_add, sub_eq_zero]
      exact (congrArg₂ (· + ·) (hin h₀ (fun _ hx => h₁ hx) z₀)
        ((hin h₁ (fun _ hx => h₁ hx) z₁).trans (hzero h₁ _ z₁))).trans
        ((add_zero _).trans (hz₀.trans (ha _).symm))
    have hw₀ : π₀.hom w = 0 := by
      rw [hwdef, map_sub, map_add, sub_eq_zero]
      exact (congrArg₂ (· + ·) ((hin h₀ (fun _ hx => h₀ hx) z₀).trans (hzero h₀ _ z₀))
        (hin h₁ (fun _ hx => h₀ hx) z₁)).trans ((zero_add _).trans (hz₁.trans (ha _).symm))
    obtain ⟨c, hc⟩ := relativeHomology.surjective_boundary h₁ n hU₁
      ((relativeHomology.boundary ℤ univ S (subset_univ _) n).hom w)
    have hd : (relativeHomology.boundary ℤ univ S (subset_univ _) n).hom (w - j₁.hom c) = 0 := by
      rw [map_sub, show (relativeHomology.boundary ℤ univ S (subset_univ _) n).hom (j₁.hom c) =
        (relativeHomology.boundary ℤ U₁ S h₁ n).hom c from hS h₁ c, hc, sub_self]
    obtain ⟨G, hG⟩ := (relativeHomology.boundary_eq_zero_iff ℤ univ S (subset_univ _) n _).1 hd
    have hG₁ : a₁.hom G = 0 := by
      have e := relativeHomology.fromAbsolute_naturality ℤ (ContinuousMap.id X) (subset_univ S)
        (subset_univ U₁) (mapsTo_univ _ univ) (fun _ hx => h₁ hx) (n + 1)
      have h1 : singularChainMap ℤ (restrictPair (ContinuousMap.id X)
          (mapsTo_univ (ContinuousMap.id X) (univ : Set X))) = 𝟙 _ := singularChainMap_id ℤ
      rw [h1, HomologicalComplex.homologyMap_id, Category.id_comp] at e
      refine (congrArg (fun f => f.hom G) e).symm.trans ?_
      show π₁.hom ((relativeHomology.fromAbsolute ℤ univ S (subset_univ _) (n + 1)).hom G) = 0
      rw [hG, map_sub, hw₁, zero_sub, neg_eq_zero]
      exact (hin h₁ _ c).trans (hzero h₁ _ c)
    obtain ⟨y, hy⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ univ U₁ (subset_univ _)
      (n + 1) G).1 hG₁
    rw [hU₁'.elim y 0, map_zero] at hy
    rw [← hy, map_zero, eq_comm, sub_eq_zero] at hG
    have hc0 : c = 0 := by
      apply (ConcreteCategory.bijective_of_isIso ι₁).1
      rw [map_zero]
      rw [hG] at hw₀
      exact (hin h₁ _ c).symm.trans hw₀
    rw [hc0, map_zero] at hc
    rw [hwdef, map_sub, map_add, hdF, sub_zero] at hc
    rw [← hS h₀ z₀, ← hS h₁ z₁]
    exact hc.symm
  refine ⟨(relativeHomology.fromAbsolute ℤ S ∅ (empty_subset S) n).hom
      ((relativeHomology.boundary ℤ U₀ S h₀ n).hom z₀), ?_,
    ⟨hc₀, hm₀, hb₀, h₀, z₀, rfl, fun x hx hxS => ?_⟩,
    ⟨hc₁, hm₁, hb₁, h₁, z₁, ?_, fun x hx hxS => ?_⟩⟩
  · refine span_apply_eq_top _ (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ _ n).2
      (span_apply_eq_top _ (relativeHomology.surjective_boundary h₀ n hU₀) ?_)
    refine span_apply_eq_top (inv ι₀).hom (ConcreteCategory.bijective_of_isIso (inv ι₀)).2
      (span_apply_eq_top a₁.hom (fun y => ?_) hspan)
    exact (relativeHomology.boundary_eq_zero_iff ℤ univ U₁ (subset_univ _) n y).1 (hU₁.elim _ _)
  · exact (key h₀ _ _ (fun h => hxS (hi ⟨hx, h⟩)) _ z₀ hz₀).trans (hF x)
  · rw [← map_neg, eq_neg_of_add_eq_zero_right hsum]
  · exact (key h₁ _ _ (fun h => hxS (hi ⟨h, hx⟩)) _ z₁ hz₁).trans (hF x)

/-- **Uniqueness.**  A piece whose excision map is an isomorphism, with a complementary piece
acyclic in degree `n`, has at most one boundary class, if classes of `X` are detected at one of its
points. -/
theorem IsBoundaryClass.eq_of_pair {n : ℕ} {o : Orientation (n + 1) X} {U₀ U₁ S : Set X}
    (h₀ : S ⊆ U₀) (h₁ : S ⊆ U₁) (hi : U₀ ∩ U₁ ⊆ S)
    [IsIso (relativeHomology.map ℤ (ContinuousMap.id X) h₀ (subset_univ U₁)
      (mapsTo_univ _ U₀) (fun _ hx => h₁ hx : MapsTo (ContinuousMap.id X) S U₁) (n + 1))]
    (hU₁ : Subsingleton ((singularChainComplexB ℤ U₁).homology n))
    (x : ↥(manifoldInterior (n + 1) X)) (hxU : (x : X) ∈ U₀) (hxS : (x : X) ∉ S)
    (hdet : Function.Injective (relativeHomology.fromAbsolute ℤ univ ({(x : X)}ᶜ : Set X)
      (subset_univ _) (n + 1)).hom)
    {s s' : relativeHomology ℤ S ∅ (empty_subset S) n}
    (hs : IsBoundaryClass o U₀ S s) (hs' : IsBoundaryClass o U₀ S s') : s = s' := by
  obtain ⟨-, -, -, _, z, rfl, hz⟩ := hs
  obtain ⟨-, -, -, _, z', rfl, hz'⟩ := hs'
  suffices z = z' by rw [this]
  have hxU₁ : (x : X) ∉ U₁ := fun h => hxS (hi ⟨hxU, h⟩)
  have hm : MapsTo (ContinuousMap.id X) U₁ ({(x : X)}ᶜ : Set X) := fun y hy hyx =>
    hxU₁ (mem_singleton_iff.1 hyx ▸ hy)
  let ι := relativeHomology.map ℤ (ContinuousMap.id X) h₀ (subset_univ U₁)
    (mapsTo_univ _ U₀) (fun _ hx => h₁ hx : MapsTo (ContinuousMap.id X) S U₁) (n + 1)
  apply (ConcreteCategory.bijective_of_isIso ι).1
  obtain ⟨G, hG⟩ := (relativeHomology.boundary_eq_zero_iff ℤ univ U₁ (subset_univ _) n
    (ι.hom (z - z'))).1 (hU₁.elim _ _)
  have e := relativeHomology.fromAbsolute_naturality ℤ (ContinuousMap.id X) (subset_univ U₁)
    (subset_univ ({(x : X)}ᶜ : Set X)) (mapsTo_univ _ univ) hm (n + 1)
  have h1 : singularChainMap ℤ (restrictPair (ContinuousMap.id X)
      (mapsTo_univ (ContinuousMap.id X) (univ : Set X))) = 𝟙 _ := singularChainMap_id ℤ
  rw [h1, HomologicalComplex.homologyMap_id, Category.id_comp] at e
  have e' := relativeHomology.map_id_comp_map_id ℤ h₀ (subset_univ U₁)
    (subset_univ ({(x : X)}ᶜ : Set X)) (mapsTo_univ _ U₀) (fun _ hy => h₁ hy) (mapsTo_univ _ univ)
    hm (mapsTo_univ _ U₀) (fun _ hy hyx => hxS (mem_singleton_iff.1 hyx ▸ hy)) (n + 1)
  have hG0 : G = 0 := by
    apply hdet
    rw [map_zero]
    refine (congrArg (fun f => f.hom G) e).symm.trans ?_
    show (relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ U₁) _ _ hm (n + 1)).hom
      ((relativeHomology.fromAbsolute ℤ univ U₁ (subset_univ _) (n + 1)).hom G) = 0
    rw [hG]
    refine (congrArg (fun f => f.hom (z - z')) e').trans ?_
    rw [map_sub, sub_eq_zero]
    exact (hz x hxU hxS).trans (hz' x hxU hxS).symm
  rw [hG0, map_zero, map_sub, eq_comm, sub_eq_zero] at hG
  exact hG

/-- The boundary class of a piece acyclic in degree `n + 1` has infinite order, if the local
orientation has at one of its points. -/
theorem IsBoundaryClass.eq_zero_of_zsmul_eq_zero {n : ℕ} {o : Orientation (n + 1) X}
    {U S : Set X} {s : relativeHomology ℤ S ∅ (empty_subset S) n}
    (hU : Subsingleton ((singularChainComplexB ℤ U).homology (n + 1)))
    (x : ↥(manifoldInterior (n + 1) X)) (hxU : (x : X) ∈ U) (hxS : (x : X) ∉ S)
    (hμ : ∀ m : ℤ, m • (relativeHomology.map ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior (n + 1) X), X))
        (subset_univ ({x}ᶜ : Set ↥(manifoldInterior (n + 1) X)))
        (subset_univ ({(x : X)}ᶜ : Set X))
        (mapsTo_univ _ _) (fun _ hy hyx => hy (Subtype.ext hyx)) (n + 1)).hom (o.toFun x).val = 0 →
      m = 0)
    (hs : IsBoundaryClass o U S s) {m : ℤ} (hm : m • s = 0) : m = 0 := by
  obtain ⟨-, -, -, h, z, rfl, hz⟩ := hs
  rw [← map_zsmul, ← map_zsmul] at hm
  have hd := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ (empty_subset S) n).1
    (hm.trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := (relativeHomology.boundary_eq_zero_iff ℤ U S h n _).1 hd
  rw [hU.elim y 0, map_zero] at hy
  refine hμ m ?_
  rw [← hz x hxU hxS, ← map_zsmul, ← hy, map_zero]

end TopManifold
