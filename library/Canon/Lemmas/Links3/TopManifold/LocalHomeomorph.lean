/-
Local homology and local homeomorphisms.
-/
import Canon.Lemmas.SingularHomology.LocalMap
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Local homology and local homeomorphisms

Let `p : N → M` be a local homeomorphism to a space with closed points.  An open neighbourhood `U`
of a point `x` of `N` on which `p` is injective identifies `H_i(N | x; R)` with `H_i(U | x; R)` by
excision, and `p` identifies this module with `H_i(M | p x; R)`.  The isomorphism
`H_i(N | x; R) ≅ H_i(M | p x; R)` does not depend on `U`, and it carries locally consistent families
of classes to locally consistent families.

## Main definitions

* `Published3.localHomologyEquiv R hp x i`: the isomorphism `H_i(N | x; R) ≅ H_i(M | p x; R)`.

## Main results

* `Published3.localHomologyEquiv_map`: it can be computed in every open neighbourhood of `x` on
  which `p` is injective.
* `Published3.isLocallyConsistent_localHomologyEquiv_symm`: families of classes are pulled back.
-/

open AlgebraicTopology Set Topology

universe u v

noncomputable section

namespace Published3

variable {N M : Type u} [TopologicalSpace N] [TopologicalSpace M] {p : N → M}

/-- A local homeomorphism is an open embedding of every open set on which it is injective. -/
theorem isOpenEmbedding_restrict (hp : IsLocalHomeomorph p) {U : Set N} (hU : IsOpen U)
    (hi : InjOn p U) : IsOpenEmbedding fun y : U => p y :=
  (hp.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
    hi.injective

/-- A space with a local homeomorphism to a space with closed points has closed points. -/
theorem t1Space_of_isLocalHomeomorph [T1Space M] (hp : IsLocalHomeomorph p) : T1Space N := by
  refine t1Space_iff_exists_open.2 fun x y hxy => ?_
  by_cases h : p x = p y
  · obtain ⟨e, hx, rfl⟩ := hp x
    exact ⟨e.source, e.open_source, hx, fun hy => hxy (e.injOn hx hy h)⟩
  · exact ⟨p ⁻¹' {p y}ᶜ, isOpen_compl_singleton.preimage hp.continuous, h, fun hy => hy rfl⟩

/-- A local homeomorphism is injective on an open neighbourhood of every point. -/
theorem exists_isOpen_injOn (hp : IsLocalHomeomorph p) (x : N) :
    ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ InjOn p U := by
  obtain ⟨e, hx, rfl⟩ := hp x
  exact ⟨e.source, e.open_source, hx, e.injOn⟩

variable (R : Type v) [CommRing R] [T1Space M]

/-- The isomorphism `H_i(N | x; R) ≅ H_i(M | p x; R)` for a local homeomorphism `p` which is
injective on the open neighbourhood `U` of `x`: both modules are identified with `H_i(U | x; R)`,
the first by the inclusion of `U` and the second by `p`. -/
def localHomologyEquivOn (hp : IsLocalHomeomorph p) {U : Set N} (hU : IsOpen U) (hi : InjOn p U)
    (x : U) (i : ℕ) :
    homologyAlong R ({(x : N)} : Set N) i ≃ₗ[R] homologyAlong R ({p x} : Set M) i :=
  have := t1Space_of_isLocalHomeomorph hp
  (LinearEquiv.ofBijective (homologyAlong.map R (Subtype.val : U → N) _ _ x i).hom
      (homologyAlong.bijective_map R _ hU.isOpenEmbedding_subtypeVal x i)).symm ≪≫ₗ
    LinearEquiv.ofBijective (homologyAlong.map R (fun y : U => p y) _ _ x i).hom
      (homologyAlong.bijective_map R _ (isOpenEmbedding_restrict hp hU hi) x i)

/-- The isomorphism carries the image of a class of `H_i(U | x; R)` in `N` to its image in `M`. -/
theorem localHomologyEquivOn_map (hp : IsLocalHomeomorph p) {U : Set N} (hU : IsOpen U)
    (hi : InjOn p U) (x : U) (i : ℕ) (α : homologyAlong R ({x} : Set U) i) :
    localHomologyEquivOn R hp hU hi x i
        ((homologyAlong.map R (Subtype.val : U → N) continuous_subtype_val
          Subtype.val_injective x i).hom α) =
      (homologyAlong.map R (fun y : U => p y) (hp.continuous.comp continuous_subtype_val)
        hi.injective x i).hom α := by
  have := t1Space_of_isLocalHomeomorph hp
  exact congrArg (LinearEquiv.ofBijective (homologyAlong.map R (fun y : U => p y) _ _ x i).hom
      (homologyAlong.bijective_map R _ (isOpenEmbedding_restrict hp hU hi) x i))
    ((LinearEquiv.ofBijective (homologyAlong.map R (Subtype.val : U → N) _ _ x i).hom
      (homologyAlong.bijective_map R _ hU.isOpenEmbedding_subtypeVal x i)).symm_apply_apply α)

/-- The isomorphism does not change when the neighbourhood is made smaller. -/
theorem localHomologyEquivOn_of_subset (hp : IsLocalHomeomorph p) {U V : Set N} (hU : IsOpen U)
    (hi : InjOn p U) (hV : IsOpen V) (h : V ⊆ U) (x : V) (i : ℕ) :
    localHomologyEquivOn R hp hV (hi.mono h) x i =
      localHomologyEquivOn R hp hU hi (inclusion h x) i := by
  have := t1Space_of_isLocalHomeomorph hp
  ext β
  obtain ⟨γ, rfl⟩ := (homologyAlong.bijective_map R _ hV.isOpenEmbedding_subtypeVal x i).2 β
  have h₁ := homologyAlong.map_map R (inclusion h) (continuous_inclusion h)
    (inclusion_injective h) (Subtype.val : U → N) continuous_subtype_val Subtype.val_injective x i γ
  have h₂ := homologyAlong.map_map R (inclusion h) (continuous_inclusion h)
    (inclusion_injective h) (fun y : U => p y) (hp.continuous.comp continuous_subtype_val)
    hi.injective x i γ
  exact (localHomologyEquivOn_map R hp hV (hi.mono h) x i γ).trans
    (h₂.symm.trans ((localHomologyEquivOn_map R hp hU hi (inclusion h x) i _).symm.trans
      (congrArg (localHomologyEquivOn R hp hU hi (inclusion h x) i) h₁)))

/-- The **isomorphism of local homology** `p_* : H_i(N | x; R) ≅ H_i(M | p x; R)` induced by a local
homeomorphism `p : N → M`: both modules are identified with `H_i(U | x; R)`, for an open
neighbourhood `U` of `x` on which `p` is injective.  The choice of `U` does not matter
(`localHomologyEquiv_eq`). -/
def localHomologyEquiv (hp : IsLocalHomeomorph p) (x : N) (i : ℕ) :
    homologyAlong R ({x} : Set N) i ≃ₗ[R] homologyAlong R ({p x} : Set M) i :=
  localHomologyEquivOn R hp (exists_isOpen_injOn hp x).choose_spec.1
    (exists_isOpen_injOn hp x).choose_spec.2.2
    ⟨x, (exists_isOpen_injOn hp x).choose_spec.2.1⟩ i

/-- The isomorphism of local homology can be computed in every open neighbourhood of the point on
which the local homeomorphism is injective. -/
theorem localHomologyEquiv_eq (hp : IsLocalHomeomorph p) {U : Set N} (hU : IsOpen U)
    (hi : InjOn p U) (x : U) (i : ℕ) :
    localHomologyEquiv R hp x i = localHomologyEquivOn R hp hU hi x i :=
  (localHomologyEquivOn_of_subset R hp _ _ ((exists_isOpen_injOn hp (x : N)).choose_spec.1.inter hU)
      inter_subset_left ⟨x, (exists_isOpen_injOn hp (x : N)).choose_spec.2.1, x.2⟩ i).symm.trans
    (localHomologyEquivOn_of_subset R hp hU hi _ inter_subset_right _ i)

/-- The isomorphism of local homology carries the image in `N` of a class of `H_i(U | x; R)` to its
image in `M`, for an open set `U` on which the local homeomorphism is injective. -/
theorem localHomologyEquiv_map (hp : IsLocalHomeomorph p) {U : Set N} (hU : IsOpen U)
    (hi : InjOn p U) (x : U) (i : ℕ) (α : homologyAlong R ({x} : Set U) i) :
    localHomologyEquiv R hp x i
        ((homologyAlong.map R (Subtype.val : U → N) continuous_subtype_val
          Subtype.val_injective x i).hom α) =
      (homologyAlong.map R (fun y : U => p y) (hp.continuous.comp continuous_subtype_val)
        hi.injective x i).hom α := by
  rw [localHomologyEquiv_eq R hp hU hi]
  exact localHomologyEquivOn_map R hp hU hi x i α

/-- For an injective local homeomorphism the isomorphism of local homology is the map induced on the
pairs of a space and the complement of a point. -/
theorem localHomologyEquiv_apply_of_injective (hp : IsLocalHomeomorph p) (hi : Function.Injective p)
    (x : N) (i : ℕ) (β : homologyAlong R ({x} : Set N) i) :
    localHomologyEquiv R hp x i β = (homologyAlong.map R p hp.continuous hi x i).hom β := by
  have := t1Space_of_isLocalHomeomorph hp
  obtain ⟨γ, rfl⟩ := (homologyAlong.bijective_map R (Subtype.val : ↥(univ : Set N) → N)
    isOpen_univ.isOpenEmbedding_subtypeVal ⟨x, mem_univ x⟩ i).2 β
  exact (localHomologyEquiv_map R hp isOpen_univ hi.injOn ⟨x, mem_univ x⟩ i γ).trans
    (homologyAlong.map_map R _ continuous_subtype_val Subtype.val_injective p hp.continuous hi _ i
      γ).symm

/-- The isomorphism of local homology of a composite of local homeomorphisms is the composite of the
isomorphisms. -/
theorem localHomologyEquiv_comp {L : Type u} [TopologicalSpace L] [T1Space L] {q : M → L}
    (hq : IsLocalHomeomorph q) (hp : IsLocalHomeomorph p) (x : N) (i : ℕ)
    (β : homologyAlong R ({x} : Set N) i) :
    localHomologyEquiv R (hq.comp hp) x i β =
      localHomologyEquiv R hq (p x) i (localHomologyEquiv R hp x i β) := by
  have := t1Space_of_isLocalHomeomorph hp
  obtain ⟨U, hU, hx, hi⟩ := exists_isOpen_injOn hp x
  obtain ⟨V, hV, hy, hj⟩ := exists_isOpen_injOn hq (p x)
  have hW : IsOpen (U ∩ p ⁻¹' V) := hU.inter (hV.preimage hp.continuous)
  have hiW : InjOn p (U ∩ p ⁻¹' V) := hi.mono inter_subset_left
  have hjW : InjOn (q ∘ p) (U ∩ p ⁻¹' V) := hj.comp hiW fun _ h => h.2
  obtain ⟨γ, rfl⟩ := (homologyAlong.bijective_map R _ hW.isOpenEmbedding_subtypeVal
    ⟨x, hx, hy⟩ i).2 β
  let g : ↥(U ∩ p ⁻¹' V) → V := fun w => ⟨p w, w.2.2⟩
  have hg : Continuous g := (hp.continuous.comp continuous_subtype_val).subtype_mk _
  have hgi : Function.Injective g := fun a b h => hiW.injective (congrArg Subtype.val h)
  have h₁ := homologyAlong.map_map R g hg hgi (Subtype.val : V → M) continuous_subtype_val
    Subtype.val_injective ⟨x, hx, hy⟩ i γ
  have h₂ := homologyAlong.map_map R g hg hgi (fun y : V => q y)
    (hq.continuous.comp continuous_subtype_val) hj.injective ⟨x, hx, hy⟩ i γ
  exact (localHomologyEquiv_map R (hq.comp hp) hW hjW ⟨x, hx, hy⟩ i γ).trans
    (h₂.symm.trans ((localHomologyEquiv_map R hq hV hj ⟨p x, hy⟩ i _).symm.trans
      (congrArg (localHomologyEquiv R hq (p x) i)
        (h₁.trans (localHomologyEquiv_map R hp hW hiW ⟨x, hx, hy⟩ i γ).symm))))

variable {R}

/-- The isomorphism of local homology carries generators to generators. -/
theorem span_localHomologyEquiv_symm_eq_top (hp : IsLocalHomeomorph p) (x : N) {i : ℕ}
    {α : homologyAlong R ({p x} : Set M) i} (h : Submodule.span R {α} = ⊤) :
    Submodule.span R {(localHomologyEquiv R hp x i).symm α} = ⊤ := by
  rw [← Set.image_singleton, ← LinearEquiv.coe_toLinearMap, Submodule.span_image, h,
    Submodule.map_top, LinearEquiv.range]

/-- **Locally consistent families are pulled back along local homeomorphisms.** -/
theorem isLocallyConsistent_localHomologyEquiv_symm [RegularSpace M] (hp : IsLocalHomeomorph p)
    {i : ℕ} {μ : ∀ y : M, homologyAlong R ({y} : Set M) i} (hμ : IsLocallyConsistent R i μ) :
    IsLocallyConsistent R i fun x => (localHomologyEquiv R hp x i).symm (μ (p x)) := by
  have := t1Space_of_isLocalHomeomorph hp
  intro x
  obtain ⟨U, hU, hx, hi⟩ := exists_isOpen_injOn hp x
  obtain ⟨γ, hγ⟩ := homologyAlong.exists_map_eq (Subtype.val : U → N) hU.isOpenEmbedding_subtypeVal
    fun y => (localHomologyEquiv R hp y i).symm (μ (p y))
  have hγ' : IsLocallyConsistent R i γ :=
    hμ.of_map_eq (fun y : U => p y) (isOpenEmbedding_restrict hp hU hi) fun w =>
      (localHomologyEquiv_map R hp hU hi w i (γ w)).symm.trans
        ((congrArg (localHomologyEquiv R hp w i) (hγ w)).trans (LinearEquiv.apply_symm_apply _ _))
  exact hγ'.exists_of_map_eq (Subtype.val : U → N) hU.isOpenEmbedding_subtypeVal hγ ⟨x, hx⟩

end Published3
