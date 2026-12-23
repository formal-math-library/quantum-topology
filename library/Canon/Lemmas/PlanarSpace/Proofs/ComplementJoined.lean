/-
Paths in the complement of a closed set, in terms of the local homology at the set.
-/
import Canon.Lemmas.Links2.Proofs.InvarianceOfDomain.ComplementHomology
import Canon.Models.InvarianceOfDomain.H0Bridge

/-!
# Local homology and paths in the complement

Whether two points are joined by a path in the complement of a closed set `N` of a path connected
space `M` is read off from the local homology `H_1(M, M ∖ N)`: the difference of the two points is
the boundary of a class, and this class decides.

## Main results

* `Jordan.joinedIn_compl`: a closed set with `H_1(M, M ∖ N) = 0` does not separate.
* `Jordan.joinedIn_compl_union`: Janiszewski's theorem for closed sets with suitable local homology.
* `Jordan.surjective_fromSpace`: if `N` does not separate, then all of `H_1(M, M ∖ N)` comes from
  `H_1(M)`.
* `Jordan.fromSpace_eq_zero`: the classes of a subspace that is null-homotopic in a larger space
  vanish in local homology.
-/

open Set Topology CategoryTheory LocalHomologyPairs LocalHomologyTransport PuncturedEuclidean
  MayerVietorisExact
open InvarianceOfDomain (pt ε_pt singularHomology₀ε_natural)
open Published2.Links.InvarianceOfDomain (fromSpace connecting connecting_restrict)

universe u

namespace Jordan

section Points

variable {M : Type} [TopologicalSpace M]

/-- Points joined by a path have the same class in `H_0`. -/
theorem pt_eq_of_joined {p q : M} (h : Joined p q) : pt p = pt q := by
  rw [pt, pt, map_eq_of_homotopic ℤ (ContinuousMap.homotopic_const_iff.2 h)]

/-- An inclusion of subsets carries the class of a point to the class of the same point. -/
theorem inclH_pt {S T : Set M} (h : S ⊆ T) (x : S) :
    (inclH ℤ 0 h).hom (pt x) = pt (inclusion h x) := by
  rw [pt, pt, ← ModuleCat.comp_apply, ← Functor.map_comp]
  rfl

/-- In a locally path connected space two points with the same class in `H_0` are joined by a
path. -/
theorem joined_of_pt_eq [LocallyPathConnectedSpace M] {p q : M} (h : pt p = pt q) :
    Joined p q := by
  by_contra hpq
  let U : Set M := pathComponent p
  have hqU : q ∉ U := fun h => hpq (mem_pathComponent_iff.1 h)
  have hcov : interior U ∪ interior Uᶜ = univ := by
    rw [(IsOpen.pathComponent p).interior_eq, (IsClosed.pathComponent p).isOpen_compl.interior_eq,
      union_compl_self]
  let pU : U := ⟨p, mem_pathComponent_self p⟩
  let qV : (Uᶜ : Set M) := ⟨q, hqU⟩
  have hs : mvSum ℤ U Uᶜ 0 (pt pU, -pt qV) = 0 := by
    rw [mvSum, LinearMap.coprod_apply, map_neg, point_toSpace_apply, point_toSpace_apply,
      ← sub_eq_add_neg, sub_eq_zero]
    exact h
  obtain ⟨c, hc⟩ := ((mv_exact_mid ℤ U Uᶜ hcov 0) (pt pU, -pt qV)).1 hs
  have : IsEmpty ↥(U ∩ Uᶜ) := ⟨fun x => x.2.2 x.2.1⟩
  have hc0 : c = 0 := (subsingleton_of_isEmpty ℤ (X := ↥(U ∩ Uᶜ)) 0).elim _ _
  rw [hc0, map_zero] at hc
  have h1 : pt pU = 0 := (congrArg Prod.fst hc).symm
  have := ε_pt pU
  rw [h1, map_zero] at this
  exact zero_ne_one this

end Points

section Joined

variable {M : Type} [TopologicalSpace M]

/-- If any two points of the complement of `N` are joined in it by a path, then every class of
`H_1(M, M ∖ N)` comes from `M`. -/
theorem surjective_fromSpace {N : Set M} (h : ∀ x ∉ N, ∀ y ∉ N, JoinedIn Nᶜ x y) :
    Function.Surjective (fromSpace ℤ N 1).hom := by
  intro s
  refine (pair_exact_rel ℤ (pair (Nᶜ : Set M)) 0 s).1 ?_
  rcases isEmpty_or_nonempty ↥Nᶜ with he | hne
  · exact (subsingleton_of_isEmpty ℤ (X := ↥Nᶜ) 0).elim _ _
  have : PathConnectedSpace ↥Nᶜ :=
    ⟨hne, fun x y => (joinedIn_iff_joined x.2 y.2).1 (h x x.2 y y.2)⟩
  have hinj := (ModuleCat.mono_iff_injective
    (TopCat.singularHomology₀ε (TopCat.of ↥Nᶜ) (ModuleCat.of ℤ ℤ))).1 inferInstance
  refine hinj (Eq.trans ?_ (map_zero _).symm)
  exact (congrArg (fun φ => ModuleCat.Hom.hom φ ((connecting ℤ N 0).hom s))
    (singularHomology₀ε_natural (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) ℤ)).symm.trans
      ((congrArg (TopCat.singularHomology₀ε (TopCat.of M) (ModuleCat.of ℤ ℤ)).hom
        ((pair_exact_δ ℤ (pair (Nᶜ : Set M)) 0 _).2 ⟨s, rfl⟩)).trans (map_zero _))

variable [PathConnectedSpace M]

/-- In a path connected space the difference of two points of the complement of `N` is the
boundary of a class of `H_1(M, M ∖ N)`. -/
theorem exists_connecting_eq {N : Set M} (a b : ↥Nᶜ) :
    ∃ s : LH ℤ M N 1, (connecting ℤ N 0).hom s = pt a - pt b := by
  refine (pair_exact_δ ℤ (pair (Nᶜ : Set M)) 0 _).1 ?_
  refine (map_sub (toSpace ℤ 0 (Nᶜ : Set M)).hom (pt a) (pt b)).trans (sub_eq_zero.2 ?_)
  rw [point_toSpace_apply, point_toSpace_apply]
  exact pt_eq_of_joined (PathConnectedSpace.joined a.1 b.1)

variable [LocallyPathConnectedSpace M]

/-- A closed set `N` with `H_1(M, M ∖ N) = 0` does not separate the space. -/
theorem joinedIn_compl {N : Set M} (hN : IsClosed N) (h : Subsingleton (LH ℤ M N 1)) {a b : M}
    (ha : a ∉ N) (hb : b ∉ N) : JoinedIn Nᶜ a b := by
  have := hN.isOpen_compl.locallyPathConnectedSpace
  refine (joinedIn_iff_joined ha hb).2 (joined_of_pt_eq (sub_eq_zero.1 ?_))
  obtain ⟨s, hs⟩ := exists_connecting_eq (⟨a, ha⟩ : ↥Nᶜ) ⟨b, hb⟩
  exact hs.symm.trans ((congrArg _ (h.elim s 0)).trans (map_zero _))

/-- **Janiszewski's theorem in terms of homology**: let `N₁`, `N₂` be closed sets such that the
classes of `H_1(M)` vanish in `H_1(M, M ∖ N₁)` and in `H_1(M, M ∖ N₂)`, and such that the
restriction from `H_2(M, M ∖ N₁)` to `N₁ ∩ N₂` is surjective.  Two points that neither `N₁` nor
`N₂` separates are not separated by the union. -/
theorem joinedIn_compl_union {N₁ N₂ N : Set M} (h₁ : IsClosed N₁) (h₂ : IsClosed N₂)
    (h : N₁ ∩ N₂ = N) (hN : N ⊆ N₁) (hf₁ : ∀ t, (fromSpace ℤ N₁ 1).hom t = 0)
    (hf₂ : ∀ t, (fromSpace ℤ N₂ 1).hom t = 0) (hs : Function.Surjective (restrict ℤ hN 2))
    {a b : M} (hab₁ : JoinedIn N₁ᶜ a b) (hab₂ : JoinedIn N₂ᶜ a b) :
    JoinedIn (N₁ ∪ N₂)ᶜ a b := by
  subst h
  have ha : a ∉ N₁ ∪ N₂ := fun h => h.elim hab₁.source_mem hab₂.source_mem
  have hb : b ∉ N₁ ∪ N₂ := fun h => h.elim hab₁.target_mem hab₂.target_mem
  have := (h₁.union h₂).isOpen_compl.locallyPathConnectedSpace
  refine (joinedIn_iff_joined ha hb).2 (joined_of_pt_eq (sub_eq_zero.1 ?_))
  obtain ⟨s, hs'⟩ := exists_connecting_eq (⟨a, ha⟩ : ↥(N₁ ∪ N₂)ᶜ) ⟨b, hb⟩
  have key : ∀ {N : Set M} (hN : N ⊆ N₁ ∪ N₂) (_ : ∀ t, (fromSpace ℤ N 1).hom t = 0)
      (_ : JoinedIn Nᶜ a b), restrict ℤ hN 1 s = 0 := by
    intro N hN hf hab
    obtain ⟨t, ht⟩ := (pair_exact_rel ℤ (pair (Nᶜ : Set M)) 0 (restrict ℤ hN 1 s)).1 <|
      (connecting_restrict ℤ hN 0 s).trans <| (congrArg _ hs').trans <|
        (map_sub (inclH ℤ 0 (compl_subset_compl.2 hN)).hom _ _).trans <| sub_eq_zero.2 <| by
          rw [inclH_pt, inclH_pt]
          exact pt_eq_of_joined ((joinedIn_iff_joined _ _).1 hab)
    exact ht.symm.trans (hf t)
  obtain ⟨c, rfl⟩ := ((relMV_exact_union ℤ h₁ h₂ 1) s).1
    (Prod.ext (key subset_union_left hf₁ hab₁) (key subset_union_right hf₂ hab₂))
  obtain ⟨c', rfl⟩ := hs c
  have h0 : relδ ℤ h₁ h₂ 1 (restrict ℤ hN 2 c') = 0 :=
    ((relMV_exact_inter ℤ h₁ h₂ 1) _).2 ⟨(c', 0), by
      simp only [relSum, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_zero, sub_zero]⟩
  exact hs'.symm.trans ((congrArg _ h0).trans (map_zero _))

end Joined

section Embedding

variable (R : Type u) [CommRing R] {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]

/-- The map from the homology of a space to its local homology is natural. -/
theorem lhMap_fromSpace (f : C(M, P)) {K : Set M} {L : Set P} (h : f ⁻¹' L ⊆ K) (k : ℕ)
    (t : H R k M) : lhMap R f h k ((fromSpace R K k).hom t) =
      (fromSpace R L k).hom (((FR R k).map (TopCat.ofHom f)).hom t) := by
  have e : fromSpace R K k ≫ TopPair.singularHomologyMap R (pairMap f h) k =
      (FR R k).map (TopCat.ofHom f) ≫ fromSpace R L k :=
    (HomologicalComplex.homologyMap_comp _ _ k).symm.trans <|
      (congrArg (fun φ => HomologicalComplex.homologyMap φ k)
        (Limits.cokernel.π_desc _ _ _)).trans <| HomologicalComplex.homologyMap_comp _ _ k
  exact congrArg (fun φ => ModuleCat.Hom.hom φ t) e

variable {f : C(M, P)} (hf : IsOpenEmbedding f) {K : Set M} {L : Set P}

include hf

/-- **Excision for an open embedding** `f`: if the closure of `L` lies in the range of `f`, then `f`
induces a bijection from the local homology at the preimage of `L` to that at `L`. -/
theorem bijective_lhMap (hL : closure L ⊆ range f) (hK : f ⁻¹' L = K) (k : ℕ) :
    Function.Bijective (lhMap R f hK.subset k) := by
  let e := hf.isEmbedding.toHomeomorph
  have he : e '' K = Subtype.val ⁻¹' L := by
    subst hK
    exact e.image_preimage (Subtype.val ⁻¹' L)
  have key : lhMap R f hK.subset k = (lhMap R (valMap (range f)) (fun _ hx => hx) k).comp
      (homeoEquiv R e he k).toLinearMap :=
    LinearMap.ext fun a => (lhMap_lhMap R _ _ _ (fun _ => rfl) _ _ hK.subset k a).symm
  rw [key]
  exact (bijective_lhMap_val R hf.isOpen_range hL rfl _ k).comp (homeoEquiv R e he k).bijective

/-- If an open embedding is null-homotopic, the classes of its source in positive degrees vanish in
the local homology at the preimage of a set whose closure lies in the range. -/
theorem fromSpace_eq_zero (hn : f.Nullhomotopic) (hL : closure L ⊆ range f) (hK : f ⁻¹' L = K)
    {k : ℕ} (hk : k ≠ 0) (t : H R k M) : (fromSpace R K k).hom t = 0 := by
  refine (bijective_lhMap R hf hL hK k).1 ?_
  obtain ⟨p, hp⟩ := hn
  have h0 : ((FR R k).map (TopCat.ofHom f)).hom t = 0 := by
    have := subsingleton_of_contractible R (X := PUnit.{u + 1}) hk
    rw [map_eq_of_homotopic R hp, show TopCat.ofHom (ContinuousMap.const M p) =
      TopCat.ofHom (ContinuousMap.const M PUnit.unit) ≫
        TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} p) from rfl, Functor.map_comp,
      ModuleCat.comp_apply]
    exact (congrArg _ (this.elim _ 0)).trans (map_zero _)
  exact (lhMap_fromSpace R f hK.subset k t).trans
    ((congrArg _ h0).trans ((map_zero _).trans (map_zero _).symm))

end Embedding

end Jordan
