import Canon.Lemmas.SingularHomology.CyclicCoveringMayerVietoris
import Canon.Lemmas.SingularHomology.OpenSquare
import Canon.AlgebraicTopology.SingularChainComplex
import Mathlib.RepresentationTheory.Basic

/-!
# Elements of a group ring that kill the homology of invariant subspaces

Let a group `G` act on a space `X` by homeomorphisms, `ρ : G →* (X ≃ₜ X)`.  The singular homology
of an invariant subspace `W` is a representation of `G`, hence a module over the group ring.
This file shows how to find elements of the group ring that kill this module:

* if the homeomorphism of a group element `g ≠ 1` restricts to a self-map of `W` that is
  homotopic to the identity, then `g - 1` kills the homology of `W` (for instance when `X` is a
  covering space, `g` a covering transformation, and `W` lies above a set on which a circle acts
  with orbits that lift to paths from a point to its image under `g`);
* if `a`, `b`, `c` kill the homology of two open invariant subspaces and of their intersection,
  then `a * b * c` kills that of their union, by the Mayer–Vietoris sequence, whose maps commute
  with the action;
* hence a power of `a` kills the homology of a finite union, if `a` kills that of all the
  intersections.

## Main definitions

* `SingularHomology.restrictAct`: the restriction of the action to an invariant subspace.
* `SingularHomology.subspaceHomologyRep`: the representation on the homology of an invariant
  subspace.
* `SingularHomology.IsKilledBy ρ M W a`: the subspace `W` is invariant and the element `a` of
  the group ring kills its homology with coefficients in `M` in every degree.

## Main results

* `SingularHomology.asAlgebraHom_of_sub_one_eq_zero_of_homotopic`,
  `SingularHomology.isKilledBy_of_homotopic`: the criterion by a homotopy.
* `SingularHomology.IsKilledBy.union`: the union of two open subspaces, killed by the product.
* `SingularHomology.IsKilledBy.biUnion`, `SingularHomology.IsKilledBy.biUnion_of_pairwise`:
  finite unions, killed by a power.
-/

universe w v t

open CategoryTheory Limits AlgebraicTopology

namespace SingularHomology

section Algebra

variable {k G : Type*} [CommRing k] [Monoid G] {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]

/-- A linear map that commutes with the action of every group element commutes with the action
of every element of the group ring. -/
theorem comp_asAlgebraHom_of_comm (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (f : V₁ →ₗ[k] V₂) (hf : ∀ g, f ∘ₗ ρ₁ g = ρ₂ g ∘ₗ f) (r : MonoidAlgebra k G) :
    f ∘ₗ ρ₁.asAlgebraHom r = ρ₂.asAlgebraHom r ∘ₗ f := by
  induction r using MonoidAlgebra.induction_on with
  | of g => rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]; exact hf g
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, hx]

/-- The same, on elements. -/
theorem apply_asAlgebraHom_of_comm (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (f : V₁ →ₗ[k] V₂) (hf : ∀ g, f ∘ₗ ρ₁ g = ρ₂ g ∘ₗ f) (r : MonoidAlgebra k G) (x : V₁) :
    f (ρ₁.asAlgebraHom r x) = ρ₂.asAlgebraHom r (f x) :=
  LinearMap.congr_fun (comp_asAlgebraHom_of_comm ρ₁ ρ₂ f hf r) x

end Algebra

section Action

variable {X : Type w} [TopologicalSpace X] {G : Type*} [Group G] (ρ : G →* (X ≃ₜ X))

/-- The restriction to an invariant subspace of the homeomorphism by which a group element
acts. -/
def restrictAct {W : Set X} (hW : ∀ g, Set.MapsTo (ρ g) W W) (g : G) : C(W, W) :=
  restrictPair ((ρ g : X ≃ₜ X) : C(X, X)) (hW g)

/-- The restricted action of a group element sends a point of `W` to its image. -/
@[simp]
theorem coe_restrictAct_apply {W : Set X} (hW : ∀ g, Set.MapsTo (ρ g) W W) (g : G) (x : W) :
    (restrictAct ρ hW g x : X) = ρ g x :=
  rfl

variable {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The representation of a group that acts on a space by homeomorphisms on the singular
homology of an invariant subspace. -/
noncomputable def subspaceHomologyRep {W : Set X} (hW : ∀ g, Set.MapsTo (ρ g) W W) (n : ℕ) :
    Representation R G (subspaceHomology M W n) where
  toFun g := (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
    (TopCat.ofHom (restrictAct ρ hW g))).hom
  map_one' := by
    have h : TopCat.ofHom (restrictAct ρ hW 1) = 𝟙 (TopCat.of W) := by
      ext x
      show ρ 1 (x : X) = x
      rw [map_one]
      rfl
    rw [h, CategoryTheory.Functor.map_id]
    rfl
  map_mul' g g' := by
    have h : TopCat.ofHom (restrictAct ρ hW (g * g')) =
        TopCat.ofHom (restrictAct ρ hW g') ≫ TopCat.ofHom (restrictAct ρ hW g) := by
      ext x
      show ρ (g * g') (x : X) = ρ g (ρ g' (x : X))
      rw [map_mul]
      rfl
    rw [h, CategoryTheory.Functor.map_comp]
    rfl

/-- The action of a group element on the homology of an invariant subspace is the map induced
by the restriction of its homeomorphism. -/
theorem subspaceHomologyRep_apply {W : Set X} (hW : ∀ g, Set.MapsTo (ρ g) W W) (n : ℕ) (g : G) :
    subspaceHomologyRep ρ M hW n g =
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
        (TopCat.ofHom (restrictAct ρ hW g))).hom :=
  rfl

/-- The map induced on homology by the inclusion of an invariant subspace into a larger one
commutes with the action of the group. -/
theorem subspaceInclusion_comp_subspaceHomologyRep {W W' : Set X} (h : W ⊆ W')
    (hW : ∀ g, Set.MapsTo (ρ g) W W) (hW' : ∀ g, Set.MapsTo (ρ g) W' W') (n : ℕ) (g : G) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
        (subspaceInclusion h)).hom ∘ₗ subspaceHomologyRep ρ M hW n g =
      subspaceHomologyRep ρ M hW' n g ∘ₗ
        (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
          (subspaceInclusion h)).hom := by
  have e : TopCat.ofHom (restrictAct ρ hW g) ≫ subspaceInclusion h =
      subspaceInclusion h ≫ TopCat.ofHom (restrictAct ρ hW' g) := rfl
  have h1 := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
    f).hom) e
  simp only [Functor.map_comp, ModuleCat.hom_comp] at h1
  exact h1

/-- If the restriction to an invariant subspace `W` of the homeomorphism of a group element `g`
is homotopic to the identity map of `W`, then `g` acts as the identity on the homology of
`W`. -/
theorem subspaceHomologyRep_eq_one_of_homotopic {W : Set X} (hW : ∀ g, Set.MapsTo (ρ g) W W)
    {g : G} (h : (ContinuousMap.id W).Homotopic (restrictAct ρ hW g)) (n : ℕ) :
    subspaceHomologyRep ρ M hW n g = 1 := by
  have e := singularHomologyFunctor_map_eq_of_homotopic M n
    (f := TopCat.ofHom (ContinuousMap.id W)) (g := TopCat.ofHom (restrictAct ρ hW g)) h
  have e' : TopCat.ofHom (ContinuousMap.id W) = 𝟙 (TopCat.of W) := rfl
  rw [subspaceHomologyRep_apply, ← e, e', CategoryTheory.Functor.map_id]
  rfl

/-- If the restriction to an invariant subspace `W` of the homeomorphism of a group element `g`
is homotopic to the identity map of `W`, then the element `g - 1` of the group ring kills the
homology of `W`. -/
theorem asAlgebraHom_of_sub_one_eq_zero_of_homotopic {W : Set X}
    (hW : ∀ g, Set.MapsTo (ρ g) W W) {g : G}
    (h : (ContinuousMap.id W).Homotopic (restrictAct ρ hW g)) (n : ℕ) :
    (subspaceHomologyRep ρ M hW n).asAlgebraHom (MonoidAlgebra.of R G g - 1) = 0 := by
  rw [map_sub, map_one, Representation.asAlgebraHom_of,
    subspaceHomologyRep_eq_one_of_homotopic ρ M hW h n, sub_self]

/-- The element `a` of the group ring *kills the homology* of the subspace `W` of a space with
an action of a group `G` by homeomorphisms: `W` is invariant, and `a` acts as zero on the
singular homology of `W` with coefficients in `M` in every degree. -/
def IsKilledBy (W : Set X) (a : MonoidAlgebra R G) : Prop :=
  ∃ hW : ∀ g, Set.MapsTo (ρ g) W W, ∀ n, (subspaceHomologyRep ρ M hW n).asAlgebraHom a = 0

/-- An invariant subspace on which the homeomorphism of a group element `g` is homotopic to the
identity has homology killed by `g - 1`. -/
theorem isKilledBy_of_homotopic {W : Set X} (hW : ∀ g, Set.MapsTo (ρ g) W W) {g : G}
    (h : (ContinuousMap.id W).Homotopic (restrictAct ρ hW g)) :
    IsKilledBy ρ M W (MonoidAlgebra.of R G g - 1) :=
  ⟨hW, fun n => asAlgebraHom_of_sub_one_eq_zero_of_homotopic ρ M hW h n⟩

/-- The homology of a subspace without points is killed by every element of the group ring: it
vanishes. -/
theorem isKilledBy_of_eq_empty {W : Set X} (h : W = ∅) (a : MonoidAlgebra R G) :
    IsKilledBy ρ M W a := by
  subst h
  refine ⟨fun g x hx => hx.elim, fun n => ?_⟩
  have hs : Subsingleton (subspaceHomology M (∅ : Set X) n) := by
    cases n with
    | zero =>
      exact (singularHomologyZeroLinearEquivOfTotallyDisconnected M
        (∅ : Set X)).toEquiv.subsingleton
    | succ n =>
      exact subsingleton_singularHomology_of_totallyDisconnectedSpace M (Nat.succ_ne_zero n)
        (∅ : Set X)
  ext x
  exact Subsingleton.elim _ _

variable {ρ M}

/-- If `a` kills the homology of `W`, so does `b * a`. -/
theorem IsKilledBy.mul_left {W : Set X} {a : MonoidAlgebra R G} (h : IsKilledBy ρ M W a)
    (b : MonoidAlgebra R G) : IsKilledBy ρ M W (b * a) := by
  obtain ⟨hW, h⟩ := h
  exact ⟨hW, fun n => by rw [map_mul, h n, mul_zero]⟩

/-- If `a` kills the homology of `W`, so does `a * b`. -/
theorem IsKilledBy.mul_right {W : Set X} {a : MonoidAlgebra R G} (h : IsKilledBy ρ M W a)
    (b : MonoidAlgebra R G) : IsKilledBy ρ M W (a * b) := by
  obtain ⟨hW, h⟩ := h
  exact ⟨hW, fun n => by rw [map_mul, h n, zero_mul]⟩

/-- If a power of `a` kills the homology of `W`, so does every higher power. -/
theorem IsKilledBy.pow_of_le {W : Set X} {a : MonoidAlgebra R G} {m n : ℕ}
    (h : IsKilledBy ρ M W (a ^ m)) (hmn : m ≤ n) : IsKilledBy ρ M W (a ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  exact h.mul_right _

/-- The value of the difference of two morphisms of modules, as a morphism from the
biproduct. -/
private theorem biprod_desc_neg_hom_apply {S : Type*} [Ring S] {M N K : ModuleCat.{t} S}
    (f : M ⟶ K) (g : N ⟶ K) (m : ↑(M ⊞ N)) :
    (biprod.desc f (-g)).hom m = f.hom ((biprod.fst : M ⊞ N ⟶ M).hom m) -
      g.hom ((biprod.snd : M ⊞ N ⟶ N).hom m) := by
  have h := congrArg (fun φ => φ.hom m) (biprod.desc_eq (f := f) (g := -g))
  simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply, ← sub_eq_add_neg] using h

/-- **Mayer–Vietoris for homology killed by elements of the group ring.**  If `a`, `b`, `c`
kill the homology of two open invariant subspaces `A`, `B` and of `A ∩ B`, then `a * b * c`
kills the homology of `A ∪ B`: the maps of the Mayer–Vietoris sequence commute with the action
of the group. -/
theorem IsKilledBy.union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    {a b c : MonoidAlgebra R G} (tA : IsKilledBy ρ M A a) (tB : IsKilledBy ρ M B b)
    (tAB : IsKilledBy ρ M (A ∩ B) c) : IsKilledBy ρ M (A ∪ B) (a * b * c) := by
  obtain ⟨iA, ha⟩ := tA
  obtain ⟨iB, hb⟩ := tB
  obtain ⟨iAB, hc⟩ := tAB
  have iU : ∀ g, Set.MapsTo (ρ g) (A ∪ B) (A ∪ B) := fun g x hx =>
    hx.elim (fun h => Or.inl (iA g h)) (fun h => Or.inr (iB g h))
  refine ⟨iU, fun n => ?_⟩
  have sq := isMayerVietorisSquare_of_isOpen hA hB
  have eA := fun m => subspaceInclusion_comp_subspaceHomologyRep ρ M
    (Set.subset_union_left : A ⊆ A ∪ B) iA iU m
  have eB := fun m => subspaceInclusion_comp_subspaceHomologyRep ρ M
    (Set.subset_union_right : B ⊆ A ∪ B) iB iU m
  -- the product of the elements that kill the homology of the two pieces kills the classes
  -- that come from the two pieces
  have key : ∀ (m : ℕ) (u : subspaceHomology M A m) (v : subspaceHomology M B m),
      (subspaceHomologyRep ρ M iU m).asAlgebraHom (a * b)
        ((((singularHomologyFunctor (ModuleCat.{max w t} R) m).obj M).map
            (subspaceInclusion (Set.subset_union_left : A ⊆ A ∪ B))).hom u -
          (((singularHomologyFunctor (ModuleCat.{max w t} R) m).obj M).map
            (subspaceInclusion (Set.subset_union_right : B ⊆ A ∪ B))).hom v) = 0 := by
    intro m u v
    rw [map_sub, ← apply_asAlgebraHom_of_comm _ _ _ (eA m),
      ← apply_asAlgebraHom_of_comm _ _ _ (eB m)]
    have h1 : (subspaceHomologyRep ρ M iA m).asAlgebraHom (a * b) u = 0 := by
      rw [map_mul, ha m, zero_mul, LinearMap.zero_apply]
    have h2 : (subspaceHomologyRep ρ M iB m).asAlgebraHom (a * b) v = 0 := by
      rw [map_mul, hb m, mul_zero, LinearMap.zero_apply]
    rw [h1, h2, map_zero, map_zero, sub_zero]
  cases n with
  | zero =>
    ext x
    rw [map_mul, Module.End.mul_apply, LinearMap.zero_apply]
    obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective _).1 (sq.epi_desc_zero M)
      ((subspaceHomologyRep ρ M iU 0).asAlgebraHom c x)
    rw [biprod_desc_neg_hom_apply] at hm
    rw [← hm, key 0]
  | succ n =>
    have eδ : ∀ g, (sq.δ M n).hom ∘ₗ subspaceHomologyRep ρ M iU (n + 1) g =
        subspaceHomologyRep ρ M iAB n g ∘ₗ (sq.δ M n).hom := by
      intro g
      have h3 := sq.δ_naturality M sq (TopCat.ofHom (restrictAct ρ iAB g))
        (TopCat.ofHom (restrictAct ρ iA g)) (TopCat.ofHom (restrictAct ρ iB g))
        (TopCat.ofHom (restrictAct ρ iU g)) rfl rfl rfl rfl n
      have h4 := congrArg ModuleCat.Hom.hom h3
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h4
      exact h4.symm
    ext x
    rw [map_mul, Module.End.mul_apply, LinearMap.zero_apply]
    have hδ : (sq.δ M n).hom ((subspaceHomologyRep ρ M iU (n + 1)).asAlgebraHom c x) = 0 := by
      rw [apply_asAlgebraHom_of_comm _ _ _ eδ, hc n, LinearMap.zero_apply]
    obtain ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff _).1 (sq.exact₃ M n) _ hδ
    replace hm : (biprod.desc
        (((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).map
          (subspaceInclusion (Set.subset_union_left : A ⊆ A ∪ B)))
        (-((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).map
          (subspaceInclusion (Set.subset_union_right : B ⊆ A ∪ B)))).hom m =
        (subspaceHomologyRep ρ M iU (n + 1)).asAlgebraHom c x := hm
    rw [biprod_desc_neg_hom_apply] at hm
    rw [← hm, key (n + 1)]

/-- **Homology of a finite union killed by a power.**  Let `W i` be open subspaces of a space
with an action of a group.  If an element `a` of the group ring kills the homology of the
intersection of every non-empty subfamily of a finite family of `k` of them, then
`a ^ (2 ^ k - 1)` kills the homology of the union of the family. -/
theorem IsKilledBy.biUnion {ι : Type*} (s : Finset ι) {a : MonoidAlgebra R G} :
    ∀ W : ι → Set X, (∀ i ∈ s, IsOpen (W i)) →
      (∀ t : Finset ι, t ⊆ s → t.Nonempty → IsKilledBy ρ M (⋂ i ∈ t, W i) a) →
      IsKilledBy ρ M (⋃ i ∈ s, W i) (a ^ (2 ^ s.card - 1)) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · intro W _ _
    exact isKilledBy_of_eq_empty ρ M (by simp) _
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    intro W _ h
    have h1 := h {i} subset_rfl (Finset.singleton_nonempty i)
    rw [Finset.set_biInter_singleton, ← Finset.set_biUnion_singleton i W] at h1
    simpa using h1
  | cons i s hi hs ih =>
    intro W hW h
    rw [Finset.cons_eq_insert, Finset.set_biUnion_insert]
    have hsub : s ⊆ Finset.cons i s hi := Finset.subset_cons hi
    have h1 : IsKilledBy ρ M (W i) a := by
      have h1 := h {i} (Finset.singleton_subset_iff.2 (Finset.mem_cons_self i s))
        (Finset.singleton_nonempty i)
      rwa [Finset.set_biInter_singleton] at h1
    have h2 : IsKilledBy ρ M (⋃ j ∈ s, W j) (a ^ (2 ^ s.card - 1)) :=
      ih W (fun j hj => hW j (hsub hj)) fun t ht htn => h t (ht.trans hsub) htn
    have h3 : IsKilledBy ρ M (W i ∩ ⋃ j ∈ s, W j) (a ^ (2 ^ s.card - 1)) := by
      rw [Set.inter_iUnion₂]
      refine ih (fun j => W i ∩ W j)
        (fun j hj => (hW i (Finset.mem_cons_self i s)).inter (hW j (hsub hj))) fun t ht htn => ?_
      have h1 := h (insert i t) (by
        rw [Finset.cons_eq_insert]
        exact Finset.insert_subset_insert i ht) (Finset.insert_nonempty i t)
      rw [Finset.set_biInter_insert] at h1
      have e : (⋂ j ∈ t, W i ∩ W j) = W i ∩ ⋂ j ∈ t, W j := by
        obtain ⟨j, hj⟩ := htn
        ext x
        simp only [Set.mem_iInter, Set.mem_inter_iff]
        exact ⟨fun hx => ⟨(hx j hj).1, fun k hk => (hx k hk).2⟩, fun hx k hk => ⟨hx.1, hx.2 k hk⟩⟩
      rwa [e]
    have h4 := IsKilledBy.union (hW i (Finset.mem_cons_self i s))
      (isOpen_biUnion fun j hj => hW j (hsub hj)) h1 h2 h3
    have e : a * a ^ (2 ^ s.card - 1) * a ^ (2 ^ s.card - 1) =
        a ^ (2 ^ (insert i s).card - 1) := by
      rw [Finset.card_insert_of_notMem hi, ← pow_succ', ← pow_add]
      congr 1
      have := Nat.one_le_two_pow (n := s.card)
      rw [pow_succ]
      omega
    rw [e] at h4
    exact h4

/-- **Homology of a finite union without triple intersections killed by a power.**  Let `W i`
be finitely many open subspaces, no three of which have a common point.  If `a` kills the
homology of each of them and of each intersection of two of them, then `a ^ (2 ^ k - 1)` kills
the homology of their union, `k` being their number. -/
theorem IsKilledBy.biUnion_of_pairwise {ι : Type*} (s : Finset ι) {a : MonoidAlgebra R G}
    (W : ι → Set X) (hW : ∀ i ∈ s, IsOpen (W i)) (h1 : ∀ i ∈ s, IsKilledBy ρ M (W i) a)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsKilledBy ρ M (W i ∩ W j) a)
    (h3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → W i ∩ W j ∩ W k = ∅) :
    IsKilledBy ρ M (⋃ i ∈ s, W i) (a ^ (2 ^ s.card - 1)) := by
  classical
  refine IsKilledBy.biUnion s W hW fun t ht htn => ?_
  rcases Nat.lt_or_ge 2 t.card with h | h
  · obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.1 h
    refine isKilledBy_of_eq_empty ρ M (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_) _
    have hx' : x ∈ W i ∩ W j ∩ W k := by
      simp only [Set.mem_iInter] at hx
      exact ⟨⟨hx i hi, hx j hj⟩, hx k hk⟩
    rw [h3 i (ht hi) j (ht hj) k (ht hk) hij hik hjk] at hx'
    exact hx'
  · have hc : t.card = 1 ∨ t.card = 2 := by
      have := Finset.card_pos.2 htn
      omega
    rcases hc with hc | hc
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
      rw [Finset.set_biInter_singleton]
      exact h1 i (ht (Finset.mem_singleton_self i))
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hc
      rw [Finset.set_biInter_insert, Finset.set_biInter_singleton]
      exact h2 i (ht (Finset.mem_insert_self i _)) j
        (ht (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))) hij

end Action

end SingularHomology
