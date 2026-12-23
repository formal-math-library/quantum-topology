/-
The topology of the symmetric product of a space: open sets, continuity, separation.
-/
import Canon.Lemmas.SymmetricProduct.Basic
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Separation.Hausdorff

/-!
# The topology of the symmetric product

The symmetric product `Sym^d(S)` of a space `S` has the quotient topology of the map `mk` from
the `d`-fold product.  This map is open, since the saturation of an open set is the union of its
translates by the permutations of the entries; so the open sets and the continuous maps of the
symmetric product are read off on the product.

## Main results

* `SymmetricProductSpace.isOpenMap_mk`: the quotient map from the product is open.
* `SymmetricProductSpace.isOpen_setOf_forall_mem`: the unordered tuples with all points in an
  open set form an open set.
* `SymmetricProductSpace.continuousOn_iff_comp_mk`: continuity on an open set is tested on the
  product.
* `SymmetricProductSpace.continuousOn_map`: a map that is continuous on an open set induces a
  continuous map on the unordered tuples of points of that set.
* `SymmetricProductSpace.instT2Space`: the symmetric product of a Hausdorff space is Hausdorff.
* `SymmetricProductSpace.isOpen_setOf_nodup`, `SymmetricProductSpace.exists_isOpen_injOn_mk`:
  the unordered tuples of distinct points form an open set, on which the quotient map is locally
  injective.
-/

open Topology

namespace SymmetricProductSpace

universe u

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-! ### The quotient map is open -/

/-- The tuples with the same image in the symmetric product as a tuple of a set `U` are the
translates of the tuples of `U` by the permutations of the entries. -/
theorem preimage_image_mk (U : Set (Fin d → S)) :
    (mk : (Fin d → S) → SymmetricProductSpace S d) ⁻¹' (mk '' U) =
      ⋃ σ : Equiv.Perm (Fin d), (fun p : Fin d → S => p ∘ σ) ⁻¹' U := by
  ext p
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨p', hp', h⟩
    obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p' p).1 h
    refine ⟨σ⁻¹, ?_⟩
    have : (p' ∘ σ) ∘ (σ⁻¹ : Equiv.Perm (Fin d)) = p' := by
      funext i
      simp
    rwa [this]
  · rintro ⟨σ, hσ⟩
    exact ⟨p ∘ σ, hσ, ((mk_eq_mk_iff p (p ∘ σ)).2 ⟨σ, rfl⟩).symm⟩

/-- The quotient map from the product onto the symmetric product is open. -/
theorem isOpenMap_mk : IsOpenMap (mk : (Fin d → S) → SymmetricProductSpace S d) := by
  intro U hU
  rw [← isQuotientMap_mk.isOpen_preimage, preimage_image_mk]
  exact isOpen_iUnion fun σ => hU.preimage (continuous_pi fun i => continuous_apply (σ i))

/-- The quotient map from the product onto the symmetric product is an open quotient map. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap (mk : (Fin d → S) → SymmetricProductSpace S d) :=
  ⟨mk_surjective, mk.continuous, isOpenMap_mk⟩

/-! ### Tuples of points of an open set -/

/-- The tuples whose image in the symmetric product has all its points in `U` are the tuples
with all entries in `U`. -/
theorem preimage_mk_setOf_forall_mem (U : Set S) :
    (mk : (Fin d → S) → SymmetricProductSpace S d) ⁻¹' {s | ∀ x ∈ points s, x ∈ U} =
      {p | ∀ k, p k ∈ U} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_points_mk]
  exact ⟨fun h k => h _ ⟨k, rfl⟩, fun h x ⟨k, hk⟩ => hk ▸ h k⟩

/-- The unordered tuples with all points in an open set form an open set of the symmetric
product. -/
theorem isOpen_setOf_forall_mem {U : Set S} (hU : IsOpen U) :
    IsOpen {s : SymmetricProductSpace S d | ∀ x ∈ points s, x ∈ U} := by
  rw [← isQuotientMap_mk.isOpen_preimage, preimage_mk_setOf_forall_mem]
  have : {p : Fin d → S | ∀ k, p k ∈ U} = ⋂ k, (fun p : Fin d → S => p k) ⁻¹' U := by
    ext p
    simp
  rw [this]
  exact isOpen_iInter_of_finite fun k => hU.preimage (continuous_apply k)

/-! ### Continuity -/

/-- A map on the symmetric product is continuous on an open set exactly when its composite with
the quotient map is continuous on the preimage of that set in the product. -/
theorem continuousOn_iff_comp_mk {Y : Type*} [TopologicalSpace Y]
    {A : Set (SymmetricProductSpace S d)} (hA : IsOpen A) {F : SymmetricProductSpace S d → Y} :
    ContinuousOn F A ↔ ContinuousOn (F ∘ mk) (mk ⁻¹' A) :=
  isQuotientMap_mk.continuousOn_isOpen_iff hA

/-- A map that is continuous on an open set `U` induces a continuous map on the unordered tuples
of points of `U`. -/
theorem continuousOn_map {T : Type*} [TopologicalSpace T] {f : S → T} {U : Set S}
    (hU : IsOpen U) (hf : ContinuousOn f U) :
    ContinuousOn (map f : SymmetricProductSpace S d → SymmetricProductSpace T d)
      {s | ∀ x ∈ points s, x ∈ U} := by
  rw [continuousOn_iff_comp_mk (isOpen_setOf_forall_mem hU), preimage_mk_setOf_forall_mem]
  have h : (map f ∘ mk : (Fin d → S) → SymmetricProductSpace T d) =
      mk ∘ fun p : Fin d → S => f ∘ p := funext fun p => map_mk f p
  rw [h]
  refine mk.continuous.comp_continuousOn (continuousOn_pi.2 fun k => ?_)
  exact hf.comp (continuous_apply k).continuousOn fun p hp => hp k

/-! ### Separation -/

/-- The symmetric product of a Hausdorff space is Hausdorff: two tuples have the same image
exactly when one is a translate of the other by one of the finitely many permutations of the
entries, a closed condition. -/
instance instT2Space [T2Space S] : T2Space (SymmetricProductSpace S d) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk]
  have : {q : (Fin d → S) × (Fin d → S) | (mk q.1 : SymmetricProductSpace S d) = mk q.2} =
      ⋃ σ : Equiv.Perm (Fin d), {q | q.2 = q.1 ∘ σ} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact mk_eq_mk_iff q.1 q.2
  rw [this]
  exact isClosed_iUnion_of_finite fun σ =>
    isClosed_eq continuous_snd (continuous_pi fun i => (continuous_apply (σ i)).comp continuous_fst)

/-! ### Tuples of distinct points -/

/-- The image of a tuple in the symmetric product has distinct points exactly when the tuple is
injective. -/
theorem nodup_points_mk {p : Fin d → S} : (points (mk p)).Nodup ↔ Function.Injective p := by
  rw [points_mk, Multiset.coe_nodup, List.nodup_ofFn]

/-- The unordered tuples of distinct points form an open set of the symmetric product of a
Hausdorff space. -/
theorem isOpen_setOf_nodup [T2Space S] :
    IsOpen {s : SymmetricProductSpace S d | (points s).Nodup} := by
  rw [← isQuotientMap_mk.isOpen_preimage]
  have : (mk : (Fin d → S) → SymmetricProductSpace S d) ⁻¹' {s | (points s).Nodup} =
      ⋂ i : Fin d, ⋂ j : Fin d, {p : Fin d → S | p i = p j → i = j} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, nodup_points_mk, Set.mem_iInter]
    exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · have : {p : Fin d → S | p i = p j → i = j} = {p : Fin d → S | p i = p j}ᶜ := by
      ext p
      simp [hij]
    rw [this]
    exact (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl

/-- Near a tuple of distinct points of a Hausdorff space the quotient map onto the symmetric
product is injective: the tuple has an open neighbourhood in the product on which no two tuples
differ by a permutation of the entries.  As the quotient map is open, it is an open embedding
there. -/
theorem exists_isOpen_injOn_mk [T2Space S] {p : Fin d → S} (hp : Function.Injective p) :
    ∃ U : Set (Fin d → S), IsOpen U ∧ p ∈ U ∧
      Set.InjOn (mk : (Fin d → S) → SymmetricProductSpace S d) U := by
  obtain ⟨V, hV, hdisj⟩ := (Set.finite_range p).t2_separation
  refine ⟨{q | ∀ k, q k ∈ V (p k)}, ?_, fun k => (hV (p k)).1, ?_⟩
  · have : {q : Fin d → S | ∀ k, q k ∈ V (p k)} =
        ⋂ k, (fun q : Fin d → S => q k) ⁻¹' V (p k) := by
      ext q
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun k => (hV (p k)).2.preimage (continuous_apply k)
  · intro q hq q' hq' h
    obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff q q').1 h
    have hσ : ∀ k, σ k = k := fun k => by
      by_contra hne
      have hpne : p (σ k) ≠ p k := fun e => hne (hp e)
      have hd := hdisj (Set.mem_range_self (σ k)) (Set.mem_range_self k) hpne
      exact Set.disjoint_left.1 hd (hq (σ k)) (hq' k)
    funext k
    simp [hσ k]

end SymmetricProductSpace
