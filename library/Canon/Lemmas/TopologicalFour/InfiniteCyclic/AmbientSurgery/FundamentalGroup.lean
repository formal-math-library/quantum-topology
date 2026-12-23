/-
The group of a union with simply connected open pieces meeting in simply connected sets.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.VanKampenFree
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Enlarging an open set by simply connected pieces

If an open path-connected set `U` is enlarged by finitely many pairwise disjoint open simply
connected sets, each meeting `U` in a simply connected set, then the union is path connected and
has the fundamental group of `U`.  Conversely, in a locally path-connected space `U` is path
connected as soon as the union is connected.

## Main results

* `TopologicalFour.InfiniteCyclic.nonempty_mulEquiv_union`: one piece.
* `TopologicalFour.InfiniteCyclic.nonempty_mulEquiv_union_iUnion`: finitely many disjoint pieces.
* `TopologicalFour.InfiniteCyclic.isPathConnected_of_union_iUnion`: the converse.
-/

open Set Topology

namespace TopologicalFour.InfiniteCyclic

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- The fundamental group of a subset, seen inside a larger one, is that of the subset. -/
theorem nonempty_mulEquiv_preimage {W : Set X} (hUW : U ⊆ W)
    (x : ↥(Subtype.val ⁻¹' U : Set W)) :
    Nonempty (FundamentalGroup ↥(Subtype.val ⁻¹' U : Set W) x ≃*
      FundamentalGroup U ⟨((x : W) : X), x.2⟩) := by
  let h : ↥(Subtype.val ⁻¹' U : Set W) ≃ₜ U :=
    { toFun := fun y => ⟨((y : W) : X), y.2⟩
      invFun := fun y => ⟨⟨y, hUW y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨MulEquiv.ofBijective (FundamentalGroup.map ⟨h, h.continuous⟩ x)
    (FundamentalGroup.map_homeomorph_bijective h x)⟩

/-- A free product with a trivial second factor is its first factor. -/
theorem nonempty_coprod_mulEquiv (M N : Type*) [Monoid M] [Monoid N] [Subsingleton N] :
    Nonempty (Monoid.Coprod M N ≃* M) := by
  refine ⟨MonoidHom.toMulEquiv (Monoid.Coprod.lift (MonoidHom.id M) 1) Monoid.Coprod.inl ?_
    (Monoid.Coprod.lift_comp_inl _ _)⟩
  refine Monoid.Coprod.hom_ext ?_ ?_
  · rw [MonoidHom.comp_assoc, Monoid.Coprod.lift_comp_inl, MonoidHom.comp_id, MonoidHom.id_comp]
  · ext a
    rw [Subsingleton.elim a 1, map_one, map_one]

/-- An open path-connected set and an open simply connected set which meet in a simply connected
set: the union is path connected and has the fundamental group of the first set. -/
theorem nonempty_mulEquiv_union {V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUc : IsPathConnected U) (hV1 : IsSimplyConnected V) (hUV : IsSimplyConnected (U ∩ V)) :
    IsPathConnected (U ∪ V) ∧ ∀ (x : ↥(U ∪ V)) (y : U),
      Nonempty (FundamentalGroup ↥(U ∪ V) x ≃* FundamentalGroup U y) := by
  have hc : IsPathConnected (U ∪ V) :=
    hUc.union hV1.isPathConnected hUV.isPathConnected.nonempty
  refine ⟨hc, fun x y => ?_⟩
  have : PathConnectedSpace ↥(U ∪ V) := isPathConnected_iff_pathConnectedSpace.1 hc
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUc
  obtain ⟨z, hzU, hzV⟩ := hUV.isPathConnected.nonempty
  set U' : Set ↥(U ∪ V) := Subtype.val ⁻¹' U with hU'
  set V' : Set ↥(U ∪ V) := Subtype.val ⁻¹' V with hV'
  let z₀ : ↥(U ∪ V) := ⟨z, Or.inl hzU⟩
  have hi : ∀ {A : Set X}, A ⊆ U ∪ V →
      (Subtype.val : ↥(U ∪ V) → X) '' (Subtype.val ⁻¹' A) = A := fun hA => by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hA]
  have hp : ∀ {A : Set X}, A ⊆ U ∪ V → IsPathConnected A →
      IsPathConnected ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' A) := fun hA h => by
    rw [IsInducing.subtypeVal.isPathConnected_iff, hi hA]
    exact h
  have hsub : U ∩ V ⊆ U ∪ V := inter_subset_left.trans subset_union_left
  have hs : SimplyConnectedSpace ↥(U' ∩ V') := by
    show IsSimplyConnected (U' ∩ V')
    rw [hU', hV', ← preimage_inter, ← IsEmbedding.subtypeVal.isSimplyConnected_image, hi hsub]
    exact hUV
  have hs' : SimplyConnectedSpace V' := by
    show IsSimplyConnected V'
    rw [hV', ← IsEmbedding.subtypeVal.isSimplyConnected_image, hi subset_union_right]
    exact hV1
  obtain ⟨e, -, -⟩ := FundamentalGroup.exists_coprod_mulEquiv_of_isOpen_union
    (x₀ := z₀) (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (eq_univ_of_forall fun w => w.2) (hp subset_union_left hUc)
    (hp subset_union_right hV1.isPathConnected)
    (by rw [← preimage_inter]; exact hp hsub hUV.isPathConnected)
    (show z₀ ∈ U' from hzU) (show z₀ ∈ V' from hzV) inferInstance
  obtain ⟨e₁⟩ := nonempty_coprod_mulEquiv (FundamentalGroup U' ⟨z₀, hzU⟩)
    (FundamentalGroup V' ⟨z₀, hzV⟩)
  obtain ⟨e₂⟩ := nonempty_mulEquiv_preimage subset_union_left ⟨z₀, hzU⟩
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x z₀).trans
    (e.symm.trans (e₁.trans (e₂.trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ y))))⟩

/-- An open path-connected set enlarged by finitely many pairwise disjoint open simply connected
sets, each meeting it in a simply connected set, is path connected and has the same fundamental
group. -/
theorem nonempty_mulEquiv_union_iUnion {ι : Type*} [Finite ι] (hU : IsOpen U)
    (hUc : IsPathConnected U) (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j)) (hV1 : ∀ i, IsSimplyConnected (V i))
    (hUV : ∀ i, IsSimplyConnected (U ∩ V i)) :
    IsPathConnected (U ∪ ⋃ i, V i) ∧ ∀ (x : ↥(U ∪ ⋃ i, V i)) (y : U),
      Nonempty (FundamentalGroup ↥(U ∪ ⋃ i, V i) x ≃* FundamentalGroup U y) := by
  classical
  have key : ∀ s : Finset ι, IsPathConnected (U ∪ ⋃ i ∈ s, V i) ∧
      ∀ (x : ↥(U ∪ ⋃ i ∈ s, V i)) (y : U),
        Nonempty (FundamentalGroup ↥(U ∪ ⋃ i ∈ s, V i) x ≃* FundamentalGroup U y) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h : (U ∪ ⋃ i ∈ (∅ : Finset ι), V i) = U := by simp
      rw [h]
      have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUc
      exact ⟨hUc, fun x y =>
        ⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y⟩⟩
    | insert j s hj ih =>
      have heq : (U ∪ ⋃ i ∈ insert j s, V i) = (U ∪ ⋃ i ∈ s, V i) ∪ V j := by
        rw [Finset.set_biUnion_insert, union_comm (V j), union_assoc]
      have hI : (U ∪ ⋃ i ∈ s, V i) ∩ V j = U ∩ V j := by
        refine subset_antisymm ?_ (inter_subset_inter_left _ subset_union_left)
        rintro p ⟨hp | hp, hpj⟩
        · exact ⟨hp, hpj⟩
        · simp only [mem_iUnion] at hp
          obtain ⟨i, hi, hpi⟩ := hp
          exact absurd hpj
            (disjoint_left.1 (hdisj i j (fun h => hj (h ▸ hi))) hpi)
      obtain ⟨h1, h2⟩ := nonempty_mulEquiv_union
        (hU.union (isOpen_biUnion fun i _ => hV i)) (hV j) ih.1 (hV1 j)
        (hI ▸ hUV j)
      rw [heq]
      refine ⟨h1, fun x y => ?_⟩
      obtain ⟨e⟩ := h2 x ⟨y, Or.inl y.2⟩
      obtain ⟨e'⟩ := ih.2 ⟨y, Or.inl y.2⟩ y
      exact ⟨e.trans e'⟩
  have := Fintype.ofFinite ι
  have hall : (⋃ i ∈ (Finset.univ : Finset ι), V i) = ⋃ i, V i := by simp
  have h := key Finset.univ
  rw [hall] at h
  exact h

/-- In a locally path-connected space an open set is path connected as soon as it becomes
connected on enlarging it by pairwise disjoint open sets, each meeting it in a path-connected
set. -/
theorem isPathConnected_of_union_iUnion [LocallyPathConnectedSpace X] {ι : Type*} (hU : IsOpen U)
    (hne : U.Nonempty) (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j)) (hUV : ∀ i, IsPathConnected (U ∩ V i))
    (hW : IsPreconnected (U ∪ ⋃ i, V i)) : IsPathConnected U := by
  obtain ⟨a, ha⟩ := hne
  set A := pathComponentIn U a with hA
  have hAU : A ⊆ U := pathComponentIn_subset
  have hdich : ∀ i, U ∩ V i ⊆ A ∨ U ∩ V i ⊆ U \ A := by
    intro i
    by_cases h : ∃ p ∈ U ∩ V i, p ∈ A
    · obtain ⟨p, hp, hpA⟩ := h
      refine Or.inl fun q hq => ?_
      exact (hpA : JoinedIn U a p).trans (((hUV i).joinedIn p hp q hq).mono inter_subset_left)
    · exact Or.inr fun q hq => ⟨hq.1, fun hqA => h ⟨q, hq, hqA⟩⟩
  have hB : IsOpen (U \ A) := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨hpU, hpA⟩
    refine ⟨pathComponentIn U p, fun q hq => ⟨pathComponentIn_subset hq, fun hqA => hpA ?_⟩,
      hU.pathComponentIn p, mem_pathComponentIn_self hpU⟩
    exact (hqA : JoinedIn U a q).trans (hq : JoinedIn U p q).symm
  have hAB : ∀ p, p ∈ A ∪ (⋃ i ∈ {i | U ∩ V i ⊆ A}, V i) →
      p ∈ (U \ A) ∪ (⋃ i ∈ {i | ¬ U ∩ V i ⊆ A}, V i) → False := by
    intro p hp hp'
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · exact hp'.2 hp
    · simp only [mem_iUnion, mem_ofPred_eq] at hp'
      obtain ⟨i, hi, hpi⟩ := hp'
      exact (((hdich i).resolve_left hi) ⟨hAU hp, hpi⟩).2 hp
    · simp only [mem_iUnion, mem_ofPred_eq] at hp
      obtain ⟨i, hi, hpi⟩ := hp
      exact hp'.2 (hi ⟨hp'.1, hpi⟩)
    · simp only [mem_iUnion, mem_ofPred_eq] at hp hp'
      obtain ⟨i, hi, hpi⟩ := hp
      obtain ⟨j, hj, hpj⟩ := hp'
      exact disjoint_left.1 (hdisj i j fun h => hj (h ▸ hi)) hpi hpj
  have hcov : U ∪ (⋃ i, V i) ⊆ (A ∪ ⋃ i ∈ {i | U ∩ V i ⊆ A}, V i) ∪
      ((U \ A) ∪ ⋃ i ∈ {i | ¬ U ∩ V i ⊆ A}, V i) := by
    rintro p (hp | hp)
    · by_cases h : p ∈ A
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl ⟨hp, h⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      by_cases h : U ∩ V i ⊆ A
      · exact Or.inl (Or.inr (mem_biUnion (show i ∈ {i | U ∩ V i ⊆ A} from h) hi))
      · exact Or.inr (Or.inr (mem_biUnion (show i ∈ {i | ¬ U ∩ V i ⊆ A} from h) hi))
  have hUA : U ⊆ A := by
    intro p hp
    by_contra hpA
    obtain ⟨q, -, hq, hq'⟩ := hW _ _
      ((hU.pathComponentIn a).union (isOpen_biUnion fun i _ => hV i))
      (hB.union (isOpen_biUnion fun i _ => hV i)) hcov
      ⟨a, Or.inl ha, Or.inl (mem_pathComponentIn_self ha)⟩
      ⟨p, Or.inl hp, Or.inl ⟨hp, hpA⟩⟩
    exact hAB q hq hq'
  exact subset_antisymm hUA hAU ▸ isPathConnected_pathComponentIn ha

end TopologicalFour.InfiniteCyclic
