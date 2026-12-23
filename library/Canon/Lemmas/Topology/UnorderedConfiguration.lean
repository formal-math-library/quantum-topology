import Canon.AlgebraicTopology.Operad.LittleCubes
import Mathlib.Topology.Homotopy.Lifting

/-!
# Unordered configurations with one point in each of given slots

The quotient map from injective tuples to unordered configurations is open and closed when the
index set is finite.  If `A i`, `i ∈ ι`, are pairwise disjoint subsets of the space, a
configuration with one point in each of them has exactly one such ordering, and these
configurations form a copy of the corresponding subspace of the tuples: they are open when all
`A i` are open and closed when all `A i` are closed.

## Main definitions and results

* `UnorderedConfigurationSpace.mk`, `UnorderedConfigurationSpace.mk_eq_mk_iff`.
* `UnorderedConfigurationSpace.map`: the map induced by an injective continuous map.
* `UnorderedConfigurationSpace.slots A`: the configurations with one point in each `A i`.
* `UnorderedConfigurationSpace.slotHomeo`: their identification with tuples.
-/

universe u v

open Function Set Topology

namespace UnorderedConfigurationSpace

variable {ι : Type u} {M : Type v} [TopologicalSpace M]

/-- The configuration of the points of an injective tuple. -/
def mk (w : TopCat.configurationSpace ι M) : UnorderedConfigurationSpace ι M :=
  Quot.mk _ w

/-- Every configuration comes from a tuple. -/
theorem mk_surjective : Surjective (mk : TopCat.configurationSpace ι M → _) :=
  Quot.exists_rep

/-- An entry of a tuple depends continuously on the tuple. -/
theorem continuous_entry (i : ι) :
    Continuous fun w : TopCat.configurationSpace ι M => (w.1 i : M) :=
  (continuous_apply i).comp continuous_induced_dom

/-- A family of tuples is continuous when each entry is. -/
theorem continuous_tuple {N : Type*} [TopologicalSpace N]
    {f : N → TopCat.configurationSpace ι M} (h : ∀ i, Continuous fun x => ((f x).1 i : M)) :
    Continuous f :=
  continuous_induced_rng.2 (continuous_pi h)

/-- A tuple with its entries permuted. -/
def permute (σ : Equiv.Perm ι) (w : TopCat.configurationSpace ι M) :
    TopCat.configurationSpace ι M :=
  ⟨w.1 ∘ σ, w.2.comp σ.injective⟩

/-- Permuting the entries is continuous. -/
theorem continuous_permute (σ : Equiv.Perm ι) :
    Continuous (permute (M := M) σ) :=
  continuous_tuple fun i => continuous_entry (σ i)

/-- Two tuples give the same configuration exactly when they differ by a permutation. -/
theorem mk_eq_mk_iff {w w' : TopCat.configurationSpace ι M} :
    mk w = mk w' ↔ ∃ σ : Equiv.Perm ι, w'.1 = w.1 ∘ σ := by
  refine ⟨fun h => ?_, fun ⟨σ, h⟩ => Quot.sound ⟨σ, h⟩⟩
  have hr : Equivalence fun f g : TopCat.configurationSpace ι M =>
      ∃ σ : Equiv.Perm ι, g.1 = f.1 ∘ σ :=
    { refl := fun f => ⟨Equiv.refl ι, rfl⟩
      symm := fun {f g} ⟨σ, hσ⟩ => ⟨σ.symm, by rw [hσ]; funext i; simp⟩
      trans := fun {f g l} ⟨σ, hσ⟩ ⟨τ, hτ⟩ => ⟨τ.trans σ, by rw [hτ, hσ]; rfl⟩ }
  exact hr.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- A permuted tuple gives the same configuration. -/
@[simp]
theorem mk_permute (σ : Equiv.Perm ι) (w : TopCat.configurationSpace ι M) :
    mk (permute σ w) = mk w :=
  (mk_eq_mk_iff.2 ⟨σ, rfl⟩).symm

/-- The quotient map is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk : TopCat.configurationSpace ι M → _) :=
  isQuotientMap_quot_mk

/-- The quotient map is continuous. -/
theorem continuous_mk : Continuous (mk : TopCat.configurationSpace ι M → _) :=
  continuous_quot_mk

/-- The tuples of the configurations of a set of tuples are its permutations. -/
theorem preimage_image_mk (V : Set (TopCat.configurationSpace ι M)) :
    mk ⁻¹' (mk '' V) = ⋃ σ : Equiv.Perm ι, permute σ ⁻¹' V := by
  ext w
  simp only [mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨w', hw', h⟩
    obtain ⟨σ, hσ⟩ := mk_eq_mk_iff.1 h.symm
    exact ⟨σ, by rwa [show permute σ w = w' from Subtype.ext hσ.symm]⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨_, hσ, mk_permute σ w⟩

/-- The quotient map is open. -/
theorem isOpenMap_mk : IsOpenMap (mk : TopCat.configurationSpace ι M → _) := fun V hV => by
  rw [← isQuotientMap_mk.isOpen_preimage, preimage_image_mk]
  exact isOpen_iUnion fun σ => hV.preimage (continuous_permute σ)

/-- For a finite index set the quotient map is closed. -/
theorem isClosedMap_mk [Finite ι] : IsClosedMap (mk : TopCat.configurationSpace ι M → _) :=
  fun V hV => by
    rw [← isQuotientMap_mk.isClosed_preimage, preimage_image_mk]
    exact isClosed_iUnion_of_finite fun σ => hV.preimage (continuous_permute σ)

/-- A function of tuples that ignores the order, as a function of configurations. -/
def descend {α : Type*} (f : TopCat.configurationSpace ι M → α)
    (hf : ∀ σ w, f (permute σ w) = f w) : UnorderedConfigurationSpace ι M → α :=
  Quot.lift f fun w w' ⟨σ, hσ⟩ => by rw [← hf σ w, show permute σ w = w' from Subtype.ext hσ.symm]

/-- The descended function on the configuration of a tuple. -/
@[simp]
theorem descend_mk {α : Type*} (f : TopCat.configurationSpace ι M → α)
    (hf : ∀ σ w, f (permute σ w) = f w) (w : TopCat.configurationSpace ι M) :
    descend f hf (mk w) = f w :=
  rfl

/-- The descended function is continuous. -/
theorem continuous_descend {α : Type*} [TopologicalSpace α]
    {f : TopCat.configurationSpace ι M → α} (hf : ∀ σ w, f (permute σ w) = f w)
    (hfc : Continuous f) : Continuous (descend f hf) :=
  continuous_quot_lift _ hfc

/-- A descended family is continuous jointly in a locally compact parameter. -/
theorem continuous_descend_prod {T α : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace α] {f : T → TopCat.configurationSpace ι M → α}
    (hf : ∀ t σ w, f t (permute σ w) = f t w)
    (hfc : Continuous fun q : T × TopCat.configurationSpace ι M => f q.1 q.2) :
    Continuous fun q : T × UnorderedConfigurationSpace ι M => descend (f q.1) (hf q.1) q.2 :=
  isQuotientMap_mk.continuous_lift_prod_right hfc

/-- The map of configurations induced by an injective map. -/
def map {N : Type*} [TopologicalSpace N] (h : M → N) (hh : Injective h) :
    UnorderedConfigurationSpace ι M → UnorderedConfigurationSpace ι N :=
  descend (fun w => mk ⟨h ∘ w.1, hh.comp w.2⟩) fun σ _w =>
    (mk_eq_mk_iff.2 ⟨σ, rfl⟩).symm

/-- The induced map on the configuration of a tuple. -/
@[simp]
theorem map_mk {N : Type*} [TopologicalSpace N] (h : M → N) (hh : Injective h)
    (w : TopCat.configurationSpace ι M) :
    map h hh (mk w) = mk ⟨h ∘ w.1, hh.comp w.2⟩ :=
  rfl

/-- The induced map of a continuous map is continuous. -/
theorem continuous_map {N : Type*} [TopologicalSpace N] {h : M → N} (hc : Continuous h)
    (hh : Injective h) : Continuous (map (ι := ι) h hh) :=
  continuous_descend _ (continuous_mk.comp (continuous_tuple fun i =>
    hc.comp (continuous_entry i)))

/-- The configurations with one point in each of the sets `A i`. -/
def slots (A : ι → Set M) : Set (UnorderedConfigurationSpace ι M) :=
  mk '' {w | ∀ i, w.1 i ∈ A i}

/-- The tuples with one entry in each of open slots form an open set. -/
theorem isOpen_slotTuples [Finite ι] {A : ι → Set M} (hA : ∀ i, IsOpen (A i)) :
    IsOpen {w : TopCat.configurationSpace ι M | ∀ i, w.1 i ∈ A i} := by
  have : {w : TopCat.configurationSpace ι M | ∀ i, w.1 i ∈ A i} =
      ⋂ i, (fun w : TopCat.configurationSpace ι M => (w.1 i : M)) ⁻¹' A i :=
    Set.ext fun w => by simp only [mem_iInter]; rfl
  rw [this]
  exact isOpen_iInter_of_finite fun i => (hA i).preimage (continuous_entry i)

/-- A configuration with one point in each of open sets: an open set. -/
theorem isOpen_slots [Finite ι] {A : ι → Set M} (hA : ∀ i, IsOpen (A i)) : IsOpen (slots A) :=
  isOpenMap_mk _ (isOpen_slotTuples hA)

/-- A configuration with one point in each of closed sets: a closed set. -/
theorem isClosed_slots [Finite ι] {A : ι → Set M} (hA : ∀ i, IsClosed (A i)) :
    IsClosed (slots A) :=
  isClosedMap_mk _ (by
    convert! isClosed_iInter fun i => (hA i).preimage (continuous_entry (ι := ι) i) using 1
    exact Set.ext fun w => by simp only [mem_iInter]; rfl)

/-- Slots grow with the sets. -/
theorem slots_mono {A B : ι → Set M} (h : ∀ i, A i ⊆ B i) : slots A ⊆ slots B :=
  image_mono fun _ hw i => h i (hw i)

/-- The tuples with one entry in each slot, a subspace of all tuples. -/
abbrev SlotTuples (A : ι → Set M) : Type (max u v) :=
  {w : TopCat.configurationSpace ι M // ∀ i, w.1 i ∈ A i}

/-- With pairwise disjoint slots a configuration is ordered in one way only. -/
theorem eq_of_mk_eq {A : ι → Set M} (hA : Pairwise (Function.onFun Disjoint A))
    {w w' : TopCat.configurationSpace ι M} (hw : ∀ i, w.1 i ∈ A i) (hw' : ∀ i, w'.1 i ∈ A i)
    (h : mk w = mk w') : w = w' := by
  obtain ⟨σ, hσ⟩ := mk_eq_mk_iff.1 h
  refine Subtype.ext (funext fun i => ?_)
  have hi : w.1 (σ i) ∈ A i := by
    have := hw' i
    rwa [hσ] at this
  have : σ i = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hA hne) (hw (σ i)) hi
  rw [hσ, comp_apply, this]

/-- For pairwise disjoint open slots, the configurations with one point in each slot are the
tuples with one entry in each slot. -/
noncomputable def slotHomeo [Finite ι] {A : ι → Set M}
    (hA : Pairwise (Function.onFun Disjoint A)) (ho : ∀ i, IsOpen (A i)) :
    SlotTuples A ≃ₜ slots A :=
  IsHomeomorph.homeomorph (fun w => ⟨mk w.1, mem_image_of_mem _ w.2⟩)
    { continuous := Continuous.subtype_mk (continuous_mk.comp continuous_subtype_val) _
      isOpenMap := by
        intro V hV
        have hV' : IsOpen (mk '' (Subtype.val '' V)) := by
          exact isOpenMap_mk _ ((isOpen_slotTuples ho).isOpenMap_subtype_val V hV)
        convert! hV'.preimage continuous_subtype_val using 1
        ext c
        simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
          exact ⟨w, hw, Subtype.ext h⟩
      bijective := by
        refine ⟨fun w w' h => Subtype.ext (eq_of_mk_eq hA w.2 w'.2 (congrArg Subtype.val h)), ?_⟩
        rintro ⟨_, w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, rfl⟩ }

/-- The entry of a configuration in the slot `i`. -/
noncomputable def slotEntry [Finite ι] {A : ι → Set M}
    (hA : Pairwise (Function.onFun Disjoint A)) (ho : ∀ i, IsOpen (A i)) (i : ι) :
    C(slots A, A i) where
  toFun c := ⟨((slotHomeo hA ho).symm c).1.1 i, ((slotHomeo hA ho).symm c).2 i⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (((continuous_entry i).comp continuous_subtype_val).comp
        (slotHomeo hA ho).symm.continuous) _

/-- The entries of the configuration of a slot tuple. -/
@[simp]
theorem slotEntry_mk [Finite ι] {A : ι → Set M} (hA : Pairwise (Function.onFun Disjoint A))
    (ho : ∀ i, IsOpen (A i)) (i : ι) (w : TopCat.configurationSpace ι M)
    (hw : ∀ j, w.1 j ∈ A j) :
    (slotEntry hA ho i ⟨mk w, mem_image_of_mem _ hw⟩ : M) = w.1 i := by
  have h : (slotHomeo hA ho).symm ⟨mk w, mem_image_of_mem _ hw⟩ = ⟨w, hw⟩ :=
    (slotHomeo hA ho).symm_apply_eq.2 rfl
  show ((slotHomeo hA ho).symm _).1.1 i = _
  rw [h]

/-- Coordinates on the slots: one function on each slot gives a function on the configurations
with one point in each slot. -/
noncomputable def slotCoord [Finite ι] {A : ι → Set M}
    (hA : Pairwise (Function.onFun Disjoint A)) (ho : ∀ i, IsOpen (A i)) {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] (f : ∀ i, C(A i, E i)) : C(slots A, ∀ i, E i) :=
  ⟨fun c i => f i (slotEntry hA ho i c),
    continuous_pi fun i => (f i).continuous.comp (slotEntry hA ho i).continuous⟩

/-- The coordinates of a slot tuple. -/
theorem slotCoord_mk [Finite ι] {A : ι → Set M} (hA : Pairwise (Function.onFun Disjoint A))
    (ho : ∀ i, IsOpen (A i)) {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    (f : ∀ i, C(A i, E i)) (w : TopCat.configurationSpace ι M) (hw : ∀ j, w.1 j ∈ A j) (i : ι) :
    slotCoord hA ho f ⟨mk w, mem_image_of_mem _ hw⟩ i = f i ⟨w.1 i, hw i⟩ :=
  congrArg (f i) (Subtype.ext (slotEntry_mk hA ho i w hw))

/-- The common zero set of the coordinates is the set of configurations with one point in each
zero set; it is closed in the configuration space when those are closed in the space. -/
theorem image_zero_slotCoord [Finite ι] {A : ι → Set M}
    (hA : Pairwise (Function.onFun Disjoint A)) (ho : ∀ i, IsOpen (A i)) {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, Zero (E i)] (f : ∀ i, C(A i, E i)) :
    Subtype.val '' (slotCoord hA ho f ⁻¹' {0}) =
      slots fun i => Subtype.val '' (f i ⁻¹' {0}) := by
  ext c
  constructor
  · rintro ⟨⟨_, w, hw, rfl⟩, h, rfl⟩
    refine ⟨w, fun i => ⟨⟨w.1 i, hw i⟩, ?_, rfl⟩, rfl⟩
    rw [mem_preimage, mem_singleton_iff] at h ⊢
    rw [← slotCoord_mk hA ho f w hw i]
    exact congrFun h i
  · rintro ⟨w, hw, rfl⟩
    have hw' : ∀ i, w.1 i ∈ A i := fun i => by
      obtain ⟨x, -, hx⟩ := hw i
      exact hx ▸ x.2
    refine ⟨⟨mk w, mem_image_of_mem _ hw'⟩, funext fun i => ?_, rfl⟩
    rw [slotCoord_mk hA ho f w hw']
    obtain ⟨x, hx0, hx⟩ := hw i
    rw [show (⟨w.1 i, hw' i⟩ : A i) = x from Subtype.ext hx.symm]
    exact hx0

end UnorderedConfigurationSpace
