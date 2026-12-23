import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Merging the legs of a tensor power of an algebra

In a tensor power of an algebra the leg `b` can be multiplied behind the leg `a`, leaving `1` in
`b`. The elements that are `1` outside a set of legs form a subalgebra; merging is linear over the
elements missing `b` on the left and, after renaming, over those missing `a` on the right.

## Main definitions

* `Canon.LegMerge.legSubalgebra`: the elements that are `1` outside a set of legs.
* `Canon.LegMerge.legMerge`: merging two legs.

## Main statements

* `Canon.LegMerge.legMerge_mul_left`, `Canon.LegMerge.legMerge_mul_right`: the module rules.
* `Canon.LegMerge.legMerge_assoc`, `Canon.LegMerge.legMerge_legMerge`: associativity and renaming.
-/

open scoped TensorProduct
open Function PiTensorProduct

noncomputable section

namespace Canon.LegMerge

variable {k A ι : Type*} [CommRing k] [Ring A] [Algebra k A] [iι : DecidableEq ι]

/-- An element of the algebra in one leg. -/
abbrev inLeg (i : ι) : A →ₐ[k] ⨂[k] _ : ι, A :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι ↦ A) i

variable (k A) in
/-- The elements that are `1` outside the legs `S`. -/
def legSubalgebra (S : Finset ι) : Subalgebra k (⨂[k] _ : ι, A) :=
  Algebra.adjoin k (⋃ i ∈ S, Set.range (inLeg (k := k) (A := A) i))

theorem legSubalgebra_mono : Monotone (legSubalgebra k A : Finset ι → _) := fun _ _ h ↦
  Algebra.adjoin_mono (Set.biUnion_subset_biUnion_left h)

theorem inLeg_mem {S : Finset ι} {i : ι} (hi : i ∈ S) (x : A) :
    inLeg (k := k) i x ∈ legSubalgebra k A S :=
  Algebra.subset_adjoin (Set.mem_biUnion hi ⟨x, rfl⟩)

theorem commute_inLeg {i j : ι} (h : i ≠ j) (x y : A) :
    Commute (inLeg (k := k) i x) (inLeg j y) := by
  simp only [PiTensorProduct.singleAlgHom_apply]
  exact Commute.tprod (Pi.mulSingle_commute h _ _)

/-- Elements on disjoint sets of legs commute. -/
theorem commute_of_disjoint {S T : Finset ι} (h : Disjoint S T) {x y : ⨂[k] _ : ι, A}
    (hx : x ∈ legSubalgebra k A S) (hy : y ∈ legSubalgebra k A T) : Commute x y := by
  refine commute_adjoin ?_ hy
  intro z hz
  obtain ⟨j, hj, w, rfl⟩ := Set.mem_iUnion₂.1 hz
  refine (commute_adjoin ?_ hx).symm
  intro z hz
  obtain ⟨i, hi, v, rfl⟩ := Set.mem_iUnion₂.1 hz
  exact (commute_inLeg (fun e : i = j ↦ Finset.disjoint_left.1 h hi (e.symm ▸ hj)) v w).symm
where
  /-- What commutes with the generators commutes with the algebra they generate. -/
  commute_adjoin {s : Set (⨂[k] _ : ι, A)} {c z : ⨂[k] _ : ι, A} (hc : ∀ g ∈ s, Commute c g)
      (hz : z ∈ Algebra.adjoin k s) : Commute c z := by
    induction hz using Algebra.adjoin_induction with
    | mem g hg => exact hc g hg
    | algebraMap r => exact Algebra.commute_algebraMap_right r c
    | add _ _ _ _ h₁ h₂ => exact h₁.add_right h₂
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul_right h₂

/-- The factors with the leg `b` multiplied behind the leg `a`. -/
def mergeFactors (a b : ι) (f : ι → A) : ι → A :=
  update (update f a (f a * f b)) b 1

theorem mergeFactors_apply (a b : ι) (f : ι → A) (i : ι) :
    mergeFactors a b f i = if i = b then 1 else if i = a then f a * f b else f i := by
  simp [mergeFactors, update_apply]

variable (k A) in
/-- The leg `b` multiplied behind the leg `a`, with `1` left in `b`. -/
def legMerge (a b : ι) : (⨂[k] _ : ι, A) →ₗ[k] ⨂[k] _ : ι, A :=
  if hab : a = b then LinearMap.id else PiTensorProduct.lift
    { toFun := fun f ↦ PiTensorProduct.tprod k (mergeFactors a b f)
      map_update_add' := fun {inst} f i x y ↦ by
        obtain rfl : inst = iι := Subsingleton.elim _ _
        have key : ∀ z, mergeFactors a b (update f i z) =
            update (mergeFactors a b f) (if i = b then a else i)
              (if i = a then z * f b else if i = b then f a * z else z) := fun z ↦ by
          funext j
          by_cases hjb : j = b <;> by_cases hja : j = a <;> by_cases hib : i = b <;>
            by_cases hia : i = a <;> by_cases hij : j = i <;>
              simp [mergeFactors_apply, update_apply, *, eq_comm] at * <;> grind
        simp only [key]
        split_ifs <;>
          simp [add_mul, mul_add, MultilinearMap.map_update_add]
      map_update_smul' := fun {inst} f i c x ↦ by
        obtain rfl : inst = iι := Subsingleton.elim _ _
        have key : ∀ z, mergeFactors a b (update f i z) =
            update (mergeFactors a b f) (if i = b then a else i)
              (if i = a then z * f b else if i = b then f a * z else z) := fun z ↦ by
          funext j
          by_cases hjb : j = b <;> by_cases hja : j = a <;> by_cases hib : i = b <;>
            by_cases hia : i = a <;> by_cases hij : j = i <;>
              simp [mergeFactors_apply, update_apply, *, eq_comm] at * <;> grind
        simp only [key]
        split_ifs <;> simp [MultilinearMap.map_update_smul] }

variable {a b c : ι}

theorem legMerge_tprod (hab : a ≠ b) (f : ι → A) :
    legMerge k A a b (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (mergeFactors a b f) := by
  rw [legMerge, dif_neg hab]
  exact PiTensorProduct.lift.tprod _

theorem mergeFactors_one (a b : ι) : mergeFactors a b (1 : ι → A) = 1 := by
  funext i
  simp [mergeFactors_apply]

theorem legMerge_one (a b : ι) : legMerge k A a b 1 = 1 := by
  by_cases hab : a = b
  · simp [legMerge, hab]
  · rw [PiTensorProduct.one_def, legMerge_tprod hab, mergeFactors_one]

omit iι in
/-- Two linear maps that agree on elementary tensors are equal. -/
theorem linear_ext {M : Type*} [AddCommMonoid M] [Module k M]
    {g g' : (⨂[k] _ : ι, A) →ₗ[k] M}
    (h : ∀ f : ι → A, g (PiTensorProduct.tprod k f) = g' (PiTensorProduct.tprod k f))
    (z : ⨂[k] _ : ι, A) : g z = g' z :=
  LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext h)) z

/-- Merging passes an element of another leg than `b` on the left. -/
theorem legMerge_inLeg_mul (hab : a ≠ b) {i : ι} (hi : i ≠ b) (x : A) (z : ⨂[k] _ : ι, A) :
    legMerge k A a b (inLeg i x * z) = inLeg i x * legMerge k A a b z := by
  refine linear_ext (g := legMerge k A a b ∘ₗ LinearMap.mulLeft k (inLeg i x))
    (g' := LinearMap.mulLeft k (inLeg i x) ∘ₗ legMerge k A a b) (fun f ↦ ?_) z
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, PiTensorProduct.singleAlgHom_apply,
    MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod, legMerge_tprod hab]
  congr 1
  funext j
  simp only [mergeFactors_apply, Pi.mul_apply, Pi.mulSingle_apply]
  split_ifs <;> simp_all [mul_assoc]

/-- Merging passes an element missing `a` on the right, renamed. -/
theorem legMerge_mul_inLeg (hab : a ≠ b) {i : ι} (hi : i ≠ a) (x : A) (z : ⨂[k] _ : ι, A) :
    legMerge k A a b (z * inLeg i x) =
      legMerge k A a b z * inLeg (if i = b then a else i) x := by
  refine linear_ext (g := legMerge k A a b ∘ₗ LinearMap.mulRight k (inLeg i x))
    (g' := LinearMap.mulRight k (inLeg (if i = b then a else i) x) ∘ₗ legMerge k A a b)
    (fun f ↦ ?_) z
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, PiTensorProduct.singleAlgHom_apply,
    MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod, legMerge_tprod hab]
  congr 1
  funext j
  simp only [mergeFactors_apply, Pi.mul_apply, Pi.mulSingle_apply]
  by_cases hjb : j = b <;> by_cases hja : j = a <;> by_cases hib : i = b <;>
    by_cases hij : j = i <;>
      simp [*, eq_comm, mul_assoc] at * <;> grind

theorem legMerge_inLeg (hab : a ≠ b) {i : ι} (hi : i ≠ a) (x : A) :
    legMerge k A a b (inLeg i x) = inLeg (if i = b then a else i) x := by
  simpa [legMerge_one] using legMerge_mul_inLeg hab hi x 1

/-- Merging is linear over the elements missing `b` on the left. -/
theorem legMerge_mul_left (hab : a ≠ b) {S : Finset ι} (hb : b ∉ S) {y : ⨂[k] _ : ι, A}
    (hy : y ∈ legSubalgebra k A S) (z : ⨂[k] _ : ι, A) :
    legMerge k A a b (y * z) = y * legMerge k A a b z := by
  induction hy using Algebra.adjoin_induction generalizing z with
  | mem g hg =>
    obtain ⟨i, hi, x, rfl⟩ := Set.mem_iUnion₂.1 hg
    exact legMerge_inLeg_mul hab (fun h ↦ hb (h ▸ hi)) x z
  | algebraMap r => simp [← Algebra.smul_def]
  | add _ _ _ _ h₁ h₂ => simp [add_mul, h₁, h₂]
  | mul _ _ _ _ h₁ h₂ => simp [mul_assoc, h₁, h₂]

/-- Merging is linear over the elements missing `a` on the right, after renaming. -/
theorem legMerge_mul_right (hab : a ≠ b) {S : Finset ι} (ha : a ∉ S) {y : ⨂[k] _ : ι, A}
    (hy : y ∈ legSubalgebra k A S) (z : ⨂[k] _ : ι, A) :
    legMerge k A a b (z * y) = legMerge k A a b z * legMerge k A a b y := by
  induction hy using Algebra.adjoin_induction generalizing z with
  | mem g hg =>
    obtain ⟨i, hi, x, rfl⟩ := Set.mem_iUnion₂.1 hg
    have hi' : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [legMerge_mul_inLeg hab hi', legMerge_inLeg hab hi']
  | algebraMap r =>
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, Algebra.algebraMap_eq_smul_one, map_smul,
      legMerge_one, mul_smul_comm, mul_one]
  | add _ _ _ _ h₁ h₂ => simp [mul_add, h₁, h₂]
  | mul u v _ _ h₁ h₂ => rw [← mul_assoc, h₂, h₁, h₂ u, mul_assoc]

/-- An elementary tensor with factors `1` outside `S` lies on `S`. -/
theorem tprod_mem {S : Finset ι} : ∀ {f : ι → A}, (∀ i ∉ S, f i = 1) →
    PiTensorProduct.tprod k f ∈ legSubalgebra k A S := by
  induction S using Finset.induction with
  | empty =>
    intro f hf
    have : f = 1 := funext fun i ↦ hf i (Finset.notMem_empty i)
    rw [this, ← PiTensorProduct.one_def]
    exact one_mem _
  | @insert j S hj ih =>
    intro f hf
    have e : PiTensorProduct.tprod k f =
        inLeg (k := k) j (f j) * PiTensorProduct.tprod k (update f j 1) := by
      rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
        PiTensorProduct.tprod_mul_tprod]
      congr 1
      funext i
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    rw [e]
    refine mul_mem (inLeg_mem (Finset.mem_insert_self _ _) _)
      (legSubalgebra_mono (Finset.subset_insert _ _) (ih fun i hi ↦ ?_))
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hf i (by simp [hij, hi])]

/-- The elements on `S` are combinations of elementary tensors with factors `1` outside `S`. -/
theorem mem_span_of_mem {S : Finset ι} {x : ⨂[k] _ : ι, A} (hx : x ∈ legSubalgebra k A S) :
    x ∈ Submodule.span k {z | ∃ f : ι → A, (∀ i ∉ S, f i = 1) ∧ PiTensorProduct.tprod k f = z} := by
  set M := Submodule.span k {z | ∃ f : ι → A, (∀ i ∉ S, f i = 1) ∧ PiTensorProduct.tprod k f = z}
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨i, hi, v, rfl⟩ := Set.mem_iUnion₂.1 hg
    refine Submodule.subset_span ⟨Pi.mulSingle i v, fun j hj ↦ ?_,
      (PiTensorProduct.singleAlgHom_apply ..).symm⟩
    have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
    exact Pi.mulSingle_eq_of_ne (M := fun _ : ι ↦ A) hji v
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact M.smul_mem r (Submodule.subset_span ⟨1, fun _ _ ↦ rfl, PiTensorProduct.one_def.symm⟩)
  | add _ _ _ _ h₁ h₂ => exact M.add_mem h₁ h₂
  | mul u v hu hv h₁ h₂ =>
    clear hu hv
    induction h₁ using Submodule.span_induction with
    | mem w hw =>
      induction h₂ using Submodule.span_induction with
      | mem w' hw' =>
        obtain ⟨f, hf, rfl⟩ := hw
        obtain ⟨g, hg, rfl⟩ := hw'
        refine Submodule.subset_span ⟨f * g, fun i hi ↦ ?_,
            (PiTensorProduct.tprod_mul_tprod ..).symm⟩
        simp [hf i hi, hg i hi]
      | zero => simp
      | add _ _ _ _ e₁ e₂ => rw [mul_add]; exact M.add_mem e₁ e₂
      | smul r _ _ e => rw [mul_smul_comm]; exact M.smul_mem r e
    | zero => simp
    | add _ _ _ _ e₁ e₂ => rw [add_mul]; exact M.add_mem e₁ e₂
    | smul r _ _ e => rw [smul_mul_assoc]; exact M.smul_mem r e

/-- Merging takes elements on `S` to elements on `S` with `b` renamed. -/
theorem legMerge_mem (hab : a ≠ b) {S : Finset ι} {x : ⨂[k] _ : ι, A}
    (hx : x ∈ legSubalgebra k A S) :
    legMerge k A a b x ∈ legSubalgebra k A (insert a (S.erase b)) := by
  replace hx := mem_span_of_mem hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, hf, rfl⟩ := hz
    rw [legMerge_tprod hab]
    refine tprod_mem fun i hi ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hi
    rw [mergeFactors_apply]
    by_cases hib : i = b
    · simp [hib]
    · simp [hib, hi.1, hf i (hi.2 hib)]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul r _ _ h => rw [map_smul]; exact Subalgebra.smul_mem _ h r

/-- Merging twice is merging in one step, the factors in their order. -/
theorem legMerge_assoc (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : ⨂[k] _ : ι, A) :
    legMerge k A a c (legMerge k A a b z) = legMerge k A a b (legMerge k A b c z) := by
  refine linear_ext (g := legMerge k A a c ∘ₗ legMerge k A a b)
    (g' := legMerge k A a b ∘ₗ legMerge k A b c) (fun f ↦ ?_) z
  simp only [LinearMap.comp_apply, legMerge_tprod, hab, hac, hbc, ne_eq, not_false_eq_true]
  congr 1
  funext j
  simp only [mergeFactors_apply]
  split_ifs <;> simp_all [mul_assoc]

/-- Moving a leg to an empty one and back does nothing. -/
theorem legMerge_legMerge (hab : a ≠ b) {S : Finset ι} (hb : b ∉ S) {z : ⨂[k] _ : ι, A}
    (hz : z ∈ legSubalgebra k A S) : legMerge k A a b (legMerge k A b a z) = z := by
  replace hz := mem_span_of_mem hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨f, hf, rfl⟩ := hw
    rw [legMerge_tprod hab.symm, legMerge_tprod hab]
    congr 1
    funext j
    simp only [mergeFactors_apply]
    split_ifs <;> simp_all
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul r _ _ h => simp [h]

end Canon.LegMerge

end
