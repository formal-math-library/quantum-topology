/-
Functionals on the nets of a sphere that turn loops into dimensions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PlainNet
import Canon.Lemmas.StringNet.ExtendedVertexNetLoop
import Canon.Lemmas.StringNet.ExtendedVertexPassing

/-!
# The value of a string net on a sphere

A functional on the nets of a closed surface is a loop value when it turns a loop around any
vertex of the cell decomposition into the dimension of its colour.  A decomposition has a sphere
value when there is exactly one loop value that is one on the empty graph.  Having a sphere
value passes both ways through the erasure of an edge and through the erasure of a vertex.

## Main definitions

* `IsLoopValue`, `HasSphereValue`, `sphereValue`.

## Main results

* `eq_smul_sphereValue`: uniqueness.
* `hasSphereValue_iff_of_transfer`: transfer along a surjection.
* `hasSphereValue_eraseEdge_iff`: the erasure of an edge.
* `hasSphereValue_eraseVertex_iff_of_plainNet`: the erasure of a vertex.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

namespace ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- A functional on the nets of a surface without discs that turns a loop around any vertex
into the dimension of its colour. -/
def IsLoopValue (φ : extendedSpace k C M o base (fun _ => none) →ₗ[k] k) : Prop :=
  ∀ (p : V) (X : C), φ ∘ₗ extendedLoops k M o base (fun _ => none) (loopAt p X) =
    PivotalCategoryB.scalarDim k X • φ

variable (C) in
/-- There is exactly one loop value that is one on the empty graph, and every loop value is a
multiple of it. -/
def HasSphereValue : Prop :=
  ∃ φ : extendedSpace k C M o base (fun _ => none) →ₗ[k] k, IsLoopValue k M o base φ ∧
    φ (plainNet k M o base) = 1 ∧
    ∀ ψ, IsLoopValue k M o base ψ → ψ = ψ (plainNet k M o base) • φ

variable {k M o base}

/-- The loop value of a sphere that is one on the empty graph. -/
noncomputable def sphereValue (h : HasSphereValue k C M o base) :
    extendedSpace k C M o base (fun _ => none) →ₗ[k] k :=
  h.choose

theorem isLoopValue_sphereValue (h : HasSphereValue k C M o base) :
    IsLoopValue k M o base (sphereValue h) :=
  h.choose_spec.1

@[simp]
theorem sphereValue_plainNet (h : HasSphereValue k C M o base) :
    sphereValue h (plainNet k M o base) = 1 :=
  h.choose_spec.2.1

/-- A loop value is the sphere value times its value on the empty graph. -/
theorem eq_smul_sphereValue (h : HasSphereValue k C M o base)
    {ψ : extendedSpace k C M o base (fun _ => none) →ₗ[k] k} (hψ : IsLoopValue k M o base ψ) :
    ψ = ψ (plainNet k M o base) • sphereValue h :=
  h.choose_spec.2.2 ψ hψ

/-- A loop value that is one on the empty graph is the sphere value. -/
theorem eq_sphereValue (h : HasSphereValue k C M o base)
    {ψ : extendedSpace k C M o base (fun _ => none) →ₗ[k] k} (hψ : IsLoopValue k M o base ψ)
    (h1 : ψ (plainNet k M o base) = 1) : ψ = sphereValue h := by
  rw [eq_smul_sphereValue h hψ, h1, one_smul]

/-- A loop value multiplies the average of the loops around a vertex by one. -/
theorem IsLoopValue.comp_extendedPlaquette [IsAlgClosed k] [IsFusion k C]
    {φ : extendedSpace k C M o base (fun _ => none) →ₗ[k] k} (hφ : IsLoopValue k M o base φ)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) (p : V) :
    φ ∘ₗ extendedPlaquette k M o base (fun _ => none) p = φ := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hdim
  refine LinearMap.ext fun x => ?_
  have h : ∀ X, φ (extendedLoops k M o base (fun _ => none) (loopAt p X) x) =
      PivotalCategoryB.scalarDim k X • φ x := fun X => LinearMap.congr_fun (hφ p X) x
  simp only [extendedPlaquette, finsum_eq_sum_of_fintype, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, h, smul_eq_mul, ← mul_assoc,
    ← sq, ← Finset.sum_mul]
  rw [inv_mul_cancel₀ hdim, one_mul]

section Transfer

variable {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
  {o' : Orientation M'} {base' : F' → D'}
  {τ : extendedSpace k C M o base (fun _ => none) →ₗ[k]
    extendedSpace k C M' o' base' (fun _ => none)}

/-- A sphere value passes both ways along a surjection of nets that carries the empty graph to
the empty graph and loop values to loop values. -/
theorem hasSphereValue_iff_of_transfer (hτ : Function.Surjective τ)
    (hplain : τ (plainNet k M o base) = plainNet k M' o' base')
    (hpull : ∀ ψ', IsLoopValue k M' o' base' ψ' → IsLoopValue k M o base (ψ' ∘ₗ τ))
    (hpush : ∀ ψ, IsLoopValue k M o base ψ → ∃ ψ', IsLoopValue k M' o' base' ψ' ∧ ψ' ∘ₗ τ = ψ) :
    HasSphereValue k C M o base ↔ HasSphereValue k C M' o' base' := by
  constructor
  · rintro ⟨φ, hφ, h1, hu⟩
    obtain ⟨φ', hφ', rfl⟩ := hpush φ hφ
    refine ⟨φ', hφ', by rwa [LinearMap.comp_apply, hplain] at h1, fun ψ' hψ' => ?_⟩
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hτ y
    simpa [hplain] using LinearMap.congr_fun (hu _ (hpull ψ' hψ')) x
  · rintro ⟨φ', hφ', h1, hu⟩
    refine ⟨φ' ∘ₗ τ, hpull φ' hφ', by rw [LinearMap.comp_apply, hplain, h1], fun ψ hψ => ?_⟩
    obtain ⟨ψ', hψ', rfl⟩ := hpush ψ hψ
    rw [LinearMap.comp_apply, hplain, ← LinearMap.smul_comp, ← hu ψ' hψ']

/-- The sphere value of the source is the sphere value of the target after the surjection. -/
theorem sphereValue_comp_of_transfer (h : HasSphereValue k C M o base)
    (h' : HasSphereValue k C M' o' base')
    (hplain : τ (plainNet k M o base) = plainNet k M' o' base')
    (hpull : ∀ ψ', IsLoopValue k M' o' base' ψ' → IsLoopValue k M o base (ψ' ∘ₗ τ)) :
    sphereValue h' ∘ₗ τ = sphereValue h :=
  eq_sphereValue h (hpull _ (isLoopValue_sphereValue h'))
    (by rw [LinearMap.comp_apply, hplain, sphereValue_plainNet])

end Transfer

section Edge

variable {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
  {d : D} {o' : Orientation M'} {base' : F' → D'}

/-- A loop value after the erasure of an edge is a loop value before it. -/
theorem IsLoopValue.comp_extendedEraseEdgeNet (hc : EraseCompatible M M' ι d o o' base base')
    {ψ' : extendedSpace k C M' o' base' (fun _ => none) →ₗ[k] k}
    (hψ' : IsLoopValue k M' o' base' ψ') :
    IsLoopValue k M o base (ψ' ∘ₗ extendedEraseEdgeNet k (Y' := fun _ => none) hc rfl) := by
  intro p X
  obtain ⟨p', rfl⟩ := hc.1.vertEquiv.surjective p
  have key := extendedEraseEdgeNet_comp_extendedLoops_loopAt k (Y' := fun _ => none) hc rfl p' X
  rw [LinearMap.comp_assoc, key, ← LinearMap.comp_assoc, hψ' p' X, LinearMap.smul_comp]

/-- **A sphere value passes through the erasure of an edge.** -/
theorem hasSphereValue_eraseEdge_iff (hc : EraseCompatible M M' ι d o o' base base') :
    HasSphereValue k C M o base ↔ HasSphereValue k C M' o' base' := by
  have hbij := bijective_extendedEraseEdgeNet k (C := C) (Y' := fun _ => none) hc rfl
  refine hasSphereValue_iff_of_transfer hbij.2 (extendedEraseEdgeNet_plainNet hc)
    (fun _ hψ' => hψ'.comp_extendedEraseEdgeNet hc) fun ψ hψ => ?_
  set τ := LinearEquiv.ofBijective _ hbij with hτ
  refine ⟨ψ ∘ₗ τ.symm.toLinearMap, fun p' X => LinearMap.ext fun y => ?_,
    LinearMap.ext fun x => congrArg ψ (τ.symm_apply_apply x)⟩
  obtain ⟨x, rfl⟩ := τ.surjective y
  have key := LinearMap.congr_fun
    (extendedEraseEdgeNet_comp_extendedLoops_loopAt k (Y' := fun _ => none) hc rfl p' X) x
  have h2 := LinearMap.congr_fun (hψ (hc.1.vertEquiv p') X) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe] at key h2 ⊢
  rw [LinearEquiv.symm_apply_apply, ← h2]
  exact congrArg ψ ((congrArg τ.symm key.symm).trans (τ.symm_apply_apply _))

/-- The sphere values on either side of the erasure of an edge. -/
theorem sphereValue_comp_extendedEraseEdgeNet (hc : EraseCompatible M M' ι d o o' base base')
    (h : HasSphereValue k C M o base) (h' : HasSphereValue k C M' o' base') :
    sphereValue h' ∘ₗ extendedEraseEdgeNet k (Y' := fun _ => none) hc rfl = sphereValue h :=
  sphereValue_comp_of_transfer h h' (extendedEraseEdgeNet_plainNet hc)
    fun _ hψ' => hψ'.comp_extendedEraseEdgeNet hc

end Edge

section Vertex

variable [IsSpherical C] {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
  {ι : D' → D} {d : D} {o' : Orientation M'} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)

include h ho hbase hbase'

/-- A loop value after the erasure of a vertex is a loop value before it. -/
theorem IsLoopValue.comp_extendedEraseVertexNet
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {ψ' : extendedSpace k C M' o' base' (fun _ => none) →ₗ[k] k}
    (hψ' : IsLoopValue k M' o' base' ψ') :
    IsLoopValue k M o base (ψ' ∘ₗ extendedEraseVertexNet k (Y := fun _ => none)
      (Y' := fun _ => none) h ho hbase hbase' fun _ => rfl) := by
  intro p X
  by_cases hp : p = M.vert d
  · subst hp
    rw [LinearMap.comp_assoc, extendedEraseVertexNet_comp_extendedLoops_loopAt_vert k h ho hbase
      hbase' (fun _ => rfl) hunit X, LinearMap.comp_smul]
  · obtain ⟨p', rfl⟩ : p ∈ Set.range h.vertMap := by
      rw [h.range_vertMap]
      exact hp
    rw [LinearMap.comp_assoc, extendedEraseVertexNet_comp_extendedLoops_loopAt_vertMap k h ho
      hbase hbase' (fun _ => rfl) p' X, ← LinearMap.comp_assoc, hψ' p' X, LinearMap.smul_comp]

/-- **A sphere value passes through the erasure of a vertex that carries the empty graph to the
empty graph.** -/
theorem hasSphereValue_eraseVertex_iff_of_plainNet [IsAlgClosed k] [IsFusion k C]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hplain : extendedEraseVertexNet k (Y := fun _ => none) (Y' := fun _ => none) h ho hbase
      hbase' (fun _ => rfl) (plainNet k (C := C) M o base) = plainNet k M' o' base') :
    HasSphereValue k C M o base ↔ HasSphereValue k C M' o' base' := by
  set τ := extendedEraseVertexNet k (C := C) (Y := fun _ => none) (Y' := fun _ => none) h ho hbase
    hbase' (fun _ => rfl) with hτ
  have hsurj : Function.Surjective τ :=
    surjective_extendedEraseVertexNet k h ho hbase hbase' _
  refine hasSphereValue_iff_of_transfer hsurj hplain
    (fun _ hψ' => hψ'.comp_extendedEraseVertexNet h ho hbase hbase' hunit) fun ψ hψ => ?_
  have hker : LinearMap.ker τ ≤ LinearMap.ker ψ := fun x hx => by
    have hx' := ker_extendedEraseVertexNet_le_ker_extendedPlaquette k h ho hbase hbase' _ hx
    rw [LinearMap.mem_ker] at hx' ⊢
    have h2 := LinearMap.congr_fun (hψ.comp_extendedPlaquette hdim (M.vert d)) x
    rw [LinearMap.comp_apply, hx', map_zero] at h2
    exact h2.symm
  obtain ⟨s, hs⟩ := τ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hψs : (ψ ∘ₗ s) ∘ₗ τ = ψ := LinearMap.ext fun x => by
    have hmem : s (τ x) - x ∈ LinearMap.ker τ := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
    exact sub_eq_zero.1 ((map_sub ψ _ _).symm.trans (LinearMap.mem_ker.1 (hker hmem)))
  refine ⟨ψ ∘ₗ s, fun p' X => LinearMap.ext fun y => ?_, hψs⟩
  obtain ⟨x, rfl⟩ := hsurj y
  have key := LinearMap.congr_fun
    (extendedEraseVertexNet_comp_extendedLoops_loopAt_vertMap k h ho hbase hbase'
      (Y := fun _ => none) (Y' := fun _ => none) (fun _ => rfl) p' X) x
  have h2 := LinearMap.congr_fun (hψ (h.vertMap p') X) x
  rw [← hψs] at h2
  rw [LinearMap.comp_apply] at key
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h2 key ⊢
  rw [← key]
  exact h2

end Vertex

end ShortProofs.TuraevViroExtended
