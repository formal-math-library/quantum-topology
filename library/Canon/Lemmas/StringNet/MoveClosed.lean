/-
Comparison of the string-net spaces of the closed surface for two cell decompositions.
-/
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.MoveReduction

/-!
# Maps of string-net spaces and the string-net spaces of the closed surfaces

Let `M` and `M'` be two cell decompositions, and `τ` a linear map from the string-net space of
the surface without the vertices of `M` to that of the surface without the vertices of `M'`.
This file gives conditions, in terms of the operators that add loops around the vertices, for
`τ` to induce a linear equivalence between the string-net spaces of the closed surfaces.

## Main statements

* `StringNet.comp_plaquette_eq_plaquette_comp`: if `τ` carries the loops around a vertex `p` of
  `M` to the loops around a vertex `p'` of `M'`, it carries `B_p` to `B_{p'}`.
* `StringNet.comp_plaquette_eq_self`: if `τ` removes the loops around a vertex `p` at the price
  of the dimensions of their colours, then `τ ∘ B_p = τ`.
* `StringNet.ker_mkQ_comp_eq_loopRelations`: the vectors that `τ` sends to relations that
  remove loops around the vertices of `M'` are the relations that remove loops around the
  vertices of `M`.
* `StringNet.exists_linearEquiv_of_comp_loops_of_ker_le`: the equivalence of the string-net
  spaces of the closed surfaces when the vertices of `M` are those of `M'` and one more vertex
  `v`: `τ` is surjective, carries loops to loops, removes the loops around `v`, and its kernel is
  killed by `B_v`.
* `StringNet.exists_linearEquiv_of_comp_loops_of_bijective`: the equivalence when the two
  decompositions have the same vertices and `τ` is bijective and carries loops to loops.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (τ : space k C M o base →ₗ[k] space k C M' o' base')

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- A map of string-net spaces that carries the loops around a vertex `p` to the loops around a
vertex `p'` carries the plaquette operator of `p` to that of `p'`. -/
theorem comp_plaquette_eq_plaquette_comp (p : V) (p' : V')
    (h : ∀ X : C, τ ∘ₗ loops k M o base (loopAt p X) =
      loops k M' o' base' (loopAt p' X) ∘ₗ τ) :
    τ ∘ₗ plaquette k M o base p = plaquette k M' o' base' p' ∘ₗ τ := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine LinearMap.ext fun x => ?_
  have hx : ∀ X : C, τ (loops k M o base (loopAt p X) x) =
      loops k M' o' base' (loopAt p' X) (τ x) := fun X =>
    congrArg (fun f : space k C M o base →ₗ[k] space k C M' o' base' => f x) (h X)
  unfold plaquette
  simp only [finsum_eq_sum_of_fintype, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum, hx]

/-- A map of string-net spaces that removes a loop around a vertex `p` at the price of the
dimension of its colour does not distinguish a vector from its image under the plaquette
operator of `p`. -/
theorem comp_plaquette_eq_self (p : V)
    (h : ∀ X : C, τ ∘ₗ loops k M o base (loopAt p X) = PivotalCategoryB.scalarDim k X • τ) :
    τ ∘ₗ plaquette k M o base p = τ := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hD := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hD
  refine LinearMap.ext fun x => ?_
  have hx : ∀ X : C, τ (loops k M o base (loopAt p X) x) =
      PivotalCategoryB.scalarDim k X • τ x := fun X =>
    congrArg (fun f : space k C M o base →ₗ[k] space k C M' o' base' => f x) (h X)
  unfold plaquette
  simp only [finsum_eq_sum_of_fintype, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum, hx, smul_smul, ← Finset.sum_smul, ← sq]
  rw [inv_mul_cancel₀ hD, one_smul]

/-- **The relations that remove loops around the vertices correspond.**  Let `τ` be a map from
the string-net space of the surface without the vertices of `M` to that of the surface without
the vertices of `M'`, and `j` a map from the vertices of `M'` to those of `M`, such that `τ`
carries the loops around `j p'` to the loops around `p'`, and carries the relations that remove
a loop around a vertex of `M` to combinations of the relations that remove a loop around a
vertex of `M'`.  Let `B` be an operator that changes vectors by such relations of `M` only and
kills the kernel of `τ`.  Then the vectors that `τ` sends to combinations of the relations that
remove a loop around a vertex of `M'` are the combinations of the relations that remove a loop
around a vertex of `M`. -/
theorem ker_mkQ_comp_eq_loopRelations (hbase' : ∀ f, M'.face (base' f) = f) (j : V' → V)
    (B : Module.End k (space k C M o base))
    (hloops : ∀ (p' : V') (X : C), τ ∘ₗ loops k M o base (loopAt (j p') X) =
      loops k M' o' base' (loopAt p' X) ∘ₗ τ)
    (hrel : ∀ (p : V) (X : C) (x : space k C M o base),
      τ (loops k M o base (loopAt p X) x - PivotalCategoryB.scalarDim k X • x) ∈
        loopRelations k C M' o' base')
    (hB : ∀ x, x - B x ∈ loopRelations k C M o base)
    (hker : LinearMap.ker τ ≤ LinearMap.ker B) :
    LinearMap.ker ((loopRelations k C M' o' base').mkQ ∘ₗ τ) = loopRelations k C M o base := by
  classical
  have hfinV' : Finite V' := Finite.of_surjective M'.vert M'.vert_surjective
  let _ : Fintype V' := Fintype.ofFinite V'
  rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  refine le_antisymm (fun x hx => ?_) ?_
  · have hx' : Finset.univ.noncommProd (plaquette k (C := C) M' o' base')
        (fun p _ q _ _ => commute_plaquette k M' o' base' p q) (τ x) = 0 := by
      rw [Submodule.mem_comap, ← ker_noncommProd_plaquette k M' o' base' hbase'] at hx
      exact hx
    have hτ := congrArg (fun f : space k C M o base →ₗ[k] space k C M' o' base' => f x)
      (comp_noncommProd_eq_noncommProd_comp
        (fun p' : V' => plaquette k (C := C) M o base (j p'))
        (plaquette k (C := C) M' o' base') τ Finset.univ
        (fun p _ q _ _ => commute_plaquette k M o base (j p) (j q))
        (fun p _ q _ _ => commute_plaquette k M' o' base' p q)
        (fun p' _ => comp_plaquette_eq_plaquette_comp k τ (j p') p' (hloops p')))
    have h1 := sub_noncommProd_apply_mem
      (fun p' : V' => plaquette k (C := C) M o base (j p')) (loopRelations k C M o base)
      Finset.univ (fun p _ q _ _ => commute_plaquette k M o base (j p) (j q))
      (fun p' _ y => sub_plaquette_apply_mem k M o base (j p') y) x
    have h2 := hB (Finset.univ.noncommProd
      (fun p' : V' => plaquette k (C := C) M o base (j p'))
      (fun p _ q _ _ => commute_plaquette k M o base (j p) (j q)) x)
    rw [LinearMap.mem_ker.1 (hker (LinearMap.mem_ker.2 (hτ.trans hx'))), sub_zero] at h2
    have h3 := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at h3
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨p, A, G, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← loops_mk]
    exact hrel p A _

/-- **Erasing a vertex: the string-net spaces of the closed surfaces are equivalent.**  Let the
vertices of `M` be the vertices `j p'`, for `p'` a vertex of `M'`, and one more vertex `v`.  Let
`τ` be a surjective map from the string-net space of the surface without the vertices of `M` to
that of the surface without the vertices of `M'` that carries the loops around `j p'` to the
loops around `p'`, removes a loop around `v` at the price of the dimension of its colour, and
whose kernel is killed by the plaquette operator of `v`.  Then `τ` induces a linear equivalence
of the string-net spaces of the closed surfaces. -/
theorem exists_linearEquiv_of_comp_loops_of_ker_le (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f) (j : V' → V) (v : V)
    (hj : ∀ p, p = v ∨ ∃ p', j p' = p)
    (hloops : ∀ (p' : V') (X : C), τ ∘ₗ loops k M o base (loopAt (j p') X) =
      loops k M' o' base' (loopAt p' X) ∘ₗ τ)
    (hloop : ∀ X : C, τ ∘ₗ loops k M o base (loopAt v X) = PivotalCategoryB.scalarDim k X • τ)
    (hpass : LinearMap.ker τ ≤ LinearMap.ker (plaquette k M o base v))
    (hsurj : Function.Surjective τ) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base',
      ∀ x, T (toClosed k C M o base x) = toClosed k C M' o' base' (τ x) := by
  refine exists_linearEquiv_apply_eq (toClosed k C M o base) (toClosed k C M' o' base') τ
    (Submodule.mkQ_surjective _) ?_ ((Submodule.mkQ_surjective _).comp hsurj)
  change LinearMap.ker ((crossRelations k C M' o' base').mkQ ∘ₗ τ) =
    LinearMap.ker (crossRelations k C M o base).mkQ
  rw [Submodule.ker_mkQ, crossRelations_eq_loopRelations k C M o base hbase,
    crossRelations_eq_loopRelations k C M' o' base' hbase']
  refine ker_mkQ_comp_eq_loopRelations k τ hbase' j (plaquette k M o base v) hloops
    (fun p X x => ?_) (sub_plaquette_apply_mem k M o base v) hpass
  rcases hj p with rfl | ⟨p', rfl⟩
  · have h := congrArg (fun f : space k C M o base →ₗ[k] space k C M' o' base' => f x) (hloop X)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [map_sub, map_smul, h, sub_self]
    exact Submodule.zero_mem _
  · have h := congrArg (fun f : space k C M o base →ₗ[k] space k C M' o' base' => f x)
      (hloops p' X)
    simp only [LinearMap.comp_apply] at h
    rw [map_sub, map_smul, h]
    exact loops_apply_sub_smul_mem k M' o' base' p' X (τ x)

/-- **Erasing an edge: the string-net spaces of the closed surfaces are equivalent.**  Let every
vertex of `M` be a vertex `j p'`, for `p'` a vertex of `M'`.  A bijective linear map `τ` from
the string-net space of the surface without the vertices of `M` to that of the surface without
the vertices of `M'` that carries the loops around `j p'` to the loops around `p'` induces a
linear equivalence of the string-net spaces of the closed surfaces. -/
theorem exists_linearEquiv_of_comp_loops_of_bijective (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f) (j : V' → V) (hj : Function.Surjective j)
    (hloops : ∀ (p' : V') (X : C), τ ∘ₗ loops k M o base (loopAt (j p') X) =
      loops k M' o' base' (loopAt p' X) ∘ₗ τ)
    (hbij : Function.Bijective τ) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base',
      ∀ x, T (toClosed k C M o base x) = toClosed k C M' o' base' (τ x) := by
  refine exists_linearEquiv_apply_eq (toClosed k C M o base) (toClosed k C M' o' base') τ
    (Submodule.mkQ_surjective _) ?_ ((Submodule.mkQ_surjective _).comp hbij.2)
  change LinearMap.ker ((crossRelations k C M' o' base').mkQ ∘ₗ τ) =
    LinearMap.ker (crossRelations k C M o base).mkQ
  rw [Submodule.ker_mkQ, crossRelations_eq_loopRelations k C M o base hbase,
    crossRelations_eq_loopRelations k C M' o' base' hbase']
  refine ker_mkQ_comp_eq_loopRelations k τ hbase' j 1 hloops (fun p X x => ?_)
    (fun x => by rw [Module.End.one_apply, sub_self]; exact Submodule.zero_mem _)
    (fun x hx => ?_)
  · obtain ⟨p', rfl⟩ := hj p
    have h := congrArg (fun f : space k C M o base →ₗ[k] space k C M' o' base' => f x)
      (hloops p' X)
    simp only [LinearMap.comp_apply] at h
    rw [map_sub, map_smul, h]
    exact loops_apply_sub_smul_mem k M' o' base' p' X (τ x)
  · rw [LinearMap.mem_ker, Module.End.one_apply]
    exact hbij.1 ((LinearMap.mem_ker.1 hx).trans (map_zero τ).symm)

end StringNet
