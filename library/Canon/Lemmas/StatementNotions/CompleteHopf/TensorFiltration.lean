import Canon.Lemmas.StatementNotions.CompleteHopf.Completion
import Canon.StatementNotions.CompleteHopfAlgebra

/-!
# The filtration of a tensor product

The filtration of `M ⊗ N` by the sums of the `F i ⊗ G j` is respected by tensor products of maps
and by the associativity isomorphism, and completing one factor does not change what lies in its
steps.

## Main results

* `StatementNotions.tensorFiltration_le`
* `StatementNotions.map_mem_tensorFiltration`
* `StatementNotions.lTensor_mem_tensorFiltration_iff`,
  `StatementNotions.rTensor_mem_tensorFiltration_iff`
-/

open scoped TensorProduct

namespace StatementNotions

variable {k M M' N N' P : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M'] [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N'] [AddCommGroup P]
  [Module k P] {F : ℕ → Submodule k M} {F' : ℕ → Submodule k M'} {G : ℕ → Submodule k N}
  {G' : ℕ → Submodule k N'} {K : ℕ → Submodule k P} {m : ℕ}

/-- A tensor of elements of steps `i` and `j` lies in the step `i + j`. -/
theorem tmul_mem_tensorFiltration {i j : ℕ} (h : i + j = m) {x : M} {y : N} (hx : x ∈ F i)
    (hy : y ∈ G j) : x ⊗ₜ[k] y ∈ tensorFiltration F G m :=
  Submodule.mem_iSup_of_mem (i, j) (Submodule.mem_iSup_of_mem
    (Finset.HasAntidiagonal.mem_antidiagonal.2 h) (Submodule.apply_mem_map₂ _ hx hy))

/-- A submodule contains a step of the filtration of the tensor product if it contains the tensors
in it. -/
theorem tensorFiltration_le {S : Submodule k (M ⊗[k] N)} :
    tensorFiltration F G m ≤ S ↔
      ∀ i j, i + j = m → ∀ x ∈ F i, ∀ y ∈ G j, x ⊗ₜ[k] y ∈ S := by
  refine ⟨fun h i j hij x hx y hy => h (tmul_mem_tensorFiltration hij hx hy), fun h => ?_⟩
  exact iSup₂_le fun q hq => Submodule.map₂_le.2 fun x hx y hy =>
    h q.1 q.2 (Finset.HasAntidiagonal.mem_antidiagonal.1 hq) x hx y hy

/-- The filtration of the tensor product of decreasing filtrations is decreasing. -/
theorem antitone_tensorFiltration (hF : Antitone F) (hG : Antitone G) :
    Antitone (tensorFiltration F G) := by
  refine antitone_nat_of_succ_le fun m => tensorFiltration_le.2 fun i j hij x hx y hy => ?_
  rcases i with _ | i
  · obtain rfl : j = m + 1 := by omega
    exact tmul_mem_tensorFiltration (zero_add m) hx (hG (Nat.le_succ m) hy)
  · exact tmul_mem_tensorFiltration (by omega) (hF (Nat.le_succ i) hx) hy

/-- Every tensor lies in the step `0`. -/
theorem tensorFiltration_zero (hF : F 0 = ⊤) (hG : G 0 = ⊤) : tensorFiltration F G 0 = ⊤ := by
  refine top_le_iff.1 fun t _ => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add s t hs ht => exact add_mem (hs trivial) (ht trivial)
  | tmul x y => exact tmul_mem_tensorFiltration (i := 0) (j := 0) rfl (hF ▸ trivial) (hG ▸ trivial)

/-- Tensor products of maps that respect filtrations respect the filtrations. -/
theorem map_mem_tensorFiltration {f : M →ₗ[k] M'} {g : N →ₗ[k] N'} (hf : ∀ m, F m ≤ (F' m).comap f)
    (hg : ∀ m, G m ≤ (G' m).comap g) {t : M ⊗[k] N} (ht : t ∈ tensorFiltration F G m) :
    TensorProduct.map f g t ∈ tensorFiltration F' G' m := by
  refine (tensorFiltration_le (S := (tensorFiltration F' G' m).comap (TensorProduct.map f g))).2
    (fun i j hij x hx y hy => ?_) ht
  exact tmul_mem_tensorFiltration hij (hf i hx) (hg j hy)

/-- The associativity isomorphism respects the filtrations. -/
theorem assoc_symm_mem_tensorFiltration {t : M ⊗[k] (N ⊗[k] P)}
    (ht : t ∈ tensorFiltration F (tensorFiltration G K) m) :
    (TensorProduct.assoc k M N P).symm t ∈ tensorFiltration (tensorFiltration F G) K m := by
  refine (tensorFiltration_le (S := (tensorFiltration (tensorFiltration F G) K m).comap
    (TensorProduct.assoc k M N P).symm.toLinearMap)).2 (fun i j hij x hx y hy => ?_) ht
  refine (tensorFiltration_le (S := (tensorFiltration (tensorFiltration F G) K m).comap
    ((TensorProduct.assoc k M N P).symm.toLinearMap ∘ₗ TensorProduct.mk k M _ x))).2
    (fun a b hab u hu v hv => ?_) hy
  exact tmul_mem_tensorFiltration (i := i + a) (by omega) (tmul_mem_tensorFiltration rfl hx hu) hv

/-- A map that respects filtrations does so on the first factor of a tensor product. -/
theorem rTensor_mem_tensorFiltration {f : M →ₗ[k] M'} (hf : ∀ m, F m ≤ (F' m).comap f)
    {t : M ⊗[k] N} (ht : t ∈ tensorFiltration F G m) :
    f.rTensor N t ∈ tensorFiltration F' G m :=
  map_mem_tensorFiltration hf (fun m => (Submodule.comap_id (G m)).ge) ht

/-- A map that respects filtrations does so on the second factor of a tensor product. -/
theorem lTensor_mem_tensorFiltration {f : N →ₗ[k] N'} (hf : ∀ m, G m ≤ (G' m).comap f)
    {t : M ⊗[k] N} (ht : t ∈ tensorFiltration F G m) :
    f.lTensor M t ∈ tensorFiltration F G' m :=
  map_mem_tensorFiltration (fun m => (Submodule.comap_id (F m)).ge) hf ht

/-- Completing the second factor does not change what lies in the steps. -/
theorem lTensor_mem_tensorFiltration_iff {f : N →ₗ[k] N'} (h : IsCompletion G G' f)
    (hF : F 0 = ⊤) (hG : Antitone G) {t : M ⊗[k] N} :
    f.lTensor M t ∈ tensorFiltration F G' m ↔ t ∈ tensorFiltration F G m := by
  refine ⟨fun ht => ?_, lTensor_mem_tensorFiltration fun m x hx => h.mem_iff.2 hx⟩
  let b₀ : N →ₗ[k] M →ₗ[k] (M ⊗[k] N) ⧸ tensorFiltration F G m :=
    ((TensorProduct.mk k M N).compr₂ (tensorFiltration F G m).mkQ).flip
  have hb₀ : ∀ y x, b₀ y x = (tensorFiltration F G m).mkQ (x ⊗ₜ[k] y) := fun _ _ => rfl
  have hle : G m ≤ LinearMap.ker b₀ := fun y hy => by
    refine LinearMap.mem_ker.2 (LinearMap.ext fun x => ?_)
    rw [hb₀]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (tmul_mem_tensorFiltration (zero_add m) (hF ▸ trivial) hy)
  have hbij : Function.Bijective ((G m).mapQ (G' m) f fun y hy => h.mem_iff.2 hy) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun q => ?_⟩
    · obtain ⟨x, rfl⟩ := (G m).mkQ_surjective q
      exact (Submodule.Quotient.mk_eq_zero _).2
        (h.mem_iff.1 ((Submodule.Quotient.mk_eq_zero (G' m)).1 hq))
    · obtain ⟨z, rfl⟩ := (G' m).mkQ_surjective q
      obtain ⟨x, hx⟩ := h.exists_sub_mem m z
      exact ⟨(G m).mkQ x, ((Submodule.Quotient.eq (G' m)).2 hx).symm⟩
  let b : N' →ₗ[k] M →ₗ[k] (M ⊗[k] N) ⧸ tensorFiltration F G m := (G m).liftQ b₀ hle ∘ₗ
    (LinearEquiv.ofBijective _ hbij).symm.toLinearMap ∘ₗ (G' m).mkQ
  have hb : ∀ z y x, z - f y ∈ G' m → b z x = (tensorFiltration F G m).mkQ (x ⊗ₜ[k] y) :=
    fun z y x hz => by
      have h1 : (LinearEquiv.ofBijective _ hbij).symm ((G' m).mkQ z) = (G m).mkQ y := by
        rw [LinearEquiv.symm_apply_eq]
        exact (Submodule.Quotient.eq (G' m)).2 hz
      change (G m).liftQ b₀ hle ((LinearEquiv.ofBijective _ hbij).symm ((G' m).mkQ z)) x = _
      rw [h1, Submodule.mkQ_apply, Submodule.liftQ_apply, hb₀]
  have key : ∀ s : M ⊗[k] N, TensorProduct.lift b.flip (f.lTensor M s) =
      (tensorFiltration F G m).mkQ s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
    | tmul x y => exact hb (f y) y x (by rw [sub_self]; exact zero_mem _)
  refine (Submodule.Quotient.mk_eq_zero _).1 ((key t).symm.trans ?_)
  refine LinearMap.mem_ker.1 ((tensorFiltration_le (S := LinearMap.ker
    (TensorProduct.lift b.flip))).2 (fun i j hij x hx z hz => ?_) ht)
  obtain ⟨y, hy⟩ := h.exists_sub_mem m z
  refine LinearMap.mem_ker.2 ((hb z y x hy).trans ((Submodule.Quotient.mk_eq_zero _).2 ?_))
  refine tmul_mem_tensorFiltration hij hx (h.mem_iff.1 ?_)
  have h2 := sub_mem hz (h.antitone hG (by omega : j ≤ m) hy)
  rwa [sub_sub_cancel] at h2

/-- The exchange of the factors respects the filtrations. -/
theorem comm_mem_tensorFiltration {t : M ⊗[k] N} (ht : t ∈ tensorFiltration F G m) :
    TensorProduct.comm k M N t ∈ tensorFiltration G F m :=
  (tensorFiltration_le (S := (tensorFiltration G F m).comap
    (TensorProduct.comm k M N).toLinearMap)).2 (fun i j hij _ hx _ hy =>
      tmul_mem_tensorFiltration ((add_comm j i).trans hij) hy hx) ht

/-- Completing the first factor does not change what lies in the steps. -/
theorem rTensor_mem_tensorFiltration_iff {f : M →ₗ[k] M'} (h : IsCompletion F F' f)
    (hG : G 0 = ⊤) (hF : Antitone F) {t : M ⊗[k] N} :
    f.rTensor N t ∈ tensorFiltration F' G m ↔ t ∈ tensorFiltration F G m := by
  have hcomm : ∀ t, TensorProduct.comm k M' N (f.rTensor N t) =
      f.lTensor N (TensorProduct.comm k M N t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => rfl
  refine ⟨fun ht => ?_, rTensor_mem_tensorFiltration fun m x hx => h.mem_iff.2 hx⟩
  have h1 := comm_mem_tensorFiltration ht
  rw [hcomm, lTensor_mem_tensorFiltration_iff h hG hF] at h1
  rw [← (TensorProduct.comm k M N).symm_apply_apply t]
  exact comm_mem_tensorFiltration h1

end StatementNotions
