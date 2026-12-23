import Canon.Lemmas.StatementNotions.CompleteHopf.Properties

/-!
# Transport of complete Hopf algebras

An isomorphism of filtered algebras that is compatible with the comultiplications, together with
its completed tensor square, carries a complete Hopf algebra to a complete Hopf algebra and is an
isomorphism between them.

## Main results

* `StatementNotions.CompleteHopfAlgebra.exists_isIso`
* `StatementNotions.CompleteHopfAlgebra.isIso_of_comul`
-/

open GoldmanTuraev
open scoped TensorProduct

namespace StatementNotions

variable {k A A₂ B B₂ : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
  [Ring B] [Algebra k B] [Ring B₂] [Algebra k B₂] {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂}
  {l r Δ : A →ₐ[k] A₂} {G : ℕ → Submodule k B} {G₂ : ℕ → Submodule k B₂} {l' r' Δ' : B →ₐ[k] B₂}

/-- An isomorphism of modules under which the filtrations correspond carries a completion to a
completion. -/
theorem IsCompletion.congr {M M' N N' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M']
    [Module k M'] [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
    {F : ℕ → Submodule k M} {F' : ℕ → Submodule k M'} {G : ℕ → Submodule k N}
    {G' : ℕ → Submodule k N'} {f : M →ₗ[k] N} {f' : M' →ₗ[k] N'} (h : IsCompletion F G f)
    (hF : Antitone F) (a : M ≃ₗ[k] M') (b : N ≃ₗ[k] N') (hf : ∀ x, f' (a x) = b (f x))
    (ha : ∀ m x, a x ∈ F' m ↔ x ∈ F m) (hb : ∀ m z, b z ∈ G' m ↔ z ∈ G m) :
    IsCompletion F' G' f' := by
  have hG := h.antitone hF
  refine isCompletion_of_forall (fun m m' hm x hx => ?_) (fun m m' hm z hz => ?_) (fun m x => ?_)
    (fun m z => ?_) (fun z hz => ?_) fun x hx => ?_
  · rw [← a.apply_symm_apply x, ha] at hx ⊢
    exact hF hm hx
  · rw [← b.apply_symm_apply z, hb] at hz ⊢
    exact hG hm hz
  · rw [← a.apply_symm_apply x, hf, hb, ha, h.mem_iff]
  · obtain ⟨x, hx⟩ := h.exists_sub_mem m (b.symm z)
    refine ⟨a x, ?_⟩
    rw [hf, ← b.apply_symm_apply z, ← map_sub, hb]
    exact hx
  · refine (LinearEquiv.symm_apply_eq b (x := z) (y := 0)).1 (h.eq_zero fun m => ?_) |>.trans
      (map_zero b)
    rw [← hb, b.apply_symm_apply]
    exact hz m
  · obtain ⟨z, hz⟩ := h.exists_limit (a := fun m => a.symm (x m)) fun m m' hm => by
      rw [← ha, map_sub, a.apply_symm_apply, a.apply_symm_apply]
      exact hx m m' hm
    refine ⟨b z, fun m => ?_⟩
    rw [← a.apply_symm_apply (x m), hf, ← map_sub, hb]
    exact hz m

/-- Isomorphisms under which filtrations correspond do so on tensor products. -/
theorem congr_mem_tensorFiltration_iff {M M' N N' : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup M'] [Module k M'] [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
    {F : ℕ → Submodule k M} {F' : ℕ → Submodule k M'} {G : ℕ → Submodule k N}
    {G' : ℕ → Submodule k N'} {a : M ≃ₗ[k] M'} {b : N ≃ₗ[k] N'}
    (ha : ∀ m x, a x ∈ F' m ↔ x ∈ F m) (hb : ∀ m z, b z ∈ G' m ↔ z ∈ G m) (m : ℕ) (t : M ⊗[k] N) :
    TensorProduct.congr a b t ∈ tensorFiltration F' G' m ↔ t ∈ tensorFiltration F G m := by
  refine ⟨fun h => ?_, fun h => map_mem_tensorFiltration (fun m x hx => (ha m x).2 hx)
    (fun m x hx => (hb m x).2 hx) h⟩
  rw [← (TensorProduct.congr a b).symm_apply_apply t, TensorProduct.congr_symm]
  refine map_mem_tensorFiltration (fun m x hx => ?_) (fun m x hx => ?_) h
  · exact (ha m _).1 ((a.apply_symm_apply x).symm ▸ hx)
  · exact (hb m _).1 ((b.apply_symm_apply x).symm ▸ hx)

/-- **Transport of complete Hopf algebras** along isomorphisms of filtered algebras that are
compatible with the inclusions of the factors and the comultiplications. -/
theorem CompleteHopfAlgebra.exists_isIso (H : CompleteHopfAlgebra F F₂ l r Δ) (φ : A ≃ₐ[k] B)
    (ψ : A₂ ≃ₐ[k] B₂) (hφ : ∀ m x, φ x ∈ G m ↔ x ∈ F m) (hψ : ∀ m z, ψ z ∈ G₂ m ↔ z ∈ F₂ m)
    (hl : ∀ x, ψ (l x) = l' (φ x)) (hr : ∀ x, ψ (r x) = r' (φ x))
    (hΔ : ∀ x, ψ (Δ x) = Δ' (φ x)) :
    ∃ H' : CompleteHopfAlgebra G G₂ l' r' Δ', H.IsIso H' φ := by
  let Φ := TensorProduct.congr φ.toLinearEquiv φ.toLinearEquiv
  have hΦ : ∀ m t, Φ t ∈ tensorFiltration G G m ↔ t ∈ tensorFiltration F F m :=
    congr_mem_tensorFiltration_iff hφ hφ
  have hlift : ∀ t, tensorLift l' r' (Φ t) = ψ (tensorLift l r t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
    | tmul x y => exact (congrArg₂ (· * ·) (hl x) (hr y)).symm.trans (map_mul ψ _ _).symm
  have hlaw : ∀ {m x t}, Δ' (φ x) - tensorLift l' r' (Φ t) ∈ G₂ m → Δ x - tensorLift l r t ∈ F₂ m :=
    fun {m x t} h => by rwa [hlift, ← hΔ, ← map_sub, hψ] at h
  let ε : B →ₐ[k] k := H.counit.comp φ.symm.toAlgHom
  have hε : ∀ x, ε (φ x) = H.counit x := fun x => congrArg H.counit (φ.symm_apply_apply x)
  let S : B →ₗ[k] B := φ.toLinearMap ∘ₗ H.antipode ∘ₗ φ.symm.toLinearMap
  have hS : ∀ x, S (φ x) = φ (H.antipode x) := fun x =>
    congrArg (fun y => φ (H.antipode y)) (φ.symm_apply_apply x)
  have hεl : ∀ t, TensorProduct.lid k B (ε.toLinearMap.rTensor B (Φ t)) =
      φ (TensorProduct.lid k A (H.counit.toLinearMap.rTensor A t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => exact (congrArg (· • φ y) (hε x)).trans (map_smul φ _ _).symm
  have hεr : ∀ t, TensorProduct.rid k B (ε.toLinearMap.lTensor B (Φ t)) =
      φ (TensorProduct.rid k A (H.counit.toLinearMap.lTensor A t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => exact (congrArg (· • φ x) (hε y)).trans (map_smul φ _ _).symm
  have hSl : ∀ t, LinearMap.mul' k B (S.rTensor B (Φ t)) =
      φ (LinearMap.mul' k A (H.antipode.rTensor A t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => exact (congrArg (· * φ y) (hS x)).trans (map_mul φ _ _).symm
  have hSr : ∀ t, LinearMap.mul' k B (S.lTensor B (Φ t)) =
      φ (LinearMap.mul' k A (H.antipode.lTensor A t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => exact (congrArg (φ x * ·) (hS y)).trans (map_mul φ _ _).symm
  have hmap : ∀ m, (F m).map φ.toLinearMap = G m := fun m => by
    ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    exact ⟨fun ⟨z, hz, hzx⟩ => (hφ m x).2 (φ.injective hzx ▸ hz), fun h => ⟨x, (hφ m x).1 h, rfl⟩⟩
  have hmap₂ : ∀ m, (F₂ m).map ψ.toLinearMap = G₂ m := fun m => by
    ext y
    obtain ⟨x, rfl⟩ := ψ.surjective y
    exact ⟨fun ⟨z, hz, hzx⟩ => (hψ m x).2 (ψ.injective hzx ▸ hz), fun h => ⟨x, (hψ m x).1 h, rfl⟩⟩
  have hG : Antitone G := fun m m' hm => by
    rw [← hmap, ← hmap]
    exact Submodule.map_mono (H.antitone hm)
  refine ⟨{
    counit := ε
    antipode := S
    filtration_zero := by
      rw [← hmap, H.filtration_zero, Submodule.map_top]
      exact LinearMap.range_eq_top.2 φ.surjective
    antitone := hG
    mul_mem := fun {i j x y} hx hy => ?_
    complete := isCompletion_id_iff.1 ((isCompletion_id_iff.2 H.complete).congr H.antitone
      φ.toLinearEquiv φ.toLinearEquiv (fun _ => rfl) hφ hφ)
    commute := fun x y => ?_
    square_mul_mem := fun {i j x y} hx hy => ?_
    square := IsCompletion.congr H.square (antitone_tensorFiltration H.antitone H.antitone) Φ
      ψ.toLinearEquiv hlift hΦ hψ
    comul_mem := fun {m x} hx => ?_
    counit_eq_zero := fun {x} hx => ?_
    antipode_mem := fun {m x} hx => ?_
    coassoc := fun m x t s ht hs => ?_
    counit_left := fun m x t ht => ?_
    counit_right := fun m x t ht => ?_
    antipode_left := fun m x t ht => ?_
    antipode_right := fun m x t ht => ?_ }, φ.bijective, hmap, AlgHom.ext hε,
    fun x => (hS x).symm, ψ, ψ.bijective, hmap₂, AlgHom.ext hl, AlgHom.ext hr, AlgHom.ext hΔ⟩
  · obtain ⟨x, rfl⟩ := φ.surjective x
    obtain ⟨y, rfl⟩ := φ.surjective y
    rw [← map_mul, hφ]
    exact H.mul_mem ((hφ _ _).1 hx) ((hφ _ _).1 hy)
  · obtain ⟨x, rfl⟩ := φ.surjective x
    obtain ⟨y, rfl⟩ := φ.surjective y
    rw [← hl, ← hr, ← map_mul, H.commute, map_mul]
  · obtain ⟨x, rfl⟩ := ψ.surjective x
    obtain ⟨y, rfl⟩ := ψ.surjective y
    rw [← map_mul, hψ]
    exact H.square_mul_mem ((hψ _ _).1 hx) ((hψ _ _).1 hy)
  · obtain ⟨x, rfl⟩ := φ.surjective x
    rw [← hΔ, hψ]
    exact H.comul_mem ((hφ _ _).1 hx)
  · obtain ⟨x, rfl⟩ := φ.surjective x
    exact (hε x).trans (H.counit_eq_zero ((hφ _ _).1 hx))
  · obtain ⟨x, rfl⟩ := φ.surjective x
    rw [hS, hφ]
    exact H.antipode_mem ((hφ _ _).1 hx)
  · obtain ⟨x, rfl⟩ := φ.surjective x
    obtain ⟨t, rfl⟩ := Φ.surjective t
    let Ψ := TensorProduct.congr φ.toLinearEquiv Φ
    obtain ⟨s, rfl⟩ := Ψ.surjective s
    have h1 : ∀ t, Δ'.toLinearMap.lTensor B (Φ t) = TensorProduct.congr φ.toLinearEquiv
        ψ.toLinearEquiv (Δ.toLinearMap.lTensor A t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul x y => exact congrArg (φ x ⊗ₜ[k] ·) (hΔ y).symm
    have h2 : ∀ s, (tensorLift l' r').lTensor B (Ψ s) = TensorProduct.congr φ.toLinearEquiv
        ψ.toLinearEquiv ((tensorLift l r).lTensor A s) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul x t => exact congrArg (φ x ⊗ₜ[k] ·) (hlift t)
    have h3 : ∀ t, Δ'.toLinearMap.rTensor B (Φ t) = TensorProduct.congr ψ.toLinearEquiv
        φ.toLinearEquiv (Δ.toLinearMap.rTensor A t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul x y => exact congrArg (· ⊗ₜ[k] φ y) (hΔ x).symm
    have h4 : ∀ s, (tensorLift l' r').rTensor B (TensorProduct.congr Φ φ.toLinearEquiv s) =
        TensorProduct.congr ψ.toLinearEquiv φ.toLinearEquiv ((tensorLift l r).rTensor A s) :=
      fun s => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [map_add, hs, ht]
        | tmul t x => exact congrArg (· ⊗ₜ[k] φ x) (hlift t)
    have h5 : (TensorProduct.assoc k B B B).symm (Ψ s) =
        TensorProduct.congr Φ φ.toLinearEquiv ((TensorProduct.assoc k A A A).symm s) :=
      (TensorProduct.map_map_assoc_symm _ _ _ s).symm
    rw [h1, h2, ← map_sub, congr_mem_tensorFiltration_iff hφ hψ] at hs
    rw [h3, h5, h4, ← map_sub, congr_mem_tensorFiltration_iff hψ hφ]
    exact H.coassoc m x t s (hlaw ht) hs
  all_goals
    obtain ⟨x, rfl⟩ := φ.surjective x
    obtain ⟨t, rfl⟩ := Φ.surjective t
  · rw [hεl, ← map_sub, hφ]
    exact H.counit_left m x t (hlaw ht)
  · rw [hεr, ← map_sub, hφ]
    exact H.counit_right m x t (hlaw ht)
  · rw [hSl, hε, ← AlgEquiv.commutes φ, ← map_sub, hφ]
    exact H.antipode_left m x t (hlaw ht)
  · rw [hSr, hε, ← AlgEquiv.commutes φ, ← map_sub, hφ]
    exact H.antipode_right m x t (hlaw ht)

/-- An isomorphism of filtered algebras that is compatible with the comultiplications is compatible
with the counits and the antipodes. -/
theorem CompleteHopfAlgebra.isIso_of_comul (H : CompleteHopfAlgebra F F₂ l r Δ)
    (H' : CompleteHopfAlgebra G G₂ l' r' Δ') {φ : A →ₐ[k] B} (hφ : Function.Bijective φ)
    (hφ' : ∀ m x, φ x ∈ G m ↔ x ∈ F m) (ψ : A₂ ≃ₐ[k] B₂) (hψ : ∀ m z, ψ z ∈ G₂ m ↔ z ∈ F₂ m)
    (hl : ∀ x, ψ (l x) = l' (φ x)) (hr : ∀ x, ψ (r x) = r' (φ x))
    (hΔ : ∀ x, ψ (Δ x) = Δ' (φ x)) : H.IsIso H' φ := by
  obtain ⟨H'', h⟩ := H.exists_isIso (AlgEquiv.ofBijective φ hφ) ψ hφ' hψ hl hr hΔ
  obtain rfl := H''.eq H'
  exact h

end StatementNotions
