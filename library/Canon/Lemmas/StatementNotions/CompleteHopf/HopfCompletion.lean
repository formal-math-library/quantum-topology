import Canon.Lemmas.StatementNotions.CompleteHopf.TensorFiltration
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The completion of a filtered Hopf algebra

The completion of a filtered Hopf algebra is a complete Hopf algebra.

## Main results

* `StatementNotions.exists_completeHopfAlgebra`
-/

open GoldmanTuraev
open scoped TensorProduct

namespace StatementNotions

variable {k B A A₂ : Type*} [CommRing k] [Ring B] [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
  {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r Δ : A →ₐ[k] A₂}

section Algebra

variable [Algebra k B] {f : B →ₐ[k] A} {f₂ : B ⊗[k] B →ₐ[k] A₂}

/-- The map from the tensor square of an algebra to that of a completion. -/
theorem tensorLift_map (hl : ∀ b, l (f b) = f₂ (b ⊗ₜ 1)) (hr : ∀ b, r (f b) = f₂ (1 ⊗ₜ b))
    (t : B ⊗[k] B) :
    tensorLift l r (TensorProduct.map f.toLinearMap f.toLinearMap t) = f₂ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  | tmul a b =>
    change l (f a) * r (f b) = f₂ (a ⊗ₜ b)
    rw [hl, hr, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The tensor square of an algebra is dense in that of a completion. -/
theorem exists_sub_map_mem (hF : F 0 = ⊤) (h : ∀ m x, ∃ b, x - f b ∈ F m) (m : ℕ)
    (t : A ⊗[k] A) :
    ∃ s, t - TensorProduct.map f.toLinearMap f.toLinearMap s ∈ tensorFiltration F F m := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add t t' ht ht' =>
    obtain ⟨s, hs⟩ := ht
    obtain ⟨s', hs'⟩ := ht'
    exact ⟨s + s', by rw [map_add, add_sub_add_comm]; exact add_mem hs hs'⟩
  | tmul x y =>
    obtain ⟨a, ha⟩ := h m x
    obtain ⟨b, hb⟩ := h m y
    refine ⟨a ⊗ₜ b, ?_⟩
    have h1 : x ⊗ₜ[k] y - f a ⊗ₜ f b = (x - f a) ⊗ₜ y + f a ⊗ₜ (y - f b) := by
      rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, sub_add_sub_cancel]
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, h1]
    exact add_mem (tmul_mem_tensorFiltration (add_zero m) ha (hF ▸ trivial))
      (tmul_mem_tensorFiltration (zero_add m) (hF ▸ trivial) hb)

end Algebra

variable [HopfAlgebra k B] {F₀ : ℕ → Submodule k B} {f : B →ₐ[k] A} {f₂ : B ⊗[k] B →ₐ[k] A₂}

/-- The map `x ⊗ y ↦ l x * r y` respects the filtrations. -/
theorem tensorLift_mem (hmul₂ : ∀ {i j x y}, x ∈ F₂ i → y ∈ F₂ j → x * y ∈ F₂ (i + j))
    (hl' : ∀ m, F m ≤ (F₂ m).comap l.toLinearMap) (hr' : ∀ m, F m ≤ (F₂ m).comap r.toLinearMap)
    (m : ℕ) : tensorFiltration F F m ≤ (F₂ m).comap (tensorLift l r) :=
  tensorFiltration_le.2 fun i j hij x hx y hy => by
    subst hij
    exact hmul₂ (hl' i hx) (hr' j hy)

/-- The comultiplication of a completion on the second factor. -/
theorem lTensor_comul_map (hl : ∀ b, l (f b) = f₂ (b ⊗ₜ 1)) (hr : ∀ b, r (f b) = f₂ (1 ⊗ₜ b))
    (hΔ : ∀ b, Δ (f b) = f₂ (Coalgebra.comul b)) (t : B ⊗[k] B) :
    Δ.toLinearMap.lTensor A (TensorProduct.map f.toLinearMap f.toLinearMap t) =
      (tensorLift l r).lTensor A (TensorProduct.map f.toLinearMap
        (TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul.lTensor B t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, tensorLift_map hl hr]
    exact congrArg (f a ⊗ₜ[k] ·) (hΔ b)

/-- The comultiplication of a completion on the first factor. -/
theorem rTensor_comul_map (hl : ∀ b, l (f b) = f₂ (b ⊗ₜ 1)) (hr : ∀ b, r (f b) = f₂ (1 ⊗ₜ b))
    (hΔ : ∀ b, Δ (f b) = f₂ (Coalgebra.comul b)) (t : B ⊗[k] B) :
    Δ.toLinearMap.rTensor A (TensorProduct.map f.toLinearMap f.toLinearMap t) =
      (tensorLift l r).rTensor A (TensorProduct.map
        (TensorProduct.map f.toLinearMap f.toLinearMap) f.toLinearMap
          (Coalgebra.comul.rTensor B t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, tensorLift_map hl hr]
    exact congrArg (· ⊗ₜ[k] f b) (hΔ a)

/-- **The completion of a filtered Hopf algebra is a complete Hopf algebra**, with the completed
counit and antipode. -/
theorem exists_completeHopfAlgebra (hF₀ : F₀ 0 = ⊤) (hF₀' : Antitone F₀)
    (hε₀ : ∀ b ∈ F₀ 1, Coalgebra.counit (R := k) b = 0)
    (hS₀ : ∀ m, F₀ m ≤ (F₀ m).comap (HopfAlgebra.antipode k))
    (h : IsCompletion F₀ F f.toLinearMap)
    (h₂ : IsCompletion (tensorFiltration F₀ F₀) F₂ f₂.toLinearMap)
    (hmul : ∀ {i j x y}, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    (hmul₂ : ∀ {i j x y}, x ∈ F₂ i → y ∈ F₂ j → x * y ∈ F₂ (i + j))
    (hl : ∀ b, l (f b) = f₂ (b ⊗ₜ 1)) (hr : ∀ b, r (f b) = f₂ (1 ⊗ₜ b))
    (hΔ : ∀ b, Δ (f b) = f₂ (Coalgebra.comul b))
    (hl' : ∀ m, F m ≤ (F₂ m).comap l.toLinearMap) (hr' : ∀ m, F m ≤ (F₂ m).comap r.toLinearMap)
    (hΔ' : ∀ m, F m ≤ (F₂ m).comap Δ.toLinearMap) :
    ∃ H : CompleteHopfAlgebra F F₂ l r Δ, (∀ b, H.counit (f b) = Coalgebra.counit (R := k) b) ∧
      ∀ b, H.antipode (f b) = f (HopfAlgebra.antipode k b) := by
  have hF : F 0 = ⊤ := h.zero_eq_top hF₀
  have hF₂ : F₂ 0 = ⊤ := h₂.zero_eq_top (tensorFiltration_zero hF₀ hF₀)
  have hF' : Antitone F := h.antitone hF₀'
  have hcomplete := h.isCompletion_id hF₀'
  have hT₀ := antitone_tensorFiltration hF₀' hF₀'
  have hT := antitone_tensorFiltration hF' hF'
  have hsquare : IsCompletion (tensorFiltration F F) F₂ (tensorLift l r) :=
    h₂.of_comp (j := TensorProduct.map f.toLinearMap f.toLinearMap) (tensorLift_map hl hr) hT₀ hT
      (fun m t => map_mem_tensorFiltration (fun m x hx => h.mem_iff.2 hx)
        fun m x hx => h.mem_iff.2 hx)
      (exists_sub_map_mem hF h.exists_sub_mem) (tensorLift_mem hmul₂ hl' hr')
  have hcomm : ∀ x y, l x * r y = r y * l x := fun x y => by
    have hleft : ∀ (m : ℕ) (u : A₂) {v : A₂}, v ∈ F₂ m → u * v ∈ F₂ m := fun m u v hv =>
      zero_add m ▸ hmul₂ (i := 0) (hF₂ ▸ Submodule.mem_top) hv
    have hright : ∀ (m : ℕ) (u : A₂) {v : A₂}, v ∈ F₂ m → v * u ∈ F₂ m := fun m u v hv =>
      add_zero m ▸ hmul₂ (j := 0) hv (hF₂ ▸ Submodule.mem_top)
    have h0 : ∀ a y, l (f a) * r y = r y * l (f a) := fun a y => sub_eq_zero.1 <|
      h.eq_zero_of_forall (K := F₂)
        ((LinearMap.mulLeft k (l (f a)) - LinearMap.mulRight k (l (f a))) ∘ₗ r.toLinearMap)
        (fun m z hz => sub_mem (hleft m _ (hr' m hz)) (hright m _ (hr' m hz)))
        (fun z hz => h₂.eq_zero hz) (fun b => sub_eq_zero.2 (by
          change l (f a) * r (f b) = r (f b) * l (f a)
          rw [hl, hr, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul])) y
    exact sub_eq_zero.1 <| h.eq_zero_of_forall (K := F₂)
      ((LinearMap.mulRight k (r y) - LinearMap.mulLeft k (r y)) ∘ₗ l.toLinearMap)
      (fun m z hz => sub_mem (hright m _ (hl' m hz)) (hleft m _ (hl' m hz)))
      (fun z hz => h₂.eq_zero hz) (fun a => sub_eq_zero.2 (h0 a y)) x
  obtain ⟨ε, hε, hε'⟩ := h.exists_extension (isCompletion_discrete Function.bijective_id)
    (Coalgebra.counit (R := k) (A := B)) fun m b hb => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Submodule.mem_top
      · rw [Submodule.mem_comap, hε₀ b (hF₀' hm hb)]
        exact zero_mem _
  have hε1 : ∀ {x}, x ∈ F 1 → ε x = 0 := fun {x} hx => by simpa using hε' 1 hx
  have hεb : ∀ x b, x - f b ∈ F 1 → ε x = Coalgebra.counit (R := k) b := fun x b hx => by
    have h1 := hε1 hx
    rw [map_sub, sub_eq_zero] at h1
    exact h1.trans (hε b)
  let ε' : A →ₐ[k] k := AlgHom.ofLinearMap ε
    ((hεb 1 1 (by rw [map_one, sub_self]; exact zero_mem _)).trans Bialgebra.counit_one)
    fun x y => by
      obtain ⟨a, ha⟩ := h.exists_sub_mem 1 x
      obtain ⟨b, hb⟩ := h.exists_sub_mem 1 y
      have h1 := hεb (x * y) (a * b) (by
        have h2 := add_mem (hmul (j := 0) ha (hF ▸ Submodule.mem_top : y ∈ F 0))
          (hmul (i := 0) (hF ▸ Submodule.mem_top : f a ∈ F 0) hb)
        rwa [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, sub_mul, mul_sub,
          sub_add_sub_cancel, ← map_mul] at h2)
      rw [h1, hεb x a ha, hεb y b hb, Bialgebra.counit_mul]
  obtain ⟨S, hS, hS'⟩ := h.exists_extension hcomplete
    (f.toLinearMap ∘ₗ HopfAlgebra.antipode k (A := B)) fun m b hb => h.mem_iff.2 (hS₀ m hb)
  have happrox : ∀ m x t, Δ x - tensorLift l r t ∈ F₂ m → ∃ b, x - f b ∈ F m ∧
      t - TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul b) ∈
        tensorFiltration F F m := fun m x t ht => by
    obtain ⟨b, hb⟩ := h.exists_sub_mem m x
    refine ⟨b, hb, hsquare.mem_iff.1 ?_⟩
    have h1 := sub_mem (Submodule.mem_comap.1 (hΔ' m hb)) ht
    rwa [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_sub, hΔ, sub_sub_sub_cancel_left,
      ← tensorLift_map hl hr, ← map_sub] at h1
  have hconst : ∀ m x b, x - f b ∈ F m →
      algebraMap k A (Coalgebra.counit (R := k) b) - algebraMap k A (ε x) ∈ F m :=
    fun m x b hb => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact hF ▸ Submodule.mem_top
      · rw [hεb x b (hF' hm hb), sub_self]
        exact zero_mem _
  have hεl : ∀ m, tensorFiltration F F m ≤ (F m).comap
      ((TensorProduct.lid k A).toLinearMap ∘ₗ ε.rTensor A) := fun m =>
    tensorFiltration_le.2 fun i j hij x hx y hy => by
      change ε x • y ∈ F m
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · obtain rfl : j = m := by omega
        exact Submodule.smul_mem _ _ hy
      · rw [hε1 (hF' hi hx), zero_smul]
        exact zero_mem _
  have hεr : ∀ m, tensorFiltration F F m ≤ (F m).comap
      ((TensorProduct.rid k A).toLinearMap ∘ₗ ε.lTensor A) := fun m =>
    tensorFiltration_le.2 fun i j hij x hx y hy => by
      change ε y • x ∈ F m
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · obtain rfl : i = m := by omega
        exact Submodule.smul_mem _ _ hx
      · rw [hε1 (hF' hj hy), zero_smul]
        exact zero_mem _
  have hSl : ∀ m, tensorFiltration F F m ≤ (F m).comap (LinearMap.mul' k A ∘ₗ S.rTensor A) :=
    fun m => tensorFiltration_le.2 fun i j hij x hx y hy => hij ▸ hmul (hS' i hx) hy
  have hSr : ∀ m, tensorFiltration F F m ≤ (F m).comap (LinearMap.mul' k A ∘ₗ S.lTensor A) :=
    fun m => tensorFiltration_le.2 fun i j hij x hx y hy => hij ▸ hmul hx (hS' j hy)
  have hεl' : ∀ u, TensorProduct.lid k A (ε.rTensor A (TensorProduct.map f.toLinearMap f.toLinearMap
      u)) = f (TensorProduct.lid k B (Coalgebra.counit.rTensor B u)) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => exact (congrArg (· • f b) (hε a)).trans (map_smul f _ _).symm
  have hεr' : ∀ u, TensorProduct.rid k A (ε.lTensor A (TensorProduct.map f.toLinearMap f.toLinearMap
      u)) = f (TensorProduct.rid k B (Coalgebra.counit.lTensor B u)) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => exact (congrArg (· • f a) (hε b)).trans (map_smul f _ _).symm
  have hSl' : ∀ u, LinearMap.mul' k A (S.rTensor A (TensorProduct.map f.toLinearMap f.toLinearMap
      u)) = f (LinearMap.mul' k B ((HopfAlgebra.antipode k).rTensor B u)) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => exact (congrArg (· * f b) (hS a)).trans (map_mul f _ _).symm
  have hSr' : ∀ u, LinearMap.mul' k A (S.lTensor A (TensorProduct.map f.toLinearMap f.toLinearMap
      u)) = f (LinearMap.mul' k B ((HopfAlgebra.antipode k).lTensor B u)) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => exact (congrArg (f a * ·) (hS b)).trans (map_mul f _ _).symm
  refine ⟨{
    counit := ε'
    antipode := S
    filtration_zero := hF
    antitone := hF'
    mul_mem := hmul
    complete := isCompletion_id_iff.1 hcomplete
    commute := hcomm
    square_mul_mem := hmul₂
    square := hsquare
    comul_mem := fun {m x} hx => hΔ' m hx
    counit_eq_zero := hε1
    antipode_mem := fun {m x} hx => hS' m hx
    coassoc := fun m x t s ht hs => ?_
    counit_left := fun m x t ht => ?_
    counit_right := fun m x t ht => ?_
    antipode_left := fun m x t ht => ?_
    antipode_right := fun m x t ht => ?_ }, hε, hS⟩
  all_goals obtain ⟨b, hb, hbt⟩ := happrox m x t ht
  · have h1 := lTensor_mem_tensorFiltration (f := Δ.toLinearMap) hΔ' hbt
    rw [map_sub, lTensor_comul_map hl hr hΔ] at h1
    have h2 := sub_mem h1 hs
    rw [sub_sub_sub_cancel_left, ← map_sub, lTensor_mem_tensorFiltration_iff hsquare hF hT] at h2
    have h3 := rTensor_mem_tensorFiltration (f := tensorLift l r) (tensorLift_mem hmul₂ hl' hr')
      (assoc_symm_mem_tensorFiltration h2)
    have h4 := rTensor_mem_tensorFiltration (f := Δ.toLinearMap) hΔ' hbt
    rw [map_sub, rTensor_comul_map hl hr hΔ] at h4
    rw [map_sub, map_sub, ← TensorProduct.map_map_assoc_symm, Coalgebra.coassoc_symm_apply] at h3
    have h5 := sub_mem h4 h3
    rwa [sub_sub_sub_cancel_right] at h5
  · have h1 := sub_mem (Submodule.mem_comap.1 (hεl m hbt)) hb
    rwa [map_sub, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hεl',
      Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul, sub_sub_sub_cancel_right]
      at h1
  · have h1 := sub_mem (Submodule.mem_comap.1 (hεr m hbt)) hb
    rwa [map_sub, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hεr',
      Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul, sub_sub_sub_cancel_right]
      at h1
  · have h1 := add_mem (Submodule.mem_comap.1 (hSl m hbt)) (hconst m x b hb)
    rwa [map_sub, LinearMap.comp_apply, LinearMap.comp_apply, hSl',
      HopfAlgebra.mul_antipode_rTensor_comul_apply, AlgHom.commutes, sub_add_sub_cancel] at h1
  · have h1 := add_mem (Submodule.mem_comap.1 (hSr m hbt)) (hconst m x b hb)
    rwa [map_sub, LinearMap.comp_apply, LinearMap.comp_apply, hSr',
      HopfAlgebra.mul_antipode_lTensor_comul_apply, AlgHom.commutes, sub_add_sub_cancel] at h1

end StatementNotions
