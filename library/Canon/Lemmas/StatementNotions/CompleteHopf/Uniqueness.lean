import Canon.Lemmas.StatementNotions.CompleteHopf.HopfCompletion
import Canon.Lemmas.StatementNotions.CompleteHopf.Transport

/-!
# Complete Hopf algebras with the same dense subalgebra

A filtered algebra has only one completion.  Two complete Hopf algebras that complete the same
filtered algebra, with comultiplications that agree on it, are isomorphic.

## Main results

* `StatementNotions.IsCompletion.exists_algEquiv`
* `StatementNotions.CompleteHopfAlgebra.exists_isIso_of_isCompletion`
-/

open GoldmanTuraev
open scoped TensorProduct

namespace StatementNotions

variable {k A A₂ A' A₂' B B₂ : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
  [Ring A'] [Algebra k A'] [Ring A₂'] [Algebra k A₂'] [Ring B] [Algebra k B] [Ring B₂]
  [Algebra k B₂] {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {G : ℕ → Submodule k A'}
  {G₂ : ℕ → Submodule k A₂'} {K : ℕ → Submodule k B} {K₂ : ℕ → Submodule k B₂}

/-- The completed tensor square of a completion of a filtered algebra completes the tensor square of
the algebra. -/
theorem IsCompletion.square {f : B →ₐ[k] A} (h : IsCompletion K F f.toLinearMap) (hK : K 0 = ⊤)
    (hK' : Antitone K) {l r : A →ₐ[k] A₂}
    (h₂ : IsCompletion (tensorFiltration F F) F₂ (tensorLift l r)) {f₂ : B ⊗[k] B →ₐ[k] A₂}
    (hl : ∀ b, l (f b) = f₂ (b ⊗ₜ 1)) (hr : ∀ b, r (f b) = f₂ (1 ⊗ₜ b)) :
    IsCompletion (tensorFiltration K K) F₂ f₂.toLinearMap := by
  have hF := h.antitone hK'
  have hF₀ := h.zero_eq_top hK
  refine h₂.comp (antitone_tensorFiltration hF hF) (antitone_tensorFiltration hK' hK')
    (j := TensorProduct.map f.toLinearMap f.toLinearMap) (fun t => (tensorLift_map hl hr t).symm)
    (fun m t => ?_) (exists_sub_map_mem hF₀ h.exists_sub_mem)
  have e : TensorProduct.map f.toLinearMap f.toLinearMap t =
      f.toLinearMap.rTensor A (f.toLinearMap.lTensor B t) := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
  rw [e, rTensor_mem_tensorFiltration_iff h hF₀ hK', lTensor_mem_tensorFiltration_iff h hK hK']

/-- A linear map from a completion of a filtered algebra that respects the filtrations and is
multiplicative on the algebra is multiplicative. -/
theorem IsCompletion.map_mul_of_dense {f : B →ₐ[k] A} (h : IsCompletion K F f.toLinearMap)
    (hK : K 0 = ⊤) (hG : ∀ z, (∀ m, z ∈ G m) → z = 0) (hG₀ : G 0 = ⊤)
    (hmul : ∀ {i j x y}, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    (hmul' : ∀ {i j x y}, x ∈ G i → y ∈ G j → x * y ∈ G (i + j)) {φ : A →ₗ[k] A'}
    (hφ : ∀ m, F m ≤ (G m).comap φ) (hφ' : ∀ a b, φ (f a * f b) = φ (f a) * φ (f b)) (x y : A) :
    φ (x * y) = φ x * φ y := by
  have hF₀ : F 0 = ⊤ := h.zero_eq_top hK
  have hφ₀ : ∀ {m x}, x ∈ F m → φ x ∈ G m := fun hx => hφ _ hx
  have h1 : ∀ a y, φ (f a * y) = φ (f a) * φ y := fun a y => sub_eq_zero.1 <|
    h.eq_zero_of_forall (φ ∘ₗ LinearMap.mulLeft k (f a) - LinearMap.mulLeft k (φ (f a)) ∘ₗ φ)
      (fun m y hy => sub_mem
        (hφ₀ (zero_add m ▸ hmul (i := 0) (hF₀ ▸ Submodule.mem_top : f a ∈ F 0) hy))
        (zero_add m ▸ hmul' (i := 0) (hG₀ ▸ Submodule.mem_top : φ (f a) ∈ G 0) (hφ₀ hy)))
      hG (fun b => sub_eq_zero.2 (hφ' a b)) y
  exact sub_eq_zero.1 <|
    h.eq_zero_of_forall (φ ∘ₗ LinearMap.mulRight k y - LinearMap.mulRight k (φ y) ∘ₗ φ)
      (fun m x hx => sub_mem (hφ₀ (hmul (j := 0) hx (hF₀ ▸ Submodule.mem_top : y ∈ F 0)))
        (hmul' (j := 0) (hφ₀ hx) (hG₀ ▸ Submodule.mem_top : φ y ∈ G 0)))
      hG (fun a => sub_eq_zero.2 (h1 a y)) x

/-- **A filtered algebra has only one completion.** -/
theorem IsCompletion.exists_algEquiv {f : B →ₐ[k] A} {f' : B →ₐ[k] A'}
    (h : IsCompletion K F f.toLinearMap) (h' : IsCompletion K G f'.toLinearMap) (hK : K 0 = ⊤)
    (hK' : Antitone K) (hmul : ∀ {i j x y}, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    (hmul' : ∀ {i j x y}, x ∈ G i → y ∈ G j → x * y ∈ G (i + j)) :
    ∃ φ : A ≃ₐ[k] A', (∀ b, φ (f b) = f' b) ∧ ∀ m x, φ x ∈ G m ↔ x ∈ F m := by
  obtain ⟨φ, hφ, hφm⟩ := h.exists_extension (h'.isCompletion_id hK') f'.toLinearMap
    fun m b hb => h'.mem_iff.2 hb
  obtain ⟨ψ, hψ, hψm⟩ := h'.exists_extension (h.isCompletion_id hK') f.toLinearMap
    fun m b hb => h.mem_iff.2 hb
  have hφ₀ : ∀ {m x}, x ∈ F m → φ x ∈ G m := fun hx => hφm _ hx
  have hψ₀ : ∀ {m x}, x ∈ G m → ψ x ∈ F m := fun hx => hψm _ hx
  have h1 : ∀ x, ψ (φ x) = x := fun x => sub_eq_zero.1 <|
    h.eq_zero_of_forall (K := F) (ψ ∘ₗ φ - LinearMap.id)
      (fun m x hx => Submodule.mem_comap.2 (by
        rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
        exact sub_mem (hψ₀ (hφ₀ hx)) hx))
      (fun z hz => h.eq_zero hz) (fun b => sub_eq_zero.2 ((congrArg ψ (hφ b)).trans (hψ b))) x
  have h2 : ∀ y, φ (ψ y) = y := fun y => sub_eq_zero.1 <|
    h'.eq_zero_of_forall (K := G) (φ ∘ₗ ψ - LinearMap.id)
      (fun m y hy => Submodule.mem_comap.2 (by
        rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
        exact sub_mem (hφ₀ (hψ₀ hy)) hy))
      (fun z hz => h'.eq_zero hz) (fun b => sub_eq_zero.2 ((congrArg φ (hψ b)).trans (hφ b))) y
  refine ⟨AlgEquiv.ofLinearEquiv (LinearEquiv.ofLinearMap φ ψ (LinearMap.ext h2)
    (LinearMap.ext h1)) ?_ ?_, hφ, fun m x => ⟨fun hx => h1 x ▸ hψ₀ hx, hφ₀⟩⟩
  · exact (congrArg φ (map_one f)).symm.trans ((hφ 1).trans (map_one f'))
  · refine h.map_mul_of_dense hK (fun z hz => h'.eq_zero hz) (h'.zero_eq_top hK) hmul hmul' hφm
      fun a b => ?_
    have h3 := hφ (a * b)
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul f, map_mul f'] at h3
    exact h3.trans (congrArg₂ (· * ·) (hφ a) (hφ b)).symm

/-- The inclusion of the first factor respects the filtrations. -/
theorem CompleteHopfAlgebra.left_mem {l r Δ : A →ₐ[k] A₂} (H : CompleteHopfAlgebra F F₂ l r Δ)
    {m : ℕ} {x : A} (hx : x ∈ F m) : l x ∈ F₂ m := by
  have h := H.isCompletion_square.mem_iff.2 (tmul_mem_tensorFiltration (add_zero m) hx
    (H.filtration_zero ▸ Submodule.mem_top : (1 : A) ∈ F 0))
  have e : tensorLift l r (x ⊗ₜ 1) = l x := by simp [tensorLift]
  rwa [e] at h

/-- The inclusion of the second factor respects the filtrations. -/
theorem CompleteHopfAlgebra.right_mem {l r Δ : A →ₐ[k] A₂} (H : CompleteHopfAlgebra F F₂ l r Δ)
    {m : ℕ} {x : A} (hx : x ∈ F m) : r x ∈ F₂ m := by
  have h := H.isCompletion_square.mem_iff.2 (tmul_mem_tensorFiltration (zero_add m)
    (H.filtration_zero ▸ Submodule.mem_top : (1 : A) ∈ F 0) hx)
  have e : tensorLift l r (1 ⊗ₜ x) = r x := by simp [tensorLift]
  rwa [e] at h

/-- **Completions of one Hopf algebra.**  Let `A` and `A'` be completions of the filtered algebra
`B`, and let `A₂` and `A₂'` be completions of the filtered algebra `B₂`.  If `A` is a complete Hopf
algebra with completed tensor square `A₂`, then so is `A'` with `A₂'`, for inclusions of the factors
and a comultiplication that come from the same maps `B → B₂`, and the two are isomorphic. -/
theorem CompleteHopfAlgebra.exists_isIso_of_isCompletion {l r Δ : A →ₐ[k] A₂}
    {l' r' Δ' : A' →ₐ[k] A₂'} (H : CompleteHopfAlgebra F F₂ l r Δ) {f : B →ₐ[k] A} {f' : B →ₐ[k] A'}
    {f₂ : B₂ →ₐ[k] A₂} {f₂' : B₂ →ₐ[k] A₂'} (h : IsCompletion K F f.toLinearMap)
    (h' : IsCompletion K G f'.toLinearMap) (h₂ : IsCompletion K₂ F₂ f₂.toLinearMap)
    (h₂' : IsCompletion K₂ G₂ f₂'.toLinearMap) (hK : K 0 = ⊤) (hK' : Antitone K) (hK₂ : K₂ 0 = ⊤)
    (hK₂' : Antitone K₂) (hmul : ∀ {i j x y}, x ∈ G i → y ∈ G j → x * y ∈ G (i + j))
    (hmul₂ : ∀ {i j x y}, x ∈ G₂ i → y ∈ G₂ j → x * y ∈ G₂ (i + j)) {i j δ : B → B₂}
    (hl : ∀ b, l (f b) = f₂ (i b)) (hr : ∀ b, r (f b) = f₂ (j b)) (hΔ : ∀ b, Δ (f b) = f₂ (δ b))
    (hl' : ∀ b, l' (f' b) = f₂' (i b)) (hr' : ∀ b, r' (f' b) = f₂' (j b))
    (hΔ' : ∀ b, Δ' (f' b) = f₂' (δ b)) (hlG : ∀ m, G m ≤ (G₂ m).comap l'.toLinearMap)
    (hrG : ∀ m, G m ≤ (G₂ m).comap r'.toLinearMap) (hΔG : ∀ m, G m ≤ (G₂ m).comap Δ'.toLinearMap) :
    ∃ (H' : CompleteHopfAlgebra G G₂ l' r' Δ') (φ : A →ₐ[k] A'),
      H.IsIso H' φ ∧ ∀ b, φ (f b) = f' b := by
  obtain ⟨φ, hφ, hφm⟩ := h.exists_algEquiv h' hK hK' H.mul_mem hmul
  obtain ⟨ψ, hψ, hψm⟩ := h₂.exists_algEquiv h₂' hK₂ hK₂' H.square_mul_mem hmul₂
  have key : ∀ {g : A →ₐ[k] A₂} {g' : A' →ₐ[k] A₂'} {c : B → B₂}, (∀ b, g (f b) = f₂ (c b)) →
      (∀ b, g' (f' b) = f₂' (c b)) → (∀ {m x}, x ∈ F m → g x ∈ F₂ m) →
      (∀ m, G m ≤ (G₂ m).comap g'.toLinearMap) → ∀ x, ψ (g x) = g' (φ x) :=
    fun {g g' c} hg hg' hgm hgm' x => sub_eq_zero.1 <|
      h.eq_zero_of_forall (K := G₂)
        (ψ.toLinearMap ∘ₗ g.toLinearMap - g'.toLinearMap ∘ₗ φ.toLinearMap)
        (fun m x hx => sub_mem (S := Submodule k A₂') ((hψm m _).2 (hgm hx))
          (hgm' m ((hφm m x).2 hx)))
        (fun z hz => h₂'.eq_zero hz) (fun b => sub_eq_zero.2 <| by
          change ψ (g (f b)) = g' (φ (f b))
          rw [hg, hψ, hφ, hg']) x
  obtain ⟨H', hH'⟩ := H.exists_isIso φ ψ hφm hψm (key hl hl' H.left_mem hlG)
    (key hr hr' H.right_mem hrG) (key hΔ hΔ' H.comul_mem hΔG)
  exact ⟨H', φ, hH', hφ⟩

end StatementNotions
