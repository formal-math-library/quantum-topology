import Canon.Models.QuantumSl2.TensorLegs

open TensorProduct

namespace HopfAlgebra

variable {k : Type*} {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

namespace DrinfeldCalculus

variable {R : H ⊗[k] H}

/-- `a ⊗ b ↦ S(b) a`; so `gam R = ∑ S(bᵢ) aᵢ` is Drinfeld's `u`. -/
def gam : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ TensorProduct.map (antipode k) LinearMap.id ∘ₗ
    (TensorProduct.comm k H H).toLinearMap

/-- `Γ(a ⊗ b) = S(b) a`. -/
@[simp] theorem gam_tmul (a b : H) : gam (k := k) (a ⊗ₜ b) = antipode k b * a := by simp [gam]

/-- `a ⊗ B ↦ (S ⊗ S)(B) M (a ⊗ 1)`. -/
def psiL (M : H ⊗[k] H) : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a B => mapSS B * M * (a ⊗ₜ 1))
    (fun a a' B => by simp [add_tmul, mul_add])
    (fun r a B => by simp [← smul_tmul'])
    (fun a B B' => by simp [add_mul])
    (fun r a B => by simp []))

/-- `Ψ_M(a ⊗ B) = (S ⊗ S)(B) M (a ⊗ 1)`. -/
@[simp] theorem psiL_tmul (M : H ⊗[k] H) (a : H) (B : H ⊗[k] H) :
    psiL M (a ⊗ₜ B) = mapSS B * M * (a ⊗ₜ 1) := by simp [psiL]

/-- `a ⊗ B ↦ (S ⊗ S)(B) N (1 ⊗ a)`. -/
def psiR (N : H ⊗[k] H) : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a B => mapSS B * N * (1 ⊗ₜ a))
    (fun a a' B => by simp [tmul_add, mul_add])
    (fun r a B => by simp [])
    (fun a B B' => by simp [add_mul])
    (fun r a B => by simp []))

/-- `Ψ'_N(a ⊗ B) = (S ⊗ S)(B) N (1 ⊗ a)`. -/
@[simp] theorem psiR_tmul (N : H ⊗[k] H) (a : H) (B : H ⊗[k] H) :
    psiR N (a ⊗ₜ B) = mapSS B * N * (1 ⊗ₜ a) := by simp [psiR]

/-- `c ⊗ d ↦ (S(d) ⊗ 1) N (c ⊗ 1)`. -/
def sand (N : H ⊗[k] H) : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun c d => (antipode k d ⊗ₜ 1) * N * (c ⊗ₜ 1))
    (fun c c' d => by simp [add_tmul, mul_add])
    (fun r c d => by simp [← smul_tmul'])
    (fun c d d' => by simp [add_tmul, add_mul])
    (fun r c d => by simp [← smul_tmul']))

/-- `sand N (c ⊗ d) = (S(d) ⊗ 1) N (c ⊗ 1)`. -/
@[simp] theorem sand_tmul (N : H ⊗[k] H) (c d : H) :
    sand N (c ⊗ₜ d) = (antipode k d ⊗ₜ 1) * N * (c ⊗ₜ 1) := by simp [sand]

/-- `c ⊗ d ↦ S(d) n ⊗ c`. -/
def lam (n : H) : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun c d => (antipode k d * n) ⊗ₜ c)
    (fun c c' d => by simp [tmul_add])
    (fun r c d => by simp)
    (fun c d d' => by simp [add_mul, add_tmul])
    (fun r c d => by simp [smul_tmul']))

/-- `lam n (c ⊗ d) = S(d) n ⊗ c`. -/
@[simp] theorem lam_tmul (n c d : H) : lam (k := k) n (c ⊗ₜ d) = (antipode k d * n) ⊗ₜ c := by
  simp only [lam, lift.tmul]; rfl

/-- `A ⊗ b ↦ (S ⊗ S)(Δ b) M A`. -/
def omega (M : H ⊗[k] H) : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun A b => mapSS (Coalgebra.comul b) * M * A)
    (fun A A' b => by simp [mul_add])
    (fun r A b => by simp [])
    (fun A b b' => by simp [add_mul])
    (fun r A b => by simp []))

/-- `Ω_M(A ⊗ b) = (S ⊗ S)(Δ b) M A`. -/
@[simp] theorem omega_tmul (M A : H ⊗[k] H) (b : H) :
    omega M (A ⊗ₜ b) = mapSS (Coalgebra.comul b) * M * A := by simp [omega]

/-- `psiL` is additive in its parameter. -/
theorem psiL_add (M M' : H ⊗[k] H) (Z : H ⊗[k] (H ⊗[k] H)) :
    psiL (M + M') Z = psiL M Z + psiL M' Z := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a B => simp [mul_add, add_mul]

/-- `psiR` is additive in its parameter. -/
theorem psiR_add (M M' : H ⊗[k] H) (Z : H ⊗[k] (H ⊗[k] H)) :
    psiR (M + M') Z = psiR M Z + psiR M' Z := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a B => simp [mul_add, add_mul]

/-- `sand` is additive in its parameter. -/
theorem sand_add (M M' : H ⊗[k] H) (Z : H ⊗[k] H) :
    sand (M + M') Z = sand M Z + sand M' Z := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a B => simp [mul_add, add_mul]

/-- The flip `τ` of `H ⊗ H` is multiplicative. -/
theorem comm_mul (x y : H ⊗[k] H) :
    TensorProduct.comm k H H (x * y) = TensorProduct.comm k H H x * TensorProduct.comm k H H y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The flip `τ` of `H ⊗ H` fixes `1`. -/
theorem comm_one : TensorProduct.comm k H H 1 = 1 := by simp [Algebra.TensorProduct.one_def]

/-- `τ ∘ (S ⊗ S) ∘ τ = S ⊗ S`. -/
theorem comm_mapSS_comm (x : H ⊗[k] H) :
    TensorProduct.comm k H H (mapSS (TensorProduct.comm k H H x)) = mapSS x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

open WithConv in
/-- The antipode is an anti-homomorphism of coalgebras: `Δ ∘ S = τ ∘ (S ⊗ S) ∘ Δ`. The map
`τ ∘ (S ⊗ S) ∘ Δ = ι₂S * ι₁S` is a left convolution inverse of `Δ = ι₁ * ι₂`, and `Δ ∘ S` is a
right one. -/
theorem comul_comp_antipode :
    Coalgebra.comul ∘ₗ antipode k (A := H) = (TensorProduct.comm k H H).toLinearMap ∘ₗ
      TensorProduct.map (antipode k) (antipode k) ∘ₗ Coalgebra.comul := by
  set S := antipode k (A := H)
  let ι₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  let ι₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  have hd : toConv (Coalgebra.comul : H →ₗ[k] H ⊗[k] H) =
      toConv ι₁.toLinearMap * toConv ι₂.toLinearMap := by
    have h : LinearMap.mul' k (H ⊗[k] H) ∘ₗ TensorProduct.map ι₁.toLinearMap ι₂.toLinearMap =
        LinearMap.id := by
      ext x y; simp [ι₁, ι₂]
    rw [LinearMap.convMul_def, ofConv_toConv, ofConv_toConv]
    congr 1
    rw [← LinearMap.comp_assoc, h, LinearMap.id_comp]
  have hG : toConv ((TensorProduct.comm k H H).toLinearMap ∘ₗ
      TensorProduct.map S S ∘ₗ Coalgebra.comul) =
      toConv (ι₂.toLinearMap ∘ₗ S) * toConv (ι₁.toLinearMap ∘ₗ S) := by
    have h : LinearMap.mul' k (H ⊗[k] H) ∘ₗ
        TensorProduct.map (ι₂.toLinearMap ∘ₗ S) (ι₁.toLinearMap ∘ₗ S) =
        (TensorProduct.comm k H H).toLinearMap ∘ₗ TensorProduct.map S S := by
      ext x y; simp [ι₁, ι₂]
    rw [LinearMap.convMul_def, ofConv_toConv, ofConv_toConv]
    congr 1
    simp only [← LinearMap.comp_assoc, h]
  have hι : ∀ ι : H →ₐ[k] H ⊗[k] H,
      toConv (ι.toLinearMap ∘ₗ S) * toConv ι.toLinearMap = 1 := by
    intro ι
    apply WithConv.ext
    have := LinearMap.algHom_comp_convMul_distrib ι (toConv S) (toConv LinearMap.id)
    rw [LinearMap.comp_id] at this
    rw [← this, LinearMap.antipode_mul_id]
    ext a
    simp
  have key : toConv ((TensorProduct.comm k H H).toLinearMap ∘ₗ
      TensorProduct.map S S ∘ₗ Coalgebra.comul) * toConv Coalgebra.comul = 1 := by
    rw [hG, hd, mul_assoc, ← mul_assoc (toConv (ι₁.toLinearMap ∘ₗ S)), hι, one_mul, hι]
  exact (toConv_injective (left_inv_eq_right_inv key LinearMap.comul_right_inv)).symm

/-- `Δ ∘ S = (S ⊗ S) ∘ Δᵒᵖ`. -/
theorem comul_antipode (x : H) : Coalgebra.comul (R := k) (antipode k x) =
    mapSS (TensorProduct.comm k H H (Coalgebra.comul x)) := by
  have h := LinearMap.congr_fun (comul_comp_antipode (k := k) (H := H)) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [h]
  induction (Coalgebra.comul (R := k) x) using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add] at hy hz ⊢; rw [hy, hz]
  | tmul a b => simp

/-- `Ω_M(X₁₃ Y₂₃)` in terms of `psiL` and `psiR` of `(id ⊗ Δ) X` and `(id ⊗ Δ) Y`. -/
theorem omega_leg13_mul_leg23 (M X Y : H ⊗[k] H) :
    omega M (leg13 X * leg23 Y) =
      psiR (psiL M (LinearMap.lTensor H (Coalgebra.comul (R := k)) X))
        (LinearMap.lTensor H (Coalgebra.comul (R := k)) Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul c d =>
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy, psiR_add]
    | tmul a b =>
      have h1 := Bialgebra.comul_mul (R := k) b d
      simp [Algebra.TensorProduct.tmul_mul_tmul, h1, mapSS_mul, mul_assoc]

/-- `Ψ_{(S ⊗ S) M}` of `X₁₃ Y₁₂` is `sand` of `(id ⊗ S)((S ⊗ id)(M) X)` at `Y`. -/
theorem psiL_assoc_leg13_mul_leg12 (M X Y : H ⊗[k] H) :
    psiL (mapSS M) (TensorProduct.assoc k H H H (leg13 X * leg12 Y)) =
      sand (LinearMap.lTensor H (antipode k) (LinearMap.rTensor H (antipode k) M * X)) Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul c d =>
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy, mul_add, sand_add]
    | tmul a b =>
      induction M using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_mul, hx, hy, psiL_add, sand_add]
      | tmul m n =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

/-- `sand 1 Y = Γ(Y) ⊗ 1`. -/
theorem sand_one (Y : H ⊗[k] H) : sand 1 Y = gam Y ⊗ₜ 1 := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
  | tmul c d => simp [Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul]

/-- `id ⊗ Δ` on `H ⊗ H` agrees with the algebra map `id ⊗ Δ` followed by the associators. -/
theorem lTensor_comul_eq (X : H ⊗[k] H) :
    LinearMap.lTensor H (Coalgebra.comul (R := k)) X =
      TensorProduct.assoc k H H H (assocH.symm
        (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) X)) := by
  rw [assoc_assocH_symm]
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- `Ψ'_{n ⊗ 1}` of `X₁₃ Y₁₂` is `(1 ⊗ Γ(X)) lam n Y`. -/
theorem psiR_assoc_leg13_mul_leg12 (n : H) (X Y : H ⊗[k] H) :
    psiR (n ⊗ₜ 1) (TensorProduct.assoc k H H H (leg13 X * leg12 Y)) =
      (1 ⊗ₜ gam X) * lam n Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul c d =>
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy, tmul_add]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

/-- If `S²(x) u = u x` for all `x`, then `(1 ⊗ u) lam u X = τ((S ⊗ id)((S ⊗ S) X)) (u ⊗ u)`. -/
theorem one_tmul_mul_lam {u : H} (hu : ∀ x, antipode k (antipode k x) * u = u * x)
    (X : H ⊗[k] H) : (1 ⊗ₜ u) * lam u X =
      TensorProduct.comm k H H (LinearMap.rTensor H (antipode k) (mapSS X)) * (u ⊗ₜ u) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy, add_mul]
  | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, hu]

/-- `Γ(t (y ⊗ z)) = S(z) Γ(t) y`. -/
theorem gam_mul_tmul (t : H ⊗[k] H) (y z : H) :
    gam (t * (y ⊗ₜ z)) = antipode k z * gam t * y := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, mul_add, add_mul]

/-- `Γ(τ(w) (a ⊗ b)) = S(b) μ((S ⊗ id) w) a`. -/
theorem gam_comm_mul_tmul (w : H ⊗[k] H) (a b : H) :
    gam (TensorProduct.comm k H H w * (a ⊗ₜ b)) =
      antipode k b * LinearMap.mul' k H ((antipode k).rTensor H w) * a := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y z =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, map_add, map_add, mul_add, add_mul]

/-- `Γ(Δᵒᵖ(x) t) = ε(x) Γ(t)`. -/
theorem gam_comm_comul_mul (x : H) (t : H ⊗[k] H) :
    gam (TensorProduct.comm k H H (Coalgebra.comul x) * t) =
      Coalgebra.counit (R := k) x • gam t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [gam_comm_mul_tmul, HopfAlgebra.mul_antipode_rTensor_comul_apply, gam_tmul,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, smul_add]

/-- `a ⊗ b ↦ S(b) u a`. -/
def umap (u : H) : H ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b => antipode k b * u * a)
    (fun a a' b => by simp [mul_add]) (fun r a b => by simp)
    (fun a b b' => by simp [add_mul]) (fun r a b => by simp))

/-- `umap u (a ⊗ b) = S(b) u a`. -/
@[simp] theorem umap_tmul (u a b : H) : umap (k := k) u (a ⊗ₜ b) = antipode k b * u * a := by
  simp only [umap, lift.tmul]; rfl

/-- `Γ(R t) = umap (Γ R) t`. -/
theorem gam_mul_eq_umap (t : H ⊗[k] H) : gam (R * t) = umap (gam R) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [gam_mul_tmul, umap_tmul]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]

/-- `(a ⊗ b) ⊗ c ↦ S²(c) S(b) u a`. -/
def wmap (u : H) : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun A c => antipode k (antipode k c) * umap u A)
    (fun A A' c => by simp [mul_add]) (fun r A c => by simp)
    (fun A c c' => by simp [add_mul]) (fun r A c => by simp))

/-- `wmap u (A ⊗ c) = S²(c) umap u A`. -/
@[simp] theorem wmap_tmul (u : H) (A : H ⊗[k] H) (c : H) :
    wmap (k := k) u (A ⊗ₜ c) = antipode k (antipode k c) * umap u A := by
  simp only [wmap, lift.tmul]; rfl

/-- `wmap u` of `a ⊗ Z`, reassociated, is `S(μ((id ⊗ S) Z)) u a`. -/
theorem wmap_assoc_symm_tmul (u a : H) (Z : H ⊗[k] H) :
    wmap u ((TensorProduct.assoc k H H H).symm (a ⊗ₜ Z)) =
      antipode k (LinearMap.mul' k H (LinearMap.lTensor H (antipode k) Z)) * u * a := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp [antipode_mul_antidistrib, mul_assoc]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy, add_mul]

/-- `wmap u` of `(id ⊗ Δ) Y`, reassociated, is `u counitR(Y)`. -/
theorem wmap_assoc_symm_lTensor_comul (u : H) (Y : H ⊗[k] H) :
    wmap u ((TensorProduct.assoc k H H H).symm
      (LinearMap.lTensor H (Coalgebra.comul (R := k)) Y)) = u * counitR Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    rw [LinearMap.lTensor_tmul, wmap_assoc_symm_tmul, HopfAlgebra.mul_antipode_lTensor_comul_apply,
      Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, counitR_tmul]
    simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

/-- `S ⊗ S` commutes with the flip. -/
theorem mapSS_comm (x : H ⊗[k] H) :
    mapSS (TensorProduct.comm k H H x) = TensorProduct.comm k H H (mapSS x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- If `Δ(v) X = v ⊗ v` for a unit `v`, then `Δ(v⁻¹) = X (v⁻¹ ⊗ v⁻¹)`. -/
theorem comul_units_inv (X : H ⊗[k] H) (V : Hˣ)
    (hv : Coalgebra.comul (R := k) (V : H) * X = (V : H) ⊗ₜ (V : H)) :
    Coalgebra.comul (R := k) (↑V⁻¹ : H) = X * ((↑V⁻¹ : H) ⊗ₜ (↑V⁻¹ : H)) := by
  have h1 : Coalgebra.comul (R := k) (↑V⁻¹ : H) * Coalgebra.comul (R := k) (V : H) = 1 := by
    rw [← Bialgebra.comul_mul, V.inv_mul, Bialgebra.comul_one]
  calc Coalgebra.comul (R := k) (↑V⁻¹ : H)
      = Coalgebra.comul (R := k) (↑V⁻¹ : H) * (((V : H) ⊗ₜ (V : H)) *
          ((↑V⁻¹ : H) ⊗ₜ (↑V⁻¹ : H))) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, V.mul_inv, ← Algebra.TensorProduct.one_def,
          mul_one]
    _ = X * ((↑V⁻¹ : H) ⊗ₜ (↑V⁻¹ : H)) := by
        rw [← hv, ← mul_assoc, ← mul_assoc, h1, one_mul]

/-- `ε(Γ X) = ε((ε ⊗ id) X)`: the counit of `∑ S(bᵢ) aᵢ` is `∑ ε(aᵢ) ε(bᵢ)`. -/
theorem counit_gam (X : H ⊗[k] H) :
    Coalgebra.counit (R := k) (gam X) = Coalgebra.counit (R := k) (counitL X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [gam_tmul, counitL_tmul, ← Bialgebra.counitAlgHom_apply, map_mul,
      Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply, counit_antipode,
      LinearMap.map_smul, smul_eq_mul, mul_comm]

end DrinfeldCalculus

end HopfAlgebra
