import Canon.Lemmas.Soergel.Singular.Restriction

/-!
# Extension by further variables and tensor products

Extending a complex of bimodules by the variables of the untouched strands is a functor that
takes tensor products over the middle ring to tensor products over the extended one, and
renamings of variables compose with tensor products when the middle renamings agree and hit
every variable.

## Main results

* `Soergel.GradedBimoduleComplex.IsBimodHom.extendScalars`, `HtpyEquiv.extendScalars`.
* `HtpyEquiv.extendScalars_tensor`.
* `HtpyEquiv.comap_tensor`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ μ σ : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}

variable {M N : GradedBimoduleComplex k wl wm} (ws : σ → ℤ)

/-- An element of the extended complex. -/
def extTmul (M : GradedBimoduleComplex k wl wm) (m : M.carrier) (f : MvPolynomial σ k) :
    (M.extendScalars ws).carrier :=
  m ⊗ₜ[k] f

/-- The extended element is additive in the first factor. -/
@[simp] theorem add_extTmul (M : GradedBimoduleComplex k wl wm) (m m' : M.carrier)
    (f : MvPolynomial σ k) : extTmul ws M (m + m') f = extTmul ws M m f + extTmul ws M m' f :=
  TensorProduct.add_tmul m m' f

/-- The extended element is additive in the second factor. -/
@[simp] theorem extTmul_add (M : GradedBimoduleComplex k wl wm) (m : M.carrier)
    (f f' : MvPolynomial σ k) : extTmul ws M m (f + f') = extTmul ws M m f + extTmul ws M m f' :=
  TensorProduct.tmul_add m f f'

/-- A scalar comes out of the first factor. -/
@[simp] theorem smul_extTmul (M : GradedBimoduleComplex k wl wm) (c : k) (m : M.carrier)
    (f : MvPolynomial σ k) : extTmul ws M (c • m) f = c • extTmul ws M m f :=
  (TensorProduct.smul_tmul' c m f).symm

/-- A scalar comes out of the second factor. -/
@[simp] theorem extTmul_smul (M : GradedBimoduleComplex k wl wm) (c : k) (m : M.carrier)
    (f : MvPolynomial σ k) : extTmul ws M m (c • f) = c • extTmul ws M m f :=
  TensorProduct.tmul_smul c m f

/-- The extended element of zero vanishes. -/
@[simp] theorem zero_extTmul (M : GradedBimoduleComplex k wl wm) (f : MvPolynomial σ k) :
    extTmul ws M 0 f = 0 :=
  TensorProduct.zero_tmul _ f

/-- The extended element with the zero polynomial vanishes. -/
@[simp] theorem extTmul_zero (M : GradedBimoduleComplex k wl wm) (m : M.carrier) :
    extTmul ws M m (0 : MvPolynomial σ k) = 0 :=
  TensorProduct.tmul_zero _ m

/-- A bilinear map gives a map out of the extended complex. -/
def extLift (M : GradedBimoduleComplex k wl wm) {V : Type*} [AddCommGroup V] [Module k V]
    (f : M.carrier →ₗ[k] MvPolynomial σ k →ₗ[k] V) : (M.extendScalars ws).carrier →ₗ[k] V :=
  TensorProduct.lift f

/-- The value on an extended element. -/
@[simp] theorem extLift_extTmul (M : GradedBimoduleComplex k wl wm) {V : Type*} [AddCommGroup V]
    [Module k V] (f : M.carrier →ₗ[k] MvPolynomial σ k →ₗ[k] V) (m : M.carrier)
    (p : MvPolynomial σ k) : extLift ws M f (extTmul ws M m p) = f m p :=
  rfl

/-- Maps out of the extended complex that agree on extended elements are equal. -/
theorem ext_extendScalars (M : GradedBimoduleComplex k wl wm) {V : Type*} [AddCommGroup V]
    [Module k V] {f g : (M.extendScalars ws).carrier →ₗ[k] V}
    (h : ∀ m p, f (extTmul ws M m p) = g (extTmul ws M m p)) : f = g :=
  TensorProduct.ext' h

/-- An extended element of homogeneous factors is homogeneous. -/
theorem extTmul_mem_piece (M : GradedBimoduleComplex k wl wm) {a b c : ℤ} {m : M.carrier}
    {f : MvPolynomial σ k} (hm : m ∈ M.piece a b)
    (hf : MvPolynomial.IsWeightedHomogeneous ws f c) :
    extTmul ws M m f ∈ (M.extendScalars ws).piece (a + c) b := by
  change m ⊗ₜ[k] f ∈ extendedPiece M ws (a + c) b
  exact Submodule.subset_span ⟨(a, b), m, f, hm, by simpa using hf, rfl⟩

/-- To check a homogeneous extended element it is enough to check extended elements of homogeneous
factors. -/
theorem extendScalars_piece_le (M : GradedBimoduleComplex k wl wm) {a b : ℤ}
    {S : Submodule k (M.extendScalars ws).carrier}
    (h : ∀ c m f, m ∈ M.piece c b → MvPolynomial.IsWeightedHomogeneous ws f (a - c) →
      extTmul ws M m f ∈ S) :
    (M.extendScalars ws).piece a b ≤ S := by
  refine Submodule.span_le (p := S).mpr ?_
  rintro _ ⟨⟨c, d⟩, m, f, hm, hf, rfl⟩
  simp only [Prod.snd_sub, Prod.fst_sub] at hf
  by_cases hbd : b - d = 0
  · obtain rfl : d = b := by omega
    rw [if_pos hbd, MvPolynomial.mem_weightedHomogeneousSubmodule] at hf
    exact h c m f hm hf
  · rw [if_neg hbd, Submodule.mem_bot] at hf
    subst hf
    rw [show m ⊗ₜ[k] (0 : MvPolynomial σ k) = extTmul ws M m 0 from rfl, extTmul_zero]
    exact S.zero_mem

/-- A homogeneous map extends. -/
theorem IsBimodHom.extendScalars {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N a b f) :
    IsBimodHom (M.extendScalars ws) (N.extendScalars ws) a b
      (TensorProduct.map f (LinearMap.id : MvPolynomial σ k →ₗ[k] MvPolynomial σ k)) where
  xl x t := by
    refine LinearMap.congr_fun (TensorProduct.ext' (g := TensorProduct.map f LinearMap.id ∘ₗ
      extendedOp M M.xl x) (h := extendedOp N N.xl x ∘ₗ TensorProduct.map f LinearMap.id)
      fun m p => ?_) t
    cases x with
    | inl i => exact congrArg (fun v => v ⊗ₜ[k] p) (hf.xl i m)
    | inr s => rfl
  xr x t := by
    refine LinearMap.congr_fun (TensorProduct.ext' (g := TensorProduct.map f LinearMap.id ∘ₗ
      extendedOp M M.xr x) (h := extendedOp N N.xr x ∘ₗ TensorProduct.map f LinearMap.id)
      fun m p => ?_) t
    cases x with
    | inl i => exact congrArg (fun v => v ⊗ₜ[k] p) (hf.xr i m)
    | inr s => rfl
  mem p q t ht := by
    have aux : extendedPiece M ws p q ≤ (extendedPiece N ws (p + a) (q + b)).comap
        (TensorProduct.map f LinearMap.id) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨c, d⟩, m, r, hm, hr, rfl⟩
      exact Submodule.subset_span ⟨(c + a, d + b), f m, r, hf.mem c d m hm,
        by simpa using hr, rfl⟩
    exact aux ht

/-- Extension keeps homotopy equivalences. -/
theorem HtpyEquiv.extendScalars (h : HtpyEquiv M N) :
    HtpyEquiv (M.extendScalars ws) (N.extendScalars ws) := by
  obtain ⟨e⟩ := h
  let T : ∀ {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B],
      (A →ₗ[k] B) → (A ⊗[k] MvPolynomial σ k →ₗ[k] B ⊗[k] MvPolynomial σ k) :=
    fun u => TensorProduct.map u LinearMap.id
  have hf : T e.f ∘ₗ T M.d = T N.d ∘ₗ T e.f := by
    simp only [T, ← TensorProduct.map_comp]
    rw [show e.f ∘ₗ M.d = N.d ∘ₗ e.f from LinearMap.ext e.f_d]
  have hg : T e.g ∘ₗ T N.d = T M.d ∘ₗ T e.g := by
    simp only [T, ← TensorProduct.map_comp]
    rw [show e.g ∘ₗ N.d = M.d ∘ₗ e.g from LinearMap.ext e.g_d]
  have hgf : T e.g ∘ₗ T e.f - LinearMap.id = T M.d ∘ₗ T e.h + T e.h ∘ₗ T M.d := by
    simp only [T, ← TensorProduct.map_comp, ← TensorProduct.map_add_left, LinearMap.id_comp]
    rw [← show e.g ∘ₗ e.f - LinearMap.id = M.d ∘ₗ e.h + e.h ∘ₗ M.d from LinearMap.ext e.gf]
    exact TensorProduct.ext' fun m p => (TensorProduct.sub_tmul _ _ p).symm
  have hfg : T e.f ∘ₗ T e.g - LinearMap.id = T N.d ∘ₗ T e.h' + T e.h' ∘ₗ T N.d := by
    simp only [T, ← TensorProduct.map_comp, ← TensorProduct.map_add_left, LinearMap.id_comp]
    rw [← show e.f ∘ₗ e.g - LinearMap.id = N.d ∘ₗ e.h' + e.h' ∘ₗ N.d from LinearMap.ext e.fg]
    exact TensorProduct.ext' fun m p => (TensorProduct.sub_tmul _ _ p).symm
  exact ⟨⟨_, _, _, _, e.hf.extendScalars ws, e.hg.extendScalars ws, e.hh.extendScalars ws,
    e.hh'.extendScalars ws, fun t => LinearMap.congr_fun hf t, fun t => LinearMap.congr_fun hg t,
    fun t => LinearMap.congr_fun hgf t, fun t => LinearMap.congr_fun hfg t⟩⟩

section Tensor

variable (A : GradedBimoduleComplex k wl wm) (B : GradedBimoduleComplex k wm wr)

/-- An element of the extended complex is a combination of extended elements. -/
theorem extendScalars_induction {motive : (A.extendScalars ws).carrier → Prop}
    (zero : motive 0) (tmul : ∀ m f, motive (extTmul ws A m f))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (t : (A.extendScalars ws).carrier) :
    motive t :=
  TensorProduct.induction_on (motive := motive) t zero tmul add

/-- The sign of an extended element. -/
theorem sign_extTmul (m : A.carrier) (f : MvPolynomial σ k) :
    (A.extendScalars ws).sign (extTmul ws A m f) = extTmul ws A (A.sign m) f := by
  refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => A.piece p.1 p.2) A.isInternal
    (motive := fun m => (A.extendScalars ws).sign (extTmul ws A m f) = extTmul ws A (A.sign m) f)
    (by simp) ?_ (fun x y hx hy => by simp [hx, hy]) m
  rintro ⟨a, b⟩ x hx
  refine Internal.induction_of_isInternal (MvPolynomial.weightedHomogeneousSubmodule k ws)
    (MvPolynomial.weightedDecomposition k ws).isInternal
    (motive := fun f => (A.extendScalars ws).sign (extTmul ws A x f) = extTmul ws A (A.sign x) f)
    (by simp) (fun c q hq => ?_) (fun u v hu hv => by simp [hu, hv]) f
  have hmem := extTmul_mem_piece ws A hx
    ((MvPolynomial.mem_weightedHomogeneousSubmodule k _ _ _).mp hq)
  rw [sign_of_mem _ hmem, A.sign_of_mem hx, smul_extTmul]

/-- For fixed `m` and `f`, the map `b ⊗ g ↦ (m ⊗ b) ⊗ f g`. -/
def mergeAux (m : A.carrier) (f : MvPolynomial σ k) :
    (B.extendScalars ws).carrier →ₗ[k] ((A.tensor B).extendScalars ws).carrier :=
  extLift ws B
    (LinearMap.mk₂ k (fun b g => extTmul ws (A.tensor B) (tmul A B m b) (f * g))
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp))

/-- The value on pure tensors. -/
@[simp] theorem mergeAux_extTmul (m : A.carrier) (f : MvPolynomial σ k) (b : B.carrier)
    (g : MvPolynomial σ k) :
    mergeAux ws A B m f (extTmul ws B b g) = extTmul ws (A.tensor B) (tmul A B m b) (f * g) :=
  rfl

/-- The map `(m ⊗ f) ⊗ (b ⊗ g) ↦ (m ⊗ b) ⊗ f g`. -/
def mergeHom : ((A.extendScalars ws).tensor (B.extendScalars ws)).carrier →ₗ[k]
    ((A.tensor B).extendScalars ws).carrier :=
  tensorLift _ _
    (extLift ws A
      (LinearMap.mk₂ k (fun m f => mergeAux ws A B m f)
        (fun m m' f => ext_extendScalars ws B fun b g => by simp)
        (fun c m f => ext_extendScalars ws B fun b g => by simp)
        (fun m f f' => ext_extendScalars ws B fun b g => by simp [add_mul])
        (fun c m f => ext_extendScalars ws B fun b g => by simp)))
    (by
      intro x u v
      induction u using extendScalars_induction with
      | zero => simp
      | tmul m f =>
        induction v using extendScalars_induction with
        | zero => simp
        | tmul b g =>
          cases x with
          | inl j =>
            change (tmulₗ A B (A.xr j m) b) ⊗ₜ[k] (f * g) =
              (tmulₗ A B m (B.xl j b)) ⊗ₜ[k] (f * g)
            exact congrArg (fun t => t ⊗ₜ[k] (f * g)) (xr_tmul A B j m b)
          | inr s =>
            change (tmulₗ A B m b) ⊗ₜ[k] ((MvPolynomial.X s * f) * g) =
              (tmulₗ A B m b) ⊗ₜ[k] (f * (MvPolynomial.X s * g))
            rw [mul_left_comm f, mul_assoc]
        | add p q hp hq => simp only [map_add, hp, hq]
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq])

/-- The value on pure tensors. -/
theorem mergeHom_tmul (m : A.carrier) (f : MvPolynomial σ k) (b : B.carrier)
    (g : MvPolynomial σ k) :
    mergeHom ws A B (tmul _ _ (extTmul ws A m f) (extTmul ws B b g)) =
      extTmul ws (A.tensor B) (tmul A B m b) (f * g) := rfl

/-- The map `m ⊗ b ↦ (m ⊗ 1) ⊗ (b ⊗ f)` for fixed `f`. -/
def splitAux (f : MvPolynomial σ k) :
    (A.tensor B).carrier →ₗ[k] ((A.extendScalars ws).tensor (B.extendScalars ws)).carrier :=
  tensorLift A B
    (LinearMap.mk₂ k (fun m b => tmul (A.extendScalars ws) (B.extendScalars ws)
        (extTmul ws A m 1) (extTmul ws B b f))
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp))
    (fun j m b => xr_tmul (A.extendScalars ws) (B.extendScalars ws) (Sum.inl j)
      (extTmul ws A m 1) (extTmul ws B b f))

/-- The value on pure tensors. -/
@[simp] theorem splitAux_tmul (f : MvPolynomial σ k) (m : A.carrier) (b : B.carrier) :
    splitAux ws A B f (tmul A B m b) =
      tmul _ _ (extTmul ws A m 1) (extTmul ws B b f) := rfl

/-- The map `(m ⊗ b) ⊗ f ↦ (m ⊗ 1) ⊗ (b ⊗ f)`. -/
def splitHom : ((A.tensor B).extendScalars ws).carrier →ₗ[k]
    ((A.extendScalars ws).tensor (B.extendScalars ws)).carrier :=
  extLift ws (A.tensor B) (LinearMap.flip
    { toFun := splitAux ws A B
      map_add' := fun f g => tensor_ext A B fun m b => by simp
      map_smul' := fun c f => tensor_ext A B fun m b => by simp })

/-- The value on pure tensors. -/
theorem splitHom_extTmul (m : A.carrier) (b : B.carrier) (f : MvPolynomial σ k) :
    splitHom ws A B (extTmul ws (A.tensor B) (tmul A B m b) f) =
      tmul _ _ (extTmul ws A m 1) (extTmul ws B b f) := rfl

/-- A further polynomial passes from one extended factor to the other. -/
theorem tmul_extTmul (m : A.carrier) (f : MvPolynomial σ k) (b : B.carrier)
    (g : MvPolynomial σ k) :
    tmul (A.extendScalars ws) (B.extendScalars ws) (extTmul ws A m f) (extTmul ws B b g) =
      tmul _ _ (extTmul ws A m 1) (extTmul ws B b (f * g)) := by
  induction f using MvPolynomial.induction_on generalizing g with
  | C c =>
    rw [show extTmul ws A m (MvPolynomial.C c) = c • extTmul ws A m 1 by
        rw [MvPolynomial.C_eq_smul_one]; exact TensorProduct.tmul_smul c m 1,
      smul_tmul, ← tmul_smul, MvPolynomial.C_mul']
    exact congrArg _ (TensorProduct.tmul_smul c b g).symm
  | add p q hp hq =>
    rw [show extTmul ws A m (p + q) = extTmul ws A m p + extTmul ws A m q from
        TensorProduct.tmul_add m p q, add_tmul, hp, hq, ← tmul_add, add_mul]
    exact congrArg _ (TensorProduct.tmul_add b _ _).symm
  | mul_X p s hp =>
    rw [mul_comm p, show extTmul ws A m (MvPolynomial.X s * p) =
        (A.extendScalars ws).xr (Sum.inr s) (extTmul ws A m p) from rfl, xr_tmul,
      show (B.extendScalars ws).xl (Sum.inr s) (extTmul ws B b g) =
        extTmul ws B b (MvPolynomial.X s * g) from rfl, hp, mul_assoc, mul_left_comm p]

/-- **Extension by further variables takes tensor products to tensor products.** -/
theorem HtpyEquiv.extendScalars_tensor :
    HtpyEquiv ((A.extendScalars ws).tensor (B.extendScalars ws))
      ((A.tensor B).extendScalars ws) := by
  have hsm : splitHom ws A B ∘ₗ mergeHom ws A B = LinearMap.id := tensor_ext _ _ fun u v => by
    induction u using extendScalars_induction with
    | zero => simp
    | tmul m f =>
      induction v using extendScalars_induction with
      | zero => simp
      | tmul b g =>
        rw [LinearMap.comp_apply, mergeHom_tmul, splitHom_extTmul, LinearMap.id_apply,
          ← tmul_extTmul]
      | add p q hp hq => simp only [tmul_add, map_add] at hp hq ⊢; rw [hp, hq]
    | add p q hp hq => simp only [add_tmul, map_add] at hp hq ⊢; rw [hp, hq]
  have hms : mergeHom ws A B ∘ₗ splitHom ws A B = LinearMap.id := TensorProduct.ext' fun u f => by
    change mergeHom ws A B (splitHom ws A B (extTmul ws (A.tensor B) u f)) =
      extTmul ws (A.tensor B) u f
    induction u using tensor_induction with
    | tmul m b =>
      rw [splitHom_extTmul, mergeHom_tmul, one_mul]
    | add p q hp hq => simp only [add_extTmul, map_add, hp, hq]
  refine HtpyEquiv.of_eq (LinearEquiv.ofLinearMap (mergeHom ws A B) (splitHom ws A B) hms hsm)
    ?_ ?_ ?_ ?_
  · intro x t
    refine LinearMap.congr_fun (tensor_ext _ _ (f := mergeHom ws A B ∘ₗ
      ((A.extendScalars ws).tensor (B.extendScalars ws)).xl x)
      (g := ((A.tensor B).extendScalars ws).xl x ∘ₗ mergeHom ws A B) fun u v => ?_) t
    induction u using extendScalars_induction with
    | zero => simp
    | tmul m f =>
      induction v using extendScalars_induction with
      | zero => simp
      | tmul b g =>
        cases x with
        | inl i => rfl
        | inr s =>
          change (tmul A B m b) ⊗ₜ[k] ((MvPolynomial.X s * f) * g) =
            (tmul A B m b) ⊗ₜ[k] (MvPolynomial.X s * (f * g))
          rw [mul_assoc]
      | add p q hp hq => simp only [tmul_add, map_add] at hp hq ⊢; rw [hp, hq]
    | add p q hp hq => simp only [add_tmul, map_add] at hp hq ⊢; rw [hp, hq]
  · intro x t
    refine LinearMap.congr_fun (tensor_ext _ _ (f := mergeHom ws A B ∘ₗ
      ((A.extendScalars ws).tensor (B.extendScalars ws)).xr x)
      (g := ((A.tensor B).extendScalars ws).xr x ∘ₗ mergeHom ws A B) fun u v => ?_) t
    induction u using extendScalars_induction with
    | zero => simp
    | tmul m f =>
      induction v using extendScalars_induction with
      | zero => simp
      | tmul b g =>
        cases x with
        | inl i => rfl
        | inr s =>
          change (tmul A B m b) ⊗ₜ[k] (f * (MvPolynomial.X s * g)) =
            (tmul A B m b) ⊗ₜ[k] (MvPolynomial.X s * (f * g))
          rw [mul_left_comm]
      | add p q hp hq => simp only [tmul_add, map_add] at hp hq ⊢; rw [hp, hq]
    | add p q hp hq => simp only [add_tmul, map_add] at hp hq ⊢; rw [hp, hq]
  · intro p q t ht
    refine tensor_piece_le _ _ (S := (((A.tensor B).extendScalars ws).piece p q).comap
      (mergeHom ws A B)) ?_ ht
    intro a b u v hu hv
    refine extendScalars_piece_le ws A (S := (((A.tensor B).extendScalars ws).piece p q).comap
      (mergeHom ws A B ∘ₗ (tmulₗ (A.extendScalars ws) (B.extendScalars ws)).flip v)) ?_ hu
    intro c m f hm hf
    refine extendScalars_piece_le ws B (S := (((A.tensor B).extendScalars ws).piece p q).comap
      (mergeHom ws A B ∘ₗ tmulₗ (A.extendScalars ws) (B.extendScalars ws) (extTmul ws A m f)))
      ?_ hv
    intro c' m' g hm' hg
    rw [Submodule.mem_comap]
    change mergeHom ws A B (tmul _ _ (extTmul ws A m f) (extTmul ws B m' g)) ∈ _
    rw [mergeHom_tmul]
    have := extTmul_mem_piece ws (A.tensor B) (tmul_mem_piece A B hm hm') (hf.mul hg)
    rwa [show c + c' + (a - c + (p - a - c')) = p by ring, add_sub_cancel] at this
  · intro t
    refine LinearMap.congr_fun (tensor_ext _ _ (f := mergeHom ws A B ∘ₗ
      ((A.extendScalars ws).tensor (B.extendScalars ws)).d)
      (g := ((A.tensor B).extendScalars ws).d ∘ₗ mergeHom ws A B) fun u v => ?_) t
    induction u using extendScalars_induction with
    | zero => simp
    | tmul m f =>
      induction v using extendScalars_induction with
      | zero => simp
      | tmul b g =>
        rw [LinearMap.comp_apply, LinearMap.comp_apply, tensor_d_tmul, map_add, sign_extTmul]
        exact ((congrArg₂ (· + ·) (mergeHom_tmul ws A B (A.d m) f b g)
          (mergeHom_tmul ws A B (A.sign m) f (B.d b) g)).trans
            (TensorProduct.add_tmul _ _ (f * g)).symm)
      | add p q hp hq => simp only [tmul_add, map_add] at hp hq ⊢; rw [hp, hq]
    | add p q hp hq => simp only [add_tmul, map_add] at hp hq ⊢; rw [hp, hq]

end Tensor

section Comap

variable {ι' κ' μ' : Type} {wl' : ι' → ℤ} {wm' : κ' → ℤ} {wr' : μ' → ℤ}

/-- Renamings of the variables that agree on the middle ring and hit all its variables commute
with the tensor product. -/
theorem HtpyEquiv.comap_tensor (A : GradedBimoduleComplex k wl wm)
    (B : GradedBimoduleComplex k wm wr) (f : ι' → ι) (g : κ' → κ) (h : μ' → μ)
    (hg : Function.Surjective g) (hf : ∀ i, wl (f i) = wl' i) (hgw : ∀ j, wm (g j) = wm' j)
    (hh : ∀ i, wr (h i) = wr' i) :
    HtpyEquiv ((A.comap f g hf hgw).tensor (B.comap g h hgw hh))
      ((A.tensor B).comap f h hf hh) := by
  let u : ((A.comap f g hf hgw).tensor (B.comap g h hgw hh)).carrier →ₗ[k]
      ((A.tensor B).comap f h hf hh).carrier :=
    tensorLift (A.comap f g hf hgw) (B.comap g h hgw hh) (tmulₗ A B)
      (fun j m b => xr_tmul A B (g j) m b)
  let v : ((A.tensor B).comap f h hf hh).carrier →ₗ[k]
      ((A.comap f g hf hgw).tensor (B.comap g h hgw hh)).carrier :=
    tensorLift A B (tmulₗ (A.comap f g hf hgw) (B.comap g h hgw hh)) (fun j m b => by
      obtain ⟨j, rfl⟩ := hg j
      exact xr_tmul (A.comap f g hf hgw) (B.comap g h hgw hh) j m b)
  refine HtpyEquiv.of_eq (LinearEquiv.ofLinearMap u v (tensor_ext A B fun _ _ => rfl)
    (tensor_ext _ _ fun _ _ => rfl)) ?_ ?_ ?_ ?_
  · intro i t
    exact LinearMap.congr_fun (tensor_ext _ _ (f := u ∘ₗ GradedBimoduleComplex.xl _ i)
      (g := ((A.tensor B).comap f h hf hh).xl i ∘ₗ u) fun _ _ => rfl) t
  · intro i t
    exact LinearMap.congr_fun (tensor_ext _ _ (f := u ∘ₗ GradedBimoduleComplex.xr _ i)
      (g := ((A.tensor B).comap f h hf hh).xr i ∘ₗ u) fun _ _ => rfl) t
  · intro p q t ht
    refine tensor_piece_le _ _ (S := (((A.tensor B).comap f h hf hh).piece p q).comap u) ?_ ht
    intro a b m m' hm hm'
    have := tmul_mem_piece A B hm hm'
    rwa [add_sub_cancel, add_sub_cancel] at this
  · intro t
    exact LinearMap.congr_fun (tensor_ext _ _ (f := u ∘ₗ GradedBimoduleComplex.d _)
      (g := ((A.tensor B).comap f h hf hh).d ∘ₗ u) fun _ _ => rfl) t

end Comap

end GradedBimoduleComplex

end Soergel
