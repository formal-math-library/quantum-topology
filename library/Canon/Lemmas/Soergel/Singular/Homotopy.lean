import Canon.Soergel.Singular.Basic
import Canon.Lemmas.Soergel.Monoidal

/-!
# Homotopy equivalences of complexes of bimodules over weighted polynomial rings

Pure tensors and the universal property of `Soergel.GradedBimoduleComplex.tensor`, homogeneous
bimodule maps, homotopy equivalences, their tensor products and the associativity isomorphism.
These are the statements of `Canon.Lemmas.Soergel.Monoidal` for two rings whose variables have
arbitrary degrees, as needed for singular Soergel bimodules.

## Main results

* `Soergel.GradedBimoduleComplex.HtpyEquiv`: the existence of a homotopy equivalence.
* `Soergel.GradedBimoduleComplex.HtpyEquiv.tensor`, `HtpyEquiv.assoc`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ μ ν : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}
  {wn : ν → ℤ}

/-- The differential squares to zero, applied to an element. -/
theorem d_d_apply (M : GradedBimoduleComplex k wl wm) (m : M.carrier) : M.d (M.d m) = 0 :=
  LinearMap.congr_fun M.d_comp_d m

/-- The differential commutes with a left variable, applied to an element. -/
theorem d_xl_apply (M : GradedBimoduleComplex k wl wm) (i : ι) (m : M.carrier) :
    M.d (M.xl i m) = M.xl i (M.d m) :=
  LinearMap.congr_fun (M.d_xl i) m

/-- The differential commutes with a right variable, applied to an element. -/
theorem d_xr_apply (M : GradedBimoduleComplex k wl wm) (i : κ) (m : M.carrier) :
    M.d (M.xr i m) = M.xr i (M.d m) :=
  LinearMap.congr_fun (M.d_xr i) m

/-- The sign keeps the pieces. -/
theorem sign_mem (M : GradedBimoduleComplex k wl wm) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) : M.sign m ∈ M.piece a b := by
  rw [M.sign_of_mem hm]
  exact Submodule.smul_mem _ _ hm

/-- The sign is an involution. -/
theorem sign_sign (M : GradedBimoduleComplex k wl wm) (m : M.carrier) :
    M.sign (M.sign m) = m := by
  refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    (motive := fun m => M.sign (M.sign m) = m) (by simp) ?_
    (fun x y hx hy => by simp only [map_add, hx, hy]) m
  rintro ⟨a, b⟩ x hx
  rw [M.sign_of_mem hx, map_smul, M.sign_of_mem hx, smul_smul, ← Int.cast_mul]
  simp

section Tensor

variable (M : GradedBimoduleComplex k wl wm) (N : GradedBimoduleComplex k wm wr)

/-- The class of a pure tensor in the tensor product over the middle ring, as a bilinear map. -/
def tmulₗ : M.carrier →ₗ[k] N.carrier →ₗ[k] (M.tensor N).carrier :=
  (LinearMap.llcomp k N.carrier (M.carrier ⊗[k] N.carrier) (M.tensor N).carrier
    (tensorKer M N).mkQ) ∘ₗ TensorProduct.mk k M.carrier N.carrier

/-- The class of a pure tensor in the tensor product over the middle ring. -/
def tmul (m : M.carrier) (m' : N.carrier) : (M.tensor N).carrier :=
  tmulₗ M N m m'

/-- The pure tensor is additive in the second factor. -/
@[simp] theorem tmul_add (m : M.carrier) (a b : N.carrier) :
    tmul M N m (a + b) = tmul M N m a + tmul M N m b :=
  map_add (tmulₗ M N m) a b

/-- The pure tensor is additive in the first factor. -/
@[simp] theorem add_tmul (a b : M.carrier) (m' : N.carrier) :
    tmul M N (a + b) m' = tmul M N a m' + tmul M N b m' := by
  simp only [tmul, map_add, LinearMap.add_apply]

/-- The pure tensor commutes with subtraction in the second factor. -/
@[simp] theorem tmul_sub (m : M.carrier) (a b : N.carrier) :
    tmul M N m (a - b) = tmul M N m a - tmul M N m b :=
  map_sub (tmulₗ M N m) a b

/-- The pure tensor commutes with subtraction in the first factor. -/
@[simp] theorem sub_tmul (a b : M.carrier) (m' : N.carrier) :
    tmul M N (a - b) m' = tmul M N a m' - tmul M N b m' := by
  simp only [tmul, map_sub, LinearMap.sub_apply]

/-- The pure tensor commutes with negation in the second factor. -/
@[simp] theorem tmul_neg (m : M.carrier) (a : N.carrier) :
    tmul M N m (-a) = -tmul M N m a :=
  map_neg (tmulₗ M N m) a

/-- The pure tensor commutes with negation in the first factor. -/
@[simp] theorem neg_tmul (a : M.carrier) (m' : N.carrier) :
    tmul M N (-a) m' = -tmul M N a m' := by
  simp only [tmul, map_neg, LinearMap.neg_apply]

/-- The pure tensor with zero in the second factor vanishes. -/
@[simp] theorem tmul_zero (m : M.carrier) : tmul M N m 0 = 0 :=
  map_zero (tmulₗ M N m)

/-- The pure tensor with zero in the first factor vanishes. -/
@[simp] theorem zero_tmul (m' : N.carrier) : tmul M N 0 m' = 0 := by
  simp only [tmul, map_zero, LinearMap.zero_apply]

/-- A scalar of the ground ring comes out of the second factor. -/
@[simp] theorem tmul_smul (c : k) (m : M.carrier) (m' : N.carrier) :
    tmul M N m (c • m') = c • tmul M N m m' :=
  map_smul (tmulₗ M N m) c m'

/-- A scalar of the ground ring comes out of the first factor. -/
@[simp] theorem smul_tmul (c : k) (m : M.carrier) (m' : N.carrier) :
    tmul M N (c • m) m' = c • tmul M N m m' := by
  simp only [tmul, map_smul, LinearMap.smul_apply]

/-- A middle variable passes from one factor to the other. -/
theorem xr_tmul (j : κ) (m : M.carrier) (m' : N.carrier) :
    tmul M N (M.xr j m) m' = tmul M N m (N.xl j m') := by
  have h : (tensorKer M N).mkQ (M.xr j m ⊗ₜ[k] m' - m ⊗ₜ[k] N.xl j m') = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨j, m, m', rfl⟩
  rw [map_sub, sub_eq_zero] at h
  exact h

/-- A left variable acts on the first factor. -/
@[simp] theorem tensor_xl_tmul (i : ι) (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).xl i (tmul M N m m') = tmul M N (M.xl i m) m' := rfl

/-- A right variable acts on the second factor. -/
@[simp] theorem tensor_xr_tmul (i : μ) (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).xr i (tmul M N m m') = tmul M N m (N.xr i m') := rfl

/-- The differential of a pure tensor, by the Leibniz rule. -/
theorem tensor_d_tmul (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).d (tmul M N m m') = tmul M N (M.d m) m' + tmul M N (M.sign m) (N.d m') := rfl

/-- A property of pure tensors that is kept by sums holds everywhere. -/
theorem tensor_induction {motive : (M.tensor N).carrier → Prop}
    (tmul : ∀ m m', motive (tmul M N m m'))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (t : (M.tensor N).carrier) :
    motive t := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (tensorKer M N) t
  induction u using TensorProduct.induction_on with
  | zero =>
    have := tmul 0 0
    rwa [zero_tmul] at this
  | tmul m m' => exact tmul m m'
  | add x y hx hy =>
    rw [map_add]
    exact add _ _ hx hy

/-- Linear maps out of a tensor product that agree on pure tensors are equal. -/
theorem tensor_ext {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (M.tensor N).carrier →ₗ[k] V} (h : ∀ m m', f (tmul M N m m') = g (tmul M N m m')) :
    f = g := by
  ext t
  induction t using tensor_induction with
  | tmul m m' => exact h m m'
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- A bilinear map balanced for the middle variables factors through the tensor product. -/
def tensorLift {V : Type*} [AddCommGroup V] [Module k V]
    (f : M.carrier →ₗ[k] N.carrier →ₗ[k] V)
    (hf : ∀ j m m', f (M.xr j m) m' = f m (N.xl j m')) : (M.tensor N).carrier →ₗ[k] V :=
  (tensorKer M N).liftQ (TensorProduct.lift f) (by
    rw [tensorKer, Submodule.span_le]
    rintro _ ⟨j, m, m', rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul]
    rw [hf, sub_self])

/-- The induced map on a pure tensor. -/
@[simp] theorem tensorLift_tmul {V : Type*} [AddCommGroup V] [Module k V]
    (f : M.carrier →ₗ[k] N.carrier →ₗ[k] V)
    (hf : ∀ j m m', f (M.xr j m) m' = f m (N.xl j m')) (m : M.carrier) (m' : N.carrier) :
    tensorLift M N f hf (tmul M N m m') = f m m' := rfl

/-- Pure tensors of homogeneous elements are homogeneous. -/
theorem tmul_mem_piece {a b a' b' : ℤ} {m : M.carrier} {m' : N.carrier}
    (hm : m ∈ M.piece a b) (hm' : m' ∈ N.piece a' b') :
    tmul M N m m' ∈ (M.tensor N).piece (a + a') (b + b') :=
  ⟨_, tmul_mem_internalPiece M N hm hm' rfl rfl, rfl⟩

/-- To check a homogeneous element it is enough to check homogeneous pure tensors. -/
theorem tensor_piece_le {a b : ℤ} {S : Submodule k (M.tensor N).carrier}
    (h : ∀ p q m m', m ∈ M.piece p q → m' ∈ N.piece (a - p) (b - q) → tmul M N m m' ∈ S) :
    (M.tensor N).piece a b ≤ S := by
  rintro _ ⟨u, hu, rfl⟩
  induction hu using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨⟨p, q⟩, m, m', hm, hm', rfl⟩ := ht
    exact h p q m m' hm hm'
  | zero => rw [map_zero]; exact zero_mem S
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The sign of a pure tensor. -/
theorem tensor_sign_tmul (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).sign (tmul M N m m') = tmul M N (M.sign m) (N.sign m') := by
  refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    (motive := fun m => (M.tensor N).sign (tmul M N m m') = tmul M N (M.sign m) (N.sign m'))
    (by simp) ?_ (fun x y hx hy => by simp only [add_tmul, map_add, hx, hy]) m
  rintro ⟨a, b⟩ x hx
  refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => N.piece p.1 p.2) N.isInternal
    (motive := fun m' => (M.tensor N).sign (tmul M N x m') = tmul M N (M.sign x) (N.sign m'))
    (by simp) ?_ (fun y z hy hz => by simp only [tmul_add, map_add, hy, hz]) m'
  rintro ⟨a', b'⟩ y hy
  rw [(M.tensor N).sign_of_mem (tmul_mem_piece M N hx hy), M.sign_of_mem hx, N.sign_of_mem hy,
    smul_tmul, tmul_smul, smul_smul, Int.negOnePow_add]
  push_cast
  rfl

end Tensor

/-- A homogeneous map of bimodules of bidegree `(a, b)`. -/
structure IsBimodHom (M N : GradedBimoduleComplex k wl wm) (a b : ℤ)
    (f : M.carrier →ₗ[k] N.carrier) : Prop where
  xl : ∀ i m, f (M.xl i m) = N.xl i (f m)
  xr : ∀ i m, f (M.xr i m) = N.xr i (f m)
  mem : ∀ p q m, m ∈ M.piece p q → f m ∈ N.piece (p + a) (q + b)

namespace IsBimodHom

variable {M N P : GradedBimoduleComplex k wl wm}

/-- The identity. -/
theorem id (M : GradedBimoduleComplex k wl wm) : IsBimodHom M M 0 0 LinearMap.id where
  xl _ _ := rfl
  xr _ _ := rfl
  mem p q m hm := by simpa using hm

/-- The zero map. -/
theorem zero (M N : GradedBimoduleComplex k wl wm) (a b : ℤ) : IsBimodHom M N a b 0 where
  xl _ _ := by simp
  xr _ _ := by simp
  mem _ _ _ _ := by simp

/-- The sign. -/
theorem sign (M : GradedBimoduleComplex k wl wm) : IsBimodHom M M 0 0 M.sign where
  xl i m := M.sign_comm (M.xl i) (wl i) (M.xl_mem i) m
  xr i m := M.sign_comm (M.xr i) (wm i) (M.xr_mem i) m
  mem p q m hm := by simpa using M.sign_mem hm

/-- The bidegree can be rewritten. -/
theorem congr_deg {a b a' b' : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f)
    (ha : a = a') (hb : b = b') : IsBimodHom M N a' b' f := by
  subst ha hb
  exact hf

/-- The composite, whose bidegree is the sum. -/
theorem comp {a b a' b' : ℤ} {g : N.carrier →ₗ[k] P.carrier} {f : M.carrier →ₗ[k] N.carrier}
    (hg : IsBimodHom N P a' b' g) (hf : IsBimodHom M N a b f) :
    IsBimodHom M P (a + a') (b + b') (g ∘ₗ f) where
  xl i m := by simp [hf.xl, hg.xl]
  xr i m := by simp [hf.xr, hg.xr]
  mem p q m hm := by
    have := hg.mem _ _ _ (hf.mem p q m hm)
    rwa [add_assoc, add_assoc] at this

/-- The sum. -/
theorem add {a b : ℤ} {f g : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f)
    (hg : IsBimodHom M N a b g) : IsBimodHom M N a b (f + g) where
  xl i m := by simp [hf.xl, hg.xl]
  xr i m := by simp [hf.xr, hg.xr]
  mem p q m hm := add_mem (hf.mem p q m hm) (hg.mem p q m hm)

/-- A multiple. -/
theorem smul {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (c : k) (hf : IsBimodHom M N a b f) :
    IsBimodHom M N a b (c • f) where
  xl i m := by simp [hf.xl]
  xr i m := by simp [hf.xr]
  mem p q m hm := Submodule.smul_mem _ c (hf.mem p q m hm)

/-- A map of homological degree `b` commutes with the signs up to `(-1) ^ b`. -/
theorem sign_apply {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f)
    (m : M.carrier) : N.sign (f m) = ((b.negOnePow : ℤ) : k) • f (M.sign m) := by
  refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    (motive := fun m => N.sign (f m) = ((b.negOnePow : ℤ) : k) • f (M.sign m)) (by simp) ?_
    (fun x y hx hy => by simp only [map_add, smul_add, hx, hy]) m
  rintro ⟨p, q⟩ v hv
  rw [N.sign_of_mem (hf.mem p q v hv), M.sign_of_mem hv, map_smul, smul_smul, Int.negOnePow_add]
  congr 1
  push_cast
  ring

/-- A map of homological degree zero commutes with the signs. -/
theorem sign_apply_zero {a : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a 0 f)
    (m : M.carrier) : N.sign (f m) = f (M.sign m) := by
  rw [hf.sign_apply]
  simp

/-- A map of homological degree `-1` anticommutes with the signs. -/
theorem sign_apply_neg_one {a : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N a (-1) f) (m : M.carrier) : N.sign (f m) = -f (M.sign m) := by
  rw [hf.sign_apply]
  simp

/-- The inverse of a bijective map of bidegree zero. -/
theorem symm (e : M.carrier ≃ₗ[k] N.carrier) (he : IsBimodHom M N 0 0 e.toLinearMap) :
    IsBimodHom N M 0 0 e.symm.toLinearMap where
  xl i m := e.injective (by
    have := he.xl i (e.symm m)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm)
  xr i m := e.injective (by
    have := he.xr i (e.symm m)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm)
  mem p q m hm := by
    have := BimoduleComplex.symm_mem_of_equiv (fun p : ℤ × ℤ => M.piece p.1 p.2)
      (fun p : ℤ × ℤ => N.piece p.1 p.2) M.isInternal N.isInternal e
      (fun i v hv => by simpa using he.mem i.1 i.2 v hv) (p, q) m hm
    simpa using this

end IsBimodHom

section TensorMap

variable {M M' : GradedBimoduleComplex k wl wm} {N N' : GradedBimoduleComplex k wm wr}

/-- The tensor product of two maps over the middle ring. -/
def tensorMap (f : M.carrier →ₗ[k] M'.carrier) (g : N.carrier →ₗ[k] N'.carrier)
    (hf : ∀ i m, f (M.xr i m) = M'.xr i (f m)) (hg : ∀ i m, g (N.xl i m) = N'.xl i (g m)) :
    (M.tensor N).carrier →ₗ[k] (M'.tensor N').carrier :=
  tensorLift M N ((tmulₗ M' N').compl₂ g ∘ₗ f) (by
    intro i m m'
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.compl₂_apply]
    rw [hf, hg]
    exact xr_tmul M' N' i (f m) (g m'))

/-- The tensor product of two maps on a pure tensor. -/
@[simp] theorem tensorMap_tmul (f : M.carrier →ₗ[k] M'.carrier) (g : N.carrier →ₗ[k] N'.carrier)
    (hf : ∀ i m, f (M.xr i m) = M'.xr i (f m)) (hg : ∀ i m, g (N.xl i m) = N'.xl i (g m))
    (m : M.carrier) (m' : N.carrier) :
    tensorMap f g hf hg (tmul M N m m') = tmul M' N' (f m) (g m') := rfl

/-- The tensor product of homogeneous maps is homogeneous. -/
theorem IsBimodHom.tensorMap {a b a' b' : ℤ} {f : M.carrier →ₗ[k] M'.carrier}
    {g : N.carrier →ₗ[k] N'.carrier} (hf : IsBimodHom M M' a b f)
    (hg : IsBimodHom N N' a' b' g) :
    IsBimodHom (M.tensor N) (M'.tensor N') (a + a') (b + b')
      (GradedBimoduleComplex.tensorMap f g hf.xr hg.xl) where
  xl i t := by
    induction t using tensor_induction with
    | tmul m m' => simp [hf.xl]
    | add x y hx hy => simp only [map_add, hx, hy]
  xr i t := by
    induction t using tensor_induction with
    | tmul m m' => simp [hg.xr]
    | add x y hx hy => simp only [map_add, hx, hy]
  mem p q t ht := by
    refine tensor_piece_le M N (S := ((M'.tensor N').piece (p + (a + a')) (q + (b + b'))).comap
      (GradedBimoduleComplex.tensorMap f g hf.xr hg.xl)) ?_ ht
    intro p' q' m m' hm hm'
    rw [Submodule.mem_comap, tensorMap_tmul]
    have := tmul_mem_piece M' N' (hf.mem _ _ _ hm) (hg.mem _ _ _ hm')
    rwa [show p' + a + (p - p' + a') = p + (a + a') by ring,
      show q' + b + (q - q' + b') = q + (b + b') by ring] at this

end TensorMap

/-- The data of a homotopy equivalence of complexes of bimodules over two weighted rings. -/
structure HtpyData (M N : GradedBimoduleComplex k wl wm) where
  /-- The chain map `M → N`. -/
  f : M.carrier →ₗ[k] N.carrier
  /-- The chain map `N → M`. -/
  g : N.carrier →ₗ[k] M.carrier
  /-- The homotopy on `M`. -/
  h : M.carrier →ₗ[k] M.carrier
  /-- The homotopy on `N`. -/
  h' : N.carrier →ₗ[k] N.carrier
  hf : IsBimodHom M N 0 0 f
  hg : IsBimodHom N M 0 0 g
  hh : IsBimodHom M M 0 (-1) h
  hh' : IsBimodHom N N 0 (-1) h'
  f_d : ∀ m, f (M.d m) = N.d (f m)
  g_d : ∀ m, g (N.d m) = M.d (g m)
  gf : ∀ m, g (f m) - m = M.d (h m) + h (M.d m)
  fg : ∀ m, f (g m) - m = N.d (h' m) + h' (N.d m)

namespace HtpyData

variable {M N P : GradedBimoduleComplex k wl wm}

/-- The identity. -/
def refl (M : GradedBimoduleComplex k wl wm) : HtpyData M M where
  f := LinearMap.id
  g := LinearMap.id
  h := 0
  h' := 0
  hf := IsBimodHom.id M
  hg := IsBimodHom.id M
  hh := IsBimodHom.zero M M 0 (-1)
  hh' := IsBimodHom.zero M M 0 (-1)
  f_d _ := rfl
  g_d _ := rfl
  gf m := by simp
  fg m := by simp

/-- The inverse. -/
def symm (e : HtpyData M N) : HtpyData N M where
  f := e.g
  g := e.f
  h := e.h'
  h' := e.h
  hf := e.hg
  hg := e.hf
  hh := e.hh'
  hh' := e.hh
  f_d := e.g_d
  g_d := e.f_d
  gf := e.fg
  fg := e.gf

/-- The composite. -/
def trans (e : HtpyData M N) (e' : HtpyData N P) : HtpyData M P where
  f := e'.f ∘ₗ e.f
  g := e.g ∘ₗ e'.g
  h := e.g ∘ₗ e'.h ∘ₗ e.f + e.h
  h' := e'.f ∘ₗ e.h' ∘ₗ e'.g + e'.h'
  hf := (e'.hf.comp e.hf).congr_deg (by simp) (by simp)
  hg := (e.hg.comp e'.hg).congr_deg (by simp) (by simp)
  hh := ((e.hg.comp (e'.hh.comp e.hf)).congr_deg (by simp) (by simp)).add e.hh
  hh' := ((e'.hf.comp (e.hh'.comp e'.hg)).congr_deg (by simp) (by simp)).add e'.hh'
  f_d m := by simp [e.f_d, e'.f_d]
  g_d m := by simp [e.g_d, e'.g_d]
  gf m := by
    have h1 := e.gf m
    have h3 := congrArg e.g (e'.gf (e.f m))
    simp only [map_sub, map_add, e.g_d, ← e.f_d] at h3
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add]
    have : e.g (e'.g (e'.f (e.f m))) - m =
        (e.g (e'.g (e'.f (e.f m))) - e.g (e.f m)) + (e.g (e.f m) - m) := by abel
    rw [this, h3, h1]
    abel
  fg m := by
    have h1 := e'.fg m
    have h3 := congrArg e'.f (e.fg (e'.g m))
    simp only [map_sub, map_add, e'.f_d, ← e'.g_d] at h3
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add]
    have : e'.f (e.f (e.g (e'.g m))) - m =
        (e'.f (e.f (e.g (e'.g m))) - e'.f (e'.g m)) + (e'.f (e'.g m) - m) := by abel
    rw [this, h3, h1]
    abel

/-- An isomorphism of complexes as a homotopy equivalence. -/
def ofEquiv (e : M.carrier ≃ₗ[k] N.carrier) (he : IsBimodHom M N 0 0 e.toLinearMap)
    (hd : ∀ m, e (M.d m) = N.d (e m)) : HtpyData M N where
  f := e.toLinearMap
  g := e.symm.toLinearMap
  h := 0
  h' := 0
  hf := he
  hg := he.symm
  hh := IsBimodHom.zero M M 0 (-1)
  hh' := IsBimodHom.zero N N 0 (-1)
  f_d := hd
  g_d m := e.injective (by simp [hd])
  gf m := by simp
  fg m := by simp

/-- Tensoring on the right with a fixed complex. -/
def tensorRight (e : HtpyData M N) (X : GradedBimoduleComplex k wm wr) :
    HtpyData (M.tensor X) (N.tensor X) where
  f := tensorMap e.f LinearMap.id e.hf.xr (fun _ _ => rfl)
  g := tensorMap e.g LinearMap.id e.hg.xr (fun _ _ => rfl)
  h := tensorMap e.h LinearMap.id e.hh.xr (fun _ _ => rfl)
  h' := tensorMap e.h' LinearMap.id e.hh'.xr (fun _ _ => rfl)
  hf := (e.hf.tensorMap (IsBimodHom.id X)).congr_deg (by simp) (by simp)
  hg := (e.hg.tensorMap (IsBimodHom.id X)).congr_deg (by simp) (by simp)
  hh := (e.hh.tensorMap (IsBimodHom.id X)).congr_deg (by simp) (by simp)
  hh' := (e.hh'.tensorMap (IsBimodHom.id X)).congr_deg (by simp) (by simp)
  f_d t := by
    induction t using tensor_induction with
    | tmul m p =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq, e.f_d,
        e.hf.sign_apply_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
  g_d t := by
    induction t using tensor_induction with
    | tmul m p =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq, e.g_d,
        e.hg.sign_apply_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
  gf t := by
    induction t using tensor_induction with
    | tmul m p =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq,
        e.hh.sign_apply_neg_one, neg_tmul]
      rw [← sub_tmul, e.gf m, add_tmul]
      abel
    | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm, hx, hy]
      abel
  fg t := by
    induction t using tensor_induction with
    | tmul m p =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq,
        e.hh'.sign_apply_neg_one, neg_tmul]
      rw [← sub_tmul, e.fg m, add_tmul]
      abel
    | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm, hx, hy]
      abel

/-- Tensoring on the left with a fixed complex. -/
def tensorLeft (X : GradedBimoduleComplex k wn wl) (e : HtpyData M N) :
    HtpyData (X.tensor M) (X.tensor N) where
  f := tensorMap LinearMap.id e.f (fun _ _ => rfl) e.hf.xl
  g := tensorMap LinearMap.id e.g (fun _ _ => rfl) e.hg.xl
  h := tensorMap X.sign e.h (IsBimodHom.sign X).xr e.hh.xl
  h' := tensorMap X.sign e.h' (IsBimodHom.sign X).xr e.hh'.xl
  hf := ((IsBimodHom.id X).tensorMap e.hf).congr_deg (by simp) (by simp)
  hg := ((IsBimodHom.id X).tensorMap e.hg).congr_deg (by simp) (by simp)
  hh := ((IsBimodHom.sign X).tensorMap e.hh).congr_deg (by simp) (by simp)
  hh' := ((IsBimodHom.sign X).tensorMap e.hh').congr_deg (by simp) (by simp)
  f_d t := by
    induction t using tensor_induction with
    | tmul p m =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq, e.f_d]
    | add x y hx hy => simp only [map_add, hx, hy]
  g_d t := by
    induction t using tensor_induction with
    | tmul p m =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq, e.g_d]
    | add x y hx hy => simp only [map_add, hx, hy]
  gf t := by
    induction t using tensor_induction with
    | tmul p m =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq, sign_sign,
        sign_d, neg_tmul]
      rw [← tmul_sub, e.gf m, tmul_add]
      abel
    | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm, hx, hy]
      abel
  fg t := by
    induction t using tensor_induction with
    | tmul p m =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq, sign_sign,
        sign_d, neg_tmul]
      rw [← tmul_sub, e.fg m, tmul_add]
      abel
    | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm, hx, hy]
      abel

end HtpyData

/-- Two complexes of bimodules over weighted rings are homotopy equivalent. -/
def HtpyEquiv (M N : GradedBimoduleComplex k wl wm) : Prop := Nonempty (HtpyData M N)

namespace HtpyEquiv

variable {M N P : GradedBimoduleComplex k wl wm}

/-- Homotopy equivalence is reflexive. -/
protected theorem refl (M : GradedBimoduleComplex k wl wm) : HtpyEquiv M M :=
  ⟨HtpyData.refl M⟩

/-- Homotopy equivalence is symmetric. -/
protected theorem symm (h : HtpyEquiv M N) : HtpyEquiv N M := h.elim fun e => ⟨e.symm⟩

/-- Homotopy equivalence is transitive. -/
protected theorem trans (h : HtpyEquiv M N) (h' : HtpyEquiv N P) : HtpyEquiv M P :=
  h.elim fun e => h'.elim fun e' => ⟨e.trans e'⟩

/-- An isomorphism of complexes is a homotopy equivalence. -/
theorem ofEquiv (e : M.carrier ≃ₗ[k] N.carrier) (he : IsBimodHom M N 0 0 e.toLinearMap)
    (hd : ∀ m, e (M.d m) = N.d (e m)) : HtpyEquiv M N :=
  ⟨HtpyData.ofEquiv e he hd⟩

/-- The tensor product respects homotopy equivalence in both factors. -/
theorem tensor {X X' : GradedBimoduleComplex k wm wr} (h : HtpyEquiv M N)
    (h' : HtpyEquiv X X') : HtpyEquiv (M.tensor X) (N.tensor X') :=
  h.elim fun e => h'.elim fun e' => ⟨(e.tensorRight X).trans (HtpyData.tensorLeft N e')⟩

end HtpyEquiv

section Assoc

variable (M : GradedBimoduleComplex k wl wm) (N : GradedBimoduleComplex k wm wr)
  (P : GradedBimoduleComplex k wr wn)

/-- Maps out of a triple tensor product that agree on pure tensors are equal. -/
theorem tensor_ext_left {V : Type*} [AddCommGroup V] [Module k V]
    {f g : ((M.tensor N).tensor P).carrier →ₗ[k] V}
    (h : ∀ m m' p, f (tmul (M.tensor N) P (tmul M N m m') p) =
      g (tmul (M.tensor N) P (tmul M N m m') p)) : f = g := by
  refine tensor_ext _ _ fun u p => ?_
  induction u using tensor_induction with
  | tmul m m' => exact h m m' p
  | add x y hx hy => rw [add_tmul, map_add, map_add, hx, hy]

/-- Maps out of a triple tensor product that agree on pure tensors are equal. -/
theorem tensor_ext_right {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (M.tensor (N.tensor P)).carrier →ₗ[k] V}
    (h : ∀ m m' p, f (tmul M (N.tensor P) m (tmul N P m' p)) =
      g (tmul M (N.tensor P) m (tmul N P m' p))) : f = g := by
  refine tensor_ext _ _ fun m u => ?_
  induction u using tensor_induction with
  | tmul m' p => exact h m m' p
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]

/-- For fixed `p`, the map `m ⊗ m' ↦ m ⊗ (m' ⊗ p)`. -/
def assocAux (p : P.carrier) : (M.tensor N).carrier →ₗ[k] (M.tensor (N.tensor P)).carrier :=
  tensorLift M N ((tmulₗ M (N.tensor P)).compl₂ ((tmulₗ N P).flip p)) (fun j m m' => by
    simp only [LinearMap.compl₂_apply, LinearMap.flip_apply]
    exact (xr_tmul M (N.tensor P) j m (tmul N P m' p)).trans
      (congrArg (tmul M (N.tensor P) m) (tensor_xl_tmul N P j m' p)))

/-- The map `(m ⊗ m') ⊗ p ↦ m ⊗ (m' ⊗ p)`. -/
def assocHom : ((M.tensor N).tensor P).carrier →ₗ[k] (M.tensor (N.tensor P)).carrier :=
  tensorLift (M.tensor N) P
    (LinearMap.flip
      { toFun := assocAux M N P
        map_add' := fun p q => tensor_ext M N fun m m' => by
          show tmul M _ m (tmul N P m' (p + q)) = _
          rw [tmul_add, tmul_add]
          rfl
        map_smul' := fun c p => tensor_ext M N fun m m' => by
          show tmul M _ m (tmul N P m' (c • p)) = _
          rw [tmul_smul, tmul_smul]
          rfl })
    (fun j u p => by
      induction u using tensor_induction with
      | tmul m m' =>
        show tmul M (N.tensor P) m (tmul N P (N.xr j m') p) =
          tmul M (N.tensor P) m (tmul N P m' (P.xl j p))
        rw [xr_tmul]
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy])

/-- The value on a pure tensor. -/
@[simp] theorem assocHom_tmul (m : M.carrier) (m' : N.carrier) (p : P.carrier) :
    assocHom M N P (tmul (M.tensor N) P (tmul M N m m') p) =
      tmul M (N.tensor P) m (tmul N P m' p) := rfl

/-- For fixed `m`, the map `m' ⊗ p ↦ (m ⊗ m') ⊗ p`. -/
def assocInvAux (m : M.carrier) :
    (N.tensor P).carrier →ₗ[k] ((M.tensor N).tensor P).carrier :=
  tensorLift N P (tmulₗ (M.tensor N) P ∘ₗ tmulₗ M N m) (fun j m' p =>
    (congrArg (fun u => tmul (M.tensor N) P u p) (tensor_xr_tmul M N j m m').symm).trans
      (xr_tmul (M.tensor N) P j (tmul M N m m') p))

/-- The map `m ⊗ (m' ⊗ p) ↦ (m ⊗ m') ⊗ p`. -/
def assocInv : (M.tensor (N.tensor P)).carrier →ₗ[k] ((M.tensor N).tensor P).carrier :=
  tensorLift M (N.tensor P)
    { toFun := assocInvAux M N P
      map_add' := fun x y => tensor_ext N P fun m' p => by
        show tmul _ P (tmul M N (x + y) m') p = _
        rw [add_tmul, add_tmul]
        rfl
      map_smul' := fun c x => tensor_ext N P fun m' p => by
        show tmul _ P (tmul M N (c • x) m') p = _
        rw [smul_tmul, smul_tmul]
        rfl }
    (fun j m u => by
      induction u using tensor_induction with
      | tmul m' p =>
        show tmul _ P (tmul M N (M.xr j m) m') p = tmul _ P (tmul M N m (N.xl j m')) p
        rw [xr_tmul]
      | add x y hx hy => simp only [map_add, hx, hy])

/-- The value on a pure tensor. -/
@[simp] theorem assocInv_tmul (m : M.carrier) (m' : N.carrier) (p : P.carrier) :
    assocInv M N P (tmul M (N.tensor P) m (tmul N P m' p)) =
      tmul (M.tensor N) P (tmul M N m m') p := rfl

/-- The associativity isomorphism of the modules. -/
def assocEquiv : ((M.tensor N).tensor P).carrier ≃ₗ[k] (M.tensor (N.tensor P)).carrier :=
  LinearEquiv.ofLinearMap (assocHom M N P) (assocInv M N P)
    (tensor_ext_right M N P fun m m' p => by simp)
    (tensor_ext_left M N P fun m m' p => by simp)

/-- The value on a pure tensor. -/
@[simp] theorem assocEquiv_tmul (m : M.carrier) (m' : N.carrier) (p : P.carrier) :
    assocEquiv M N P (tmul (M.tensor N) P (tmul M N m m') p) =
      tmul M (N.tensor P) m (tmul N P m' p) := rfl

/-- The tensor product is associative. -/
theorem HtpyEquiv.assoc : HtpyEquiv ((M.tensor N).tensor P) (M.tensor (N.tensor P)) := by
  refine HtpyEquiv.ofEquiv (assocEquiv M N P) ⟨fun i t => ?_, fun i t => ?_, fun a b t ht => ?_⟩
    fun t => ?_
  · exact LinearMap.congr_fun (tensor_ext_left M N P
      (f := (assocEquiv M N P).toLinearMap ∘ₗ ((M.tensor N).tensor P).xl i)
      (g := (M.tensor (N.tensor P)).xl i ∘ₗ (assocEquiv M N P).toLinearMap)
      fun m m' p => by simp) t
  · exact LinearMap.congr_fun (tensor_ext_left M N P
      (f := (assocEquiv M N P).toLinearMap ∘ₗ ((M.tensor N).tensor P).xr i)
      (g := (M.tensor (N.tensor P)).xr i ∘ₗ (assocEquiv M N P).toLinearMap)
      fun m m' p => by simp) t
  · rw [add_zero, add_zero]
    refine tensor_piece_le (M.tensor N) P
      (S := ((M.tensor (N.tensor P)).piece a b).comap (assocEquiv M N P).toLinearMap) ?_ ht
    intro p q u x hu hx
    refine tensor_piece_le M N (S := ((M.tensor (N.tensor P)).piece a b).comap
      ((assocEquiv M N P).toLinearMap ∘ₗ (tmulₗ (M.tensor N) P).flip x)) ?_ hu
    intro p' q' m m' hm hm'
    have h := tmul_mem_piece M (N.tensor P) hm (tmul_mem_piece N P hm' hx)
    rw [show p' + (p - p' + (a - p)) = a by ring,
      show q' + (q - q' + (b - q)) = b by ring] at h
    exact h
  · exact LinearMap.congr_fun (tensor_ext_left M N P
      (f := (assocEquiv M N P).toLinearMap ∘ₗ ((M.tensor N).tensor P).d)
      (g := (M.tensor (N.tensor P)).d ∘ₗ (assocEquiv M N P).toLinearMap)
      fun m m' p => by
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, tensor_d_tmul,
          tensor_sign_tmul, add_tmul, tmul_add, map_add, assocEquiv_tmul]
        abel) t

end Assoc

end GradedBimoduleComplex

end Soergel
