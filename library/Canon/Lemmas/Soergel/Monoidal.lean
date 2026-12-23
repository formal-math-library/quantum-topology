import Canon.Soergel.Tensor
import Canon.Soergel.Homotopy
import Canon.Soergel.HomotopyData

/-!
# Tensor products, homotopy equivalences and the monoidal structure for complexes of bimodules

Lemma-level bookkeeping on top of `Soergel.BimoduleComplex`.

* Pure tensors `tmul m m'` in `M.tensor N`, the formulas for the operators on them, induction
  principles, extensionality for linear maps, and the universal property (`tensorLift`).
* Properties of `IsBimodHom M N a b f` (from `Canon.Soergel.HomotopyData`);
  `tensorMap f g`: the map `f ⊗ g` between tensor products over the polynomial ring.
* `HtpyData M N` (from `Canon.Soergel.HomotopyData`): identities, inverses, composites and tensor products of such data; `HtpyEquiv M N` says that
  such data exist.
* `polyAct`: the action of the polynomial ring through a commuting family of endomorphisms;
  `lact`, `ract`: the left and right actions of polynomials on a complex of graded bimodules.
* `assocEquiv`: `(M ⊗ N) ⊗ P ≃ M ⊗ (N ⊗ P)`, `leftUnitEquiv`: `M ≃ R ⊗ M`,
  `rightUnitEquiv`: `M ≃ M ⊗ R`, each compatible with all the structure, and the resulting
  homotopy equivalences `HtpyEquiv.assoc`, `HtpyEquiv.leftUnit`, `HtpyEquiv.rightUnit`.
* `isBimodHom_zero_iff_isHom` and `htpyEquiv_iff_homotopyEquivalent`: the bridge to
  `Soergel.BimoduleComplex.IsHom` and `Soergel.BimoduleComplex.HomotopyEquivalent`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The class of the pure tensor `m ⊗ m'` in the tensor product over the polynomial ring,
as a bilinear map. -/
def tmulₗ (M N : BimoduleComplex k n) :
    M.carrier →ₗ[k] N.carrier →ₗ[k] (M.tensor N).carrier :=
  (LinearMap.llcomp k N.carrier (M.carrier ⊗[k] N.carrier) (M.tensor N).carrier
    (tensorKer M N).mkQ) ∘ₗ TensorProduct.mk k M.carrier N.carrier

/-- The class of the pure tensor `m ⊗ m'` in the tensor product over the polynomial ring. -/
def tmul (M N : BimoduleComplex k n) (m : M.carrier) (m' : N.carrier) : (M.tensor N).carrier :=
  tmulₗ M N m m'

/-- The pure tensor is additive in the second factor. -/
@[simp]
theorem tmul_add (M N : BimoduleComplex k n) (m : M.carrier) (a b : N.carrier) :
    tmul M N m (a + b) = tmul M N m a + tmul M N m b :=
  map_add (tmulₗ M N m) a b

/-- The pure tensor is additive in the first factor. -/
@[simp]
theorem add_tmul (M N : BimoduleComplex k n) (a b : M.carrier) (m' : N.carrier) :
    tmul M N (a + b) m' = tmul M N a m' + tmul M N b m' := by
  simp only [tmul, map_add, LinearMap.add_apply]

/-- The pure tensor commutes with subtraction in the second factor. -/
@[simp]
theorem tmul_sub (M N : BimoduleComplex k n) (m : M.carrier) (a b : N.carrier) :
    tmul M N m (a - b) = tmul M N m a - tmul M N m b :=
  map_sub (tmulₗ M N m) a b

/-- The pure tensor commutes with subtraction in the first factor. -/
@[simp]
theorem sub_tmul (M N : BimoduleComplex k n) (a b : M.carrier) (m' : N.carrier) :
    tmul M N (a - b) m' = tmul M N a m' - tmul M N b m' := by
  simp only [tmul, map_sub, LinearMap.sub_apply]

/-- The pure tensor commutes with negation in the second factor. -/
@[simp]
theorem tmul_neg (M N : BimoduleComplex k n) (m : M.carrier) (a : N.carrier) :
    tmul M N m (-a) = -tmul M N m a :=
  map_neg (tmulₗ M N m) a

/-- The pure tensor commutes with negation in the first factor. -/
@[simp]
theorem neg_tmul (M N : BimoduleComplex k n) (a : M.carrier) (m' : N.carrier) :
    tmul M N (-a) m' = -tmul M N a m' := by
  simp only [tmul, map_neg, LinearMap.neg_apply]

/-- The pure tensor with zero in the second factor vanishes. -/
@[simp]
theorem tmul_zero (M N : BimoduleComplex k n) (m : M.carrier) :
    tmul M N m 0 = 0 :=
  map_zero (tmulₗ M N m)

/-- The pure tensor with zero in the first factor vanishes. -/
@[simp]
theorem zero_tmul (M N : BimoduleComplex k n) (m' : N.carrier) :
    tmul M N 0 m' = 0 := by
  simp only [tmul, map_zero, LinearMap.zero_apply]

/-- A scalar of the ground ring can be taken out of the second factor of a pure tensor. -/
@[simp]
theorem tmul_smul (M N : BimoduleComplex k n) (c : k) (m : M.carrier) (m' : N.carrier) :
    tmul M N m (c • m') = c • tmul M N m m' :=
  map_smul (tmulₗ M N m) c m'

/-- A scalar of the ground ring can be taken out of the first factor of a pure tensor. -/
@[simp]
theorem smul_tmul (M N : BimoduleComplex k n) (c : k) (m : M.carrier) (m' : N.carrier) :
    tmul M N (c • m) m' = c • tmul M N m m' := by
  simp only [tmul, map_smul, LinearMap.smul_apply]

/-- The defining relation of the tensor product over the polynomial ring: right multiplication
by a variable on the first factor is left multiplication on the second. -/
theorem xr_tmul (M N : BimoduleComplex k n) (i : Fin n) (m : M.carrier) (m' : N.carrier) :
    tmul M N (M.xr i m) m' = tmul M N m (N.xl i m') := by
  have h : (tensorKer M N).mkQ (M.xr i m ⊗ₜ[k] m' - m ⊗ₜ[k] N.xl i m') = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i, m, m', rfl⟩
  rw [map_sub, sub_eq_zero] at h
  exact h

/-- On a tensor product, left multiplication by a variable acts on the first factor. -/
@[simp]
theorem tensor_xl_tmul (M N : BimoduleComplex k n) (i : Fin n) (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).xl i (tmul M N m m') = tmul M N (M.xl i m) m' := rfl

/-- On a tensor product, right multiplication by a variable acts on the second factor. -/
@[simp]
theorem tensor_xr_tmul (M N : BimoduleComplex k n) (i : Fin n) (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).xr i (tmul M N m m') = tmul M N m (N.xr i m') := rfl

/-- The differential of a tensor product on a pure tensor, by the Leibniz rule:
`d (m ⊗ m') = d m ⊗ m' + ε m ⊗ d m'`, where `ε` is the sign operator. -/
theorem tensor_d_tmul (M N : BimoduleComplex k n) (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).d (tmul M N m m') = tmul M N (M.d m) m' + tmul M N (M.sign m) (N.d m') := rfl

/-- Induction principle for the tensor product: a property that holds for pure tensors and is
preserved by sums holds for every element. -/
theorem tensor_induction (M N : BimoduleComplex k n) {motive : (M.tensor N).carrier → Prop}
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

/-- Two linear maps out of a tensor product that agree on pure tensors are equal. -/
theorem tensor_ext (M N : BimoduleComplex k n) {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (M.tensor N).carrier →ₗ[k] V} (h : ∀ m m', f (tmul M N m m') = g (tmul M N m m')) :
    f = g := by
  ext t
  induction t using tensor_induction with
  | tmul m m' => exact h m m'
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The universal property of the tensor product over the polynomial ring: a bilinear map
that is balanced for the variables factors through it. -/
def tensorLift (M N : BimoduleComplex k n) {V : Type*} [AddCommGroup V] [Module k V]
    (f : M.carrier →ₗ[k] N.carrier →ₗ[k] V)
    (hf : ∀ i m m', f (M.xr i m) m' = f m (N.xl i m')) : (M.tensor N).carrier →ₗ[k] V :=
  (tensorKer M N).liftQ (TensorProduct.lift f) (by
    rw [tensorKer, Submodule.span_le]
    rintro _ ⟨i, m, m', rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul]
    rw [hf, sub_self])

/-- The map given by the universal property of the tensor product takes the value `f m m'` on the
pure tensor `m ⊗ m'`. -/
@[simp]
theorem tensorLift_tmul (M N : BimoduleComplex k n) {V : Type*} [AddCommGroup V] [Module k V]
    (f : M.carrier →ₗ[k] N.carrier →ₗ[k] V)
    (hf : ∀ i m m', f (M.xr i m) m' = f m (N.xl i m')) (m : M.carrier) (m' : N.carrier) :
    tensorLift M N f hf (tmul M N m m') = f m m' := rfl

/-- Pure tensors of homogeneous elements are homogeneous, with the degrees added. -/
theorem tmul_mem_piece (M N : BimoduleComplex k n) {a b a' b' : ℤ} {m : M.carrier}
    {m' : N.carrier} (hm : m ∈ M.piece a b) (hm' : m' ∈ N.piece a' b') :
    tmul M N m m' ∈ (M.tensor N).piece (a + a') (b + b') := by
  show (tensorKer M N).mkQ (m ⊗ₜ[k] m') ∈ tensorPiece M N (a + a') (b + b')
  refine Submodule.subset_span ⟨a, b, m, m', hm, ?_, rfl⟩
  rw [add_sub_cancel_left, add_sub_cancel_left]
  exact hm'

/-- A property of the elements of a homogeneous piece of a tensor product that holds for pure
tensors of homogeneous elements and is preserved by sums and scalar multiples holds on the
whole piece. -/
theorem tensor_piece_induction (M N : BimoduleComplex k n) {a b : ℤ}
    {motive : (M.tensor N).carrier → Prop}
    (tmul : ∀ (p q : ℤ) (m : M.carrier) (m' : N.carrier), m ∈ M.piece p q →
      m' ∈ N.piece (a - p) (b - q) → motive (tmul M N m m'))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : k) x, motive x → motive (c • x))
    (t : (M.tensor N).carrier) (ht : t ∈ (M.tensor N).piece a b) : motive t := by
  change t ∈ tensorPiece M N a b at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, q, m, m', hm, hm', rfl⟩ := ht
    exact tmul p q m m' hm hm'
  | zero => exact zero
  | add x y _ _ hx hy => exact add _ _ hx hy
  | smul c x _ hx => exact smul c _ hx

namespace IsBimodHom

variable {M N P : BimoduleComplex k n}

/-- The identity is a bimodule map of bidegree `(0, 0)`. -/
theorem id (M : BimoduleComplex k n) : IsBimodHom M M 0 0 LinearMap.id where
  xl _ _ := rfl
  xr _ _ := rfl
  mem p q m hm := by simpa using hm

/-- The zero map is a bimodule map of every bidegree. -/
theorem zero (M N : BimoduleComplex k n) (a b : ℤ) : IsBimodHom M N a b 0 where
  xl _ _ := by simp
  xr _ _ := by simp
  mem _ _ _ _ := by simp

/-- The bidegree of a bimodule map can be rewritten along equalities. -/
theorem congr_deg {a b a' b' : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f)
    (ha : a = a') (hb : b = b') : IsBimodHom M N a' b' f := by
  subst ha hb; exact hf

/-- The composite of two homogeneous bimodule maps is a bimodule map, and the bidegrees add. -/
theorem comp {a b a' b' : ℤ} {g : N.carrier →ₗ[k] P.carrier} {f : M.carrier →ₗ[k] N.carrier}
    (hg : IsBimodHom N P a' b' g) (hf : IsBimodHom M N a b f) :
    IsBimodHom M P (a + a') (b + b') (g ∘ₗ f) where
  xl i m := by simp [hf.xl, hg.xl]
  xr i m := by simp [hf.xr, hg.xr]
  mem p q m hm := by
    have := hg.mem _ _ _ (hf.mem p q m hm)
    rwa [add_assoc, add_assoc] at this

/-- The sum of two bimodule maps of the same bidegree is a bimodule map of that bidegree. -/
theorem add {a b : ℤ} {f g : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f)
    (hg : IsBimodHom M N a b g) : IsBimodHom M N a b (f + g) where
  xl i m := by simp [hf.xl, hg.xl]
  xr i m := by simp [hf.xr, hg.xr]
  mem p q m hm := add_mem (hf.mem p q m hm) (hg.mem p q m hm)

/-- A multiple of a homogeneous bimodule map by a scalar of the ground ring is a bimodule map of
the same bidegree. -/
theorem smul {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (c : k) (hf : IsBimodHom M N a b f) :
    IsBimodHom M N a b (c • f) where
  xl i m := by simp [hf.xl]
  xr i m := by simp [hf.xr]
  mem p q m hm := Submodule.smul_mem _ c (hf.mem p q m hm)

/-- The negative of a homogeneous bimodule map is a bimodule map of the same bidegree. -/
theorem neg {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f) :
    IsBimodHom M N a b (-f) where
  xl i m := by simp [hf.xl]
  xr i m := by simp [hf.xr]
  mem p q m hm := neg_mem (hf.mem p q m hm)

/-- The difference of two bimodule maps of the same bidegree is a bimodule map of that bidegree. -/
theorem sub {a b : ℤ} {f g : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f)
    (hg : IsBimodHom M N a b g) : IsBimodHom M N a b (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- The differential is a bimodule map of bidegree `(0, 1)`. -/
theorem d (M : BimoduleComplex k n) : IsBimodHom M M 0 1 M.d where
  xl i m := M.d_xl_apply i m
  xr i m := M.d_xr_apply i m
  mem p q m hm := by simpa using M.d_mem p q m hm

/-- The sign operator is a bimodule map of bidegree `(0, 0)`. -/
theorem sign (M : BimoduleComplex k n) : IsBimodHom M M 0 0 M.sign where
  xl i m := LinearMap.congr_fun (M.sign_comp_xl i) m
  xr i m := LinearMap.congr_fun (M.sign_comp_xr i) m
  mem p q m hm := by simpa using M.sign_mem hm

/-- A bimodule map of homological degree `b` commutes with the sign operators up to the
sign `(-1)^b`. -/
theorem sign_apply {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f)
    (m : M.carrier) : N.sign (f m) = ((b.negOnePow : ℤ) : k) • f (M.sign m) := by
  have key : N.sign ∘ₗ f = ((b.negOnePow : ℤ) : k) • (f ∘ₗ M.sign) := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
    rintro ⟨p, q⟩ v hv
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply]
    rw [N.sign_of_mem (hf.mem p q v hv), M.sign_of_mem hv, map_smul, smul_smul,
      Int.negOnePow_add]
    congr 1
    push_cast
    ring
  exact LinearMap.congr_fun key m

/-- A bimodule map of homological degree `0` commutes with the sign operators. -/
theorem sign_apply_zero {a : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a 0 f)
    (m : M.carrier) : N.sign (f m) = f (M.sign m) := by
  rw [hf.sign_apply]; simp

/-- A bimodule map of homological degree `-1` anticommutes with the sign operators. -/
theorem sign_apply_neg_one {a : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N a (-1) f) (m : M.carrier) : N.sign (f m) = -f (M.sign m) := by
  rw [hf.sign_apply]; simp

/-- A bimodule map of homological degree `1` anticommutes with the sign operators. -/
theorem sign_apply_one {a : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N a 1 f) (m : M.carrier) : N.sign (f m) = -f (M.sign m) := by
  rw [hf.sign_apply]; simp

end IsBimodHom

/-- The sign operator is an involution. -/
theorem sign_sign_apply (M : BimoduleComplex k n) (m : M.carrier) : M.sign (M.sign m) = m :=
  LinearMap.congr_fun M.sign_comp_sign m

/-- The sign operator anticommutes with the differential. -/
theorem sign_d_apply (M : BimoduleComplex k n) (m : M.carrier) :
    M.sign (M.d m) = -M.d (M.sign m) :=
  LinearMap.congr_fun M.sign_comp_d m

/-- The tensor product `f ⊗ g` of two linear maps, on tensor products over the polynomial ring;
`f` has to commute with the right multiplications and `g` with the left ones. -/
def tensorMap {M M' N N' : BimoduleComplex k n} (f : M.carrier →ₗ[k] M'.carrier)
    (g : N.carrier →ₗ[k] N'.carrier) (hf : ∀ i m, f (M.xr i m) = M'.xr i (f m))
    (hg : ∀ i m, g (N.xl i m) = N'.xl i (g m)) :
    (M.tensor N).carrier →ₗ[k] (M'.tensor N').carrier :=
  tensorLift M N ((tmulₗ M' N').compl₂ g ∘ₗ f) (by
    intro i m m'
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.compl₂_apply]
    rw [hf, hg]
    exact xr_tmul M' N' i (f m) (g m'))

/-- The tensor product of two linear maps sends the pure tensor `m ⊗ m'` to `f m ⊗ g m'`. -/
@[simp]
theorem tensorMap_tmul {M M' N N' : BimoduleComplex k n} (f : M.carrier →ₗ[k] M'.carrier)
    (g : N.carrier →ₗ[k] N'.carrier) (hf : ∀ i m, f (M.xr i m) = M'.xr i (f m))
    (hg : ∀ i m, g (N.xl i m) = N'.xl i (g m)) (m : M.carrier) (m' : N.carrier) :
    tensorMap f g hf hg (tmul M N m m') = tmul M' N' (f m) (g m') := rfl

/-- The tensor product of two homogeneous bimodule maps is a homogeneous bimodule map, and
the bidegrees add. -/
theorem IsBimodHom.tensorMap {M M' N N' : BimoduleComplex k n} {a b a' b' : ℤ}
    {f : M.carrier →ₗ[k] M'.carrier} {g : N.carrier →ₗ[k] N'.carrier}
    (hf : IsBimodHom M M' a b f) (hg : IsBimodHom N N' a' b' g) :
    IsBimodHom (M.tensor N) (M'.tensor N') (a + a') (b + b')
      (BimoduleComplex.tensorMap f g hf.xr hg.xl) where
  xl i t := by
    induction t using tensor_induction with
    | tmul m m' => simp [hf.xl]
    | add x y hx hy => simp only [map_add, hx, hy]
  xr i t := by
    induction t using tensor_induction with
    | tmul m m' => simp [hg.xr]
    | add x y hx hy => simp only [map_add, hx, hy]
  mem p q t ht := by
    refine tensor_piece_induction M N
      (motive := fun t => BimoduleComplex.tensorMap f g hf.xr hg.xl t ∈
        (M'.tensor N').piece (p + (a + a')) (q + (b + b'))) ?_ ?_ ?_ ?_ t ht
    · intro p' q' m m' hm hm'
      rw [tensorMap_tmul]
      have := tmul_mem_piece M' N' (hf.mem _ _ _ hm) (hg.mem _ _ _ hm')
      have e1 : p' + a + (p - p' + a') = p + (a + a') := by ring
      have e2 : q' + b + (q - q' + b') = q + (b + b') := by ring
      rwa [e1, e2] at this
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy
    · intro c x hx
      rw [map_smul]; exact Submodule.smul_mem _ c hx


namespace HtpyData

variable {M N P : BimoduleComplex k n}

/-- The identity homotopy equivalence. -/
def refl (M : BimoduleComplex k n) : HtpyData M M where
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

/-- The inverse homotopy equivalence. -/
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

/-- The composite of two homotopy equivalences. -/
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

/-- Tensoring a homotopy equivalence on the right with a fixed complex. -/
def tensorRight (e : HtpyData M N) (P : BimoduleComplex k n) :
    HtpyData (M.tensor P) (N.tensor P) where
  f := tensorMap e.f LinearMap.id e.hf.xr (fun _ _ => rfl)
  g := tensorMap e.g LinearMap.id e.hg.xr (fun _ _ => rfl)
  h := tensorMap e.h LinearMap.id e.hh.xr (fun _ _ => rfl)
  h' := tensorMap e.h' LinearMap.id e.hh'.xr (fun _ _ => rfl)
  hf := (e.hf.tensorMap (IsBimodHom.id P)).congr_deg (by simp) (by simp)
  hg := (e.hg.tensorMap (IsBimodHom.id P)).congr_deg (by simp) (by simp)
  hh := (e.hh.tensorMap (IsBimodHom.id P)).congr_deg (by simp) (by simp)
  hh' := (e.hh'.tensorMap (IsBimodHom.id P)).congr_deg (by simp) (by simp)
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

/-- Tensoring a homotopy equivalence on the left with a fixed complex. -/
def tensorLeft (P : BimoduleComplex k n) (e : HtpyData M N) :
    HtpyData (P.tensor M) (P.tensor N) where
  f := tensorMap LinearMap.id e.f (fun _ _ => rfl) e.hf.xl
  g := tensorMap LinearMap.id e.g (fun _ _ => rfl) e.hg.xl
  h := tensorMap P.sign e.h (IsBimodHom.sign P).xr e.hh.xl
  h' := tensorMap P.sign e.h' (IsBimodHom.sign P).xr e.hh'.xl
  hf := ((IsBimodHom.id P).tensorMap e.hf).congr_deg (by simp) (by simp)
  hg := ((IsBimodHom.id P).tensorMap e.hg).congr_deg (by simp) (by simp)
  hh := ((IsBimodHom.sign P).tensorMap e.hh).congr_deg (by simp) (by simp)
  hh' := ((IsBimodHom.sign P).tensorMap e.hh').congr_deg (by simp) (by simp)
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
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq,
        sign_sign_apply, sign_d_apply, neg_tmul]
      rw [← tmul_sub, e.gf m, tmul_add]
      abel
    | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm, hx, hy]
      abel
  fg t := by
    induction t using tensor_induction with
    | tmul p m =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq,
        sign_sign_apply, sign_d_apply, neg_tmul]
      rw [← tmul_sub, e.fg m, tmul_add]
      abel
    | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm, hx, hy]
      abel

/-- An isomorphism of complexes of graded bimodules, as a homotopy equivalence. -/
def ofEquiv (e : M.carrier ≃ₗ[k] N.carrier) (he : IsBimodHom M N 0 0 e.toLinearMap)
    (he' : IsBimodHom N M 0 0 e.symm.toLinearMap) (hd : ∀ m, e (M.d m) = N.d (e m)) :
    HtpyData M N where
  f := e.toLinearMap
  g := e.symm.toLinearMap
  h := 0
  h' := 0
  hf := he
  hg := he'
  hh := IsBimodHom.zero M M 0 (-1)
  hh' := IsBimodHom.zero N N 0 (-1)
  f_d := hd
  g_d m := by
    apply e.injective
    simp [hd]
  gf m := by simp
  fg m := by simp

end HtpyData

/-- Two complexes of graded bimodules are homotopy equivalent (lemma-level form). -/
def HtpyEquiv (M N : BimoduleComplex k n) : Prop := Nonempty (HtpyData M N)

/-- Every complex of graded bimodules is homotopy equivalent to itself. -/
theorem HtpyEquiv.refl (M : BimoduleComplex k n) : HtpyEquiv M M := ⟨HtpyData.refl M⟩

/-- Homotopy equivalence of complexes of graded bimodules is symmetric. -/
theorem HtpyEquiv.symm {M N : BimoduleComplex k n} (h : HtpyEquiv M N) : HtpyEquiv N M :=
  h.elim fun e => ⟨e.symm⟩

/-- Homotopy equivalence of complexes of graded bimodules is transitive. -/
theorem HtpyEquiv.trans {M N P : BimoduleComplex k n} (h : HtpyEquiv M N) (h' : HtpyEquiv N P) :
    HtpyEquiv M P :=
  h.elim fun e => h'.elim fun e' => ⟨e.trans e'⟩

/-- The tensor product respects homotopy equivalence in both variables. -/
theorem HtpyEquiv.tensor {M M' N N' : BimoduleComplex k n} (h : HtpyEquiv M M')
    (h' : HtpyEquiv N N') : HtpyEquiv (M.tensor N) (M'.tensor N') :=
  h.elim fun e => h'.elim fun e' => ⟨(e.tensorRight N).trans (HtpyData.tensorLeft M' e')⟩

/-- A degree-preserving linear bijection between internally graded modules has a
degree-preserving inverse. -/
theorem symm_mem_of_equiv {ι : Type*} [DecidableEq ι] {V W : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (P : ι → Submodule k V) (Q : ι → Submodule k W)
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) (e : V ≃ₗ[k] W)
    (he : ∀ i, ∀ v ∈ P i, e v ∈ Q i) : ∀ i, ∀ w ∈ Q i, e.symm w ∈ P i := by
  intro i w hw
  have key : Internal.proj Q hQ i ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ Internal.proj P hP i := by
    refine Internal.ext_of_isInternal P hP ?_
    intro j v hv
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    by_cases hij : i = j
    · subst hij
      rw [Internal.proj_of_mem Q hQ (he i v hv), Internal.proj_of_mem P hP hv]
    · rw [Internal.proj_of_mem_ne Q hQ hij (he j v hv), Internal.proj_of_mem_ne P hP hij hv,
        map_zero]
  have h1 := LinearMap.congr_fun key (e.symm w)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply] at h1
  rw [Internal.proj_of_mem Q hQ hw] at h1
  have h2 : e.symm w = Internal.proj P hP i (e.symm w) := by
    apply e.injective
    rw [← h1, LinearEquiv.apply_symm_apply]
  rw [h2]
  exact Internal.proj_mem P hP i _

/-- The inverse of a bijective degree-preserving bimodule map is a degree-preserving bimodule
map. -/
theorem IsBimodHom.symm {M N : BimoduleComplex k n} (e : M.carrier ≃ₗ[k] N.carrier)
    (he : IsBimodHom M N 0 0 e.toLinearMap) : IsBimodHom N M 0 0 e.symm.toLinearMap where
  xl i m := by
    apply e.injective
    have := he.xl i (e.symm m)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm
  xr i m := by
    apply e.injective
    have := he.xr i (e.symm m)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm
  mem p q m hm := by
    have := symm_mem_of_equiv (fun p : ℤ × ℤ => M.piece p.1 p.2) (fun p : ℤ × ℤ => N.piece p.1 p.2)
      M.isInternal N.isInternal e (fun i v hv => by simpa using he.mem i.1 i.2 v hv) (p, q) m hm
    simpa using this

/-- An isomorphism of complexes of graded bimodules, given by a linear bijection which is a
degree-preserving bimodule map commuting with the differentials, as a homotopy equivalence. -/
def HtpyData.ofEquiv' {M N : BimoduleComplex k n} (e : M.carrier ≃ₗ[k] N.carrier)
    (he : IsBimodHom M N 0 0 e.toLinearMap) (hd : ∀ m, e (M.d m) = N.d (e m)) : HtpyData M N :=
  HtpyData.ofEquiv e he (IsBimodHom.symm e he) hd

/-- The sign operator of a tensor product is the tensor product of the sign operators. -/
theorem tensor_sign_tmul (M N : BimoduleComplex k n) (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).sign (tmul M N m m') = tmul M N (M.sign m) (N.sign m') := by
  have key : (M.tensor N).sign =
      tensorMap M.sign N.sign (IsBimodHom.sign M).xr (IsBimodHom.sign N).xl := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => (M.tensor N).piece p.1 p.2)
      (M.tensor N).isInternal ?_
    rintro ⟨a, b⟩ t ht
    rw [(M.tensor N).sign_of_mem ht]
    refine tensor_piece_induction M N
      (motive := fun t => ((b.negOnePow : ℤ) : k) • t =
        tensorMap M.sign N.sign (IsBimodHom.sign M).xr (IsBimodHom.sign N).xl t) ?_ ?_ ?_ ?_ t ht
    · intro p q m m' hm hm'
      rw [tensorMap_tmul, M.sign_of_mem hm, N.sign_of_mem hm', smul_tmul, tmul_smul, smul_smul]
      congr 1
      have : b = q + (b - q) := by ring
      conv_lhs => rw [this, Int.negOnePow_add]
      push_cast
      ring
    · simp
    · intro x y hx hy
      rw [smul_add, map_add, hx, hy]
    · intro c x hx
      rw [smul_comm, map_smul, hx]
  rw [key, tensorMap_tmul]

section Assoc

variable (M N P : BimoduleComplex k n)

/-- Two linear maps out of `(M ⊗ N) ⊗ P` that agree on the pure tensors `(m ⊗ m') ⊗ p` are
equal. -/
theorem tensor_ext_left {V : Type*} [AddCommGroup V] [Module k V]
    {f g : ((M.tensor N).tensor P).carrier →ₗ[k] V}
    (h : ∀ m m' p, f (tmul (M.tensor N) P (tmul M N m m') p) =
      g (tmul (M.tensor N) P (tmul M N m m') p)) : f = g := by
  refine tensor_ext (M.tensor N) P ?_
  intro t p
  refine tensor_induction M N (motive := fun t => f (tmul (M.tensor N) P t p) =
    g (tmul (M.tensor N) P t p)) ?_ ?_ t
  · intro m m'
    exact h m m' p
  · intro x y hx hy
    rw [add_tmul, map_add, map_add, hx, hy]

/-- Two linear maps out of `M ⊗ (N ⊗ P)` that agree on the pure tensors `m ⊗ (m' ⊗ p)` are
equal. -/
theorem tensor_ext_right {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (M.tensor (N.tensor P)).carrier →ₗ[k] V}
    (h : ∀ m m' p, f (tmul M (N.tensor P) m (tmul N P m' p)) =
      g (tmul M (N.tensor P) m (tmul N P m' p))) : f = g := by
  refine tensor_ext M (N.tensor P) ?_
  intro m t
  refine tensor_induction N P (motive := fun t => f (tmul M (N.tensor P) m t) =
    g (tmul M (N.tensor P) m t)) ?_ ?_ t
  · intro m' p
    exact h m m' p
  · intro x y hx hy
    rw [tmul_add, map_add, map_add, hx, hy]

/-- For fixed `p`, the map `m ⊗ m' ↦ m ⊗ (m' ⊗ p)`. -/
def assocAux (p : P.carrier) : (M.tensor N).carrier →ₗ[k] (M.tensor (N.tensor P)).carrier :=
  tensorLift M N
    (LinearMap.mk₂ k (fun m m' => tmul M (N.tensor P) m (tmul N P m' p))
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp))
    (fun i m m' => by
      simp only [LinearMap.mk₂_apply]
      rw [xr_tmul, tensor_xl_tmul])

/-- For fixed `p`, the auxiliary associativity map sends `m ⊗ m'` to `m ⊗ (m' ⊗ p)`. -/
@[simp]
theorem assocAux_tmul (p : P.carrier) (m : M.carrier) (m' : N.carrier) :
    assocAux M N P p (tmul M N m m') = tmul M (N.tensor P) m (tmul N P m' p) := rfl

/-- The associativity map `(m ⊗ m') ⊗ p ↦ m ⊗ (m' ⊗ p)`. -/
def assocHom : ((M.tensor N).tensor P).carrier →ₗ[k] (M.tensor (N.tensor P)).carrier :=
  tensorLift (M.tensor N) P
    (LinearMap.mk₂ k (fun t p => assocAux M N P p t)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun t p p' => by
        refine tensor_induction M N (motive := fun t => assocAux M N P (p + p') t =
          assocAux M N P p t + assocAux M N P p' t) ?_ ?_ t
        · intro m m'
          simp
        · intro x y hx hy
          rw [map_add, map_add, map_add, hx, hy]
          abel)
      (fun c t p => by
        refine tensor_induction M N (motive := fun t => assocAux M N P (c • p) t =
          c • assocAux M N P p t) ?_ ?_ t
        · intro m m'
          simp
        · intro x y hx hy
          rw [map_add, map_add, hx, hy, smul_add]))
    (fun i t p => by
      simp only [LinearMap.mk₂_apply]
      refine tensor_induction M N (motive := fun t => assocAux M N P p ((M.tensor N).xr i t) =
          assocAux M N P (P.xl i p) t) ?_ ?_ t
      · intro m m'
        rw [tensor_xr_tmul, assocAux_tmul, assocAux_tmul, xr_tmul]
      · intro x y hx hy
        rw [map_add, map_add, map_add, hx, hy])

/-- The associativity map sends `(m ⊗ m') ⊗ p` to `m ⊗ (m' ⊗ p)`. -/
@[simp]
theorem assocHom_tmul (m : M.carrier) (m' : N.carrier) (p : P.carrier) :
    assocHom M N P (tmul (M.tensor N) P (tmul M N m m') p) =
      tmul M (N.tensor P) m (tmul N P m' p) := rfl

/-- For fixed `m`, the map `m' ⊗ p ↦ (m ⊗ m') ⊗ p`. -/
def assocInvAux (m : M.carrier) : (N.tensor P).carrier →ₗ[k] ((M.tensor N).tensor P).carrier :=
  tensorLift N P
    (LinearMap.mk₂ k (fun m' p => tmul (M.tensor N) P (tmul M N m m') p)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp))
    (fun i m' p => by
      simp only [LinearMap.mk₂_apply]
      rw [← tensor_xr_tmul, xr_tmul])

/-- For fixed `m`, the auxiliary inverse associativity map sends `m' ⊗ p` to `(m ⊗ m') ⊗ p`. -/
@[simp]
theorem assocInvAux_tmul (m : M.carrier) (m' : N.carrier) (p : P.carrier) :
    assocInvAux M N P m (tmul N P m' p) = tmul (M.tensor N) P (tmul M N m m') p := rfl

/-- The inverse associativity map `m ⊗ (m' ⊗ p) ↦ (m ⊗ m') ⊗ p`. -/
def assocInv : (M.tensor (N.tensor P)).carrier →ₗ[k] ((M.tensor N).tensor P).carrier :=
  tensorLift M (N.tensor P)
    (LinearMap.mk₂ k (fun m t => assocInvAux M N P m t)
      (fun m m₂ t => by
        refine tensor_induction N P (motive := fun t => assocInvAux M N P (m + m₂) t =
          assocInvAux M N P m t + assocInvAux M N P m₂ t) ?_ ?_ t
        · intro m' p
          simp
        · intro x y hx hy
          rw [map_add, map_add, map_add, hx, hy]
          abel)
      (fun c m t => by
        refine tensor_induction N P (motive := fun t => assocInvAux M N P (c • m) t =
          c • assocInvAux M N P m t) ?_ ?_ t
        · intro m' p
          simp
        · intro x y hx hy
          rw [map_add, map_add, hx, hy, smul_add])
      (fun _ _ _ => by simp) (fun _ _ _ => by simp))
    (fun i m t => by
      simp only [LinearMap.mk₂_apply]
      refine tensor_induction N P (motive := fun t => assocInvAux M N P (M.xr i m) t =
          assocInvAux M N P m ((N.tensor P).xl i t)) ?_ ?_ t
      · intro m' p
        rw [tensor_xl_tmul, assocInvAux_tmul, assocInvAux_tmul, xr_tmul]
      · intro x y hx hy
        rw [map_add, map_add, map_add, hx, hy])

/-- The inverse associativity map sends `m ⊗ (m' ⊗ p)` to `(m ⊗ m') ⊗ p`. -/
@[simp]
theorem assocInv_tmul (m : M.carrier) (m' : N.carrier) (p : P.carrier) :
    assocInv M N P (tmul M (N.tensor P) m (tmul N P m' p)) =
      tmul (M.tensor N) P (tmul M N m m') p := rfl

/-- The associativity isomorphism `(M ⊗ N) ⊗ P ≃ M ⊗ (N ⊗ P)` of the underlying modules. -/
def assocEquiv : ((M.tensor N).tensor P).carrier ≃ₗ[k] (M.tensor (N.tensor P)).carrier :=
  LinearEquiv.ofLinearMap (assocHom M N P) (assocInv M N P)
    (tensor_ext_right M N P fun m m' p => by simp)
    (tensor_ext_left M N P fun m m' p => by simp)

/-- The associativity isomorphism sends `(m ⊗ m') ⊗ p` to `m ⊗ (m' ⊗ p)`. -/
@[simp]
theorem assocEquiv_tmul (m : M.carrier) (m' : N.carrier) (p : P.carrier) :
    assocEquiv M N P (tmul (M.tensor N) P (tmul M N m m') p) =
      tmul M (N.tensor P) m (tmul N P m' p) := rfl

/-- The associativity isomorphism is a bimodule map of bidegree `(0, 0)`. -/
theorem assocEquiv_isBimodHom :
    IsBimodHom ((M.tensor N).tensor P) (M.tensor (N.tensor P)) 0 0
      (assocEquiv M N P).toLinearMap where
  xl i t := by
    have key : (assocEquiv M N P).toLinearMap ∘ₗ ((M.tensor N).tensor P).xl i =
        (M.tensor (N.tensor P)).xl i ∘ₗ (assocEquiv M N P).toLinearMap :=
      tensor_ext_left M N P fun m m' p => by simp
    exact LinearMap.congr_fun key t
  xr i t := by
    have key : (assocEquiv M N P).toLinearMap ∘ₗ ((M.tensor N).tensor P).xr i =
        (M.tensor (N.tensor P)).xr i ∘ₗ (assocEquiv M N P).toLinearMap :=
      tensor_ext_left M N P fun m m' p => by simp
    exact LinearMap.congr_fun key t
  mem a b t ht := by
    rw [add_zero, add_zero]
    refine tensor_piece_induction (M.tensor N) P
      (motive := fun t => (assocEquiv M N P).toLinearMap t ∈ (M.tensor (N.tensor P)).piece a b)
      ?_ ?_ ?_ ?_ t ht
    · intro p q u x hu hx
      refine tensor_piece_induction M N
        (motive := fun u => (assocEquiv M N P).toLinearMap (tmul (M.tensor N) P u x) ∈
          (M.tensor (N.tensor P)).piece a b) ?_ ?_ ?_ ?_ u hu
      · intro p' q' m m' hm hm'
        have h := tmul_mem_piece M (N.tensor P) hm (tmul_mem_piece N P hm' hx)
        have e1 : p' + (p - p' + (a - p)) = a := by ring
        have e2 : q' + (q - q' + (b - q)) = b := by ring
        rw [e1, e2] at h
        exact h
      · simp
      · intro y z hy hz
        rw [add_tmul, map_add]
        exact add_mem hy hz
      · intro c y hy
        rw [smul_tmul, map_smul]
        exact Submodule.smul_mem _ c hy
    · simp
    · intro y z hy hz
      rw [map_add]
      exact add_mem hy hz
    · intro c y hy
      rw [map_smul]
      exact Submodule.smul_mem _ c hy

/-- The associativity isomorphism commutes with the differentials. -/
theorem assocEquiv_d (t : ((M.tensor N).tensor P).carrier) :
    assocEquiv M N P (((M.tensor N).tensor P).d t) =
      (M.tensor (N.tensor P)).d (assocEquiv M N P t) := by
  have key : (assocEquiv M N P).toLinearMap ∘ₗ ((M.tensor N).tensor P).d =
      (M.tensor (N.tensor P)).d ∘ₗ (assocEquiv M N P).toLinearMap :=
    tensor_ext_left M N P fun m m' p => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, tensor_d_tmul,
        tensor_sign_tmul, add_tmul, tmul_add, map_add, assocEquiv_tmul]
      abel
  exact LinearMap.congr_fun key t

/-- The tensor product of complexes of graded bimodules is associative up to isomorphism. -/
def HtpyData.assoc : HtpyData ((M.tensor N).tensor P) (M.tensor (N.tensor P)) :=
  HtpyData.ofEquiv' (assocEquiv M N P) (assocEquiv_isBimodHom M N P) (assocEquiv_d M N P)

/-- The tensor product of complexes of graded bimodules is associative up to homotopy equivalence
(in fact up to isomorphism). -/
theorem HtpyEquiv.assoc : HtpyEquiv ((M.tensor N).tensor P) (M.tensor (N.tensor P)) :=
  ⟨HtpyData.assoc M N P⟩

end Assoc

section PolyAct

open scoped IsMulCommutative in
/-- The action of the polynomial ring in `n` variables on a module through a commuting family
of `n` endomorphisms. -/
def polyAct {V : Type*} [AddCommGroup V] [Module k V] (x : Fin n → V →ₗ[k] V)
    (hx : ∀ i j, x i ∘ₗ x j = x j ∘ₗ x i) :
    MvPolynomial (Fin n) k →ₐ[k] Module.End k V :=
  haveI := Algebra.isMulCommutative_adjoin k (s := Set.range x) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hx i j)
  (Algebra.adjoin k (Set.range x)).val.comp
    (MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

/-- A variable acts through the corresponding endomorphism of the commuting family. -/
@[simp]
theorem polyAct_X {V : Type*} [AddCommGroup V] [Module k V] (x : Fin n → V →ₗ[k] V)
    (hx : ∀ i j, x i ∘ₗ x j = x j ∘ₗ x i) (i : Fin n) :
    polyAct x hx (MvPolynomial.X i) = x i := by
  simp [polyAct]

/-- The action of `f * X i` is the endomorphism `x i` followed by the action of `f`. -/
theorem polyAct_mul_X {V : Type*} [AddCommGroup V] [Module k V] (x : Fin n → V →ₗ[k] V)
    (hx : ∀ i j, x i ∘ₗ x j = x j ∘ₗ x i) (f : MvPolynomial (Fin n) k) (i : Fin n) (v : V) :
    polyAct x hx (f * MvPolynomial.X i) v = polyAct x hx f (x i v) := by
  rw [map_mul, polyAct_X]; rfl

/-- The action of `X i * f` is the action of `f` followed by the endomorphism `x i`. -/
theorem polyAct_X_mul {V : Type*} [AddCommGroup V] [Module k V] (x : Fin n → V →ₗ[k] V)
    (hx : ∀ i j, x i ∘ₗ x j = x j ∘ₗ x i) (f : MvPolynomial (Fin n) k) (i : Fin n) (v : V) :
    polyAct x hx (MvPolynomial.X i * f) v = x i (polyAct x hx f v) := by
  rw [map_mul, polyAct_X]; rfl

end PolyAct

/-- The left action of polynomials on a complex of graded bimodules. -/
def lact (M : BimoduleComplex k n) : MvPolynomial (Fin n) k →ₐ[k] Module.End k M.carrier :=
  polyAct M.xl M.xl_comm

/-- The right action of polynomials on a complex of graded bimodules. -/
def ract (M : BimoduleComplex k n) : MvPolynomial (Fin n) k →ₐ[k] Module.End k M.carrier :=
  polyAct M.xr M.xr_comm

/-- The left action of `X i * f` is the left action of `f` followed by the left multiplication by
the `i`-th variable. -/
theorem lact_X_mul (M : BimoduleComplex k n) (i : Fin n) (f : MvPolynomial (Fin n) k)
    (m : M.carrier) : lact M (MvPolynomial.X i * f) m = M.xl i (lact M f m) :=
  polyAct_X_mul M.xl M.xl_comm f i m

/-- The left action of `f * X i` is the left multiplication by the `i`-th variable followed by
the left action of `f`. -/
theorem lact_mul_X (M : BimoduleComplex k n) (i : Fin n) (f : MvPolynomial (Fin n) k)
    (m : M.carrier) : lact M (f * MvPolynomial.X i) m = lact M f (M.xl i m) :=
  polyAct_mul_X M.xl M.xl_comm f i m

/-- The right action of `f * X i` is the right multiplication by the `i`-th variable followed by
the right action of `f`. -/
theorem ract_mul_X (M : BimoduleComplex k n) (i : Fin n) (f : MvPolynomial (Fin n) k)
    (m : M.carrier) : ract M (f * MvPolynomial.X i) m = ract M f (M.xr i m) :=
  polyAct_mul_X M.xr M.xr_comm f i m

/-- A constant polynomial acts on the left as the corresponding scalar of the ground ring. -/
theorem lact_C (M : BimoduleComplex k n) (a : k) (m : M.carrier) :
    lact M (MvPolynomial.C a) m = a • m := by
  have h : lact M (MvPolynomial.C a) = a • (1 : Module.End k M.carrier) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rw [h]
  simp

/-- A constant polynomial acts on the right as the corresponding scalar of the ground ring. -/
theorem ract_C (M : BimoduleComplex k n) (a : k) (m : M.carrier) :
    ract M (MvPolynomial.C a) m = a • m := by
  have h : ract M (MvPolynomial.C a) = a • (1 : Module.End k M.carrier) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rw [h]
  simp

section Unit

/-- A polynomial, as an element of the regular bimodule. -/
def ofPoly : MvPolynomial (Fin n) k ≃ₗ[k] (regular k n).carrier :=
  LinearEquiv.refl k (MvPolynomial (Fin n) k)

/-- On the regular bimodule, left multiplication by the `i`-th variable is multiplication by `X
i`. -/
theorem regular_xl_ofPoly (i : Fin n) (f : MvPolynomial (Fin n) k) :
    (regular k n).xl i (ofPoly f) = ofPoly (MvPolynomial.X i * f) := rfl

/-- On the regular bimodule, right multiplication by the `i`-th variable is multiplication by `X
i`. -/
theorem regular_xr_ofPoly (i : Fin n) (f : MvPolynomial (Fin n) k) :
    (regular k n).xr i (ofPoly f) = ofPoly (MvPolynomial.X i * f) := rfl

/-- The differential of the regular bimodule is zero. -/
theorem regular_d_apply (f : (regular k n).carrier) : (regular k n).d f = 0 := rfl

/-- A polynomial in the part of internal degree `a` of the polynomial ring lies in the part of
bidegree `(a, 0)` of the regular bimodule. -/
theorem ofPoly_mem_piece {a : ℤ} {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n a) :
    ofPoly f ∈ (regular k n).piece a 0 := by
  show f ∈ (if (0 : ℤ) = 0 then polyPiece k n a else ⊥)
  rw [if_pos rfl]
  exact hf

/-- The unit of the regular bimodule has bidegree `(0, 0)`. -/
theorem ofPoly_one_mem_piece : ofPoly (1 : MvPolynomial (Fin n) k) ∈ (regular k n).piece 0 0 := by
  refine ofPoly_mem_piece ?_
  rw [polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_one k _

/-- The sign operator of the regular bimodule fixes the unit. -/
theorem regular_sign_ofPoly_one :
    (regular k n).sign (ofPoly (1 : MvPolynomial (Fin n) k)) = ofPoly 1 := by
  rw [(regular k n).sign_of_mem ofPoly_one_mem_piece]
  simp

/-- In the regular bimodule, a constant polynomial is the corresponding multiple of the unit. -/
theorem ofPoly_C (a : k) : (ofPoly (MvPolynomial.C a) : (regular k n).carrier) = a • ofPoly 1 := by
  rw [← map_smul, MvPolynomial.smul_eq_C_mul, mul_one]

variable (M : BimoduleComplex k n)

/-- In `R ⊗ M` the polynomial can be moved to the right factor. -/
theorem regular_tmul (f : MvPolynomial (Fin n) k) (m : M.carrier) :
    tmul (regular k n) M (ofPoly f) m = tmul (regular k n) M (ofPoly 1) (lact M f m) := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C a => rw [lact_C, tmul_smul, ← smul_tmul, ofPoly_C]
  | add p q hp hq => rw [map_add, add_tmul, hp, hq, map_add, LinearMap.add_apply, tmul_add]
  | mul_X p i hp =>
    rw [mul_comm, ← regular_xr_ofPoly, xr_tmul, hp, mul_comm, lact_mul_X]

/-- In `M ⊗ R` the polynomial can be moved to the left factor. -/
theorem tmul_regular (m : M.carrier) (f : MvPolynomial (Fin n) k) :
    tmul M (regular k n) m (ofPoly f) = tmul M (regular k n) (ract M f m) (ofPoly 1) := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C a => rw [ract_C, smul_tmul, ← tmul_smul, ofPoly_C]
  | add p q hp hq => rw [map_add, tmul_add, hp, hq, map_add, LinearMap.add_apply, add_tmul]
  | mul_X p i hp =>
    rw [mul_comm, ← regular_xl_ofPoly, ← xr_tmul, hp, mul_comm, ract_mul_X]

/-- The inverse of the left unit map: `f ⊗ m ↦ f m`. -/
def leftUnitInv : ((regular k n).tensor M).carrier →ₗ[k] M.carrier :=
  tensorLift (regular k n) M ((lact M).toLinearMap ∘ₗ ofPoly.symm.toLinearMap) (fun i f m => by
    obtain ⟨f, rfl⟩ := ofPoly.surjective f
    rw [regular_xr_ofPoly]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, AlgHom.toLinearMap_apply]
    rw [mul_comm]
    exact lact_mul_X M i f m)

/-- The inverse of the left unit map sends `f ⊗ m` to the left action of `f` on `m`. -/
@[simp]
theorem leftUnitInv_tmul (f : MvPolynomial (Fin n) k) (m : M.carrier) :
    leftUnitInv M (tmul (regular k n) M (ofPoly f) m) = lact M f m := rfl

/-- The left unit isomorphism `M ≃ R ⊗ M`, `m ↦ 1 ⊗ m`, of the underlying modules. -/
def leftUnitEquiv : M.carrier ≃ₗ[k] ((regular k n).tensor M).carrier :=
  LinearEquiv.ofLinearMap (tmulₗ (regular k n) M (ofPoly 1)) (leftUnitInv M)
    (tensor_ext (regular k n) M fun f m => by
      obtain ⟨f, rfl⟩ := ofPoly.surjective f
      simp only [LinearMap.coe_comp, Function.comp_apply, leftUnitInv_tmul, LinearMap.id_coe,
        id_eq]
      exact (regular_tmul M f m).symm)
    (by
      ext m
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      show lact M 1 m = m
      rw [map_one]
      rfl)

/-- The left unit isomorphism sends `m` to `1 ⊗ m`. -/
@[simp]
theorem leftUnitEquiv_apply (m : M.carrier) :
    leftUnitEquiv M m = tmul (regular k n) M (ofPoly 1) m := rfl

/-- The left unit isomorphism is a bimodule map of bidegree `(0, 0)`. -/
theorem leftUnitEquiv_isBimodHom :
    IsBimodHom M ((regular k n).tensor M) 0 0 (leftUnitEquiv M).toLinearMap where
  xl i m := by
    show tmul (regular k n) M (ofPoly 1) (M.xl i m) =
      tmul (regular k n) M ((regular k n).xr i (ofPoly 1)) m
    rw [xr_tmul]
  xr i m := rfl
  mem p q m hm := by
    have h := tmul_mem_piece (regular k n) M ofPoly_one_mem_piece hm
    rw [zero_add, zero_add] at h
    rw [add_zero, add_zero]
    exact h

/-- The left unit isomorphism commutes with the differentials. -/
theorem leftUnitEquiv_d (m : M.carrier) :
    leftUnitEquiv M (M.d m) = ((regular k n).tensor M).d (leftUnitEquiv M m) := by
  rw [leftUnitEquiv_apply, leftUnitEquiv_apply, tensor_d_tmul, regular_sign_ofPoly_one,
    regular_d_apply, zero_tmul, zero_add]

/-- The regular bimodule is a left unit for the tensor product, up to isomorphism. -/
theorem HtpyEquiv.leftUnit : HtpyEquiv ((regular k n).tensor M) M :=
  HtpyEquiv.symm ⟨HtpyData.ofEquiv' (leftUnitEquiv M) (leftUnitEquiv_isBimodHom M)
    (leftUnitEquiv_d M)⟩

/-- The inverse of the right unit map: `m ⊗ f ↦ m f`. -/
def rightUnitInv : (M.tensor (regular k n)).carrier →ₗ[k] M.carrier :=
  tensorLift M (regular k n) ((ract M).toLinearMap ∘ₗ ofPoly.symm.toLinearMap).flip
    (fun i m f => by
      obtain ⟨f, rfl⟩ := ofPoly.surjective f
      rw [regular_xl_ofPoly]
      simp only [LinearMap.flip_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, LinearEquiv.symm_apply_apply, AlgHom.toLinearMap_apply]
      rw [mul_comm]
      exact (ract_mul_X M i f m).symm)

/-- The inverse of the right unit map sends `m ⊗ f` to the right action of `f` on `m`. -/
@[simp]
theorem rightUnitInv_tmul (m : M.carrier) (f : MvPolynomial (Fin n) k) :
    rightUnitInv M (tmul M (regular k n) m (ofPoly f)) = ract M f m := rfl

/-- The right unit isomorphism `M ≃ M ⊗ R`, `m ↦ m ⊗ 1`, of the underlying modules. -/
def rightUnitEquiv : M.carrier ≃ₗ[k] (M.tensor (regular k n)).carrier :=
  LinearEquiv.ofLinearMap ((tmulₗ M (regular k n)).flip (ofPoly 1))
    (rightUnitInv M)
    (tensor_ext M (regular k n) fun m f => by
      obtain ⟨f, rfl⟩ := ofPoly.surjective f
      simp only [LinearMap.coe_comp, Function.comp_apply, rightUnitInv_tmul, LinearMap.id_coe,
        id_eq]
      exact (tmul_regular M m f).symm)
    (by
      ext m
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      show ract M 1 m = m
      rw [map_one]
      rfl)

/-- The right unit isomorphism sends `m` to `m ⊗ 1`. -/
@[simp]
theorem rightUnitEquiv_apply (m : M.carrier) :
    rightUnitEquiv M m = tmul M (regular k n) m (ofPoly 1) := rfl

/-- The right unit isomorphism is a bimodule map of bidegree `(0, 0)`. -/
theorem rightUnitEquiv_isBimodHom :
    IsBimodHom M (M.tensor (regular k n)) 0 0 (rightUnitEquiv M).toLinearMap where
  xl i m := rfl
  xr i m := by
    show tmul M (regular k n) (M.xr i m) (ofPoly 1) =
      tmul M (regular k n) m ((regular k n).xl i (ofPoly 1))
    rw [xr_tmul]
  mem p q m hm := tmul_mem_piece M (regular k n) hm ofPoly_one_mem_piece

/-- The right unit isomorphism commutes with the differentials. -/
theorem rightUnitEquiv_d (m : M.carrier) :
    rightUnitEquiv M (M.d m) = (M.tensor (regular k n)).d (rightUnitEquiv M m) := by
  rw [rightUnitEquiv_apply, rightUnitEquiv_apply, tensor_d_tmul, regular_d_apply, tmul_zero,
    add_zero]

/-- The regular bimodule is a right unit for the tensor product, up to isomorphism. -/
theorem HtpyEquiv.rightUnit : HtpyEquiv (M.tensor (regular k n)) M :=
  HtpyEquiv.symm ⟨HtpyData.ofEquiv' (rightUnitEquiv M) (rightUnitEquiv_isBimodHom M)
    (rightUnitEquiv_d M)⟩

end Unit

/-- A bimodule map of bidegree `(0, q)` is the same as a homomorphism of bimodules of
homological degree `q`. -/
theorem isBimodHom_zero_iff_isHom {M N : BimoduleComplex k n} (q : ℤ)
    (f : M.carrier →ₗ[k] N.carrier) : IsBimodHom M N 0 q f ↔ M.IsHom N q f := by
  constructor
  · intro h
    refine ⟨fun i => LinearMap.ext (h.xl i), fun i => LinearMap.ext (h.xr i), fun a b m hm => ?_⟩
    have h1 := h.mem a b m hm
    rwa [add_zero] at h1
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i m => LinearMap.congr_fun (h1 i) m, fun i m => LinearMap.congr_fun (h2 i) m,
      fun p q' m hm => ?_⟩
    rw [add_zero]
    exact h3 p q' m hm

/-- The existence of homotopy equivalence data is homotopy equivalence. -/
theorem htpyEquiv_iff_homotopyEquivalent {M N : BimoduleComplex k n} :
    HtpyEquiv M N ↔ M.HomotopyEquivalent N := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.f, e.g, e.h, e.h', (isBimodHom_zero_iff_isHom 0 _).1 e.hf, LinearMap.ext e.f_d,
      (isBimodHom_zero_iff_isHom 0 _).1 e.hg, LinearMap.ext e.g_d,
      (isBimodHom_zero_iff_isHom _ _).1 e.hh, (isBimodHom_zero_iff_isHom _ _).1 e.hh',
      LinearMap.ext e.gf, LinearMap.ext e.fg⟩
  · rintro ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', hgf, hfg⟩
    exact ⟨⟨f, g, h, h', (isBimodHom_zero_iff_isHom 0 _).2 hf,
      (isBimodHom_zero_iff_isHom 0 _).2 hg, (isBimodHom_zero_iff_isHom _ _).2 hh,
      (isBimodHom_zero_iff_isHom _ _).2 hh', fun m => LinearMap.congr_fun hfd m,
      fun m => LinearMap.congr_fun hgd m, fun m => LinearMap.congr_fun hgf m,
      fun m => LinearMap.congr_fun hfg m⟩⟩

/-- Homotopy equivalence data give a homotopy equivalence. -/
theorem HtpyEquiv.homotopyEquivalent {M N : BimoduleComplex k n} (h : HtpyEquiv M N) :
    M.HomotopyEquivalent N :=
  htpyEquiv_iff_homotopyEquivalent.1 h

end BimoduleComplex

end Soergel
