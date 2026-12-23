import Canon.Lemmas.Soergel.Singular.PolynomialAction
import Canon.Soergel.Singular.Extension

/-!
# Restriction along polynomials, and complexes of bimodules as complexes over weighted rings

A complex of bimodules restricts along maps of weighted polynomial rings that send the variables
to homogeneous polynomials of their degree, on the left or on the right.  A complex of bimodules
over `k[x_1, …, x_n]` is one over the ring with all degrees two.

## Main definitions

* `Soergel.GradedBimoduleComplex.restrictLeft`, `restrictRight`.
* `Soergel.BimoduleComplex.toGraded`.

## Main results

* The functors respect homotopy equivalences.
* `HtpyEquiv.restrictLeft_tensor`, `HtpyEquiv.tensor_restrictRight`: they act on the outer
  factors of a tensor product.
* `Soergel.BimoduleComplex.htpyEquiv_toGraded_tensor`, `htpyEquiv_toGraded_regular`.
-/

open MvPolynomial

noncomputable section

namespace Soergel

namespace GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ μ ι' κ' ι'' : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}
  {wl' : ι' → ℤ} {wm' : κ' → ℤ} {wl'' : ι'' → ℤ}

/-- A family of homogeneous polynomials of given degrees. -/
def IsHomogeneousFamily (w : ι → ℤ) (w' : ι' → ℤ) (p : ι' → MvPolynomial ι k) : Prop :=
  ∀ i, IsWeightedHomogeneous w (p i) (w' i)

/-- Restriction of the left ring along homogeneous polynomials. -/
def restrictLeft (M : GradedBimoduleComplex k wl wm) (p : ι' → MvPolynomial ι k)
    (hp : IsHomogeneousFamily wl wl' p) : GradedBimoduleComplex k wl' wm where
  carrier := M.carrier
  xl i := M.leftAct (p i)
  xr := M.xr
  xl_comm i j := by
    show M.leftAct (p i) * M.leftAct (p j) = M.leftAct (p j) * M.leftAct (p i)
    rw [← map_mul, ← map_mul, mul_comm]
  xr_comm := M.xr_comm
  xl_xr_comm i j := LinearMap.ext fun m => M.leftAct_xr (p i) j m
  piece := M.piece
  isInternal := M.isInternal
  xl_mem i _ _ _ hm := M.leftAct_mem (hp i) hm
  xr_mem := M.xr_mem
  d := M.d
  d_xl i := LinearMap.ext fun m => M.d_leftAct (p i) m
  d_xr := M.d_xr
  d_mem := M.d_mem
  d_comp_d := M.d_comp_d

/-- Restriction of the right ring along homogeneous polynomials. -/
def restrictRight (M : GradedBimoduleComplex k wl wm) (p : κ' → MvPolynomial κ k)
    (hp : IsHomogeneousFamily wm wm' p) : GradedBimoduleComplex k wl wm' where
  carrier := M.carrier
  xl := M.xl
  xr i := M.rightAct (p i)
  xl_comm := M.xl_comm
  xr_comm i j := by
    show M.rightAct (p i) * M.rightAct (p j) = M.rightAct (p j) * M.rightAct (p i)
    rw [← map_mul, ← map_mul, mul_comm]
  xl_xr_comm i j := LinearMap.ext fun m => (M.rightAct_xl (p j) i m).symm
  piece := M.piece
  isInternal := M.isInternal
  xl_mem := M.xl_mem
  xr_mem i _ _ _ hm := M.rightAct_mem (hp i) hm
  d := M.d
  d_xl := M.d_xl
  d_xr i := LinearMap.ext fun m => M.d_rightAct (p i) m
  d_mem := M.d_mem
  d_comp_d := M.d_comp_d

variable {M N : GradedBimoduleComplex k wl wm}

/-- A bimodule map is one of the left restrictions. -/
theorem IsBimodHom.restrictLeft {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N a b f) (p : ι' → MvPolynomial ι k) (hp : IsHomogeneousFamily wl wl' p) :
    IsBimodHom (M.restrictLeft p hp) (N.restrictLeft p hp) a b f :=
  ⟨fun i m => hf.leftAct (p i) m, hf.xr, hf.mem⟩

/-- A bimodule map is one of the right restrictions. -/
theorem IsBimodHom.restrictRight {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N a b f) (p : κ' → MvPolynomial κ k) (hp : IsHomogeneousFamily wm wm' p) :
    IsBimodHom (M.restrictRight p hp) (N.restrictRight p hp) a b f :=
  ⟨hf.xl, fun i m => hf.rightAct (p i) m, hf.mem⟩

/-- Restriction on the left keeps homotopy equivalences. -/
theorem HtpyEquiv.restrictLeft (h : HtpyEquiv M N) (p : ι' → MvPolynomial ι k)
    (hp : IsHomogeneousFamily wl wl' p) :
    HtpyEquiv (M.restrictLeft p hp) (N.restrictLeft p hp) :=
  h.elim fun e => ⟨⟨e.f, e.g, e.h, e.h', e.hf.restrictLeft p hp, e.hg.restrictLeft p hp,
    e.hh.restrictLeft p hp, e.hh'.restrictLeft p hp, e.f_d, e.g_d, e.gf, e.fg⟩⟩

/-- Restriction on the right keeps homotopy equivalences. -/
theorem HtpyEquiv.restrictRight (h : HtpyEquiv M N) (p : κ' → MvPolynomial κ k)
    (hp : IsHomogeneousFamily wm wm' p) :
    HtpyEquiv (M.restrictRight p hp) (N.restrictRight p hp) :=
  h.elim fun e => ⟨⟨e.f, e.g, e.h, e.h', e.hf.restrictRight p hp, e.hg.restrictRight p hp,
    e.hh.restrictRight p hp, e.hh'.restrictRight p hp, e.f_d, e.g_d, e.gf, e.fg⟩⟩

/-- A change of the operators that keeps their values keeps the complex up to equivalence. -/
theorem HtpyEquiv.of_eq (h : M.carrier ≃ₗ[k] N.carrier) (hl : ∀ i m, h (M.xl i m) = N.xl i (h m))
    (hr : ∀ i m, h (M.xr i m) = N.xr i (h m))
    (hmem : ∀ p q m, m ∈ M.piece p q → h m ∈ N.piece p q)
    (hd : ∀ m, h (M.d m) = N.d (h m)) : HtpyEquiv M N :=
  HtpyEquiv.ofEquiv h ⟨hl, hr, fun p q m hm => by simpa using hmem p q m hm⟩ hd

variable (M) in
/-- The action of the restricted left ring is that of the substituted polynomial. -/
theorem restrictLeft_leftAct (p : ι' → MvPolynomial ι k) (hp : IsHomogeneousFamily wl wl' p)
    (f : MvPolynomial ι' k) (m : M.carrier) :
    (M.restrictLeft p hp).leftAct f m = M.leftAct (aeval p f) m := by
  have h : varAct (V := M.carrier) (fun i => M.leftAct (p i)) (M.restrictLeft p hp).xl_comm =
      M.leftAct.comp (aeval p) :=
    MvPolynomial.algHom_ext fun i =>
      (varAct_X _ _ i).trans (congrArg M.leftAct (aeval_X p i)).symm
  exact congrFun (congrArg DFunLike.coe (AlgHom.congr_fun h f)) m

variable (M) in
/-- Restricting twice on the left is restricting along the composite. -/
theorem HtpyEquiv.restrictLeft_restrictLeft (p : ι' → MvPolynomial ι k)
    (hp : IsHomogeneousFamily wl wl' p) (q : ι'' → MvPolynomial ι' k)
    (hq : IsHomogeneousFamily wl' wl'' q) (r : ι'' → MvPolynomial ι k)
    (hr : IsHomogeneousFamily wl wl'' r) (h : ∀ i, aeval p (q i) = r i) :
    HtpyEquiv ((M.restrictLeft p hp).restrictLeft q hq) (M.restrictLeft r hr) :=
  HtpyEquiv.of_eq (LinearEquiv.refl k M.carrier)
    (fun i m => by
      show (M.restrictLeft p hp).leftAct (q i) m = M.leftAct (r i) m
      exact (restrictLeft_leftAct M p hp (q i) m).trans (by rw [h]))
    (fun _ _ => rfl) (fun _ _ _ hm => hm) (fun _ => rfl)

variable (M) in
/-- Restriction of the left ring acts on the first factor of a tensor product. -/
theorem HtpyEquiv.restrictLeft_tensor (X : GradedBimoduleComplex k wm wr)
    (p : ι' → MvPolynomial ι k) (hp : IsHomogeneousFamily wl wl' p) :
    HtpyEquiv ((M.tensor X).restrictLeft p hp) ((M.restrictLeft p hp).tensor X) :=
  HtpyEquiv.of_eq (LinearEquiv.refl k _)
    (fun i m => by
      show (M.tensor X).leftAct (p i) m = ((M.restrictLeft p hp).tensor X).xl i m
      induction m using tensor_induction with
      | tmul m x => exact leftAct_tmul M X (p i) m x
      | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
          (map_add (((M.restrictLeft p hp).tensor X).xl i) x y).symm))
    (fun _ _ => rfl) (fun _ _ _ hm => hm) (fun _ => rfl)

variable (M) in
/-- Restriction of the right ring acts on the last factor of a tensor product. -/
theorem HtpyEquiv.tensor_restrictRight (X : GradedBimoduleComplex k wm wr) {μ' : Type}
    {wr' : μ' → ℤ} (p : μ' → MvPolynomial μ k) (hp : IsHomogeneousFamily wr wr' p) :
    HtpyEquiv ((M.tensor X).restrictRight p hp) (M.tensor (X.restrictRight p hp)) :=
  HtpyEquiv.of_eq (LinearEquiv.refl k _) (fun _ _ => rfl)
    (fun i m => by
      show (M.tensor X).rightAct (p i) m = (M.tensor (X.restrictRight p hp)).xr i m
      induction m using tensor_induction with
      | tmul m x => exact rightAct_tmul M X (p i) m x
      | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
          (map_add ((M.tensor (X.restrictRight p hp)).xr i) x y).symm))
    (fun _ _ _ hm => hm) (fun _ => rfl)

/-- Renaming the variables keeps homotopy equivalences. -/
theorem HtpyEquiv.comap (h : HtpyEquiv M N) (f : ι' → ι) (g : κ' → κ)
    (hf : ∀ i, wl (f i) = wl' i) (hg : ∀ j, wm (g j) = wm' j) :
    HtpyEquiv (M.comap f g hf hg) (N.comap f g hf hg) :=
  h.elim fun e => ⟨⟨e.f, e.g, e.h, e.h',
    ⟨fun i => e.hf.xl (f i), fun j => e.hf.xr (g j), e.hf.mem⟩,
    ⟨fun i => e.hg.xl (f i), fun j => e.hg.xr (g j), e.hg.mem⟩,
    ⟨fun i => e.hh.xl (f i), fun j => e.hh.xr (g j), e.hh.mem⟩,
    ⟨fun i => e.hh'.xl (f i), fun j => e.hh'.xr (g j), e.hh'.mem⟩,
    e.f_d, e.g_d, e.gf, e.fg⟩⟩

end GradedBimoduleComplex

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The degrees of the variables of `k[x_1, …, x_n]`. -/
abbrev twoWeight (n : ℕ) : Fin n → ℤ := fun _ => 2

/-- A complex of bimodules over `k[x_1, …, x_n]` as one over weighted rings. -/
def toGraded (M : BimoduleComplex k n) :
    GradedBimoduleComplex k (twoWeight n) (twoWeight n) where
  carrier := M.carrier
  xl := M.xl
  xr := M.xr
  xl_comm := M.xl_comm
  xr_comm := M.xr_comm
  xl_xr_comm := M.xl_xr_comm
  piece := M.piece
  isInternal := M.isInternal
  xl_mem := M.xl_mem
  xr_mem := M.xr_mem
  d := M.d
  d_xl := M.d_xl
  d_xr := M.d_xr
  d_mem := M.d_mem
  d_comp_d := M.d_comp_d

/-- The left action is the same. -/
theorem toGraded_leftAct (M : BimoduleComplex k n) (p : MvPolynomial (Fin n) k) (m : M.carrier) :
    M.toGraded.leftAct p m = lact M p m := by
  have h : M.toGraded.leftAct = lact M := MvPolynomial.algHom_ext fun i =>
    (GradedBimoduleComplex.leftAct_X _ i).trans (polyAct_X M.xl M.xl_comm i).symm
  exact congrFun (congrArg DFunLike.coe (AlgHom.congr_fun h p)) m

/-- The right action is the same. -/
theorem toGraded_rightAct (M : BimoduleComplex k n) (p : MvPolynomial (Fin n) k) (m : M.carrier) :
    M.toGraded.rightAct p m = ract M p m := by
  have h : M.toGraded.rightAct = ract M := MvPolynomial.algHom_ext fun i =>
    (GradedBimoduleComplex.rightAct_X _ i).trans (polyAct_X M.xr M.xr_comm i).symm
  exact congrFun (congrArg DFunLike.coe (AlgHom.congr_fun h p)) m

/-- Homogeneous maps are homogeneous maps over the weighted rings. -/
theorem IsBimodHom.toGraded {M N : BimoduleComplex k n} {a b : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f) :
    GradedBimoduleComplex.IsBimodHom M.toGraded N.toGraded a b f :=
  ⟨hf.xl, hf.xr, hf.mem⟩

/-- Homotopy equivalences are homotopy equivalences over the weighted rings. -/
theorem HtpyEquiv.toGraded {M N : BimoduleComplex k n} (h : HtpyEquiv M N) :
    GradedBimoduleComplex.HtpyEquiv M.toGraded N.toGraded :=
  h.elim fun e => ⟨⟨e.f, e.g, e.h, e.h', e.hf.toGraded, e.hg.toGraded, e.hh.toGraded,
    e.hh'.toGraded, e.f_d, e.g_d, e.gf, e.fg⟩⟩

/-- The two constructions of the tensor product agree. -/
theorem htpyEquiv_toGraded_tensor (M N : BimoduleComplex k n) :
    GradedBimoduleComplex.HtpyEquiv (M.tensor N).toGraded (M.toGraded.tensor N.toGraded) := by
  let f : (M.tensor N).carrier →ₗ[k] (M.toGraded.tensor N.toGraded).carrier :=
    tensorLift M N (GradedBimoduleComplex.tmulₗ M.toGraded N.toGraded)
      (fun i m m' => GradedBimoduleComplex.xr_tmul M.toGraded N.toGraded i m m')
  let g : (M.toGraded.tensor N.toGraded).carrier →ₗ[k] (M.tensor N).carrier :=
    GradedBimoduleComplex.tensorLift M.toGraded N.toGraded (tmulₗ M N)
      (fun i m m' => xr_tmul M N i m m')
  refine GradedBimoduleComplex.HtpyEquiv.of_eq (LinearEquiv.ofLinearMap f g
    (GradedBimoduleComplex.tensor_ext _ _ fun _ _ => rfl) (tensor_ext _ _ fun _ _ => rfl))
    ?_ ?_ ?_ ?_
  · intro i t
    exact LinearMap.congr_fun (tensor_ext M N (f := f ∘ₗ (M.tensor N).xl i)
      (g := (M.toGraded.tensor N.toGraded).xl i ∘ₗ f) fun _ _ => rfl) t
  · intro i t
    exact LinearMap.congr_fun (tensor_ext M N (f := f ∘ₗ (M.tensor N).xr i)
      (g := (M.toGraded.tensor N.toGraded).xr i ∘ₗ f) fun _ _ => rfl) t
  · intro p q t ht
    refine tensor_piece_induction M N
      (motive := fun t => f t ∈ (M.toGraded.tensor N.toGraded).piece p q) ?_ ?_ ?_ ?_ t ht
    · intro a b m m' hm hm'
      show GradedBimoduleComplex.tmul M.toGraded N.toGraded m m' ∈ _
      have := GradedBimoduleComplex.tmul_mem_piece M.toGraded N.toGraded hm hm'
      rwa [add_sub_cancel, add_sub_cancel] at this
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy
    · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · intro t
    exact LinearMap.congr_fun (tensor_ext M N (f := f ∘ₗ (M.tensor N).d)
      (g := (M.toGraded.tensor N.toGraded).d ∘ₗ f) fun _ _ => rfl) t

/-- The regular bimodules agree. -/
theorem htpyEquiv_toGraded_regular :
    GradedBimoduleComplex.HtpyEquiv (regular k n).toGraded (regularGraded k (twoWeight n)) :=
  GradedBimoduleComplex.HtpyEquiv.of_eq (LinearEquiv.refl k (MvPolynomial (Fin n) k))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ hm => hm) (fun _ => rfl)

end BimoduleComplex

end Soergel
