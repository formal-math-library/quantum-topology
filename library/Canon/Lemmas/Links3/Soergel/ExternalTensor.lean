import Canon.Lemmas.Soergel.ExtensionWords
import Canon.Lemmas.Soergel.PartialTrace
import Canon.Published3.Soergel.ExternalTensor

/-!
# The external tensor product up to homotopy

* `Published3.ExternalTensor.htpyEquiv_congr`: the external tensor product respects homotopy
  equivalence in both variables.
* `Published3.ExternalTensor.htpyEquiv_regular_zero`: the polynomial ring in no variables is a
  unit.
* `Published3.ExternalTensor.htpyEquiv_extend`, `Published3.ExternalTensor.htpyEquiv_regular_succ`:
  adding a last variable to the second factor adds a last variable to the product.
* `Published3.ExternalTensor.htpyEquiv_regular_regular`: the product of two polynomial rings is
  the polynomial ring in all variables.
-/

open TensorProduct

noncomputable section

namespace Published3.ExternalTensor

open _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {m n : ℕ} {M M' : BimoduleComplex k m} {N N' : BimoduleComplex k n}

section Elements

variable (M N)

/-- The pure tensor `x ⊗ y` in the external tensor product, as a bilinear map. -/
def mk : M.carrier →ₗ[k] N.carrier →ₗ[k] (externalTensor M N).carrier :=
  TensorProduct.mk k M.carrier N.carrier

variable {M N}

theorem xl_castAdd (i : Fin m) (x : M.carrier) (y : N.carrier) :
    (externalTensor M N).xl (i.castAdd n) (mk M N x y) = mk M N (M.xl i x) y := by
  simp only [externalTensor, Fin.addCases_left]
  rfl

theorem xl_natAdd (i : Fin n) (x : M.carrier) (y : N.carrier) :
    (externalTensor M N).xl (i.natAdd m) (mk M N x y) = mk M N x (N.xl i y) := by
  simp only [externalTensor, Fin.addCases_right]
  rfl

theorem xr_castAdd (i : Fin m) (x : M.carrier) (y : N.carrier) :
    (externalTensor M N).xr (i.castAdd n) (mk M N x y) = mk M N (M.xr i x) y := by
  simp only [externalTensor, Fin.addCases_left]
  rfl

theorem xr_natAdd (i : Fin n) (x : M.carrier) (y : N.carrier) :
    (externalTensor M N).xr (i.natAdd m) (mk M N x y) = mk M N x (N.xr i y) := by
  simp only [externalTensor, Fin.addCases_right]
  rfl

theorem d_mk (x : M.carrier) (y : N.carrier) :
    (externalTensor M N).d (mk M N x y) = mk M N (M.d x) y + mk M N (M.sign x) (N.d y) := rfl

theorem mk_mem {a b a' b' : ℤ} {x : M.carrier} {y : N.carrier} (hx : x ∈ M.piece a b)
    (hy : y ∈ N.piece a' b') : mk M N x y ∈ (externalTensor M N).piece (a + a') (b + b') :=
  show x ⊗ₜ[k] y ∈ Internal.tensorPiece (fun p : ℤ × ℤ => M.piece p.1 p.2)
    (fun p : ℤ × ℤ => N.piece p.1 p.2) (a + a', b + b') from
  Submodule.subset_span ⟨(a, b), x, y, hx, by simpa using hy, rfl⟩

/-- A property that holds for pure tensors and is preserved by sums holds for every element. -/
theorem induction {motive : (externalTensor M N).carrier → Prop}
    (mk : ∀ x y, motive (mk M N x y)) (add : ∀ s t, motive s → motive t → motive (s + t))
    (t : (externalTensor M N).carrier) : motive t := by
  induction t using TensorProduct.induction_on with
  | zero =>
    have := mk 0 0
    rwa [map_zero] at this
  | tmul x y => exact mk x y
  | add s t hs ht => exact add s t hs ht

/-- A property of the elements of a piece of the external tensor product that holds for the pure
tensors of homogeneous elements and is preserved by linear combinations holds on the piece. -/
theorem piece_induction {a b : ℤ} {motive : (externalTensor M N).carrier → Prop}
    (mk : ∀ p q x y, x ∈ M.piece p q → y ∈ N.piece (a - p) (b - q) → motive (mk M N x y))
    (zero : motive 0) (add : ∀ s t, motive s → motive t → motive (s + t))
    (smul : ∀ (c : k) t, motive t → motive (c • t)) (t : (externalTensor M N).carrier)
    (ht : t ∈ (externalTensor M N).piece a b) : motive t := by
  change t ∈ Internal.tensorPiece (fun p : ℤ × ℤ => M.piece p.1 p.2)
    (fun p : ℤ × ℤ => N.piece p.1 p.2) (a, b) at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, x, y, hx, hy, rfl⟩ := ht
    exact mk p.1 p.2 x y hx hy
  | zero => exact zero
  | add x y _ _ hx hy => exact add _ _ hx hy
  | smul c x _ hx => exact smul c _ hx

end Elements

section Maps

/-- The tensor product `f ⊗ g` of two linear maps, on external tensor products. -/
def map (f : M.carrier →ₗ[k] M'.carrier) (g : N.carrier →ₗ[k] N'.carrier) :
    (externalTensor M N).carrier →ₗ[k] (externalTensor M' N').carrier :=
  TensorProduct.map f g

@[simp]
theorem map_mk (f : M.carrier →ₗ[k] M'.carrier) (g : N.carrier →ₗ[k] N'.carrier) (x : M.carrier)
    (y : N.carrier) : map f g (mk M N x y) = mk M' N' (f x) (g y) := rfl

/-- The tensor product of two homogeneous maps of bimodules is one. -/
theorem isBimodHom_map {f : M.carrier →ₗ[k] M'.carrier} {g : N.carrier →ₗ[k] N'.carrier}
    {a b a' b' : ℤ} (hf : IsBimodHom M M' a b f) (hg : IsBimodHom N N' a' b' g) :
    IsBimodHom (externalTensor M N) (externalTensor M' N') (a + a') (b + b') (map f g) where
  xl i t := by
    induction t using induction with
    | mk x y =>
      induction i using Fin.addCases with
      | left i => simp only [xl_castAdd, map_mk, hf.xl]
      | right i => simp only [xl_natAdd, map_mk, hg.xl]
    | add s t hs ht => simp only [map_add, hs, ht]
  xr i t := by
    induction t using induction with
    | mk x y =>
      induction i using Fin.addCases with
      | left i => simp only [xr_castAdd, map_mk, hf.xr]
      | right i => simp only [xr_natAdd, map_mk, hg.xr]
    | add s t hs ht => simp only [map_add, hs, ht]
  mem p q t ht := by
    refine piece_induction (motive := fun t => map f g t ∈
      (externalTensor M' N').piece (p + (a + a')) (q + (b + b'))) ?_ ?_ ?_ ?_ t ht
    · intro p' q' x y hx hy
      rw [map_mk]
      convert mk_mem (hf.mem _ _ _ hx) (hg.mem _ _ _ hy) using 2 <;> ring
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy
    · intro c x hx
      rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- A homotopy equivalence of the first factors. -/
def congrLeft (e : HtpyData M M') (N : BimoduleComplex k n) :
    HtpyData (externalTensor M N) (externalTensor M' N) where
  f := map e.f LinearMap.id
  g := map e.g LinearMap.id
  h := map e.h LinearMap.id
  h' := map e.h' LinearMap.id
  hf := isBimodHom_map e.hf (IsBimodHom.id N)
  hg := isBimodHom_map e.hg (IsBimodHom.id N)
  hh := isBimodHom_map e.hh (IsBimodHom.id N)
  hh' := isBimodHom_map e.hh' (IsBimodHom.id N)
  f_d t := by
    induction t using induction with
    | mk x y => simp only [d_mk, map_add, map_mk, LinearMap.id_apply, e.f_d, e.hf.sign_apply_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
  g_d t := by
    induction t using induction with
    | mk x y => simp only [d_mk, map_add, map_mk, LinearMap.id_apply, e.g_d, e.hg.sign_apply_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
  gf t := by
    induction t using induction with
    | mk x y =>
      have h := congrArg (fun z => mk M N z y) (e.gf x)
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h
      simp only [d_mk, map_add, map_mk, LinearMap.id_apply, e.hh.sign_apply_neg_one, map_neg,
        LinearMap.neg_apply, h]
      abel
    | add s t hs ht =>
      simp only [map_add]
      rw [add_sub_add_comm, hs, ht]
      abel
  fg t := by
    induction t using induction with
    | mk x y =>
      have h := congrArg (fun z => mk M' N z y) (e.fg x)
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h
      simp only [d_mk, map_add, map_mk, LinearMap.id_apply, e.hh'.sign_apply_neg_one, map_neg,
        LinearMap.neg_apply, h]
      abel
    | add s t hs ht =>
      simp only [map_add]
      rw [add_sub_add_comm, hs, ht]
      abel

/-- A homotopy equivalence of the second factors. -/
def congrRight (M : BimoduleComplex k m) (e : HtpyData N N') :
    HtpyData (externalTensor M N) (externalTensor M N') where
  f := map LinearMap.id e.f
  g := map LinearMap.id e.g
  h := map M.sign e.h
  h' := map M.sign e.h'
  hf := isBimodHom_map (IsBimodHom.id M) e.hf
  hg := isBimodHom_map (IsBimodHom.id M) e.hg
  hh := isBimodHom_map (IsBimodHom.sign M) e.hh
  hh' := isBimodHom_map (IsBimodHom.sign M) e.hh'
  f_d t := by
    induction t using induction with
    | mk x y => simp only [d_mk, map_add, map_mk, LinearMap.id_apply, e.f_d]
    | add s t hs ht => simp only [map_add, hs, ht]
  g_d t := by
    induction t using induction with
    | mk x y => simp only [d_mk, map_add, map_mk, LinearMap.id_apply, e.g_d]
    | add s t hs ht => simp only [map_add, hs, ht]
  gf t := by
    induction t using induction with
    | mk x y =>
      have h := congrArg (mk M N x) (e.gf y)
      simp only [map_sub, map_add] at h
      simp only [d_mk, map_add, map_mk, LinearMap.id_apply, sign_sign_apply, sign_d_apply, map_neg,
        LinearMap.neg_apply, h]
      abel
    | add s t hs ht =>
      simp only [map_add]
      rw [add_sub_add_comm, hs, ht]
      abel
  fg t := by
    induction t using induction with
    | mk x y =>
      have h := congrArg (mk M N' x) (e.fg y)
      simp only [map_sub, map_add] at h
      simp only [d_mk, map_add, map_mk, LinearMap.id_apply, sign_sign_apply, sign_d_apply, map_neg,
        LinearMap.neg_apply, h]
      abel
    | add s t hs ht =>
      simp only [map_add]
      rw [add_sub_add_comm, hs, ht]
      abel

/-- **The external tensor product respects homotopy equivalence** in both variables. -/
theorem htpyEquiv_congr (h : HtpyEquiv M M') (h' : HtpyEquiv N N') :
    HtpyEquiv (externalTensor M N) (externalTensor M' N') :=
  h.elim fun e => h'.elim fun e' => ⟨(congrLeft e N).trans (congrRight M' e')⟩

end Maps

section Extend

variable (M N)

/-- The isomorphism `(M ⊗ N)[y] ≅ M ⊗ N[y]`. -/
def extendEquiv :
    (externalTensor M N).extend.carrier ≃ₗ[k] (externalTensor M N.extend).carrier :=
  (TensorProduct.finsuppRight k k M.carrier N.carrier ℕ).symm

variable {M N}

theorem extendEquiv_single (j : ℕ) (x : M.carrier) (y : N.carrier) :
    extendEquiv M N ((externalTensor M N).extendSingle j (mk M N x y)) =
      mk M N.extend x (N.extendSingle j y) :=
  TensorProduct.finsuppRight_symm_apply_single j x y

/-- Two linear maps out of `(M ⊗ N)[y]` that agree on the monomials `(x ⊗ y') y ^ j` are equal. -/
theorem extend_hom_ext' {V : Type*} [AddCommGroup V] [Module k V]
    {F G : (externalTensor M N).extend.carrier →ₗ[k] V}
    (h : ∀ j x y, F ((externalTensor M N).extendSingle j (mk M N x y)) =
      G ((externalTensor M N).extendSingle j (mk M N x y))) : F = G := by
  refine extend_hom_ext fun j t => ?_
  induction t using induction with
  | mk x y => exact h j x y
  | add s t hs ht => simp only [map_add, hs, ht]

theorem isBimodHom_extendEquiv :
    IsBimodHom (n := m + (n + 1)) (externalTensor M N).extend (externalTensor M N.extend) 0 0
      (extendEquiv M N).toLinearMap where
  xl i u := by
    refine LinearMap.congr_fun (f := (extendEquiv M N).toLinearMap ∘ₗ
      (externalTensor M N).extend.xl i) (g := (externalTensor M N.extend).xl i ∘ₗ
      (extendEquiv M N).toLinearMap) (extend_hom_ext' fun j x y => ?_) u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    change Fin (m + n + 1) at i
    induction i using Fin.lastCases with
    | last =>
      rw [extend_xl_last_single, extendEquiv_single, extendEquiv_single]
      refine Eq.trans ?_ (xl_natAdd (N := N.extend) (Fin.last n) x (N.extendSingle j y)).symm
      rw [extend_xl_last_single]
    | cast i =>
      rw [extend_xl_castSucc_single]
      induction i using Fin.addCases with
      | left i =>
        rw [xl_castAdd, extendEquiv_single, extendEquiv_single]
        exact (xl_castAdd (N := N.extend) i x (N.extendSingle j y)).symm
      | right i =>
        rw [xl_natAdd, extendEquiv_single, extendEquiv_single]
        refine Eq.trans ?_ (xl_natAdd (N := N.extend) i.castSucc x (N.extendSingle j y)).symm
        rw [extend_xl_castSucc_single]
  xr i u := by
    refine LinearMap.congr_fun (f := (extendEquiv M N).toLinearMap ∘ₗ
      (externalTensor M N).extend.xr i) (g := (externalTensor M N.extend).xr i ∘ₗ
      (extendEquiv M N).toLinearMap) (extend_hom_ext' fun j x y => ?_) u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    change Fin (m + n + 1) at i
    induction i using Fin.lastCases with
    | last =>
      rw [extend_xr_last_single, extendEquiv_single, extendEquiv_single]
      refine Eq.trans ?_ (xr_natAdd (N := N.extend) (Fin.last n) x (N.extendSingle j y)).symm
      rw [extend_xr_last_single]
    | cast i =>
      rw [extend_xr_castSucc_single]
      induction i using Fin.addCases with
      | left i =>
        rw [xr_castAdd, extendEquiv_single, extendEquiv_single]
        exact (xr_castAdd (N := N.extend) i x (N.extendSingle j y)).symm
      | right i =>
        rw [xr_natAdd, extendEquiv_single, extendEquiv_single]
        refine Eq.trans ?_ (xr_natAdd (N := N.extend) i.castSucc x (N.extendSingle j y)).symm
        rw [extend_xr_castSucc_single]
  mem p q u hu := by
    rw [add_zero, add_zero]
    refine extend_piece_induction (motive := fun u => (extendEquiv M N).toLinearMap u ∈
      (externalTensor M N.extend).piece p q) ?_ ?_ ?_ u hu
    · intro j t ht
      refine piece_induction (motive := fun t => (extendEquiv M N).toLinearMap
        ((externalTensor M N).extendSingle j t) ∈ (externalTensor M N.extend).piece p q)
        ?_ ?_ ?_ ?_ t ht
      · intro a b x y hx hy
        rw [LinearEquiv.coe_coe, extendEquiv_single]
        convert mk_mem hx (extendSingle_mem j hy) using 2 <;> ring
      · rw [map_zero, map_zero]; exact zero_mem _
      · intro s t hs ht
        rw [map_add, map_add]; exact add_mem hs ht
      · intro c t ht
        rw [map_smul, map_smul]; exact Submodule.smul_mem _ c ht
    · rw [map_zero]; exact zero_mem _
    · intro s t hs ht
      rw [map_add]; exact add_mem hs ht

theorem extendEquiv_d (u : (externalTensor M N).extend.carrier) :
    extendEquiv M N ((externalTensor M N).extend.d u) =
      (externalTensor M N.extend).d (extendEquiv M N u) := by
  refine LinearMap.congr_fun (f := (extendEquiv M N).toLinearMap ∘ₗ
    (externalTensor M N).extend.d) (g := (externalTensor M N.extend).d ∘ₗ
    (extendEquiv M N).toLinearMap) (extend_hom_ext' fun j x y => ?_) u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [extend_d_single, d_mk, map_add, map_add, extendEquiv_single, extendEquiv_single,
    extendEquiv_single, d_mk, extend_d_single]

/-- Adding a last variable to the second factor adds a last variable to the product. -/
theorem htpyEquiv_extend :
    HtpyEquiv (n := m + (n + 1)) (externalTensor M N).extend (externalTensor M N.extend) :=
  ⟨HtpyData.ofEquiv' (extendEquiv M N) isBimodHom_extendEquiv extendEquiv_d⟩

end Extend

section Regular

variable (k) in
/-- The isomorphism of the polynomial ring in no variables with `k`. -/
def regularZeroScalar : (regular k 0).carrier ≃ₗ[k] k :=
  (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toLinearEquiv

/-- The polynomial ring in no variables is concentrated in bidegree `(0, 0)`. -/
theorem eq_zero_of_mem_regular_zero {a b : ℤ} {f : (regular k 0).carrier}
    (hf : f ∈ (regular k 0).piece a b) (h : a ≠ 0 ∨ b ≠ 0) : f = 0 := by
  by_cases hb : b = 0
  · subst hb
    rw [regular_piece_zero] at hf
    change MvPolynomial.IsWeightedHomogeneous _ _ _ at hf
    refine MvPolynomial.ext _ _ fun d => ?_
    by_contra hd
    have := hf hd
    simp [Subsingleton.elim d 0] at this
    exact h.elim (fun h => h this.symm) fun h => h rfl
  · rwa [regular_piece_of_ne k 0 a hb] at hf

variable (M)

/-- The isomorphism `M ⊗ k ≅ M`, where `k` is the polynomial ring in no variables. -/
def regularZeroEquiv : (externalTensor M (regular k 0)).carrier ≃ₗ[k] M.carrier :=
  TensorProduct.congr (LinearEquiv.refl k M.carrier) (regularZeroScalar k) ≪≫ₗ
    TensorProduct.rid k M.carrier

variable {M}

theorem regularZeroEquiv_mk (x : M.carrier) (f : (regular k 0).carrier) :
    regularZeroEquiv M (mk M (regular k 0) x f) = regularZeroScalar k f • x :=
  TensorProduct.rid_tmul _ _

theorem isBimodHom_regularZeroEquiv :
    IsBimodHom (externalTensor M (regular k 0)) M 0 0 (regularZeroEquiv M).toLinearMap where
  xl i t := by
    induction t using induction with
    | mk x f =>
      refine Eq.trans (congrArg (regularZeroEquiv M) (xl_castAdd i x f)) ?_
      rw [LinearEquiv.coe_coe, regularZeroEquiv_mk, regularZeroEquiv_mk, map_smul]
    | add s t hs ht => simp only [map_add, hs, ht]
  xr i t := by
    induction t using induction with
    | mk x f =>
      refine Eq.trans (congrArg (regularZeroEquiv M) (xr_castAdd i x f)) ?_
      rw [LinearEquiv.coe_coe, regularZeroEquiv_mk, regularZeroEquiv_mk, map_smul]
    | add s t hs ht => simp only [map_add, hs, ht]
  mem p q t ht := by
    refine piece_induction (motive := fun t => (regularZeroEquiv M).toLinearMap t ∈
      M.piece (p + 0) (q + 0)) ?_ ?_ ?_ ?_ t ht
    · intro a b x f hx hf
      rw [LinearEquiv.coe_coe, regularZeroEquiv_mk]
      by_cases h : p - a ≠ 0 ∨ q - b ≠ 0
      · rw [eq_zero_of_mem_regular_zero hf h, map_zero, zero_smul]
        exact zero_mem _
      · obtain ⟨h₁, h₂⟩ : p + 0 = a ∧ q + 0 = b := by omega
        rw [h₁, h₂]
        exact Submodule.smul_mem _ _ hx
    · rw [map_zero]; exact zero_mem _
    · intro s t hs ht
      rw [map_add]; exact add_mem hs ht
    · intro c t ht
      rw [map_smul]; exact Submodule.smul_mem _ c ht

variable (M) in
/-- The polynomial ring in no variables is a unit for the external tensor product. -/
theorem htpyEquiv_regular_zero : HtpyEquiv (externalTensor M (regular k 0)) M :=
  ⟨HtpyData.ofEquiv' (regularZeroEquiv M) isBimodHom_regularZeroEquiv fun t => by
    induction t using induction with
    | mk x f =>
      have h : (externalTensor M (regular k 0)).d (mk M (regular k 0) x f) =
          mk M (regular k 0) (M.d x) f := by
        rw [d_mk, show (regular k 0).d f = 0 from rfl, map_zero]
        exact add_zero _
      rw [h, regularZeroEquiv_mk, regularZeroEquiv_mk, map_smul]
    | add s t hs ht => simp only [map_add, hs, ht]⟩

variable (M n) in
/-- The product with the polynomial ring in one more variable is obtained by adding a variable. -/
theorem htpyEquiv_regular_succ :
    HtpyEquiv (n := m + (n + 1)) (externalTensor M (regular k (n + 1)))
      (externalTensor M (regular k n)).extend :=
  (htpyEquiv_congr (HtpyEquiv.refl M) (htpyEquiv_extend_regular k n).symm).trans
    htpyEquiv_extend.symm

variable (k m n) in
/-- The product of two polynomial rings is the polynomial ring in all variables. -/
theorem htpyEquiv_regular_regular :
    HtpyEquiv (externalTensor (regular k m) (regular k n)) (regular k (m + n)) := by
  induction n with
  | zero => exact htpyEquiv_regular_zero (regular k m)
  | succ n ih =>
    exact (htpyEquiv_regular_succ n (regular k m)).trans
      (ih.extend.trans (htpyEquiv_extend_regular k (m + n)))

end Regular

end Published3.ExternalTensor
