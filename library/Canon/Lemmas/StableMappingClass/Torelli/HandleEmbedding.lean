/-
Automorphisms of a free group extended along an increasing choice of handles.
-/
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms

/-!
# Handle embeddings

An increasing map `T` of `Fin k` to `Fin g` chooses `k` of the `g` handles.  Conjugating each
chosen handle by the product of the commutators of the handles passed over before it gives a
free factor `F_k` of `F_g`, and an automorphism of `F_k` extends by the identity on the other
handles.  Geometrically this is the inclusion of the subsurface spanned by the chosen handles.

## Main definitions

* `StableMappingClass.Handles.skip T m`: the product of the commutators of the handles below
  `m` that `T` does not choose.
* `StableMappingClass.Handles.incl T`: the inclusion of the chosen free factor.
* `StableMappingClass.Handles.ext T`: the extension of automorphisms.

## Main results

* `StableMappingClass.Handles.ext_ext`: extension is functorial.
* `StableMappingClass.Handles.ext_mem_wordStabilizer`: extension keeps the surface word fixed.
-/

open scoped commutatorElement
open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.Handles

variable {k l g : ℕ}

/-- The commutator of the `i`-th handle. -/
abbrev comm (i : Fin g) : FreeGroup (Fin g ⊕ Fin g) := ⁅genA i, genB i⁆

/-- The product of the commutators of the first `m` handles. -/
def prefixWord (g : ℕ) : ℕ → FreeGroup (Fin g ⊕ Fin g)
  | 0 => 1
  | m + 1 => prefixWord g m * if h : m < g then comm ⟨m, h⟩ else 1

open Classical in
/-- The product of the commutators of those handles below `m` which `T` does not choose. -/
def skip (T : Fin k ↪o Fin g) : ℕ → FreeGroup (Fin g ⊕ Fin g)
  | 0 => 1
  | m + 1 => skip T m *
      if h : m < g then (if (⟨m, h⟩ : Fin g) ∈ Set.range T then 1 else comm ⟨m, h⟩) else 1

/-- Nothing is skipped below the first handle. -/
@[simp] theorem skip_zero (T : Fin k ↪o Fin g) : skip T 0 = 1 := rfl

/-- The step at a chosen handle. -/
theorem skip_succ_of_mem (T : Fin k ↪o Fin g) {m : Fin g} (h : m ∈ Set.range T) :
    skip T ((m : ℕ) + 1) = skip T m := by
  simp [skip, h]

/-- The step at a handle that is passed over. -/
theorem skip_succ_of_notMem (T : Fin k ↪o Fin g) {m : Fin g} (h : m ∉ Set.range T) :
    skip T ((m : ℕ) + 1) = skip T m * comm m := by
  simp [skip, h]

/-- The handle `i` of the small surface, conjugated by what was passed over before it. -/
def inclGen (T : Fin k ↪o Fin g) (x : Fin k ⊕ Fin k) : FreeGroup (Fin g ⊕ Fin g) :=
  skip T (T (Sum.elim id id x)) * FreeGroup.of (Sum.map T T x) *
    (skip T (T (Sum.elim id id x)))⁻¹

/-- The inclusion of the free factor chosen by `T`. -/
def incl (T : Fin k ↪o Fin g) : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin g ⊕ Fin g) :=
  FreeGroup.lift (inclGen T)

/-- The inclusion on a generator. -/
@[simp] theorem incl_of (T : Fin k ↪o Fin g) (x : Fin k ⊕ Fin k) :
    incl T (FreeGroup.of x) = inclGen T x := by
  simp [incl]

/-- The inclusion of the commutator of a handle. -/
theorem incl_comm (T : Fin k ↪o Fin g) (i : Fin k) :
    incl T (comm i) = skip T (T i) * comm (T i) * (skip T (T i))⁻¹ := by
  simp [map_commutatorElement, inclGen, ← conjugate_commutatorElement]

open Classical in
/-- The images of the generators under the extension of an endomorphism. -/
def extGen (T : Fin k ↪o Fin g) (φ : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k))
    (x : Fin g ⊕ Fin g) : FreeGroup (Fin g ⊕ Fin g) :=
  if h : ∃ y, Sum.map T T y = x then
    (skip T (T (Sum.elim id id h.choose)))⁻¹ * incl T (φ (FreeGroup.of h.choose)) *
      skip T (T (Sum.elim id id h.choose))
  else FreeGroup.of x

/-- The extension of an endomorphism along `T`. -/
def extHom (T : Fin k ↪o Fin g) (φ : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k)) :
    FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) :=
  FreeGroup.lift (extGen T φ)

/-- The two maps of index types are injective. -/
theorem sumMap_injective (T : Fin k ↪o Fin g) :
    Function.Injective (Sum.map T T : Fin k ⊕ Fin k → Fin g ⊕ Fin g) :=
  Sum.map_injective.2 ⟨T.injective, T.injective⟩

/-- The extension on a generator of a chosen handle. -/
theorem extHom_of_map (T : Fin k ↪o Fin g)
    (φ : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k)) (y : Fin k ⊕ Fin k) :
    extHom T φ (FreeGroup.of (Sum.map T T y)) =
      (skip T (T (Sum.elim id id y)))⁻¹ * incl T (φ (FreeGroup.of y)) *
        skip T (T (Sum.elim id id y)) := by
  have h : ∃ z, Sum.map T T z = Sum.map T T y := ⟨y, rfl⟩
  have hy : h.choose = y := sumMap_injective T h.choose_spec
  simp only [extHom, FreeGroup.lift_apply_of, extGen, dif_pos h, hy]

/-- The extension fixes the generators of the other handles. -/
theorem extHom_of_notMem (T : Fin k ↪o Fin g)
    (φ : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k)) {x : Fin g ⊕ Fin g}
    (hx : Sum.elim id id x ∉ Set.range T) : extHom T φ (FreeGroup.of x) = FreeGroup.of x := by
  have h : ¬ ∃ z, Sum.map T T z = x := by
    rintro ⟨z, rfl⟩
    exact hx ⟨Sum.elim id id z, by rcases z with i | i <;> rfl⟩
  simp only [extHom, FreeGroup.lift_apply_of, extGen, dif_neg h]

/-- The extension fixes the commutators of the other handles. -/
theorem extHom_comm_of_notMem (T : Fin k ↪o Fin g)
    (φ : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k)) {i : Fin g}
    (hi : i ∉ Set.range T) : extHom T φ (comm i) = comm i := by
  rw [map_commutatorElement, extHom_of_notMem T φ (x := .inl i) hi,
    extHom_of_notMem T φ (x := .inr i) hi]

/-- The extension fixes what is passed over. -/
theorem extHom_skip (T : Fin k ↪o Fin g)
    (φ : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k)) (m : ℕ) :
    extHom T φ (skip T m) = skip T m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [skip, map_mul, ih]
    congr 1
    split_ifs with h h' <;> first | exact map_one _ | exact extHom_comm_of_notMem T φ h'

/-- The extension restricts to the endomorphism on the chosen free factor. -/
theorem extHom_incl (T : Fin k ↪o Fin g)
    (φ : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k))
    (a : FreeGroup (Fin k ⊕ Fin k)) : extHom T φ (incl T a) = incl T (φ a) := by
  suffices (extHom T φ).comp (incl T) = (incl T).comp φ from DFunLike.congr_fun this a
  refine FreeGroup.ext_hom _ _ fun y => ?_
  simp only [MonoidHom.comp_apply, incl_of, inclGen, map_mul, map_inv, extHom_skip, extHom_of_map]
  group

/-- Every generator is either a generator of a chosen handle or of another handle. -/
theorem forall_gen (T : Fin k ↪o Fin g) {p : Fin g ⊕ Fin g → Prop}
    (h₁ : ∀ y, p (Sum.map T T y)) (h₂ : ∀ x, Sum.elim id id x ∉ Set.range T → p x)
    (x : Fin g ⊕ Fin g) : p x := by
  by_cases hx : Sum.elim id id x ∈ Set.range T
  · obtain ⟨i, hi⟩ := hx
    rcases x with j | j
    · simpa [Sum.map, show T i = j from hi] using h₁ (.inl i)
    · simpa [Sum.map, show T i = j from hi] using h₁ (.inr i)
  · exact h₂ x hx

/-- A homomorphism is the extension of `φ` if it restricts to `φ` on the chosen free factor and
fixes the other handles. -/
theorem eq_extHom (T : Fin k ↪o Fin g)
    {φ : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k)}
    {ψ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)}
    (h₁ : ∀ y, ψ (inclGen T y) = incl T (φ (FreeGroup.of y)))
    (h₂ : ∀ x, Sum.elim id id x ∉ Set.range T → ψ (FreeGroup.of x) = FreeGroup.of x) :
    ψ = extHom T φ := by
  have hskip : ∀ m, ψ (skip T m) = skip T m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [skip, map_mul, ih]
      congr 1
      split_ifs with h h'
      · exact map_one _
      · rw [map_commutatorElement, h₂ (.inl _) h', h₂ (.inr _) h']
      · exact map_one _
  refine FreeGroup.ext_hom _ _ (forall_gen T (fun y => ?_) fun x hx => ?_)
  · rw [extHom_of_map, ← h₁]
    simp only [inclGen, map_mul, map_inv, hskip]
    group
  · rw [h₂ x hx, extHom_of_notMem T φ hx]

/-- The extension of the identity is the identity. -/
theorem extHom_id (T : Fin k ↪o Fin g) : extHom T (MonoidHom.id _) = MonoidHom.id _ :=
  (eq_extHom T (fun y => by simp) fun x _ => rfl).symm

/-- The extension of a composition is the composition of the extensions. -/
theorem extHom_comp (T : Fin k ↪o Fin g)
    (φ φ' : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k)) :
    extHom T (φ.comp φ') = (extHom T φ).comp (extHom T φ') :=
  (eq_extHom T (fun y => by simp [← incl_of, extHom_incl])
    fun x hx => by simp [extHom_of_notMem T _ hx]).symm

/-- The extension of an automorphism along `T`. -/
def ext (T : Fin k ↪o Fin g) :
    MulAut (FreeGroup (Fin k ⊕ Fin k)) →* MulAut (FreeGroup (Fin g ⊕ Fin g)) where
  toFun α := (extHom T α.toMonoidHom).toMulEquiv (extHom T α.symm.toMonoidHom)
    (by rw [← extHom_comp]; convert extHom_id T; ext; simp)
    (by rw [← extHom_comp]; convert extHom_id T; ext; simp)
  map_one' := MulEquiv.ext fun a => DFunLike.congr_fun (extHom_id T) a
  map_mul' α β := MulEquiv.ext fun a =>
    DFunLike.congr_fun (extHom_comp T α.toMonoidHom β.toMonoidHom) a

/-- The extension applied to an element. -/
theorem ext_apply (T : Fin k ↪o Fin g) (α : MulAut (FreeGroup (Fin k ⊕ Fin k)))
    (a : FreeGroup (Fin g ⊕ Fin g)) : ext T α a = extHom T α.toMonoidHom a := rfl

/-- The extension restricts to the automorphism on the chosen free factor. -/
theorem ext_incl (T : Fin k ↪o Fin g) (α : MulAut (FreeGroup (Fin k ⊕ Fin k)))
    (a : FreeGroup (Fin k ⊕ Fin k)) : ext T α (incl T a) = incl T (α a) :=
  extHom_incl T _ a

/-- The extension fixes the other handles. -/
theorem ext_of_notMem (T : Fin k ↪o Fin g) (α : MulAut (FreeGroup (Fin k ⊕ Fin k)))
    {x : Fin g ⊕ Fin g} (hx : Sum.elim id id x ∉ Set.range T) :
    ext T α (FreeGroup.of x) = FreeGroup.of x :=
  extHom_of_notMem T _ hx

/-- The extension is the only automorphism with these two properties. -/
theorem eq_ext (T : Fin k ↪o Fin g) {α : MulAut (FreeGroup (Fin k ⊕ Fin k))}
    {β : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (h₁ : ∀ y, β (inclGen T y) = incl T (α (FreeGroup.of y)))
    (h₂ : ∀ x, Sum.elim id id x ∉ Set.range T → β (FreeGroup.of x) = FreeGroup.of x) :
    β = ext T α :=
  MulEquiv.ext fun a => DFunLike.congr_fun (eq_extHom (φ := α.toMonoidHom)
    (ψ := β.toMonoidHom) T h₁ h₂) a

/-- How many of the chosen handles lie below `m`. -/
def countBelow (T : Fin k ↪o Fin g) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin k => (T i : ℕ) < m).card

/-- Below a chosen handle lie the handles chosen before it. -/
theorem countBelow_apply (T : Fin k ↪o Fin g) (i : Fin k) : countBelow T (T i) = i := by
  have : (Finset.univ.filter fun j : Fin k => (T j : ℕ) < T i) = Finset.Iio i := by
    ext j
    simp [Fin.val_fin_lt]
  rw [countBelow, this, Fin.card_Iio]

/-- All chosen handles lie below `g`. -/
theorem countBelow_self (T : Fin k ↪o Fin g) : countBelow T g = k := by
  simp [countBelow]

/-- The count does not grow at a handle that is passed over. -/
theorem countBelow_succ_of_notMem (T : Fin k ↪o Fin g) {m : Fin g} (h : m ∉ Set.range T) :
    countBelow T ((m : ℕ) + 1) = countBelow T m := by
  unfold countBelow
  congr 1
  ext j
  have : T j ≠ m := fun hj => h ⟨j, hj⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Nat.lt_succ_iff_lt_or_eq]
  exact or_iff_left fun e => this (Fin.ext e)

/-- The count grows by one at a chosen handle. -/
theorem countBelow_succ_apply (T : Fin k ↪o Fin g) (i : Fin k) :
    countBelow T ((T i : ℕ) + 1) = i + 1 := by
  have : (Finset.univ.filter fun j : Fin k => (T j : ℕ) < T i + 1) = Finset.Iic i := by
    ext j
    simp
  rw [countBelow, this, Fin.card_Iic]

/-- The product of the first handles is that of the chosen ones, then of those passed over. -/
theorem prefixWord_eq (T : Fin k ↪o Fin g) (m : ℕ) (hm : m ≤ g) :
    prefixWord g m = incl T (prefixWord k (countBelow T m)) * skip T m := by
  induction m with
  | zero => simp [prefixWord, countBelow]
  | succ m ih =>
    have hm' : m < g := hm
    rw [prefixWord, dif_pos hm', ih hm'.le]
    by_cases h : (⟨m, hm'⟩ : Fin g) ∈ Set.range T
    · obtain ⟨i, hi⟩ := h
      have hi' : (T i : ℕ) = m := congrArg Fin.val hi
      have h₁ : countBelow T m = i := by rw [← hi']; exact countBelow_apply T i
      have h₂ : countBelow T (m + 1) = i + 1 := by rw [← hi']; exact countBelow_succ_apply T i
      have h₃ : skip T (m + 1) = skip T m := skip_succ_of_mem T (m := ⟨m, hm'⟩) ⟨i, hi⟩
      rw [h₁, h₂, h₃, prefixWord, dif_pos i.isLt, map_mul, incl_comm, hi]
      group
    · rw [countBelow_succ_of_notMem T (m := ⟨m, hm'⟩) h,
        skip_succ_of_notMem T (m := ⟨m, hm'⟩) h, mul_assoc]

/-- The prefix product as a product over a list. -/
theorem prefixWord_eq_prod {m : ℕ} (hm : m ≤ g) :
    prefixWord g m = (List.ofFn fun i : Fin m => comm (Fin.castLE hm i)).prod := by
  induction m with
  | zero => simp [prefixWord]
  | succ m ih =>
    rw [prefixWord, dif_pos (show m < g from hm), ih (Nat.le_of_succ_le hm), List.ofFn_succ',
      List.prod_concat]
    rfl

/-- The product of all the handles is the surface word. -/
theorem prefixWord_self : prefixWord g g = surfaceRelator g := by
  simp [prefixWord_eq_prod le_rfl, surfaceRelator, commutatorElement_def]

/-- Extension keeps the surface word fixed. -/
theorem ext_mem_wordStabilizer (T : Fin k ↪o Fin g) {α : MulAut (FreeGroup (Fin k ⊕ Fin k))}
    (hα : α ∈ wordStabilizer k) : ext T α ∈ wordStabilizer g := by
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def] at hα ⊢
  rw [← prefixWord_self, prefixWord_eq T g le_rfl, countBelow_self, prefixWord_self, map_mul,
    ext_incl, hα, ext_apply, extHom_skip]

/-- The extension along chosen handles, between the stabilisers of the surface words. -/
def stabExt (T : Fin k ↪o Fin g) : wordStabilizer k →* wordStabilizer g :=
  ((ext T).comp (wordStabilizer k).subtype).codRestrict _ fun α => ext_mem_wordStabilizer T α.2

/-- The extension on an element of the stabiliser. -/
@[simp] theorem coe_stabExt (T : Fin k ↪o Fin g) (α : wordStabilizer k) :
    (stabExt T α : MulAut (FreeGroup (Fin g ⊕ Fin g))) = ext T α := rfl

/-- What the composite passes over is what `U` passes over inside `T`, then what `T` does. -/
theorem skip_trans (T : Fin k ↪o Fin g) (U : Fin l ↪o Fin k) (m : ℕ) (hm : m ≤ g) :
    skip (U.trans T) m = incl T (skip U (countBelow T m)) * skip T m := by
  induction m with
  | zero => simp [countBelow]
  | succ m ih =>
    have hm' : m < g := hm
    obtain ⟨x, rfl⟩ : ∃ x : Fin g, (x : ℕ) = m := ⟨⟨m, hm'⟩, rfl⟩
    by_cases h : x ∈ Set.range T
    · obtain ⟨i, rfl⟩ := h
      rw [countBelow_succ_apply, skip_succ_of_mem T ⟨i, rfl⟩]
      by_cases h' : i ∈ Set.range U
      · rw [skip_succ_of_mem (U.trans T) (by obtain ⟨j, rfl⟩ := h'; exact ⟨j, rfl⟩), ih hm'.le,
          countBelow_apply, skip_succ_of_mem U h']
      · rw [skip_succ_of_notMem (U.trans T) (fun ⟨j, hj⟩ => h' ⟨j, T.injective hj⟩), ih hm'.le,
          countBelow_apply, skip_succ_of_notMem U h', map_mul, incl_comm]
        group
    · rw [skip_succ_of_notMem (U.trans T) (fun ⟨j, hj⟩ => h ⟨U j, hj⟩), ih hm'.le,
        countBelow_succ_of_notMem T h, skip_succ_of_notMem T h, mul_assoc]

/-- The inclusions compose. -/
theorem incl_trans (T : Fin k ↪o Fin g) (U : Fin l ↪o Fin k) (a : FreeGroup (Fin l ⊕ Fin l)) :
    incl (U.trans T) a = incl T (incl U a) := by
  suffices incl (U.trans T) = (incl T).comp (incl U) from DFunLike.congr_fun this a
  refine FreeGroup.ext_hom _ _ fun y => ?_
  rcases y with i | i <;>
    simp only [MonoidHom.comp_apply, incl_of, inclGen, map_mul, map_inv, Sum.elim_inl,
      Sum.elim_inr, id_eq, Sum.map_inl, Sum.map_inr, RelEmbedding.trans_apply,
      skip_trans T U _ (T (U i)).isLt.le, countBelow_apply] <;>
    group

/-- Extension is functorial. -/
theorem ext_ext (T : Fin k ↪o Fin g) (U : Fin l ↪o Fin k)
    (α : MulAut (FreeGroup (Fin l ⊕ Fin l))) : ext T (ext U α) = ext (U.trans T) α := by
  refine eq_ext _ (fun y => ?_) (forall_gen T (fun y hy => ?_) fun x hx _ => ext_of_notMem T _ hx)
  · rw [← incl_of, incl_trans, ext_incl, ext_incl, incl_trans]
  · have hy' : Sum.elim id id y ∉ Set.range U := by
      rintro ⟨j, hj⟩
      exact hy ⟨j, by rcases y with i | i <;> simp_all⟩
    rw [ext_apply, extHom_of_map, MulEquiv.coe_toMonoidHom, ext_of_notMem U α hy', incl_of,
      inclGen]
    group

end StableMappingClass.Handles
