import Canon.Published5.GradedSymbol
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The associated graded space of a tensor square

## Main results

* `Published5.gradedTensor_bijective`: the associated graded space of `A ⊗ A` is the tensor square
  of the associated graded space of `A`, for a filtration of a vector space `A` of either direction.
* `Published5.IsTensorSymbol.unique`: an element of `A ⊗ A` has only one class in the tensor square
  of the associated graded space.
* `Published5.eq_zero_of_map_leadingPart`: an element of the tensor square of the associated graded
  space is determined by its images in the products `A / nextStep F p ⊗ A / nextStep F q`.
-/

noncomputable section

open TensorProduct

universe u v

namespace Published5

section Separation

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} {W : ι → Type*}
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] {U : Type*} [AddCommGroup U] [Module K U]

/-- Linear maps that together separate the vectors of a space `V` still do so after a tensor product
with a further space on the right. -/
theorem eq_zero_of_forall_rTensor (f : ∀ i, V →ₗ[K] W i) (hf : ∀ v, (∀ i, f i v = 0) → v = 0)
    (z : V ⊗[K] U) (hz : ∀ i, (f i).rTensor U z = 0) : z = 0 := by
  obtain ⟨⟨κ, b⟩⟩ := Module.Free.exists_basis (R := K) (M := U)
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right (M := V) b z
  have hc : c = 0 := by
    ext k
    refine hf _ fun i => ?_
    have h := TensorProduct.sum_tmul_basis_right_eq_zero b (c.mapRange (f i) (map_zero _)) (by
      rw [Finsupp.sum_mapRange_index (by simp), ← hz i, Finsupp.sum, Finsupp.sum, map_sum]
      rfl)
    simpa using DFunLike.congr_fun h k
  rw [hc, Finsupp.sum_zero_index]

/-- Linear maps that together separate the vectors of a space `V` still do so after a tensor product
with a further space on the left. -/
theorem eq_zero_of_forall_lTensor (f : ∀ i, V →ₗ[K] W i) (hf : ∀ v, (∀ i, f i v = 0) → v = 0)
    (z : U ⊗[K] V) (hz : ∀ i, (f i).lTensor U z = 0) : z = 0 := by
  refine (TensorProduct.comm K U V).injective ?_
  rw [map_zero]
  refine eq_zero_of_forall_rTensor f hf _ fun i => ?_
  rw [← LinearMap.comm_comp_lTensor_comp_comm_eq]
  simp [hz i]

end Separation

variable {K : Type u} {A : Type v} [Field K] [AddCommGroup A] [Module K A]
  (F : VectorSpaceFiltration K A)

/-- The `n`-th factor of a filtration lies in the quotient of the whole space by the subspace that
the factor divides out. -/
def factorInclusion (n : ℕ) : F.gr n →ₗ[K] A ⧸ nextStep F n :=
  liftFactor F n ((nextStep F n).mkQ ∘ₗ (step F n).subtype)
    fun _ ha => (Submodule.Quotient.mk_eq_zero _).2 ha

theorem factorInclusion_toFactor (n : ℕ) (a : step F n) :
    factorInclusion F n (toFactor F n a) = (nextStep F n).mkQ a :=
  liftFactor_toFactor ..

theorem factorInclusion_injective (n : ℕ) : Function.Injective (factorInclusion F n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := toFactor_surjective F n x
  rw [factorInclusion_toFactor] at hx
  exact (toFactor_eq_zero_iff _ _ _).2 ((Submodule.Quotient.mk_eq_zero _).1 hx)

/-- The part of degree `n` of an element of the associated graded space, as a class in the quotient
of the whole space by the subspace that the `n`-th factor divides out. -/
def leadingPart (n : ℕ) : F.AssocGraded →ₗ[K] A ⧸ nextStep F n :=
  factorInclusion F n ∘ₗ DirectSum.component K ℕ F.gr n

theorem leadingPart_symbol (n : ℕ) (a : step F n) :
    leadingPart F n (symbol F n a) = (nextStep F n).mkQ a := by
  rw [leadingPart, symbol, LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.component.lof_self,
    factorInclusion_toFactor]

theorem leadingPart_symbol_of_ne {m n : ℕ} (h : m ≠ n) (a : step F m) :
    leadingPart F n (symbol F m a) = 0 := by
  rw [leadingPart, symbol, LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.component.of,
    dif_neg h, map_zero]

theorem eq_zero_of_leadingPart (x : F.AssocGraded) (hx : ∀ n, leadingPart F n x = 0) : x = 0 :=
  DirectSum.ext_component K fun n => by
    rw [map_zero]
    exact (injective_iff_map_eq_zero _).1 (factorInclusion_injective F n) _ (hx n)

theorem eq_zero_of_map_leadingPart (z : F.AssocGraded ⊗[K] F.AssocGraded)
    (hz : ∀ p q, TensorProduct.map (leadingPart F p) (leadingPart F q) z = 0) : z = 0 :=
  eq_zero_of_forall_rTensor (leadingPart F) (eq_zero_of_leadingPart F) z fun p =>
    eq_zero_of_forall_lTensor (leadingPart F) (eq_zero_of_leadingPart F) _ fun q => by
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]
      exact hz p q

/-- Of two pairs of indices with the same sum, the first gives a smaller subspace in one of the two
places. -/
theorem step_le_nextStep_or {i j p q : ℕ} (h : i + j = p + q) (hip : i ≠ p) :
    step F i ≤ nextStep F p ∨ step F j ≤ nextStep F q := by
  cases F with
  | decreasing F =>
    rcases lt_or_gt_of_ne hip with h' | h'
    · exact Or.inr (F.antitone (by omega : q + 1 ≤ j))
    · exact Or.inl (F.antitone (by omega : p + 1 ≤ i))
  | increasing F =>
    rcases lt_or_gt_of_ne hip with h' | h'
    · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      exact Or.inl (F.monotone (by omega : i ≤ p))
    · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      exact Or.inr (F.monotone (by omega : j ≤ q))

/-- What the factor of index `p + q` of `A ⊗ A` divides out has the image zero in the tensor product
of the quotients of `A` for the indices `p` and `q`. -/
theorem map_mkQ_eq_zero (p q : ℕ) {x : A ⊗[K] A} (hx : x ∈ nextStep (tensorSquare F) (p + q)) :
    TensorProduct.map (nextStep F p).mkQ (nextStep F q).mkQ x = 0 := by
  have key : ∀ i j : ℕ, (step F i ≤ nextStep F p ∨ step F j ≤ nextStep F q) →
      Submodule.map₂ (TensorProduct.mk K A A) (step F i) (step F j) ≤
        LinearMap.ker (TensorProduct.map (nextStep F p).mkQ (nextStep F q).mkQ) := by
    intro i j h
    refine Submodule.map₂_le.2 fun a ha b hb => ?_
    rcases h with h | h
    · simp [(Submodule.Quotient.mk_eq_zero _).2 (h ha)]
    · simp [(Submodule.Quotient.mk_eq_zero _).2 (h hb)]
  refine (?_ : nextStep (tensorSquare F) (p + q) ≤ LinearMap.ker _) hx
  cases F with
  | decreasing F =>
    refine iSup₂_le fun ij hij => key _ _ ?_
    rcases le_or_gt (p + 1) ij.1 with h | h
    · exact Or.inl (F.antitone h)
    · exact Or.inr (F.antitone (by omega : q + 1 ≤ ij.2))
  | increasing F =>
    cases hn : p + q with
    | zero => exact bot_le
    | succ n =>
      refine iSup₂_le fun ij hij => key _ _ ?_
      rcases lt_or_ge ij.1 p with h | h
      · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        exact Or.inl (F.monotone (by omega : ij.1 ≤ p))
      · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        exact Or.inr (F.monotone (by omega : ij.2 ≤ q))

/-- The part of bidegree `(p, q)` of an element of the associated graded space of `A ⊗ A`. -/
def leadingSquare (p q : ℕ) :
    (tensorSquare F).AssocGraded →ₗ[K] (A ⧸ nextStep F p) ⊗[K] (A ⧸ nextStep F q) :=
  liftFactor (tensorSquare F) (p + q) (TensorProduct.map (nextStep F p).mkQ (nextStep F q).mkQ ∘ₗ
    (step (tensorSquare F) (p + q)).subtype) (fun _ hx => map_mkQ_eq_zero F p q hx) ∘ₗ
      DirectSum.component K ℕ (tensorSquare F).gr (p + q)

theorem leadingSquare_symbol {n p q : ℕ} (h : n = p + q) (x : step (tensorSquare F) n) :
    leadingSquare F p q (symbol (tensorSquare F) n x) =
      TensorProduct.map (nextStep F p).mkQ (nextStep F q).mkQ x := by
  subst h
  rw [leadingSquare, symbol, LinearMap.comp_apply, LinearMap.comp_apply,
    DirectSum.component.lof_self, liftFactor_toFactor]
  rfl

theorem leadingSquare_symbol_of_ne {n p q : ℕ} (h : n ≠ p + q) (x : step (tensorSquare F) n) :
    leadingSquare F p q (symbol (tensorSquare F) n x) = 0 := by
  rw [leadingSquare, symbol, LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.component.of,
    dif_neg h, map_zero]

theorem leadingSquare_comp_gradedTensor (p q : ℕ) :
    leadingSquare F p q ∘ₗ gradedTensor F =
      TensorProduct.map (leadingPart F p) (leadingPart F q) := by
  refine TensorProduct.ext (hom_ext_symbol F fun i a => hom_ext_symbol F fun j b => ?_)
  change leadingSquare F p q (gradedTensor F (symbol F i a ⊗ₜ symbol F j b)) =
    TensorProduct.map (leadingPart F p) (leadingPart F q) (symbol F i a ⊗ₜ symbol F j b)
  rw [gradedTensor_symbol, TensorProduct.map_tmul]
  rcases eq_or_ne (i + j) (p + q) with h | h
  · rw [leadingSquare_symbol F h, TensorProduct.map_tmul]
    rcases eq_or_ne i p with rfl | hi
    · obtain rfl : j = q := by omega
      rw [leadingPart_symbol, leadingPart_symbol]
    · rw [leadingPart_symbol_of_ne F hi, zero_tmul]
      rcases step_le_nextStep_or F h hi with h' | h'
      · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (h' a.2), zero_tmul]
      · rw [Submodule.mkQ_apply (nextStep F q), (Submodule.Quotient.mk_eq_zero _).2 (h' b.2),
          tmul_zero]
  · rw [leadingSquare_symbol_of_ne F h]
    rcases eq_or_ne i p with rfl | hi
    · rw [leadingPart_symbol_of_ne F (m := j) (n := q) (by omega), tmul_zero]
    · rw [leadingPart_symbol_of_ne F hi, zero_tmul]

/-- **The associated graded space of `A ⊗ A`** is the tensor square of the associated graded space
of `A`. -/
theorem gradedTensor_bijective : Function.Bijective (gradedTensor F) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun x => ?_⟩
  · refine eq_zero_of_map_leadingPart F z fun p q => ?_
    rw [← leadingSquare_comp_gradedTensor, LinearMap.comp_apply, hz, map_zero]
  · induction x using symbol_induction with
    | zero => exact ⟨0, map_zero _⟩
    | symbol n x =>
      have h : step (tensorSquare F) n ≤ ((LinearMap.range (gradedTensor F)).comap
          (symbol (tensorSquare F) n)).map (step (tensorSquare F) n).subtype := by
        conv_lhs => rw [step_tensorSquare]
        refine iSup₂_le fun pq hpq => Submodule.map₂_le.2 fun a ha b hb => ?_
        obtain ⟨p, q⟩ := pq
        obtain rfl : p + q = n := hpq
        exact ⟨⟨a ⊗ₜ b, tmul_mem_step F ha hb⟩, ⟨_, gradedTensor_symbol F p q ⟨a, ha⟩ ⟨b, hb⟩⟩, rfl⟩
      obtain ⟨y, hy, hyx⟩ := h x.2
      obtain rfl : y = x := Subtype.ext hyx
      exact hy
    | add x y hx hy =>
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      exact ⟨z + w, map_add _ _ _⟩

section TensorSymbol

/-- The element `z` of the tensor square of the associated graded space is the class in degree `n`
of the element `x` of `A ⊗ A`. -/
def IsTensorSymbol (n : ℕ) (x : A ⊗[K] A) (z : F.AssocGraded ⊗[K] F.AssocGraded) : Prop :=
  ∃ hx : x ∈ step (tensorSquare F) n, gradedTensor F z = symbol (tensorSquare F) n ⟨x, hx⟩

variable {F}

theorem symbol_congr {m n : ℕ} (h : m = n) {a b : A} (hab : a = b) (ha : a ∈ step F m)
    (hb : b ∈ step F n) : symbol F m ⟨a, ha⟩ = symbol F n ⟨b, hb⟩ := by
  subst h hab
  rfl

/-- What holds for sums and for pure tensors of total degree `n` holds for every element of degree
`n` of `A ⊗ A`. -/
theorem tensorAntidiagonal_induction {𝒜 : ℕ → Submodule K A} {n : ℕ}
    {P : A ⊗[K] A → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (tmul : ∀ p q, p + q = n → ∀ a ∈ 𝒜 p, ∀ b ∈ 𝒜 q, P (a ⊗ₜ b)) {x : A ⊗[K] A}
    (hx : x ∈ Submodule.tensorAntidiagonal 𝒜 n) : P x := by
  let S : AddSubmonoid (A ⊗[K] A) :=
    { carrier := {x | P x}
      zero_mem' := zero
      add_mem' := fun hx hy => add _ _ hx hy }
  refine Submodule.iSup_induction _ (motive := (· ∈ S)) hx (fun pq y hy => ?_) S.zero_mem
    fun _ _ => S.add_mem
  refine Submodule.iSup_induction _ (motive := (· ∈ S)) hy (fun hpq y hy => ?_) S.zero_mem
    fun _ _ => S.add_mem
  refine Submodule.iSup_induction _ (motive := (· ∈ S)) hy (fun a y hy => ?_) S.zero_mem
    fun _ _ => S.add_mem
  obtain ⟨b, hb, rfl⟩ := hy
  exact tmul pq.1 pq.2 hpq a a.2 b hb

theorem isTensorSymbol_zero (n : ℕ) : IsTensorSymbol F n 0 0 :=
  ⟨zero_mem _, (map_zero _).trans (map_zero (symbol (tensorSquare F) n)).symm⟩

theorem isTensorSymbol_tmul {n p q : ℕ} (h : p + q = n) (a : step F p) (b : step F q) :
    IsTensorSymbol F n (a.1 ⊗ₜ b.1) (symbol F p a ⊗ₜ symbol F q b) := by
  subst h
  exact ⟨tmul_mem_step F a.2 b.2, gradedTensor_symbol F p q a b⟩

namespace IsTensorSymbol

variable {m n : ℕ} {x y : A ⊗[K] A} {z w : F.AssocGraded ⊗[K] F.AssocGraded}

theorem add (hx : IsTensorSymbol F n x z) (hy : IsTensorSymbol F n y w) :
    IsTensorSymbol F n (x + y) (z + w) := by
  obtain ⟨hx, hz⟩ := hx
  obtain ⟨hy, hw⟩ := hy
  refine ⟨add_mem hx hy, ?_⟩
  rw [map_add, hz, hw]
  exact (map_add (symbol (tensorSquare F) n) ⟨x, hx⟩ ⟨y, hy⟩).symm

theorem unique (hz : IsTensorSymbol F n x z) (hw : IsTensorSymbol F n x w) : z = w := by
  obtain ⟨_, hz⟩ := hz
  obtain ⟨_, hw⟩ := hw
  exact (gradedTensor_bijective F).1 (hz.trans hw.symm)

theorem induction {P : A ⊗[K] A → F.AssocGraded ⊗[K] F.AssocGraded → Prop}
    (h : IsTensorSymbol F n x z) (h0 : P 0 0) (ha : ∀ x y z w, P x z → P y w → P (x + y) (z + w))
    (ht : ∀ p q (_ : p + q = n) (a : step F p) (b : step F q),
      P (a.1 ⊗ₜ b.1) (symbol F p a ⊗ₜ symbol F q b)) : P x z := by
  obtain ⟨w, hw, hP⟩ : ∃ w, IsTensorSymbol F n x w ∧ P x w := by
    refine tensorAntidiagonal_induction (P := fun x => ∃ w, IsTensorSymbol F n x w ∧ P x w)
      ⟨0, isTensorSymbol_zero n, h0⟩ ?_ ?_ (step_tensorSquare F ▸ h.1)
    · rintro x y ⟨z, hz, hP⟩ ⟨w, hw, hQ⟩
      exact ⟨z + w, hz.add hw, ha _ _ _ _ hP hQ⟩
    · exact fun p q h a hp b hq =>
        ⟨_, isTensorSymbol_tmul h ⟨a, hp⟩ ⟨b, hq⟩, ht p q h ⟨a, hp⟩ ⟨b, hq⟩⟩
  rwa [hw.unique h] at hP

end IsTensorSymbol

end TensorSymbol

end Published5
