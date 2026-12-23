/-
Lemmas on threading polynomials along framed links.
-/
import Canon.Skein.Threading
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CableClass
import Canon.Lemmas.Skein.ThreadSum
import Canon.Lemmas.Skein.ModuleLift

/-!
# Threading polynomials along framed links: first properties

Lemmas about `Skein.threadFamily`.

## Main results

* `Skein.thread_eq_threadSum`: threading is the sum `Skein.threadSum` of the classes of cables.
* `Skein.thread_X_pow`, `Skein.thread_monomial`, `Skein.thread_X`, `Skein.thread_one`,
  `Skein.thread_C`: threading monomials; threading `X` gives the class of the link and threading `1` the class of the empty
  link.
* `Skein.thread_update_add`, `Skein.thread_update_smul`: threading is additive and homogeneous in
  the polynomial of each component.
* `Skein.thread_knot`, `Skein.thread_knot_eq_sum_range`, `Skein.thread_knot_add`,
  `Skein.thread_knot_smul`, `Skein.thread_knot_sub`, `Skein.thread_knot_X_pow`,
  `Skein.thread_knot_C`: threading a polynomial along a knot.
* `Skein.emptyIndicator_thread`: for `A ^ 4 = -1`, the coefficient of the empty link in a
  threading is the product of the constant terms.
* `Skein.exists_equiv_thread_eq`, `Skein.thread_const_eq_of_bandSet_eq`: threading does not
  depend on the parametrisation of the bands of the framed link.
* `Skein.thread_stack`, `Skein.thread_const_stack`: in a thickened surface, threading along the
  stack of two families of bands is the product of the threadings.
* `Skein.map_mul_of_map_mk_eq_thread`, `Skein.map_one_of_map_mk_eq_thread`: a linear map between
  skein algebras which sends the class of every framed link to the threading of one polynomial
  along it is multiplicative, and it preserves the unit.
-/

open scoped Manifold ContDiff
open Polynomial

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-- Threading is the sum `threadSum` applied to the classes of the parallel cables. -/
theorem thread_eq_threadSum [T2Space M] {n : ℕ} (P : Fin n → R[X]) (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A P b = threadSum P fun k => SkeinModule.mk o R A (cable I b k) :=
  rfl

/-- Threading the monomials `c i • X ^ k i` gives the class of the cable with multiplicities `k`,
multiplied by the product of the `c i`. -/
theorem thread_monomial [T2Space M] {n : ℕ} (k : Fin n → ℕ) (c : Fin n → R)
    (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A (fun i => monomial (k i) (c i)) b =
      (∏ i, c i) • SkeinModule.mk o R A (cable I b k) :=
  threadSum_monomial k c _

/-- Threading the powers `X ^ k i` gives the class of the cable with multiplicities `k`. -/
theorem thread_X_pow [T2Space M] {n : ℕ} (k : Fin n → ℕ) (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A (fun i => (X : R[X]) ^ k i) b = SkeinModule.mk o R A (cable I b k) :=
  threadSum_X_pow k _

/-- Threading `X` along every component of a framed link gives the class of the link. -/
theorem thread_X [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (L : FramedLink I M)
    (hL : (L : Set M) = bandSet b) :
    threadFamily o A (fun _ => (X : R[X])) b = SkeinModule.mk o R A L := by
  rw [thread_eq_threadSum, threadSum_X, ← cable_one hb L hL]
  rfl

/-- Threading the constant polynomial `1` along every component gives the class of the empty
link. -/
theorem thread_one [T2Space M] {n : ℕ} (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A (fun _ => (1 : R[X])) b = SkeinModule.mk o R A ∅ := by
  rw [thread_eq_threadSum, threadSum_one, ← cable_zero (I := I) b]
  rfl

/-- Threading constant polynomials `c i` gives the class of the empty link multiplied by the
product of the `c i`. -/
theorem thread_C [T2Space M] {n : ℕ} (c : Fin n → R) (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A (fun i => Polynomial.C (c i)) b = (∏ i, c i) • SkeinModule.mk o R A ∅ := by
  have h := thread_monomial o A (fun _ : Fin n => 0) c b
  rw [cable_zero] at h
  rw [← h]
  simp only [monomial_zero_left]

/-- Threading is additive in the polynomial of each component. -/
theorem thread_update_add [T2Space M] {n : ℕ} (P : Fin n → R[X]) (i : Fin n) (p q : R[X])
    (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A (Function.update P i (p + q)) b =
      threadFamily o A (Function.update P i p) b + threadFamily o A (Function.update P i q) b :=
  threadSum_update_add P i p q _

/-- Threading is homogeneous in the polynomial of each component. -/
theorem thread_update_smul [T2Space M] {n : ℕ} (P : Fin n → R[X]) (i : Fin n) (c : R) (p : R[X])
    (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A (Function.update P i (c • p)) b = c • threadFamily o A (Function.update P i p) b :=
  threadSum_update_smul P i c p _

/-- Threading vanishes as soon as one of the polynomials is zero. -/
theorem thread_eq_zero [T2Space M] {n : ℕ} (P : Fin n → R[X]) (b : Fin n → ℝ × ℝ → M) {i : Fin n}
    (hi : P i = 0) : threadFamily o A P b = 0 :=
  threadSum_eq_zero P _ hi

/-- Threading along the link with no components gives the class of the empty link. -/
theorem thread_fin_zero [T2Space M] (P : Fin 0 → R[X]) (b : Fin 0 → ℝ × ℝ → M) :
    threadFamily o A P b = SkeinModule.mk o R A ∅ := by
  have hP : P = fun _ => (1 : R[X]) := funext fun i => i.elim0
  rw [hP, thread_one]

/-- Threading a polynomial `p` along a knot with band `β`: the coefficient of `X ^ j` in `p`
multiplies the class of `j` parallel copies of the knot. -/
theorem thread_knot [T2Space M] (p : R[X]) (β : ℝ × ℝ → M) :
    threadFamily o A (fun _ : Fin 1 => p) (fun _ => β) =
      p.sum fun j a => a • SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => j) :=
  threadSum_unique _ _

/-- Threading a polynomial `p` of degree less than `d` along a knot with band `β`, as a sum over
the first `d` exponents. -/
theorem thread_knot_eq_sum_range [T2Space M] (p : R[X]) (β : ℝ × ℝ → M) (d : ℕ)
    (hd : p.natDegree < d) :
    threadFamily o A (fun _ : Fin 1 => p) (fun _ => β) =
      ∑ j ∈ Finset.range d,
        p.coeff j • SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => j) := by
  rw [thread_knot]
  exact Polynomial.sum_over_range' p
    (f := fun j a => a • SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => j))
    (fun j => zero_smul R _) d hd

/-- Threading along a knot is additive in the polynomial. -/
theorem thread_knot_add [T2Space M] (p q : R[X]) (β : ℝ × ℝ → M) :
    threadFamily o A (fun _ : Fin 1 => p + q) (fun _ => β) =
      threadFamily o A (fun _ : Fin 1 => p) (fun _ => β) +
        threadFamily o A (fun _ : Fin 1 => q) fun _ => β := by
  simp only [thread_knot]
  exact Polynomial.sum_add_index p q
    (fun j a => a • SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => j))
    (fun j => zero_smul R _) fun j a b => add_smul a b _

/-- Threading along a knot is homogeneous in the polynomial. -/
theorem thread_knot_smul [T2Space M] (c : R) (p : R[X]) (β : ℝ × ℝ → M) :
    threadFamily o A (fun _ : Fin 1 => c • p) (fun _ => β) =
      c • threadFamily o A (fun _ : Fin 1 => p) fun _ => β := by
  have h : ∀ q : R[X], (fun _ : Fin 1 => q) = Function.update (fun _ => 0) 0 q := by
    intro q
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  rw [h (c • p), h p]
  exact thread_update_smul o A _ 0 c p _

/-- Threading along a knot turns differences of polynomials into differences. -/
theorem thread_knot_sub [T2Space M] (p q : R[X]) (β : ℝ × ℝ → M) :
    threadFamily o A (fun _ : Fin 1 => p - q) (fun _ => β) =
      threadFamily o A (fun _ : Fin 1 => p) (fun _ => β) -
        threadFamily o A (fun _ : Fin 1 => q) fun _ => β := by
  have h : p - q = p + (-1 : R) • q := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, thread_knot_add, thread_knot_smul, neg_one_smul, sub_eq_add_neg]

/-- Threading `X ^ j` along a knot gives the class of `j` parallel copies of the knot. -/
theorem thread_knot_X_pow [T2Space M] (j : ℕ) (β : ℝ × ℝ → M) :
    threadFamily o A (fun _ : Fin 1 => (X : R[X]) ^ j) (fun _ => β) =
      SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => j) :=
  thread_X_pow o A (fun _ : Fin 1 => j) _

/-- Threading a constant polynomial along a knot gives that multiple of the class of the empty
link. -/
theorem thread_knot_C [T2Space M] (c : R) (β : ℝ × ℝ → M) :
    threadFamily o A (fun _ : Fin 1 => Polynomial.C c) (fun _ => β) = c • SkeinModule.mk o R A ∅ := by
  have h := thread_monomial o A (fun _ : Fin 1 => 0) (fun _ => c) fun _ => β
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, cable_zero] at h
  rw [← h]
  simp only [monomial_zero_left]

/-- A linear map applied to a threading. -/
theorem map_thread [T2Space M] {N : Type*} [AddCommGroup N] [Module R N]
    (f : SkeinModule o R A →ₗ[R] N)
    {n : ℕ} (P : Fin n → R[X]) (b : Fin n → ℝ × ℝ → M) :
    f (threadFamily o A P b) = threadSum P fun k => f (SkeinModule.mk o R A (cable I b k)) :=
  map_threadSum f P _

/-- For `A ^ 4 = -1`, the coefficient of the empty link in the threading of polynomials along a
family of bands is the product of their constant terms. -/
theorem emptyIndicator_thread [T2Space M] (hA : (A : R) ^ 4 = -1) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (P : Fin n → R[X]) :
    SkeinModule.emptyIndicator o R A hA (threadFamily o A P b) = ∏ i, (P i).coeff 0 :=
  SkeinModule.emptyIndicator_threadSum_cable o R A hA hb P

/-- **Threading depends only on the framed link.**  If two families of bands in a Hausdorff
manifold sweep out the same set, there is a bijection between their bands, matching the bands
which are the same subsets, such that threading polynomials along the second family is threading
the matching polynomials along the first. -/
theorem exists_equiv_thread_eq [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') :
    ∃ e : Fin n ≃ Fin n', (∀ i, band b i = band b' (e i)) ∧
      ∀ P : Fin n' → R[X], threadFamily o A P b' = threadFamily o A (fun i => P (e i)) b :=
  exists_equiv_threadSum_mk_cable_eq o A hb hb' h

/-- If two families of bands in a Hausdorff manifold sweep out the same set, threading one
polynomial along all the bands of either family gives the same element of the skein module. -/
theorem thread_const_eq_of_bandSet_eq [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') (p : R[X]) :
    threadFamily o A (fun _ => p) b' = threadFamily o A (fun _ => p) b := by
  obtain ⟨e, -, he⟩ := exists_equiv_thread_eq o A hb hb' h
  exact he fun _ => p

/-! ### Threading along a stack in a thickened surface -/

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) {R : Type*} [CommRing R] (A : Rˣ)

/-- **Threading along a stack is the product of the threadings.**  For two families of bands in
a thickened surface, threading polynomials `P i` along the first family pushed up and `Q j` along
the second pushed down gives the product, in the skein algebra, of the threading of the `P i`
along the first family and the threading of the `Q j` along the second. -/
theorem thread_stack [T2Space F] {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b')
    (P : Fin n → R[X]) (Q : Fin n' → R[X]) :
    threadFamily (thickenedOrientation o) A (Fin.append P Q)
        (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
          fun i p => ((b' i p).1, Height.down (b' i p).2)) =
      threadFamily (thickenedOrientation o) A P b * threadFamily (thickenedOrientation o) A Q b' :=
  threadSum_mk_cable_stack o A hb hb' P Q

/-- Threading one polynomial along all the bands of a stack of two families of bands in a
thickened surface gives the product of its threadings along the two families. -/
theorem thread_const_stack [T2Space F] {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b')
    (p : R[X]) :
    threadFamily (thickenedOrientation o) A (fun _ => p)
        (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
          fun i p => ((b' i p).1, Height.down (b' i p).2)) =
      threadFamily (thickenedOrientation o) A (fun _ => p) b *
        threadFamily (thickenedOrientation o) A (fun _ => p) b' := by
  rw [← thread_stack o A hb hb']
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]
  | right j => rw [Fin.append_right]

variable {o} {ε ζ : Rˣ}

/-- **Threading one polynomial along every link is multiplicative.**  Let `f` be a linear map
from the skein algebra of a surface at the parameter `ε` to its skein algebra at the parameter
`ζ` which sends the class of every framed link to the threading of the polynomial `p` along all
its components, for every parametrisation of its bands.  Then `f` respects the products. -/
theorem map_mul_of_map_mk_eq_thread [T2Space F] (p : R[X])
    (f : SkeinModule (thickenedOrientation o) R ε →ₗ[R] SkeinModule (thickenedOrientation o) R ζ)
    (hf : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
      IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b → (L : Set (F × ℝ)) = bandSet b →
        f (SkeinModule.mk (thickenedOrientation o) R ε L) =
          threadFamily (thickenedOrientation o) ζ (fun _ => p) b)
    (x y : SkeinModule (thickenedOrientation o) R ε) : f (x * y) = f x * f y := by
  refine SkeinModule.induction_on _ _ _ (p := fun x => f (x * y) = f x * f y) x (fun L₁ => ?_)
    (fun x₁ x₂ h₁ h₂ => ?_) fun r x₁ h₁ => ?_
  · refine SkeinModule.induction_on _ _ _ (p := fun y =>
      f (SkeinModule.mk (thickenedOrientation o) R ε L₁ * y) =
        f (SkeinModule.mk (thickenedOrientation o) R ε L₁) * f y) y (fun L₂ => ?_)
      (fun y₁ y₂ h₁ h₂ => ?_) fun r y₁ h₁ => ?_
    · obtain ⟨n, b, hb, hL₁⟩ := L₁.exists_bands
      obtain ⟨n', b', hb', hL₂⟩ := L₂.exists_bands
      have hst : ((L₁.stack L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
          bandSet (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
            fun i p => ((b' i p).1, Height.down (b' i p).2)) := by
        rw [bandSet_stack, FramedLink.coe_stack]
        exact congrArg₂ _ (congrArg _ hL₁) (congrArg _ hL₂)
      rw [SkeinAlgebra.mk_mul_mk, hf _ _ _ (hb.stack hb') hst, hf _ b L₁ hb hL₁,
        hf _ b' L₂ hb' hL₂, thread_const_stack o ζ hb hb']
    · rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
    · rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, h₁]
  · rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
  · rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, h₁]

/-- A linear map between skein algebras of a surface which sends the class of every framed link
to the threading of one polynomial along all its components preserves the unit: the empty link
has no component. -/
theorem map_one_of_map_mk_eq_thread [T2Space F] (p : R[X])
    (f : SkeinModule (thickenedOrientation o) R ε →ₗ[R] SkeinModule (thickenedOrientation o) R ζ)
    (hf : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
      IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b → (L : Set (F × ℝ)) = bandSet b →
        f (SkeinModule.mk (thickenedOrientation o) R ε L) =
          threadFamily (thickenedOrientation o) ζ (fun _ => p) b) :
    f 1 = 1 := by
  have hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → F × ℝ)) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hS : ((∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
      bandSet fun i : Fin 0 => (i.elim0 : ℝ × ℝ → F × ℝ) := by
    ext x
    simp only [FramedLink.coe_empty, Set.mem_empty_iff_false, bandSet, Set.mem_ofPred_eq, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0
  rw [SkeinAlgebra.one_def, hf 0 _ ∅ hb hS, thread_fin_zero, SkeinAlgebra.one_def]

end Stack

end Skein
