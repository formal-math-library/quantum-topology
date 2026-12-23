import Canon.Lemmas.Subfactor.BimoduleClasses
import Canon.Lemmas.Subfactor.EvenPartPowers

/-!
# Bimodules that are finitely generated on the left

A bimodule over algebras `A` and `B` over `k`, with `A` acting on the left and `B` on the right,
is finitely generated on the left when finitely many of its elements generate it under the left
action of `A`. The regular bimodule is so, and the class of these bimodules is closed under the
tensor product of bimodules, finite direct sums and images of bimodule maps, in particular direct
summands. Hence every direct summand of a finite direct sum
of tensor powers of a bimodule that is finitely generated on the left is finitely generated on
the left. The direct sum of infinitely many copies of a non-zero regular bimodule is not.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite
  ModuleCat.Algebra

universe w u

namespace Subfactor

section

variable {k : Type w} [CommRing k] {A B C : Type u} [Ring A] [Ring B] [Ring C] [Algebra k A]
  [Algebra k B] [Algebra k C]

/-- The elements of an `A`-`B`-bimodule `X` that a finite family `x` generates under the left
action of `A`: the sums of the elements `(a i ⊗ₜ 1) • x i` with `a i` in `A`. -/
def leftSpan {X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} {ι : Type} [Fintype ι] (x : ι → X) :
    AddSubmonoid X where
  carrier := {y | ∃ a : ι → A, y = ∑ i, (a i ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x i}
  zero_mem' := ⟨0, (Finset.sum_eq_zero fun i _ => by
    rw [Pi.zero_apply, TensorProduct.zero_tmul]
    exact zero_smul (A ⊗[k] Bᵐᵒᵖ) (x i)).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [TensorProduct.add_tmul, add_smul, Finset.sum_add_distrib]⟩

variable {X Y : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The left span of a family is stable under the left action of `A`. -/
theorem smul_mem_leftSpan {x : ι → X} (c : A) {y : X} (hy : y ∈ leftSpan x) :
    (c ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • y ∈ leftSpan x := by
  obtain ⟨a, rfl⟩ := hy
  refine ⟨fun i => c * a i, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The members of a family lie in its left span. -/
theorem self_mem_leftSpan (x : ι → X) (j : ι) : x j ∈ leftSpan x := by
  classical
  refine ⟨Pi.single j 1, ?_⟩
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, ← Algebra.TensorProduct.one_def, one_smul]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, TensorProduct.zero_tmul]
    exact zero_smul (A ⊗[k] Bᵐᵒᵖ) (x i)
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- A family whose members lie in the left span of another family has a smaller left span. -/
theorem leftSpan_le {x : ι → X} {z : κ → X} (h : ∀ i, x i ∈ leftSpan z) :
    leftSpan x ≤ leftSpan z := by
  rintro _ ⟨a, rfl⟩
  exact sum_mem fun i _ => smul_mem_leftSpan _ (h i)

/-- A map of bimodules carries the left span of a family into the left span of its image. -/
theorem map_mem_leftSpan (g : X ⟶ Y) {x : ι → X} {y : X} (hy : y ∈ leftSpan x) :
    g.hom y ∈ leftSpan fun i => g.hom (x i) := by
  obtain ⟨a, rfl⟩ := hy
  exact ⟨a, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _⟩

/-- An `A`-`B`-bimodule is finitely generated on the left when finitely many of its elements
generate it under the left action of `A`. -/
def IsLeftFinite (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X), ∀ y : X, y ∈ leftSpan x

/-- The regular bimodule is generated on the left by the unit of `A`. -/
theorem isLeftFinite_regularBimod : IsLeftFinite (regularBimod k A) := by
  refine ⟨Unit, inferInstance, fun _ => regularBimod.equiv k A 1, fun y => ?_⟩
  obtain ⟨c, rfl⟩ := (regularBimod.equiv k A).surjective y
  have h := smul_mem_leftSpan (k := k) c
    (self_mem_leftSpan (fun _ : Unit => regularBimod.equiv k A 1) ())
  rwa [regularBimod.smul_equiv, mul_one, MulOpposite.unop_one, mul_one] at h

/-- The tensor product over `B` of an `A`-`B`-bimodule and a `B`-`C`-bimodule that are finitely
generated on the left is finitely generated on the left, by the classes of the tensors of the
generators. -/
theorem isLeftFinite_bimodTensor {X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} (hX : IsLeftFinite X) (hY : IsLeftFinite Y) :
    IsLeftFinite (bimodTensor X Y) := by
  obtain ⟨ι, _, x, hx⟩ := hX
  obtain ⟨κ, _, y, hy⟩ := hY
  refine ⟨ι × κ, inferInstance, fun p => bimodTensor.tmul (x p.1) (y p.2), fun t => ?_⟩
  have h1 : ∀ (x' : X) (j : κ), bimodTensor.tmul x' (y j) ∈
      leftSpan fun p : ι × κ => bimodTensor.tmul (x p.1) (y p.2) := by
    intro x' j
    obtain ⟨a, rfl⟩ := hx x'
    have e : bimodTensor.tmul (∑ i, (a i ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x i) (y j) =
        ∑ i, (a i ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • bimodTensor.tmul (x i) (y j) := by
      rw [← bimodTensor.tmulₗ_apply, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (bimodTensor.left_smul_tmul _ _ _).symm
    rw [e]
    exact sum_mem fun i _ => smul_mem_leftSpan _
      (self_mem_leftSpan (fun p : ι × κ => bimodTensor.tmul (x p.1) (y p.2)) (i, j))
  induction t using bimodTensor.induction with
  | h x' y' =>
    obtain ⟨b, rfl⟩ := hy y'
    have e : bimodTensor.tmul x' (∑ j, (b j ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y j) =
        ∑ j, bimodTensor.tmul (((1 : A) ⊗ₜ[k] op (b j)) • x') (y j) := by
      rw [← bimodTensor.tmulₗ_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ => (bimodTensor.tmul_balanced _ _ _).symm
    rw [e]
    exact sum_mem fun j _ => h1 _ j
  | hadd s t hs ht => exact add_mem hs ht

/-- The image of a bimodule that is finitely generated on the left under a surjective map of
bimodules is finitely generated on the left. -/
theorem IsLeftFinite.of_surjective (g : X ⟶ Y) (hg : Function.Surjective g.hom)
    (hX : IsLeftFinite X) : IsLeftFinite Y := by
  obtain ⟨ι, _, x, hx⟩ := hX
  refine ⟨ι, inferInstance, fun i => g.hom (x i), fun y => ?_⟩
  obtain ⟨y, rfl⟩ := hg y
  exact map_mem_leftSpan g (hx y)

/-- A finite direct sum of bimodules that are finitely generated on the left is finitely generated
on the left, by the images of the generators of the summands. -/
theorem isLeftFinite_biproduct {J : Type} [Fintype J] (f : J → BimodCatB k A) [HasBiproduct f]
    (h : ∀ j, IsLeftFinite (f j).toModuleCat) :
    IsLeftFinite (⨁ f : BimodCatB k A).toModuleCat := by
  choose κ hκ x hx using h
  let ιh : ∀ j, (f j).toModuleCat ⟶ (⨁ f : BimodCatB k A).toModuleCat := fun j => biproduct.ι f j
  let πh : ∀ j, (⨁ f : BimodCatB k A).toModuleCat ⟶ (f j).toModuleCat := fun j => biproduct.π f j
  have htot' : ∑ j, πh j ≫ ιh j = 𝟙 (⨁ f : BimodCatB k A).toModuleCat := biproduct.total (f := f)
  refine ⟨Σ j, κ j, inferInstance, fun p => (ιh p.1).hom (x p.1 p.2), fun y => ?_⟩
  have htot : ∑ j, (ιh j).hom ((πh j).hom y) = y := by
    have h := congrArg (fun g : (⨁ f : BimodCatB k A).toModuleCat ⟶
      (⨁ f : BimodCatB k A).toModuleCat => g.hom y) htot'
    simpa [ModuleCat.hom_sum] using h
  rw [← htot]
  refine sum_mem fun j _ => ?_
  refine leftSpan_le (x := fun i => (ιh j).hom (x j i)) (fun i => ?_)
    (map_mem_leftSpan (ιh j) (hx j _))
  exact self_mem_leftSpan (fun p : Σ j, κ j => (ιh p.1).hom (x p.1 p.2)) ⟨j, i⟩

/-- The tensor powers of a bimodule that is finitely generated on the left are finitely generated
on the left. -/
theorem isLeftFinite_pow {G : BimodCatB k A} (hG : IsLeftFinite G.toModuleCat) (n : ℕ) :
    IsLeftFinite ((fun Y : BimodCatB k A => G ⊗ Y)^[n] (𝟙_ (BimodCatB k A))).toModuleCat := by
  induction n with
  | zero => exact isLeftFinite_regularBimod
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isLeftFinite_bimodTensor hG ih

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- Every direct summand of a finite direct sum of tensor powers of a bimodule that is finitely
generated on the left is finitely generated on the left. -/
theorem isLeftFinite_of_summandOfPowers {G X : BimodCatB k A}
    (hG : IsLeftFinite G.toModuleCat) (hX : SummandOfPowers G X) :
    IsLeftFinite X.toModuleCat := by
  obtain ⟨ι, _, a, ⟨r⟩⟩ := hX
  let rh : (⨁ fun i => (fun Y : BimodCatB k A => G ⊗ Y)^[a i] (𝟙_ (BimodCatB k A)) :
      BimodCatB k A).toModuleCat ⟶ X.toModuleCat := r.r
  let ih : X.toModuleCat ⟶ (⨁ fun i => (fun Y : BimodCatB k A => G ⊗ Y)^[a i]
      (𝟙_ (BimodCatB k A)) : BimodCatB k A).toModuleCat := r.i
  have hret : ih ≫ rh = 𝟙 X.toModuleCat := r.retract
  refine IsLeftFinite.of_surjective rh (fun y => ⟨ih.hom y, ?_⟩)
    (isLeftFinite_biproduct _ fun i => isLeftFinite_pow hG (a i))
  exact congrArg (fun g : X.toModuleCat ⟶ X.toModuleCat => g.hom y) hret

/-- The direct sum of countably many copies of a non-zero bimodule is not finitely generated on
the left: finitely many of its elements live on finitely many copies, and so does everything that
they generate. -/
theorem not_isLeftFinite_finsupp_of_ne_zero {Y : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} {y₀ : Y}
    (h₀ : y₀ ≠ 0) : ¬ IsLeftFinite (ModuleCat.of (A ⊗[k] Bᵐᵒᵖ) (ℕ →₀ Y)) := by
  rintro ⟨ι, _, x, hx⟩
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i, (x i : ℕ →₀ Y) n = 0 := by
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
      (Finset.univ.biUnion fun i => (x i : ℕ →₀ Y).support)
    refine ⟨n, fun i => ?_⟩
    by_contra h
    exact hn (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.2 h⟩)
  obtain ⟨a, ha⟩ := hx (Finsupp.single n y₀ : ℕ →₀ Y)
  have h := congrArg (fun v : ℕ →₀ Y => v n) ha
  simp only [Finsupp.single_eq_same, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, hn, smul_zero, Finset.sum_const_zero] at h
  exact h₀ h

/-- The direct sum of countably many copies of the regular bimodule of a non-zero algebra is not
finitely generated on the left. -/
theorem not_isLeftFinite_finsupp [Nontrivial A] :
    ¬ IsLeftFinite (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (ℕ →₀ regularBimod k A)) :=
  not_isLeftFinite_finsupp_of_ne_zero (y₀ := regularBimod.equiv k A 1) fun h =>
    one_ne_zero ((regularBimod.equiv k A).injective (h.trans (map_zero _).symm))

/-- The tensor product of the direct sum of countably many copies of the regular bimodule of `A`
with a non-zero `A`-`B`-bimodule `Y` is not finitely generated on the left: the coordinate maps to
`Y` vanish, all but finitely many of them, on each element, and none of them vanishes
everywhere. -/
theorem not_isLeftFinite_bimodTensor_finsupp {Y : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} {y₀ : Y}
    (h₀ : y₀ ≠ 0) :
    ¬ IsLeftFinite
      (bimodTensor (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (ℕ →₀ regularBimod k A)) Y) := by
  classical
  let R : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ) := ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (ℕ →₀ regularBimod k A)
  let φ : ℕ → (bimodTensor R Y ⟶ Y) := fun n =>
    bimodTensor.map (ModuleCat.ofHom (Finsupp.lapply n)) (𝟙 Y) ≫ bimodTensor.leftUnitorHom Y
  have hφ : ∀ (n : ℕ) (r : R) (y : Y), (φ n).hom (bimodTensor.tmul r y) =
      ((regularBimod.equiv k A).symm ((r : ℕ →₀ regularBimod k A) n) ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • y :=
    fun n r y => bimodTensor.leftUnitorHom_tmul Y _ y
  have hfin : ∀ t : bimodTensor R Y, {n | (φ n).hom t ≠ 0}.Finite := by
    intro t
    induction t using bimodTensor.induction with
    | h r y =>
      refine ((r : ℕ →₀ regularBimod k A).support.finite_toSet).subset fun n hn => ?_
      by_contra h
      refine hn ?_
      rw [hφ, Finsupp.notMem_support_iff.1 h, map_zero, TensorProduct.zero_tmul]
      exact zero_smul (A ⊗[k] Bᵐᵒᵖ) y
    | hadd s t hs ht =>
      refine (hs.union ht).subset fun n hn => ?_
      by_contra h
      rw [Set.mem_union, not_or] at h
      refine hn ?_
      rw [map_add, not_not.1 h.1, not_not.1 h.2, add_zero]
  rintro ⟨ι, _, x, hx⟩
  obtain ⟨n, hn⟩ := (Set.finite_iUnion fun i => hfin (x i)).exists_notMem
  have hx0 : ∀ i, (φ n).hom (x i) = 0 := fun i => by
    by_contra h
    exact hn (Set.mem_iUnion.2 ⟨i, h⟩)
  obtain ⟨a, ha⟩ := hx (bimodTensor.tmul
    (Finsupp.single n (regularBimod.equiv k A 1) : ℕ →₀ regularBimod k A) y₀)
  have h1 : (φ n).hom (bimodTensor.tmul
      (Finsupp.single n (regularBimod.equiv k A 1) : ℕ →₀ regularBimod k A) y₀) = y₀ := by
    have h : (Finsupp.single n (regularBimod.equiv k A 1) : ℕ →₀ regularBimod k A) n =
        regularBimod.equiv k A 1 := Finsupp.single_eq_same
    rw [hφ, h, AddEquiv.symm_apply_apply, ← Algebra.TensorProduct.one_def, one_smul]
  have h2 : (φ n).hom (∑ i, (a i ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hx0, smul_zero]
  exact h₀ (h1.symm.trans ((congrArg (φ n).hom ha).trans h2))

end

end Subfactor
