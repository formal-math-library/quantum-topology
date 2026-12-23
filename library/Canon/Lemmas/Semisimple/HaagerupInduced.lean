import Canon.Lemmas.Semisimple.HaagerupTable

/-!
# The four induced objects of the Haagerup fusion rules

Let `K` be a Frobenius class of a monoidal category `C` with generator `G`, and let `G`, `S`,
`Y` satisfy the Haagerup fusion rules, `S ≇ 𝟙`. Let `I : C ⥤ D` ("induction", `X ↦ M ⊗_N X`)
and `T : D ⥤ D` ("tensoring with `G` on the right") be as in `IsInduction`: `T` preserves
direct sums, `T (I X) ≅ I (X ⊗ G)`, and `⟨I X, I Z⟩ = ⟨X, G ⊗ Z⟩` on `K`. Then `I 𝟙` is a
direct summand of `I Y`; with `c` the complement, the four objects
`I 𝟙`, `I S`, `I (S ⊗ S)`, `c` have one-dimensional endomorphisms, no non-zero morphisms between
two of them, and `⟨T (A i), A j⟩ = HaagerupGram.dualMatrix i j`; every object with
one-dimensional endomorphisms that receives a non-zero morphism from some `T (A i)` is
isomorphic to some `A j` (`Rules.exists_four`).

All dimensions reduce to `C` by `IsInduction.finrank_ind` and `T (I X) ≅ I (X ⊗ G)`, where they
are scalar products of multiplicity vectors in the six simple objects. Those for `c` follow by
subtraction from `I Y ≅ I 𝟙 ⊞ c`; the numbers are checked by `decide`.
-/

open CategoryTheory Limits Module MonoidalCategory

universe v' u' v u

namespace CategoryTheory.HaagerupCount

open Subfactor.HaagerupGram (evenMatrix dualMatrix)

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [HasBinaryBiproducts D]

variable (k) in
/-- Induction from a Frobenius class `K` of `C` with generator `G` to a Schur class `L` of
`D`: a functor `I : C ⥤ D` that maps `K` to `L` and a functor `T : D ⥤ D` ("tensoring with
`G`") that maps `L` to `L` and preserves binary direct sums, with `T (I X) ≅ I (X ⊗ G)` and
`dim Hom (I X, I Z) = dim Hom (X, G ⊗ Z)` for `X`, `Z` in `K`. -/
structure IsInduction (K : ObjectProperty C) (G : C) (L : ObjectProperty D) (I : C ⥤ D)
    (T : D ⥤ D) : Prop where
  /-- The target class is a Schur class. -/
  schur : L.IsSchurClass k
  /-- Induction maps `K` to `L`. -/
  prop_ind : ∀ {X : C}, K X → L (I.obj X)
  /-- Tensoring with `G` preserves `L`. -/
  prop_step : ∀ {W : D}, L W → L (T.obj W)
  /-- Tensoring with `G` preserves binary direct sums. -/
  step_biprod : ∀ W W' : D, Nonempty (T.obj (W ⊞ W') ≅ T.obj W ⊞ T.obj W')
  /-- Tensoring with `G` after induction is induction after tensoring with `G`. -/
  step_ind : ∀ X : C, Nonempty (T.obj (I.obj X) ≅ I.obj (X ⊗ G))
  /-- Morphisms between induced objects. -/
  finrank_ind : ∀ {X Z : C}, K X → K Z →
    finrank k (I.obj X ⟶ I.obj Z) = finrank k (X ⟶ G ⊗ Z)

/-- The four objects `I 𝟙`, `I S`, `I (S ⊗ S)` and `c`. -/
def four (I : C ⥤ D) (S : C) (c : D) : Fin 4 → D :=
  ![I.obj (𝟙_ C), I.obj S, I.obj (S ⊗ S), c]

/-! ### The numbers -/

/-- The objects `𝟙`, `S`, `S ⊗ S` and `Y`, whose images under induction are `I 𝟙`, `I S`,
`I (S ⊗ S)` and `I Y ≅ I 𝟙 ⊞ c`. -/
def base (S Y : C) : Fin 4 → C :=
  ![𝟙_ C, S, S ⊗ S, Y]

/-- The multiplicities of the six objects in `𝟙`, `S`, `S ⊗ S` and `Y`. -/
def baseVec : Fin 4 → Fin 3 ⊕ Fin 3 → ℕ :=
  ![Pi.single (Sum.inl 0) 1, Pi.single (Sum.inl 1) 1, Pi.single (Sum.inl 2) 1,
    Pi.single (Sum.inr 0) 1]

/-- The multiplicity of `I 𝟙` in the difference between `I (base S Y i)` and the `i`-th of the
four objects: `1` for `I Y ≅ I 𝟙 ⊞ c`, and `0` for the other three. -/
def baseCorr : Fin 4 → ℕ :=
  ![0, 0, 0, 1]

/-- The number `dim Hom (I X i, I X j)` for `X = base S Y`. -/
def indGram (i j : Fin 4) : ℕ :=
  ∑ u, baseVec i u * leftMatrix.mulVec (baseVec j) u

/-- The number `dim Hom (T (I X i), I X j)` for `X = base S Y`. -/
def stepGram (i j : Fin 4) : ℕ :=
  ∑ u, (evenMatrix (Fin 3)).mulVec (baseVec i) u * leftMatrix.mulVec (baseVec j) u

/-- The number `dim Hom (T (I X i), T (I X j))` for `X = base S Y`. -/
def stepStepGram (i j : Fin 4) : ℕ :=
  ∑ u, (evenMatrix (Fin 3)).mulVec (baseVec i) u *
    leftMatrix.mulVec ((evenMatrix (Fin 3)).mulVec (baseVec j)) u

/-- The entry of `indGram` at `(0, 0)` is `1`. -/
theorem indGram_zero_zero : indGram 0 0 = 1 := by decide

/-- The entry of `indGram` at `(0, 3)` is `1`. -/
theorem indGram_zero_three : indGram 0 3 = 1 := by decide

/-- The dimensions of the spaces of morphisms between the four objects. -/
theorem indGram_corr (i j : Fin 4) :
    indGram i j + baseCorr i * baseCorr j * indGram 0 0 -
      (baseCorr i * indGram 0 j + baseCorr j * indGram i 0) = if i = j then 1 else 0 := by
  revert i j
  decide

/-- The dimensions of the spaces of morphisms from the four objects tensored with `G` to the
four objects. -/
theorem stepGram_corr (i j : Fin 4) :
    stepGram i j + baseCorr i * baseCorr j * stepGram 0 0 -
      (baseCorr i * stepGram 0 j + baseCorr j * stepGram i 0) = dualMatrix i j := by
  have key : ∀ p : Fin 4 × Fin 4, stepGram p.1 p.2 + baseCorr p.1 * baseCorr p.2 * stepGram 0 0 -
      (baseCorr p.1 * stepGram 0 p.2 + baseCorr p.2 * stepGram p.1 0) = dualMatrix p.1 p.2 := by
    decide
  exact key (i, j)

/-- The dimensions of the spaces of endomorphisms of the four objects tensored with `G`. -/
theorem stepStepGram_corr (i : Fin 4) :
    stepStepGram i i + baseCorr i * baseCorr i * stepStepGram 0 0 -
      (baseCorr i * stepStepGram 0 i + baseCorr i * stepStepGram i 0) =
        ∑ j, dualMatrix i j ^ 2 := by
  revert i
  decide

/-- The arithmetic of a complement on both sides: from `a + s b = c`, `b + t g₀₀ = g₀ⱼ` and
`c + t gᵢ₀ = gᵢⱼ` one gets `a = gᵢⱼ + s t g₀₀ - (s g₀ⱼ + t gᵢ₀)`. -/
theorem eq_sub_of_add_mul_eq {a b c s t g00 g0j gi0 gij : ℕ} (h1 : a + s * b = c)
    (h2 : b + t * g00 = g0j) (h3 : c + t * gi0 = gij) :
    a = gij + s * t * g00 - (s * g0j + t * gi0) := by
  subst h1 h2 h3
  exact Nat.eq_sub_of_add_eq (by ring)

/-! ### Morphisms between induced objects -/

variable {K : ObjectProperty C} {G S Y : C} {L : ObjectProperty D} {I : C ⥤ D} {T : D ⥤ D}

namespace Rules

section Induced

variable (hK : K.IsFrobeniusClass k G) (h : Rules G S Y) (h5 : IsEmpty (S ≅ 𝟙_ C))
  (hI : IsInduction k K G L I T)

include hK h h5 hI

/-- Morphisms between the images under induction of two objects with multiplicities. -/
theorem finrank_ind_hom_ind {n n' : Fin 3 ⊕ Fin 3 → ℕ} {X Z : C}
    (hX : K.HasMultiplicity k (six S Y) n X) (hZ : K.HasMultiplicity k (six S Y) n' Z) :
    finrank k (I.obj X ⟶ I.obj Z) = ∑ u, n u * leftMatrix.mulVec n' u := by
  rw [hI.finrank_ind hX.1 hZ.1]
  exact ObjectProperty.HasMultiplicity.finrank_hom hK.toIsSchurClass (h.prop_six hK)
    (h.finrank_six_hom_six hK h5) hX
    (ObjectProperty.HasMultiplicity.tensorLeft hK (h.prop_six hK) leftMatrix
      (h.hasMultiplicity_gen_tensor hK) hZ)

/-- Morphisms from an induced object tensored with `G` to an induced object. -/
theorem finrank_step_ind_hom_ind {n n' : Fin 3 ⊕ Fin 3 → ℕ} {X Z : C}
    (hX : K.HasMultiplicity k (six S Y) n X) (hZ : K.HasMultiplicity k (six S Y) n' Z) :
    finrank k (T.obj (I.obj X) ⟶ I.obj Z) =
      ∑ u, (evenMatrix (Fin 3)).mulVec n u * leftMatrix.mulVec n' u := by
  obtain ⟨e⟩ := hI.step_ind X
  rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e (Iso.refl _)]
  exact h.finrank_ind_hom_ind hK h5 hI
    (ObjectProperty.HasMultiplicity.tensorRight hK (h.prop_six hK) (evenMatrix (Fin 3))
      (h.hasMultiplicity_tensor_gen hK) hX) hZ

/-- Morphisms between two induced objects tensored with `G`. -/
theorem finrank_step_ind_hom_step_ind {n n' : Fin 3 ⊕ Fin 3 → ℕ} {X Z : C}
    (hX : K.HasMultiplicity k (six S Y) n X) (hZ : K.HasMultiplicity k (six S Y) n' Z) :
    finrank k (T.obj (I.obj X) ⟶ T.obj (I.obj Z)) =
      ∑ u, (evenMatrix (Fin 3)).mulVec n u *
        leftMatrix.mulVec ((evenMatrix (Fin 3)).mulVec n') u := by
  obtain ⟨e⟩ := hI.step_ind X
  obtain ⟨e'⟩ := hI.step_ind Z
  rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e e']
  exact h.finrank_ind_hom_ind hK h5 hI
    (ObjectProperty.HasMultiplicity.tensorRight hK (h.prop_six hK) (evenMatrix (Fin 3))
      (h.hasMultiplicity_tensor_gen hK) hX)
    (ObjectProperty.HasMultiplicity.tensorRight hK (h.prop_six hK) (evenMatrix (Fin 3))
      (h.hasMultiplicity_tensor_gen hK) hZ)

end Induced

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The objects `𝟙`, `S`, `S ⊗ S` and `Y` are sums of the six objects, with the multiplicities
`baseVec`. -/
theorem hasMultiplicity_base (hK : K.IsFrobeniusClass k G) (h : Rules G S Y) (i : Fin 4) :
    K.HasMultiplicity k (six S Y) (baseVec i) (base S Y i) :=
  match i with
  | 0 => ObjectProperty.HasMultiplicity.single (h.prop_six hK) (Sum.inl 0)
  | 1 => ObjectProperty.HasMultiplicity.single (h.prop_six hK) (Sum.inl 1)
  | 2 => ObjectProperty.HasMultiplicity.single (h.prop_six hK) (Sum.inl 2)
  | 3 => ObjectProperty.HasMultiplicity.of_iso hK.toIsSchurClass
      (ObjectProperty.HasMultiplicity.single (h.prop_six hK) (Sum.inr 0)) (λ_ Y)

/-- **The four induced objects.** Under the Haagerup fusion rules with `S ≇ 𝟙`, and for an
induction `I` with its functor `T` of tensoring with the generator: `I 𝟙` is a direct summand of
`I Y`, and with `c` the complement the four objects `I 𝟙`, `I S`, `I (S ⊗ S)`, `c` have
one-dimensional endomorphisms and no non-zero morphisms between two of them, the dimensions of
the spaces of morphisms from `T (A i)` to `A j` are the entries of `dualMatrix`, and every object
with one-dimensional endomorphisms that receives a non-zero morphism from some `T (A i)` is
isomorphic to one of the four. -/
theorem exists_four (hK : K.IsFrobeniusClass k G) (h : Rules G S Y)
    (h5 : IsEmpty (S ≅ 𝟙_ C)) (hI : IsInduction k K G L I T) :
    ∃ c : D, L c ∧ Nonempty (I.obj Y ≅ I.obj (𝟙_ C) ⊞ c) ∧
      (∀ i j, finrank k (four I S c i ⟶ four I S c j) = if i = j then 1 else 0) ∧
      (∀ i j, finrank k (T.obj (four I S c i) ⟶ four I S c j) =
        Subfactor.HaagerupGram.dualMatrix i j) ∧
      ∀ (i : Fin 4) (W : D), L W → finrank k (W ⟶ W) = 1 →
        finrank k (T.obj (four I S c i) ⟶ W) ≠ 0 → ∃ j, Nonempty (W ≅ four I S c j) := by
  have hs : L.IsSchurClass k := hI.schur
  have hb := h.hasMultiplicity_base hK
  -- the dimensions between the images of `𝟙`, `S`, `S ⊗ S` and `Y`
  have G1 : ∀ i j, finrank k (I.obj (base S Y i) ⟶ I.obj (base S Y j)) = indGram i j :=
    fun i j => h.finrank_ind_hom_ind hK h5 hI (hb i) (hb j)
  have G2 : ∀ i j, finrank k (T.obj (I.obj (base S Y i)) ⟶ I.obj (base S Y j)) = stepGram i j :=
    fun i j => h.finrank_step_ind_hom_ind hK h5 hI (hb i) (hb j)
  have G3 : ∀ i j, finrank k (T.obj (I.obj (base S Y i)) ⟶ T.obj (I.obj (base S Y j))) =
      stepStepGram i j := fun i j => h.finrank_step_ind_hom_step_ind hK h5 hI (hb i) (hb j)
  have hLJ : ∀ i, L (I.obj (base S Y i)) := fun i => hI.prop_ind (hb i).1
  -- the complement of `I 𝟙` in `I Y`
  obtain ⟨c, hc, ⟨e⟩⟩ := hs.exists_iso_biprod (hLJ 0) (hLJ 3)
    ((G1 0 0).trans indGram_zero_zero) (by rw [G1 0 3, indGram_zero_three]; exact one_ne_zero)
  refine ⟨c, hc, ⟨e⟩, ?_⟩
  have hLA : ∀ i, L (four I S c i) := fun i =>
    match i with
    | 0 => hLJ 0
    | 1 => hLJ 1
    | 2 => hLJ 2
    | 3 => hc
  -- each of the four objects is the image of a base object, up to a copy of `I 𝟙`
  have hAJ : ∀ i, (baseCorr i = 0 ∧ four I S c i = I.obj (base S Y i)) ∨
      (baseCorr i = 1 ∧
        Nonempty (I.obj (base S Y i) ≅ I.obj (base S Y 0) ⊞ four I S c i)) := fun i =>
    match i with
    | 0 => Or.inl ⟨rfl, rfl⟩
    | 1 => Or.inl ⟨rfl, rfl⟩
    | 2 => Or.inl ⟨rfl, rfl⟩
    | 3 => Or.inr ⟨rfl, ⟨e⟩⟩
  have c1 : ∀ i W, L W → finrank k (four I S c i ⟶ W) +
      baseCorr i * finrank k (I.obj (base S Y 0) ⟶ W) = finrank k (I.obj (base S Y i) ⟶ W) := by
    intro i W hW
    rcases hAJ i with ⟨h0, hA⟩ | ⟨h1, ⟨e'⟩⟩
    · rw [h0, hA, zero_mul, add_zero]
    · rw [h1, one_mul, ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e' (Iso.refl W),
        hs.finrank_biprod_hom (hLJ 0) (hLA i) hW, add_comm]
  have c2 : ∀ i W, L W → finrank k (W ⟶ four I S c i) +
      baseCorr i * finrank k (W ⟶ I.obj (base S Y 0)) = finrank k (W ⟶ I.obj (base S Y i)) := by
    intro i W hW
    rcases hAJ i with ⟨h0, hA⟩ | ⟨h1, ⟨e'⟩⟩
    · rw [h0, hA, zero_mul, add_zero]
    · rw [h1, one_mul, ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl W) e',
        hs.finrank_hom_biprod (hLJ 0) (hLA i) hW, add_comm]
  have c3 : ∀ i W, L W → finrank k (T.obj (four I S c i) ⟶ W) +
      baseCorr i * finrank k (T.obj (I.obj (base S Y 0)) ⟶ W) =
        finrank k (T.obj (I.obj (base S Y i)) ⟶ W) := by
    intro i W hW
    rcases hAJ i with ⟨h0, hA⟩ | ⟨h1, ⟨e'⟩⟩
    · rw [h0, hA, zero_mul, add_zero]
    · obtain ⟨e₂⟩ := hI.step_biprod (I.obj (base S Y 0)) (four I S c i)
      rw [h1, one_mul, ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
        (T.mapIso e' ≪≫ e₂) (Iso.refl W),
        hs.finrank_biprod_hom (hI.prop_step (hLJ 0)) (hI.prop_step (hLA i)) hW, add_comm]
  have c4 : ∀ i W, L W → finrank k (W ⟶ T.obj (four I S c i)) +
      baseCorr i * finrank k (W ⟶ T.obj (I.obj (base S Y 0))) =
        finrank k (W ⟶ T.obj (I.obj (base S Y i))) := by
    intro i W hW
    rcases hAJ i with ⟨h0, hA⟩ | ⟨h1, ⟨e'⟩⟩
    · rw [h0, hA, zero_mul, add_zero]
    · obtain ⟨e₂⟩ := hI.step_biprod (I.obj (base S Y 0)) (four I S c i)
      rw [h1, one_mul, ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl W)
        (T.mapIso e' ≪≫ e₂),
        hs.finrank_hom_biprod (hI.prop_step (hLJ 0)) (hI.prop_step (hLA i)) hW, add_comm]
  -- the three tables
  have t1 : ∀ i j, finrank k (four I S c i ⟶ four I S c j) = if i = j then 1 else 0 := by
    intro i j
    have h1 := c1 i _ (hLA j)
    have h2 := c2 j _ (hLJ 0)
    have h3 := c2 j _ (hLJ i)
    rw [G1 0 0, G1 0 j] at h2
    rw [G1 i 0, G1 i j] at h3
    rw [← indGram_corr i j]
    exact eq_sub_of_add_mul_eq h1 h2 h3
  have t2 : ∀ i j, finrank k (T.obj (four I S c i) ⟶ four I S c j) = dualMatrix i j := by
    intro i j
    have h1 := c3 i _ (hLA j)
    have h2 := c2 j _ (hI.prop_step (hLJ 0))
    have h3 := c2 j _ (hI.prop_step (hLJ i))
    rw [G2 0 0, G2 0 j] at h2
    rw [G2 i 0, G2 i j] at h3
    rw [← stepGram_corr i j]
    exact eq_sub_of_add_mul_eq h1 h2 h3
  have t3 : ∀ i, finrank k (T.obj (four I S c i) ⟶ T.obj (four I S c i)) =
      ∑ j, dualMatrix i j ^ 2 := by
    intro i
    have h1 := c3 i _ (hI.prop_step (hLA i))
    have h2 := c4 i _ (hI.prop_step (hLJ 0))
    have h3 := c4 i _ (hI.prop_step (hLJ i))
    rw [G3 0 0, G3 0 i] at h2
    rw [G3 i 0, G3 i i] at h3
    rw [← stepStepGram_corr i]
    exact eq_sub_of_add_mul_eq h1 h2 h3
  refine ⟨t1, t2, fun i W hW hW1 hne => ?_⟩
  refine hs.exists_iso_of_finrank_end_eq (T := four I S c) hLA t1 (hI.prop_step (hLA i)) ?_ hW
    hW1 hne
  rw [t3 i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs.finrank_comm (hLA j) (hI.prop_step (hLA i)), t2 i j]

end Rules

end CategoryTheory.HaagerupCount
